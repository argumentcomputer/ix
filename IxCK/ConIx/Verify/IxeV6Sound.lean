module

public import IxCK.ConIx.Verify.IxeV6PhaseA
public import IxCK.ConIx.Verify.FastSound
public import IxCK.ConIx.ABI
import all IxCK.ConIx.Verify.IxeV6PhaseA
import all IxCK.Kernel.Verify.Cached.NativeABIRefCore
import all IxCK.Kernel.Verify.Cached.NativeABIRef
import IxCK.Kernel.Model.Capstone

public section

/-!
# End-to-End ZFC+ω Soundness of `.ixe` v6 Ingress & `ConIxABI` (`IxCK.ConIx.Verify.IxeV6Sound`)

Seals Pass-4 `P0-2` end-to-end:
1. **Section 3 (`envAtOfSteps` & `FastEnvSim`):** Constructs the prefix environment family
   `envAtOfSteps ceFin steps` from the Phase-A declaration trace `IxePhaseAInv` (zero circularity!)
   and proves `ixePhaseA_fastEnvSim : FastEnvSim res.env (envAtOfSteps stFin.env steps)`.
2. **Section 4 (Phase-B `IxeCacheProv` + Forward Replay + ZFC+ω Capstones):**
   Proves `checkOneConIxTask_ixe_sound`, `checkConIxBatchLoop_ixe_sound`, and forward replay
   `replayIxeEvents` combining `ConIx-KHM` accept-only fast path (`conIxFast_accept_sound`) AND
   verified `IxCK.Native` fallback (`checkHDeclPairCachedExpected_sound_prefix`) + `sorryAx`
   skip (`checkConstantValCached_rulesJ`), exporting:
   - `finalizeStreamedIxe_checkBatch_cached_has_model`
   - `conIxABI_ixeV6_cached_has_model`
   - `conIxABI_ixeV6_has_model`
   - `conIxABI_ixeV6_no_proof_of_False`
   - `conIxABI_ixeV6_no_proof_of_Empty`

Strictly `⊆ [propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` `admit`, `0` custom axioms).
-/

set_option autoImplicit false

namespace Ix.ConIx.Verify

open Ix.ConIx
open Ix.Kernel (CheckMode Env Expr HExpr Key Level LevelParam Literal BinderMeta
  ConstantVal ConstantInfo Declaration ReducibilityHint FinalHEnv CheckCache
  LiftCache UnliftCache KeyTrie PhaseAEnv EnvWF RecCtorsResolved NatOpGuardInv
  FinalHEnvInv FinalHEnvShapeInv FinalHEnvAgree HEnvAgree FinalHCapsMatch FinalHEnvPrefix
  EnvThmSub EnvThmEquiv EnvExt StoreClosed SetTheory reservedBasisNames
  falseName emptyName natOpNames natDivModNames HConstInfo HDeclTask
  hConstsResolveAtC annotateCached checkConstantValCached checkHDeclPairCachedExpected
  checkConstantValCached_rulesJ checkHDeclPairCachedExpected_sound_prefix
  finalHEnvAgree_of_prefix cfTaskCtx nativeEnvEmpty nativeWorkerCacheEmpty cfk1Magic
  hAllLevelParamsDefined mkTrieOfEnv HNoLateAux)
open Ix.Kernel.Rules (Grade Annot Infer Red DefEq)
open Ix.Kernel.Semantics (ConstantValRunJ ValueFrontRunJ DeclRunJ DeclUniformRunJ)
open Ix.Kernel.Model (rulesJ rulesJ_thmValue judgeSound_rulesJ_of axiomBits_rulesJ
  EnvModelT EnvModelTU declStep_preservesTU no_constant_of_False no_constant_of_Empty)

universe w

private local instance (priority := high) : BEq UInt8 := ⟨beqU8⟩
private local instance (priority := high) : BEq UInt32 := ⟨beqU32⟩
private local instance (priority := high) : BEq UInt64 := ⟨beqU64⟩
private local instance (priority := high) : BEq Nat := ⟨Nat.beq⟩
private local instance (priority := high) : BEq Bool := ⟨beqBool⟩

/-! ## Section 3A: Foundational Transport Helpers -/

theorem lvlDenotes_of_ofEnv {ce : ConIxEnv} {a : ConIxArena} (henv : a.env = ce) :
    ∀ {u : LevelId} {L : Level},
      LvlDenotes (ConIxArena.ofEnv ce 64 64) u L → LvlDenotes a u L := by
  have hlive : ∀ u : LevelId, LiveLvlHandle (ConIxArena.ofEnv ce 64 64) u →
      isScratchHandle u = false ∧ u.toNat < ce.levels.info.size ∧ LiveLvlHandle a u := by
    intro u hu
    have ⟨hns, hlt⟩ := (ofEnv_liveLvl_iff 64 64 u).mp hu
    refine ⟨hns, hlt, ?_⟩
    unfold LiveLvlHandle; simp only [hns, Bool.false_eq_true, ↓reduceIte, henv]; exact hlt
  have hInfo : ∀ u : LevelId, isScratchHandle u = false →
      a.lvlInfo u = (ConIxArena.ofEnv ce 64 64).lvlInfo u ∧
      a.lvlTag u = (ConIxArena.ofEnv ce 64 64).lvlTag u ∧
      a.lvlArg0 u = (ConIxArena.ofEnv ce 64 64).lvlArg0 u ∧
      a.lvlArg1 u = (ConIxArena.ofEnv ce 64 64).lvlArg1 u := by
    intro u hns
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold ConIxArena.lvlInfo; simp [hns, henv]
    · unfold ConIxArena.lvlTag ConIxArena.lvlInfo; simp [hns, henv]
    · unfold ConIxArena.lvlArg0; simp [hns, henv]
    · unfold ConIxArena.lvlArg1; simp [hns, henv]
  intro u L hd
  induction hd with
  | zero hr ht =>
    have ⟨hns, _, hr'⟩ := hlive _ hr
    have ⟨_, hte, _, _⟩ := hInfo _ hns
    exact .zero hr' (hte.trans ht)
  | succ hr ht ha0 _ ih =>
    have ⟨hns, _, hr'⟩ := hlive _ hr
    have ⟨_, hte, ha0e, _⟩ := hInfo _ hns
    exact .succ hr' (hte.trans ht) (ha0e.trans ha0) ih
  | max hr ht ha0 ha1 _ _ ih1 ih2 =>
    have ⟨hns, _, hr'⟩ := hlive _ hr
    have ⟨_, hte, ha0e, ha1e⟩ := hInfo _ hns
    exact .max hr' (hte.trans ht) (ha0e.trans ha0) (ha1e.trans ha1) ih1 ih2
  | imax hr ht ha0 ha1 _ _ ih1 ih2 =>
    have ⟨hns, _, hr'⟩ := hlive _ hr
    have ⟨_, hte, ha0e, ha1e⟩ := hInfo _ hns
    exact .imax hr' (hte.trans ht) (ha0e.trans ha0) (ha1e.trans ha1) ih1 ih2
  | param hr ht ha0 =>
    have ⟨hns, _, hr'⟩ := hlive _ hr
    have ⟨_, hte, ha0e, _⟩ := hInfo _ hns
    exact .param hr' (hte.trans ht) (ha0e.trans ha0)

theorem exprDenotes_of_ofEnv {ce : ConIxEnv} {a : ConIxArena} (henv : a.env = ce) :
    ∀ {e : ExprId} {E : Expr .anon},
      ExprDenotes (ConIxArena.ofEnv ce 64 64) e E → ExprDenotes a e E := by
  have hreal : ∀ e : ExprId, RealExprHandle (ConIxArena.ofEnv ce 64 64) e →
      isScratchHandle e = false ∧ RealExprHandle a e := by
    intro e he
    have ⟨hns, hne, hlt⟩ := (ofEnv_realExpr_iff 64 64 e).mp he
    refine ⟨hns, ?_⟩
    unfold RealExprHandle; simp only [hns, Bool.false_eq_true, ↓reduceIte, henv]; exact ⟨hne, hlt⟩
  have hSlot : ∀ e : ExprId, isScratchHandle e = false →
      a.exprInfo e = (ConIxArena.ofEnv ce 64 64).exprInfo e ∧
      a.exprTag e = (ConIxArena.ofEnv ce 64 64).exprTag e ∧
      a.exprPwCode e = (ConIxArena.ofEnv ce 64 64).exprPwCode e ∧
      a.exprArg0 e = (ConIxArena.ofEnv ce 64 64).exprArg0 e ∧
      a.exprArg1 e = (ConIxArena.ofEnv ce 64 64).exprArg1 e := by
    intro e hns
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold ConIxArena.exprInfo; simp [hns, henv]
    · unfold ConIxArena.exprTag ConIxArena.exprInfo; simp [hns, henv]
    · unfold ConIxArena.exprPwCode ConIxArena.exprInfo; simp [hns, henv]
    · unfold ConIxArena.exprArg0; simp [hns, henv]
    · unfold ConIxArena.exprArg1; simp [hns, henv]
  intro e E hd
  induction hd with
  | bvar hr ht ha0 =>
    have ⟨hns, hr'⟩ := hreal _ hr; have ⟨_, hte, _, ha0e, _⟩ := hSlot _ hns
    exact .bvar hr' (hte.trans ht) (ha0e.trans ha0)
  | fvar hr ht ha0 ha1 _ ih =>
    have ⟨hns, hr'⟩ := hreal _ hr; have ⟨_, hte, _, ha0e, ha1e⟩ := hSlot _ hns
    exact .fvar hr' (hte.trans ht) (ha0e.trans ha0) (ha1e.trans ha1) ih
  | sort hr ht ha0 hu =>
    have ⟨hns, hr'⟩ := hreal _ hr; have ⟨_, hte, _, ha0e, _⟩ := hSlot _ hns
    exact .sort hr' (hte.trans ht) (ha0e.trans ha0) (lvlDenotes_of_ofEnv henv hu)
  | @const0 _ cid hr ht ha0 =>
    have ⟨hns, hr'⟩ := hreal _ hr; have ⟨_, hte, _, ha0e, _⟩ := hSlot _ hns
    have hk : a.env.keyOfCid cid = (ConIxArena.ofEnv ce 64 64).env.keyOfCid cid := by rw [henv, env_ofEnv]
    rw [← hk]; exact .const0 hr' (hte.trans ht) (ha0e.trans ha0)
  | @const1 _ cid _ _ hr ht ha0 ha1 hu =>
    have ⟨hns, hr'⟩ := hreal _ hr; have ⟨_, hte, _, ha0e, ha1e⟩ := hSlot _ hns
    have hk : a.env.keyOfCid cid = (ConIxArena.ofEnv ce 64 64).env.keyOfCid cid := by rw [henv, env_ofEnv]
    rw [← hk]; exact .const1 hr' (hte.trans ht) (ha0e.trans ha0) (ha1e.trans ha1) (lvlDenotes_of_ofEnv henv hu)
  | @const _ cid p _ hr ht ha0 ha1 hsl hlen hus =>
    have ⟨hns, hr'⟩ := hreal _ hr; have ⟨_, hte, _, ha0e, ha1e⟩ := hSlot _ hns
    have hk : a.env.keyOfCid cid = (ConIxArena.ofEnv ce 64 64).env.keyOfCid cid := by rw [henv, env_ofEnv]
    rw [← hk]
    cases hb : Nat.ble 33554432 (lvlSliceStart p) with
    | true =>
      unfold LiveLvlSlice at hsl
      simp only [hb, ↓reduceIte, ConIxArena.ofEnv, ScratchExprSoA.empty] at hsl
      have h0 : lvlSliceStart p - 33554432 + lvlSliceLen p = 0 := Nat.le_zero.mp hsl
      have hlen0 : lvlSliceLen p = 0 := by omega
      have hsl' : LiveLvlSlice a p := by
        unfold LiveLvlSlice; simp only [hb, ↓reduceIte, h0]; exact Nat.zero_le _
      exact .const hr' (hte.trans ht) (ha0e.trans ha0) (ha1e.trans ha1) hsl' hlen
        (fun i hi => by omega)
    | false =>
      have hsl' : LiveLvlSlice a p := by
        unfold LiveLvlSlice at hsl ⊢
        simp only [hb, Bool.false_eq_true, ↓reduceIte, env_ofEnv] at hsl
        simp only [hb, Bool.false_eq_true, ↓reduceIte, henv]; exact hsl
      refine .const hr' (hte.trans ht) (ha0e.trans ha0) (ha1e.trans ha1) hsl' hlen (fun i hi => ?_)
      have hlat : a.lvlSliceElemAt p i = (ConIxArena.ofEnv ce 64 64).lvlSliceElemAt p i := by
        unfold ConIxArena.lvlSliceElemAt
        simp only [hb, Bool.false_eq_true, ↓reduceIte, henv, env_ofEnv]
      rw [hlat]; exact lvlDenotes_of_ofEnv henv (hus i hi)
  | app hr ht ha0 ha1 _ _ ih1 ih2 =>
    have ⟨hns, hr'⟩ := hreal _ hr; have ⟨_, hte, _, ha0e, ha1e⟩ := hSlot _ hns
    exact .app hr' (hte.trans ht) (ha0e.trans ha0) (ha1e.trans ha1) ih1 ih2
  | lam hr ht ha0 ha1 _ _ ih1 ih2 =>
    have ⟨hns, hr'⟩ := hreal _ hr; have ⟨_, hte, hpwe, ha0e, ha1e⟩ := hSlot _ hns
    rw [← hpwe]; exact .lam hr' (hte.trans ht) (ha0e.trans ha0) (ha1e.trans ha1) ih1 ih2
  | forallE hr ht ha0 ha1 _ _ ih1 ih2 =>
    have ⟨hns, hr'⟩ := hreal _ hr; have ⟨_, hte, hpwe, ha0e, ha1e⟩ := hSlot _ hns
    rw [← hpwe]; exact .forallE hr' (hte.trans ht) (ha0e.trans ha0) (ha1e.trans ha1) ih1 ih2
  | @letE _ _ ex _ _ _ _ _ hr ht ha0 ha1 hex hx0 hx1 _ _ _ ih1 ih2 ih3 =>
    have ⟨hns, hr'⟩ := hreal _ hr; have ⟨_, hte, _, ha0e, ha1e⟩ := hSlot _ hns
    have hxe : LiveExtraHandle a ex ∧ a.extra0At ex = (ConIxArena.ofEnv ce 64 64).extra0At ex ∧
        a.extra1At ex = (ConIxArena.ofEnv ce 64 64).extra1At ex := by
      unfold LiveExtraHandle at hex ⊢
      cases hsx : isScratchHandle ex with
      | true =>
        simp only [hsx, ↓reduceIte, ConIxArena.ofEnv, ScratchExprSoA.empty] at hex
        exact absurd hex (Nat.not_lt_zero _)
      | false =>
        simp only [hsx, Bool.false_eq_true, ↓reduceIte, env_ofEnv] at hex
        refine ⟨by simp [henv]; exact hex,
          by unfold ConIxArena.extra0At; simp [hsx, henv],
          by unfold ConIxArena.extra1At; simp [hsx, henv]⟩
    exact .letE hr' (hte.trans ht) (ha0e.trans ha0) (ha1e.trans ha1) hxe.1
      (hxe.2.1.trans hx0) (hxe.2.2.trans hx1) ih1 ih2 ih3
  | natImm hr ht ha0 ha1 =>
    have ⟨hns, hr'⟩ := hreal _ hr; have ⟨_, hte, _, ha0e, ha1e⟩ := hSlot _ hns
    exact .natImm hr' (hte.trans ht) (ha0e.trans ha0) (ha1e.trans ha1)
  | @natBig _ idx hr ht ha0 hnat =>
    have ⟨hns, hr'⟩ := hreal _ hr; have ⟨_, hte, _, ha0e, _⟩ := hSlot _ hns
    have hnat' : LiveNatHandle a idx := by
      unfold LiveNatHandle at hnat ⊢
      cases hsn : isScratchHandle idx with
      | true =>
        simp only [hsn, ↓reduceIte, ConIxArena.ofEnv, ScratchExprSoA.empty] at hnat
        exact absurd hnat (Nat.not_lt_zero _)
      | false =>
        simp only [hsn, Bool.false_eq_true, ↓reduceIte, env_ofEnv] at hnat
        simp [henv]; exact hnat
    have hnp : a.natPoolAt idx = (ConIxArena.ofEnv ce 64 64).natPoolAt idx := by
      unfold LiveNatHandle at hnat
      cases hsn : isScratchHandle idx with
      | true =>
        simp only [hsn, ↓reduceIte, ConIxArena.ofEnv, ScratchExprSoA.empty] at hnat
        exact absurd hnat (Nat.not_lt_zero _)
      | false => unfold ConIxArena.natPoolAt; simp [hsn, henv]
    rw [← hnp]; exact .natBig hr' (hte.trans ht) (ha0e.trans ha0) hnat'
  | @strLit e0 sOff sLen hr ht ha0 ha1 hstr =>
    have ⟨hns, hr'⟩ := hreal _ hr; have ⟨_, hte, _, ha0e, ha1e⟩ := hSlot _ hns
    have hss : isScratchHandle sOff = false := by
      unfold LiveStrHandle at hstr
      cases hsn : isScratchHandle sOff with
      | false => rfl
      | true =>
        simp only [hsn, ↓reduceIte, ConIxArena.ofEnv, ScratchExprSoA.empty] at hstr
        exact absurd hstr.1 (Nat.not_lt_zero _)
    have hoff : a.strOffAt sOff = (ConIxArena.ofEnv ce 64 64).strOffAt sOff := by
      unfold ConIxArena.strOffAt; simp [hss, henv]
    have hstr' : LiveStrHandle a sOff sLen.toNat := by
      unfold LiveStrHandle at hstr ⊢
      simp only [hss, Bool.false_eq_true, ↓reduceIte, env_ofEnv] at hstr
      simp only [hss, Bool.false_eq_true, ↓reduceIte, henv, hoff]
      exact hstr
    have hsEq : a.strLitToString e0 = (ConIxArena.ofEnv ce 64 64).strLitToString e0 := by
      unfold ConIxArena.strLitToString
      rw [ha0e, ha1e, ha0, ha1]; dsimp only
      rw [hoff, hss]
      have hbytes : ∀ (rem i : Nat) (acc : ByteArray),
          ConIxArena.strLitBytesLoop a false ((ConIxArena.ofEnv ce 64 64).strOffAt sOff).toNat sLen.toNat rem i acc =
          ConIxArena.strLitBytesLoop (ConIxArena.ofEnv ce 64 64) false ((ConIxArena.ofEnv ce 64 64).strOffAt sOff).toNat sLen.toNat rem i acc := by
        intro rem; induction rem with
        | zero => intro _ _; rfl
        | succ r ih =>
          intro i acc; unfold ConIxArena.strLitBytesLoop
          split
          · rfl
          · have hb : a.strByteAt false (((ConIxArena.ofEnv ce 64 64).strOffAt sOff).toNat + i) =
                (ConIxArena.ofEnv ce 64 64).strByteAt false (((ConIxArena.ofEnv ce 64 64).strOffAt sOff).toNat + i) := by
              unfold ConIxArena.strByteAt; simp [henv]
            rw [hb]; exact ih _ _
      rw [hbytes]
    rw [← hsEq]; exact .strLit hr' (hte.trans ht) (ha0e.trans ha0) (ha1e.trans ha1) hstr'
  | @proj _ scid ex _ _ _ hr ht ha0 ha1 hex hx0 hx1 _ ih =>
    have ⟨hns, hr'⟩ := hreal _ hr; have ⟨_, hte, _, ha0e, ha1e⟩ := hSlot _ hns
    have hk : a.env.keyOfCid scid = (ConIxArena.ofEnv ce 64 64).env.keyOfCid scid := by rw [henv, env_ofEnv]
    have hxe : LiveExtraHandle a ex ∧ a.extra0At ex = (ConIxArena.ofEnv ce 64 64).extra0At ex ∧
        a.extra1At ex = (ConIxArena.ofEnv ce 64 64).extra1At ex := by
      unfold LiveExtraHandle at hex ⊢
      cases hsx : isScratchHandle ex with
      | true =>
        simp only [hsx, ↓reduceIte, ConIxArena.ofEnv, ScratchExprSoA.empty] at hex
        exact absurd hex (Nat.not_lt_zero _)
      | false =>
        simp only [hsx, Bool.false_eq_true, ↓reduceIte, env_ofEnv] at hex
        refine ⟨by simp [henv]; exact hex,
          by unfold ConIxArena.extra0At; simp [hsx, henv],
          by unfold ConIxArena.extra1At; simp [hsx, henv]⟩
    rw [← hk]
    exact .proj hr' (hte.trans ht) (ha0e.trans ha0) (ha1e.trans ha1) hxe.1
      (hxe.2.1.trans hx0) (hxe.2.2.trans hx1) ih

theorem exprNoEmptyKeys_of_constsResolve {env : Env .anon}
    (hEnvNE : ∀ k, (env.find? k).isSome = true → ¬ isConIxEmptyKey k) :
    ∀ {E : Expr .anon}, E.constsResolve env = true → E.hasFvar = false → ExprNoEmptyKeys E
  | .bvar _, _, _ | .sort _, _, _ | .lit _, _, _ => trivial
  | .fvar _ _, _, hfv => by simp [Expr.hasFvar] at hfv
  | .const k _, hcr, _ => hEnvNE k (by simpa [Expr.constsResolve, Expr.constsResolveBy] using hcr)
  | .app f x, hcr, hfv => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at hcr
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    exact ⟨exprNoEmptyKeys_of_constsResolve hEnvNE hcr.1 hfv.1,
           exprNoEmptyKeys_of_constsResolve hEnvNE hcr.2 hfv.2⟩
  | .lam t b _, hcr, hfv | .forallE t b _, hcr, hfv => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at hcr
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    exact ⟨exprNoEmptyKeys_of_constsResolve hEnvNE hcr.1 hfv.1,
           exprNoEmptyKeys_of_constsResolve hEnvNE hcr.2 hfv.2⟩
  | .letE t v b _, hcr, hfv => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at hcr
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    exact ⟨exprNoEmptyKeys_of_constsResolve hEnvNE hcr.1.1 hfv.1.1,
           exprNoEmptyKeys_of_constsResolve hEnvNE hcr.1.2 hfv.1.2,
           exprNoEmptyKeys_of_constsResolve hEnvNE hcr.2 hfv.2⟩
  | .proj sn _ s, hcr, hfv => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at hcr
    simp only [Expr.hasFvar] at hfv
    exact ⟨hEnvNE sn hcr.1, exprNoEmptyKeys_of_constsResolve hEnvNE hcr.2 hfv⟩

private def FVarIdxLt (d : Nat) : Expr .anon → Prop
  | .bvar _ | .sort _ | .const _ _ | .lit _ => True
  | .fvar i _ => i < d
  | .app f a | .lam f a _ | .forallE f a _ => FVarIdxLt d f ∧ FVarIdxLt d a
  | .letE t v b _ => FVarIdxLt d t ∧ FVarIdxLt d v ∧ FVarIdxLt d b
  | .proj _ _ s => FVarIdxLt d s

private theorem fvarIdxLt_mono {d₁ d₂ : Nat} (hle : d₁ ≤ d₂) :
    ∀ {e : Expr .anon}, FVarIdxLt d₁ e → FVarIdxLt d₂ e
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => trivial
  | .fvar _ _, h => Nat.lt_of_lt_of_le h hle
  | .app f a, ⟨h1, h2⟩ | .lam f a _, ⟨h1, h2⟩ | .forallE f a _, ⟨h1, h2⟩ =>
    ⟨fvarIdxLt_mono hle (e := f) h1, fvarIdxLt_mono hle (e := a) h2⟩
  | .letE t v b _, ⟨h1, h2, h3⟩ =>
    ⟨fvarIdxLt_mono hle (e := t) h1, fvarIdxLt_mono hle (e := v) h2, fvarIdxLt_mono hle (e := b) h3⟩
  | .proj _ _ s, h => fvarIdxLt_mono hle (e := s) h

private theorem fvarIdxLt_zero_of_hasFvar_false :
    ∀ {e : Expr .anon}, e.hasFvar = false → FVarIdxLt 0 e
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => trivial
  | .fvar _ _, h => by simp [Expr.hasFvar] at h
  | .app f a, h | .lam f a _, h | .forallE f a _, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    exact ⟨fvarIdxLt_zero_of_hasFvar_false (e := f) h.1, fvarIdxLt_zero_of_hasFvar_false (e := a) h.2⟩
  | .letE t v b _, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    exact ⟨fvarIdxLt_zero_of_hasFvar_false (e := t) h.1.1,
           fvarIdxLt_zero_of_hasFvar_false (e := v) h.1.2,
           fvarIdxLt_zero_of_hasFvar_false (e := b) h.2⟩
  | .proj _ _ s, h => fvarIdxLt_zero_of_hasFvar_false (e := s) h

private theorem hasFvar_false_of_fvarIdxLt_zero :
    ∀ {e : Expr .anon}, FVarIdxLt 0 e → e.hasFvar = false
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .fvar _ _, h => absurd h (Nat.not_lt_zero _)
  | .app f a, ⟨h1, h2⟩ | .lam f a _, ⟨h1, h2⟩ | .forallE f a _, ⟨h1, h2⟩ => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff]
    exact ⟨hasFvar_false_of_fvarIdxLt_zero (e := f) h1, hasFvar_false_of_fvarIdxLt_zero (e := a) h2⟩
  | .letE t v b _, ⟨h1, h2, h3⟩ => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff]
    exact ⟨⟨hasFvar_false_of_fvarIdxLt_zero (e := t) h1, hasFvar_false_of_fvarIdxLt_zero (e := v) h2⟩,
           hasFvar_false_of_fvarIdxLt_zero (e := b) h3⟩
  | .proj _ _ s, h => hasFvar_false_of_fvarIdxLt_zero (e := s) h

private theorem fvarIdxLt_instantiate1 {d : Nat} {v : Expr .anon} (hv : FVarIdxLt d v) :
    ∀ (e : Expr .anon) (k : Nat), FVarIdxLt d e → FVarIdxLt d (e.instantiate1 v k)
  | .bvar i, k, _ => by unfold Expr.instantiate1; split; exact hv; split <;> trivial
  | .fvar _ _, _, h => h
  | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => trivial
  | .app f a, k, ⟨h1, h2⟩ => ⟨fvarIdxLt_instantiate1 hv f k h1, fvarIdxLt_instantiate1 hv a k h2⟩
  | .lam t b _, k, ⟨h1, h2⟩ | .forallE t b _, k, ⟨h1, h2⟩ =>
    ⟨fvarIdxLt_instantiate1 hv t k h1, fvarIdxLt_instantiate1 hv b (k + 1) h2⟩
  | .letE t x b _, k, ⟨h1, h2, h3⟩ =>
    ⟨fvarIdxLt_instantiate1 hv t k h1, fvarIdxLt_instantiate1 hv x k h2, fvarIdxLt_instantiate1 hv b (k + 1) h3⟩
  | .proj _ _ s, k, h => fvarIdxLt_instantiate1 hv s k h

private theorem fvarIdxLt_abstract1 {d : Nat} :
    ∀ (e : Expr .anon) (depth : Nat), FVarIdxLt (d + 1) e → FVarIdxLt d (e.abstract1 d depth)
  | .bvar _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => trivial
  | .fvar i _, depth, h => by
    unfold Expr.abstract1
    split
    · trivial
    · rename_i hne; exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) hne
  | .app f a, depth, ⟨h1, h2⟩ => ⟨fvarIdxLt_abstract1 f depth h1, fvarIdxLt_abstract1 a depth h2⟩
  | .lam t b _, depth, ⟨h1, h2⟩ | .forallE t b _, depth, ⟨h1, h2⟩ =>
    ⟨fvarIdxLt_abstract1 t depth h1, fvarIdxLt_abstract1 b (depth + 1) h2⟩
  | .letE t x b _, depth, ⟨h1, h2, h3⟩ =>
    ⟨fvarIdxLt_abstract1 t depth h1, fvarIdxLt_abstract1 x depth h2, fvarIdxLt_abstract1 b (depth + 1) h3⟩
  | .proj _ _ s, depth, h => fvarIdxLt_abstract1 s depth h

private theorem annot_fvarIdxLt : ∀ {d : Nat} {e e' : Expr .anon}, Annot d e e' →
    FVarIdxLt d e → FVarIdxLt d e'
  | _, _, _, .bvar, _ | _, _, _, .sort, _ | _, _, _, .const, _ | _, _, _, .lit, _ => trivial
  | _, _, _, .fvar hlt, _ => hlt
  | _, _, _, .app hf ha, ⟨h1, h2⟩ => ⟨annot_fvarIdxLt hf h1, annot_fvarIdxLt ha h2⟩
  | _, _, _, .lam ht hb, ⟨h1, h2⟩ | _, _, _, .forallE ht hb, ⟨h1, h2⟩ =>
    ⟨annot_fvarIdxLt ht h1,
     fvarIdxLt_abstract1 _ 0 (annot_fvarIdxLt hb
       (fvarIdxLt_instantiate1 (Nat.lt_succ_self _) _ 0 (fvarIdxLt_mono (Nat.le_succ _) h2)))⟩
  | _, _, _, .letE hb, ⟨_, h2, h3⟩ =>
    annot_fvarIdxLt hb (fvarIdxLt_instantiate1 h2 _ 0 h3)
  | _, _, _, .letE' hv hb, ⟨_, h2, h3⟩ =>
    annot_fvarIdxLt hb (fvarIdxLt_instantiate1 (annot_fvarIdxLt hv h2) _ 0 h3)
  | _, _, _, .proj (e := e0) (e' := e0') hs, h => annot_fvarIdxLt (e := e0) (e' := e0') hs h

theorem annot_hasFvar_false {e e' : Expr .anon}
    (ha : Annot 0 e e') (hfv : e.hasFvar = false) : e'.hasFvar = false :=
  hasFvar_false_of_fvarIdxLt_zero (annot_fvarIdxLt ha (fvarIdxLt_zero_of_hasFvar_false hfv))

/-! ## Section 3: Zero-Circularity `envAtOfSteps` & `FastEnvSim` -/

/-- Store-level syntactic well-formedness needed by `StoreNoLetE` and `StoreClosed`. -/
def ConstOkStore (ci : ConstantInfo .anon) : Prop :=
  NoLetE ci.toConstantVal.type ∧ ci.toConstantVal.type.hasFvar = false ∧
  (∀ cv v h, ci = .defnInfo cv v h → NoLetE v ∧ v.hasFvar = false)

/-- Constant entry placed into `envAtOfSteps ceFin steps` for step `d`:
- When `d.okFast = true`, uses the arena-mapped `tyA` / `valA` directly (matching `ExprDenotes`
  at `ceFin` with zero forward-replay dependency!).
- When `d.okFast = false`, uses `d.ci` whenever `ConstOkStore d.ci` holds (which forward replay
  discharges via `IxeAnnotStep.sound`), else a benign closed placeholder with the same `d.key`. -/
noncomputable def ciAt (ceFin : ConIxEnv) (d : IxeDeclRec) : ConstantInfo .anon :=
  if d.okFast then
    match d.kind with
    | .thm  => .thmInfo ⟨d.key, List.range d.numLvls, exprMapKeys (ceMapKey ceFin) d.tyA.toExpr⟩ (.bvar 0)
    | .opaq => .axiomInfo ⟨d.key, List.range d.numLvls, exprMapKeys (ceMapKey ceFin) d.tyA.toExpr⟩
    | .defn => .defnInfo ⟨d.key, List.range d.numLvls, exprMapKeys (ceMapKey ceFin) d.tyA.toExpr⟩
                 (exprMapKeys (ceMapKey ceFin) d.valA.toExpr) (.regular 1)
  else
    @ite _ (ConstOkStore d.ci) (Classical.propDecidable _)
      d.ci (.axiomInfo ⟨d.key, List.range d.numLvls, .sort .zero⟩)

theorem ciAt_name (ceFin : ConIxEnv) (d : IxeDeclRec) : (ciAt ceFin d).name = d.key := by
  unfold ciAt
  split
  · cases d.kind <;> rfl
  · split
    · unfold IxeDeclRec.ci; cases d.kind <;> rfl
    · rfl

theorem ciAt_isTowerEntry (ceFin : ConIxEnv) (d : IxeDeclRec) :
    (ciAt ceFin d).isTowerEntry = false := by
  unfold ciAt
  split
  · cases d.kind <;> rfl
  · split
    · unfold IxeDeclRec.ci; cases d.kind <;> rfl
    · rfl

theorem ciAt_not_rec (ceFin : ConIxEnv) (d : IxeDeclRec) :
    ∀ cv mI rP rs, ciAt ceFin d ≠ .recInfo cv mI rP rs := by
  unfold ciAt; intro cv mI rP rs
  split
  · cases d.kind <;> intro h <;> exact nomatch h
  · split
    · unfold IxeDeclRec.ci; cases d.kind <;> intro h <;> exact nomatch h
    · intro h; exact nomatch h

theorem ciAt_not_proj (ceFin : ConIxEnv) (d : IxeDeclRec) :
    ∀ tbl, ciAt ceFin d ≠ .projInfo tbl := by
  unfold ciAt; intro tbl
  split
  · cases d.kind <;> intro h <;> exact nomatch h
  · split
    · unfold IxeDeclRec.ci; cases d.kind <;> intro h <;> exact nomatch h
    · intro h; exact nomatch h

theorem ciAt_okStore (ceFin : ConIxEnv) (d : IxeDeclRec) : ConstOkStore (ciAt ceFin d) := by
  unfold ciAt
  cases hok : d.okFast with
  | true =>
    simp only [↓reduceIte]
    have ⟨_, _, hnlT, _, hfvT, _, _, _⟩ := d.fastTy hok
    cases hk : d.kind with
    | thm =>
      refine ⟨exprMapKeys_noLetE _ hnlT, by dsimp only [ConstantInfo.toConstantVal]; rw [exprMapKeys_hasFvar]; exact hfvT,
        fun _ _ _ h => nomatch h⟩
    | opaq =>
      refine ⟨exprMapKeys_noLetE _ hnlT, by dsimp only [ConstantInfo.toConstantVal]; rw [exprMapKeys_hasFvar]; exact hfvT,
        fun _ _ _ h => nomatch h⟩
    | defn =>
      have ⟨_, _, hnlV, _, hfvV, _, _, _⟩ := d.fastVal hok hk
      refine ⟨exprMapKeys_noLetE _ hnlT, by dsimp only [ConstantInfo.toConstantVal]; rw [exprMapKeys_hasFvar]; exact hfvT,
        fun _ _ _ h => by
          cases h
          exact ⟨exprMapKeys_noLetE _ hnlV, by rw [exprMapKeys_hasFvar]; exact hfvV⟩⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · assumption
    · exact ⟨trivial, rfl, fun _ _ _ h => nomatch h⟩

/-- Prefix environment family induced by a Phase-A declaration list `steps`. -/
noncomputable def envAtOfSteps (ceFin : ConIxEnv) (steps : List IxeDeclRec) (lim : UInt32) : Env .anon :=
  ⟨((steps.take lim.toNat).map (ciAt ceFin)).reverse⟩

private theorem list_find?_of_rev_map {steps : List IxeDeclRec} (ceFin : ConIxEnv)
    (hDistinct : ∀ i j (hi : i < steps.length) (hj : j < steps.length),
      (steps[i]'hi).key = (steps[j]'hj).key → i = j) :
    ∀ (n : Nat) (k : Key .anon),
      let cs := ((steps.take n).map (ciAt ceFin)).reverse
      (∀ t (ht : t < steps.length), t < n → (steps[t]'ht).key = k →
        cs.find? (fun c => c.name == k) = some (ciAt ceFin (steps[t]'ht))) ∧
      ((∀ t (ht : t < steps.length), t < n → (steps[t]'ht).key ≠ k) →
        cs.find? (fun c => c.name == k) = none)
  | 0, k => ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩
  | n + 1, k => by
    have ih := list_find?_of_rev_map ceFin hDistinct n k
    by_cases hn : n < steps.length
    · have htake : steps.take (n + 1) = steps.take n ++ [steps[n]'hn] := List.take_succ_eq_append_getElem hn
      have hrev : ((steps.take (n + 1)).map (ciAt ceFin)).reverse =
          ciAt ceFin (steps[n]'hn) :: ((steps.take n).map (ciAt ceFin)).reverse := by
        rw [htake, List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton, List.singleton_append]
      dsimp only at ih ⊢
      rw [hrev]
      constructor
      · intro t ht htn hkey
        unfold List.find?
        by_cases htnEq : t = n
        · subst htnEq
          have hbeq : ((ciAt ceFin (steps[t]'ht)).name == k) = true := by
            rw [ciAt_name, hkey]; exact beq_self_eq_true _
          simp [hbeq]
        · have hne : (steps[n]'hn).key ≠ k := fun h =>
            htnEq (hDistinct t n ht hn (hkey.trans h.symm))
          have hbeq : ((ciAt ceFin (steps[n]'hn)).name == k) = false := by
            rw [ciAt_name]; exact beq_false_of_ne hne
          simp only [hbeq]
          exact ih.1 t ht (by omega) hkey
      · intro hall
        unfold List.find?
        have hbeq : ((ciAt ceFin (steps[n]'hn)).name == k) = false := by
          rw [ciAt_name]; exact beq_false_of_ne (hall n hn (Nat.lt_succ_self n))
        simp only [hbeq]
        exact ih.2 (fun t ht hlt => hall t ht (Nat.lt_succ_of_lt hlt))
    · have htake : steps.take (n + 1) = steps.take n := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      dsimp only at ih ⊢
      rw [htake]
      exact ⟨fun t ht _ hkey => ih.1 t ht (by omega) hkey,
             fun hall => ih.2 (fun t ht hlt => hall t ht (Nat.lt_succ_of_lt hlt))⟩

private theorem steps_keys_distinct {c0 : CheckCache .anon} {lc0 : LiftCache .anon}
    {uc0 : UnliftCache .anon} {ctx0 : FinalHEnv .anon} {st : IxeV6PhaseAState}
    {evts : List IxePhaseAEvent} (hinv : IxePhaseAInv c0 lc0 uc0 ctx0 st evts) :
    ∀ i j (hi : i < (declStepsOf evts).length) (hj : j < (declStepsOf evts).length),
      ((declStepsOf evts)[i]'hi).key = ((declStepsOf evts)[j]'hj).key → i = j := by
  intro i j hi hj hkeq
  have hsi := hinv.stepsSpec i hi
  have hsj := hinv.stepsSpec j hj
  have hcidEq : ((declStepsOf evts)[i]'hi).cid = ((declStepsOf evts)[j]'hj).cid :=
    hinv.keyInj hsi.2.1 hsj.2.1 (hsi.2.2.1.trans (hkeq.trans hsj.2.2.1.symm))
  have hdlI := hsi.2.2.2.2.2.2.2.2.2.1
  have hdlJ := hsj.2.2.2.2.2.2.2.2.2.1
  rw [hcidEq] at hdlI
  have huEq : UInt32.ofNat i = UInt32.ofNat j := hdlI.symm.trans hdlJ
  have hiLt : i < 2 ^ 32 := by have := hinv.limitLt; rw [← hinv.stepsLen] at this; omega
  have hjLt : j < 2 ^ 32 := by have := hinv.limitLt; rw [← hinv.stepsLen] at this; omega
  have := congrArg UInt32.toNat huEq
  rw [u32_ofNat_toNat_is hiLt, u32_ofNat_toNat_is hjLt] at this
  exact this

private theorem envAtOfSteps_find?_mem {ceFin : ConIxEnv} {steps : List IxeDeclRec} {lim : UInt32}
    {k : Key .anon} {ci : ConstantInfo .anon}
    (hf : (envAtOfSteps ceFin steps lim).find? k = some ci) :
    ∃ (t : Nat) (ht : t < steps.length), t < lim.toNat ∧ ci = ciAt ceFin (steps[t]'ht) := by
  unfold envAtOfSteps Env.find? at hf
  have hmem : ci ∈ ((steps.take lim.toNat).map (ciAt ceFin)).reverse := List.mem_of_find?_eq_some hf
  rw [List.mem_reverse, List.mem_map] at hmem
  obtain ⟨d, hdMem, rfl⟩ := hmem
  obtain ⟨t, htTake, rfl⟩ := List.mem_iff_getElem.mp hdMem
  have htLim : t < lim.toNat := by
    have := List.length_take (i := lim.toNat) (l := steps); omega
  have htLen : t < steps.length := by
    have := List.length_take (i := lim.toNat) (l := steps); omega
  exact ⟨t, htLen, htLim, by rw [List.getElem_take]⟩

private theorem envAtOfSteps_findProj?_none (ceFin : ConIxEnv) (steps : List IxeDeclRec) (lim : UInt32)
    (sn : Key .anon) (i : Nat) :
    (envAtOfSteps ceFin steps lim).findProj? sn i = none := by
  unfold Env.findProj?
  cases hf : (envAtOfSteps ceFin steps lim).find? (Ix.Kernel.projTableName sn) with
  | none => rfl
  | some ci =>
    obtain ⟨t, ht, _, rfl⟩ := envAtOfSteps_find?_mem hf
    cases hci : ciAt ceFin (steps[t]'ht) with
    | projInfo tbl => exact absurd hci (ciAt_not_proj ceFin (steps[t]'ht) tbl)
    | _ => rfl

private theorem envAtOfSteps_mono {c0 : CheckCache .anon} {lc0 : LiftCache .anon}
    {uc0 : UnliftCache .anon} {ctx0 : FinalHEnv .anon} {st : IxeV6PhaseAState}
    {evts : List IxePhaseAEvent} (hinv : IxePhaseAInv c0 lc0 uc0 ctx0 st evts)
    {l₁ l₂ : UInt32} (hle : l₁.toNat ≤ l₂.toNat) :
    EnvExt (envAtOfSteps st.env (declStepsOf evts) l₁) (envAtOfSteps st.env (declStepsOf evts) l₂) := by
  let steps := declStepsOf evts
  have hDist := steps_keys_distinct hinv
  have hgo : ∀ (k : Nat), EnvExt ⟨((steps.take l₁.toNat).map (ciAt st.env)).reverse⟩
      ⟨((steps.take (l₁.toNat + k)).map (ciAt st.env)).reverse⟩ := by
    intro k; induction k with
    | zero => exact EnvExt.refl _
    | succ m ih =>
      by_cases hlt : l₁.toNat + m < steps.length
      · have htake : steps.take (l₁.toNat + m + 1) = steps.take (l₁.toNat + m) ++ [steps[l₁.toNat + m]'hlt] :=
          List.take_succ_eq_append_getElem hlt
        have hrev : ((steps.take (l₁.toNat + m + 1)).map (ciAt st.env)).reverse =
            ciAt st.env (steps[l₁.toNat + m]'hlt) :: ((steps.take (l₁.toNat + m)).map (ciAt st.env)).reverse := by
          rw [htake, List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton, List.singleton_append]
        rw [Nat.add_succ, hrev]
        have hnone : (⟨((steps.take (l₁.toNat + m)).map (ciAt st.env)).reverse⟩ : Env .anon).find?
            (ciAt st.env (steps[l₁.toNat + m]'hlt)).name = none := by
          rw [ciAt_name]
          exact (list_find?_of_rev_map st.env hDist (l₁.toNat + m) _).2 (fun t ht hltT heq => by
            have := hDist t (l₁.toNat + m) ht hlt heq; omega)
        have hnotProj : ∀ sn, (ciAt st.env (steps[l₁.toNat + m]'hlt)).name ≠ Ix.Kernel.projTableName sn := by
          intro sn
          rw [ciAt_name]
          exact Ix.Kernel.Semantics.ne_projTableName_of_shape (steps[l₁.toNat + m]'hlt).keyNotProj sn
        exact ih.trans (EnvExt.cons hnone (fun _ => hnotProj _))
      · have htake : steps.take (l₁.toNat + m + 1) = steps.take (l₁.toNat + m) := by
          rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        rw [Nat.add_succ, htake]; exact ih
  have hsub : l₁.toNat + (l₂.toNat - l₁.toNat) = l₂.toNat := Nat.add_sub_of_le hle
  unfold envAtOfSteps
  rw [← hsub]; exact hgo (l₂.toNat - l₁.toNat)

/-- **Master Section-3 Theorem (`ixePhaseA_fastEnvSim`):**
Any `IxePhaseAInv` immediately yields `FastEnvSim stFin.env (envAtOfSteps stFin.env (declStepsOf evts))`! -/
theorem ixePhaseA_fastEnvSim {c0 : CheckCache .anon} {lc0 : LiftCache .anon}
    {uc0 : UnliftCache .anon} {ctx0 : FinalHEnv .anon} {st : IxeV6PhaseAState}
    {evts : List IxePhaseAEvent} (hinv : IxePhaseAInv c0 lc0 uc0 ctx0 st evts) :
    FastEnvSim st.env (envAtOfSteps st.env (declStepsOf evts)) := by
  let steps := declStepsOf evts
  let envAt := envAtOfSteps st.env steps
  have hDist := steps_keys_distinct hinv
  have hVisStep : ∀ {cid lim : UInt32}, st.env.consts.isVisibleAt cid lim = true →
      ∃ (t : Nat) (ht : t < steps.length),
        (steps[t]'ht).cid = cid ∧ t < lim.toNat ∧
        (envAt lim).find? (st.env.keyOfCid cid) = some (ciAt st.env (steps[t]'ht)) := by
    intro cid lim hvis
    unfold ConstSoA.isVisibleAt at hvis
    have ⟨h12, hltLim⟩ := Bool.and_eq_true_iff.mp hvis
    have ⟨_, hneEmpty⟩ := Bool.and_eq_true_iff.mp h12
    have hne : cmetaKind (st.env.consts.meta0At cid) ≠ ckindEmpty := fun hem => by
      rw [hem] at hneEmpty; exact absurd hneEmpty (by decide)
    obtain ⟨t, ht, hcid⟩ := hinv.instFromSteps cid hne
    have hs := hinv.stepsSpec t ht
    dsimp only at hs
    rw [hcid] at hs
    have hdl : st.env.consts.declLimitAt cid = UInt32.ofNat t := hs.2.2.2.2.2.2.2.2.2.1
    rw [hdl] at hltLim
    have htLim : t < lim.toNat := by
      have h1 := (u32Lt_eq_true _ _).mp hltLim
      have ht32 : t < 2 ^ 32 := by have := hinv.limitLt; rw [← hinv.stepsLen] at this; omega
      rwa [u32_ofNat_toNat_is ht32] at h1
    have hfind : (envAt lim).find? (st.env.keyOfCid cid) = some (ciAt st.env (steps[t]'ht)) := by
      rw [hs.2.2.1]
      exact (list_find?_of_rev_map st.env hDist lim.toNat _).1 t ht htLim rfl
    exact ⟨t, ht, hcid, htLim, hfind⟩
  have hTypeSortProp : ∀ {dcid lim : UInt32} {dus : List Level} {dom : Expr .anon},
      st.env.consts.isVisibleAt dcid lim = true →
      (cmetaPropFlags (st.env.consts.meta0At dcid) &&& pflagTypeAlwaysZero) ≠ (0 : UInt32) →
      cmetaTypeArity (st.env.consts.meta0At dcid) ≠ (0xFFFF : UInt32) →
      NoLetE dom → dom.getAppFn = .const (st.env.keyOfCid dcid) dus →
      dom.numArgs = (cmetaTypeArity (st.env.consts.meta0At dcid)).toNat →
      dus.length = (cmetaNumLvls (st.env.consts.meta0At dcid)).toNat →
      Ix.Kernel.typeSortPW (envAt lim).find? dom = some (.ifAllZero []) := by
    intro dcid lim dus dom hvis hpf har _ hfn hna hdus
    obtain ⟨t, ht, hcid, _, hfind⟩ := hVisStep hvis
    let d := steps[t]'ht
    have hs := hinv.stepsSpec t ht
    dsimp only at hs; rw [hcid] at hs
    have hm0 : st.env.consts.meta0At dcid = d.meta0 := hs.2.2.2.1
    rw [hm0] at hpf har hna hdus
    have hokF : d.okFast = true := by
      cases hb : d.okFast with
      | true => rfl
      | false =>
        have hpf0 := (d.slowIds hb).2.2.1
        rw [hpf0] at hpf; exact absurd rfl hpf
    obtain ⟨L, hpeel, hLzero⟩ := d.pfTypeZero hokF hpf har
    have hpeelM : (exprMapKeys (ceMapKey st.env) d.tyA.toExpr).peelNeverPis (cmetaTypeArity d.meta0).toNat =
        some (.sort L) := by
      rw [exprMapKeys_peelNeverPis, hpeel]; rfl
    have hnlD : (cmetaNumLvls d.meta0).toNat = d.numLvls := by
      have hnlLt : (declStepsOf evts)[t].numLvls < 64 := d.numLvlsLt
      rw [hs.2.2.2.2.2.2.1, u32_ofNat_toNat_is (by omega)]
    have hciLps : (ciAt st.env d).toConstantVal.levelParams = List.range d.numLvls := by
      unfold ciAt; simp only [hokF, ↓reduceIte]; cases d.kind <;> rfl
    have hciTy : (ciAt st.env d).toConstantVal.type = exprMapKeys (ceMapKey st.env) d.tyA.toExpr := by
      unfold ciAt; simp only [hokF, ↓reduceIte]; cases d.kind <;> rfl
    have hhead : Ix.Kernel.headTypePW (envAt lim).find? (.const (st.env.keyOfCid dcid) dus) dom.numArgs =
        some (.ifAllZero []) := by
      unfold Ix.Kernel.headTypePW
      rw [hfind]; dsimp only
      change (if (ciAt st.env d).isTowerEntry = true then none
        else
          have cv := (ciAt st.env d).toConstantVal
          if dus.length = cv.levelParams.length then
            Option.map (Level.substPW cv.levelParams dus) (Ix.Kernel.residualPW (Expr.peelNeverPis dom.numArgs cv.type))
          else none) = some (.ifAllZero [])
      rw [ciAt_isTowerEntry]; dsimp only
      rw [hciLps, hciTy, hna, hdus, hnlD, hpeelM]
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_range, Ix.Kernel.residualPW, Option.map_some, Option.some.injEq]
      rw [Ix.Kernel.PropWhen.eq_iff_holds]; intro φ
      rw [Level.holds_substPW, Ix.Kernel.PropWhen.zeronessOf_sound, hLzero,
          Ix.Kernel.PropWhen.holds_ifAllZero]; rfl
    cases dom with
    | forallE _ _ _ => simp [Expr.getAppFn] at hfn
    | sort _ => simp [Expr.getAppFn] at hfn
    | const k us' =>
      unfold Expr.getAppFn at hfn
      unfold Ix.Kernel.typeSortPW
      have hna0 : (Expr.const k us').numArgs = 0 := rfl
      rw [hna0] at hhead; rw [hfn]; exact hhead
    | app f a =>
      unfold Ix.Kernel.typeSortPW
      rw [hfn]; exact hhead
    | bvar _ | fvar _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      simp [Expr.getAppFn] at hfn
  refine ⟨{
    envMono := fun hle => envAtOfSteps_mono hinv hle
    storeNoLetE := fun lim => ⟨
      fun hf => by obtain ⟨t, ht, _, rfl⟩ := envAtOfSteps_find?_mem hf; exact (ciAt_okStore st.env (steps[t]'ht)).1,
      fun hf => by obtain ⟨t, ht, _, hci⟩ := envAtOfSteps_find?_mem hf; exact ((ciAt_okStore st.env (steps[t]'ht)).2.2 _ _ _ hci.symm).1,
      fun hf => by obtain ⟨t, ht, _, hci⟩ := envAtOfSteps_find?_mem hf; exact absurd hci.symm (ciAt_not_rec st.env (steps[t]'ht) _ _ _ _),
      fun hf => by rw [envAtOfSteps_findProj?_none] at hf; exact nomatch hf⟩
    storeClosed := fun lim => ⟨
      fun hf => by obtain ⟨t, ht, _, rfl⟩ := envAtOfSteps_find?_mem hf; exact (ciAt_okStore st.env (steps[t]'ht)).2.1,
      fun hf => by obtain ⟨t, ht, _, hci⟩ := envAtOfSteps_find?_mem hf; exact ((ciAt_okStore st.env (steps[t]'ht)).2.2 _ _ _ hci.symm).2,
      fun hf => by obtain ⟨t, ht, _, hci⟩ := envAtOfSteps_find?_mem hf; exact absurd hci.symm (ciAt_not_rec st.env (steps[t]'ht) _ _ _ _),
      fun hf => by rw [envAtOfSteps_findProj?_none] at hf; exact nomatch hf⟩
    pinnedRoles := fun cid r hr => hinv.keysClean.roles cid r hr
    constInfo := fun {cid lim} hvis htyNe => by
      obtain ⟨t, ht, hcid, _, hfind⟩ := hVisStep hvis
      let d := steps[t]'ht
      have hs := hinv.stepsSpec t ht
      dsimp only at hs; rw [hcid] at hs
      have htyAt : st.env.consts.typeIdAt cid = d.tyIdA := hs.2.2.2.2.2.2.2.1
      rw [htyAt] at htyNe
      have hokF : d.okFast = true := by
        cases hb : d.okFast with
        | true => rfl
        | false => exact absurd (d.slowIds hb).1 htyNe
      have ⟨_, _, hnlT, _, _, _, _, _⟩ := d.fastTy hokF
      have ⟨hDenT, _⟩ := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hokF
      have hnlEq : (cmetaNumLvls (st.env.consts.meta0At cid)).toNat = d.numLvls := by
        have hnlLt : (declStepsOf evts)[t].numLvls < 64 := d.numLvlsLt
        rw [hs.2.2.2.1, hs.2.2.2.2.2.2.1, u32_ofNat_toNat_is (by omega)]
      have hciLps : (ciAt st.env d).toConstantVal.levelParams = List.range d.numLvls := by
        unfold ciAt; simp only [hokF, ↓reduceIte]; cases d.kind <;> rfl
      have hciTy : (ciAt st.env d).toConstantVal.type = exprMapKeys (ceMapKey st.env) d.tyA.toExpr := by
        unfold ciAt; simp only [hokF, ↓reduceIte]; cases d.kind <;> rfl
      refine ⟨ciAt st.env d, exprMapKeys (ceMapKey st.env) d.tyA.toExpr, hfind, ciAt_isTowerEntry st.env d,
        by rw [hciLps, List.length_range, hnlEq], exprMapKeys_noLetE _ hnlT,
        fun a ha _ => by rw [htyAt]; exact exprDenotes_of_ofEnv ha hDenT,
        fun us hus => by rw [hciLps, List.length_range] at hus; rw [hciLps, hciTy, hus]⟩
    defnUnfold := fun {cid lim} hvis hkd hunf hvalNe => by
      obtain ⟨t, ht, hcid, _, hfind⟩ := hVisStep hvis
      let d := steps[t]'ht
      have hs := hinv.stepsSpec t ht
      dsimp only at hs; rw [hcid] at hs
      rw [hs.2.2.2.1, hs.2.2.2.2.2.1] at hunf
      obtain ⟨hdefB, hokF⟩ := Bool.and_eq_true_iff.mp hunf
      have hdef : d.kind = .defn := by
        change (d.kind == .defn) = true at hdefB
        cases hk : d.kind <;> simp [hk] at hdefB ⊢
      have ⟨_, _, hnlV, _, _, _, _, _⟩ := d.fastVal hokF hdef
      have ⟨_, hDenV⟩ := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hokF
      have hciDef : ciAt st.env (steps[t]'ht) = .defnInfo ⟨d.key, List.range d.numLvls, exprMapKeys (ceMapKey st.env) d.tyA.toExpr⟩
          (exprMapKeys (ceMapKey st.env) d.valA.toExpr) (.regular 1) := by
        change ciAt st.env d = _
        unfold ciAt; rw [hokF, hdef]; rfl
      have hnlEq : (cmetaNumLvls (st.env.consts.meta0At cid)).toNat = d.numLvls := by
        have hnlLt : (declStepsOf evts)[t].numLvls < 64 := d.numLvlsLt
        rw [hs.2.2.2.1, hs.2.2.2.2.2.2.1, u32_ofNat_toNat_is (by omega)]
      have hvalAt : st.env.consts.valAt cid = d.valIdA := by
        have h1 := hs.2.2.2.2.2.2.2.2.1
        change st.env.consts.valAt cid = if (d.kind == .defn && d.okFast) = true then d.valIdA else nullHandle at h1
        rw [h1, hdef, hokF]; rfl
      rw [hciDef] at hfind
      refine ⟨_, _, _, exprMapKeys (ceMapKey st.env) d.valA.toExpr, hfind,
        by rw [List.length_range, hnlEq], exprMapKeys_noLetE _ hnlV,
        fun a ha _ => by rw [hvalAt]; exact exprDenotes_of_ofEnv ha (hDenV hdef),
        fun us hus => by rw [List.length_range] at hus; rw [hus]⟩
    projTable := fun _ hne hlt => by
      rw [hinv.noProjTbls] at hlt
      exact absurd (u32_eq_of_toNat_eq_is (show _ = (0 : UInt32).toNat by
        have : (0 : UInt32).toNat = 0 := rfl; omega)) hne
    projCtorInfo := fun _ hne hlt => by
      rw [hinv.noProjTbls] at hlt
      exact absurd (u32_eq_of_toNat_eq_is (show _ = (0 : UInt32).toNat by
        have : (0 : UInt32).toNat = 0 := rfl; omega)) hne
    recRulePlain := fun _ hrec => absurd hrec (hinv.noRecs _)
    proofFastConst := fun {cid lim us e} hvis hpf hus _ hfn => by
      obtain ⟨t, ht, hcid, htLim, hfind⟩ := hVisStep hvis
      let d := steps[t]'ht
      have hs := hinv.stepsSpec t ht
      dsimp only at hs; rw [hcid] at hs
      rw [hs.2.2.2.1] at hpf hus
      have hokF : d.okFast = true := by
        cases hb : d.okFast with
        | true => rfl
        | false =>
          have hpf0 := (d.slowIds hb).2.2.1
          rw [hpf0] at hpf; exact absurd rfl hpf
      have hnlD : (cmetaNumLvls d.meta0).toNat = d.numLvls := by
        have hnlLt : (declStepsOf evts)[t].numLvls < 64 := d.numLvlsLt
        rw [hs.2.2.2.2.2.2.1, u32_ofNat_toNat_is (by omega)]
      have hciLps : (ciAt st.env d).toConstantVal.levelParams = List.range d.numLvls := by
        unfold ciAt; simp only [hokF, ↓reduceIte]; cases d.kind <;> rfl
      have hciTy : (ciAt st.env d).toConstantVal.type = exprMapKeys (ceMapKey st.env) d.tyA.toExpr := by
        unfold ciAt; simp only [hokF, ↓reduceIte]; cases d.kind <;> rfl
      have hTyPW : Ix.Kernel.typeSortPW (envAt lim).find? (ciAt st.env d).toConstantVal.type = some (.ifAllZero []) := by
        rw [hciTy]
        rcases hinv.pfDepSteps t ht hokF hpf with ⟨dom, bd, m, htyEq, hmpw⟩ | ⟨t', ht', us', htlt, hfn', hpf', har', hna', hus'⟩
        · rw [htyEq]; simp [exprMapKeys, Ix.Kernel.typeSortPW, hmpw]
        · let d' := steps[t']'ht'
          have hs' := hinv.stepsSpec t' ht'
          dsimp only at hs'
          have hvis' : st.env.consts.isVisibleAt d'.cid lim = true := by
            unfold ConstSoA.isVisibleAt
            have hltS : Nat.blt d'.cid.toNat st.env.consts.meta0.size = true :=
              Nat.ble_eq_true_of_le (by have := hs'.2.1; exact this)
            have hneK : (cmetaKind (st.env.consts.meta0At d'.cid) != ckindEmpty) = true := by
              rw [hs'.2.2.2.1, hs'.2.2.2.2.1]; unfold IxeDeclRec.ckind; cases d'.kind <;> decide
            have hltL : u32Lt (st.env.consts.declLimitAt d'.cid) lim = true := by
              rw [hs'.2.2.2.2.2.2.2.2.2.1]
              exact (u32Lt_eq_true _ _).mpr (by
                rw [u32_ofNat_toNat_is (by have := hinv.limitLt; rw [← hinv.stepsLen] at this; omega)]; omega)
            simp [hltS, hneK, hltL]
          have hfnM : (exprMapKeys (ceMapKey st.env) d.tyA.toExpr).getAppFn = .const (st.env.keyOfCid d'.cid) us' := by
            change (exprMapKeys (ceMapKey st.env) (declStepsOf evts)[t].tyA.toExpr).getAppFn = _
            rw [exprMapKeys_getAppFn, hfn', hs'.2.2.1]
            simp only [exprMapKeys, Expr.const.injEq, and_true]
            exact ceMapKey_eq_self d'.keyNonEmpty
          have ⟨_, _, hnlT, _, _, _, _, _⟩ := d.fastTy hokF
          exact hTypeSortProp hvis' (by rw [hs'.2.2.2.1]; exact hpf')
            (by rw [hs'.2.2.2.1]; exact har') (exprMapKeys_noLetE _ hnlT) hfnM
            (by change (exprMapKeys (ceMapKey st.env) (declStepsOf evts)[t].tyA.toExpr).numArgs = _; rw [exprMapKeys_numArgs, hs'.2.2.2.1]; exact hna')
            (by
              have hnlLt' : (declStepsOf evts)[t'].numLvls < 64 := d'.numLvlsLt
              rw [hs'.2.2.2.1, hs'.2.2.2.2.2.2.1, u32_ofNat_toNat_is (by omega)]; exact hus')
      have hHeadPrf : Ix.Kernel.headProofPW (envAt lim).find? (.const (st.env.keyOfCid cid) us) = some (.ifAllZero []) := by
        unfold Ix.Kernel.headProofPW
        rw [hfind]; dsimp only
        change (if (ciAt st.env d).isTowerEntry = true then none
          else
            have cv := (ciAt st.env d).toConstantVal
            if us.length = cv.levelParams.length then
              Option.map (Level.substPW cv.levelParams us) (Ix.Kernel.typeSortPW (envAt lim).find? cv.type)
            else none) = some (.ifAllZero [])
        rw [ciAt_isTowerEntry]; dsimp only
        rw [hciLps, hus, hnlD, hTyPW]
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_range, Option.map_some, Option.some.injEq]
        rw [Ix.Kernel.PropWhen.eq_iff_holds]; intro φ
        rw [Level.holds_substPW, Ix.Kernel.PropWhen.holds_ifAllZero, Ix.Kernel.PropWhen.holds_ifAllZero]; rfl
      unfold Ix.Kernel.isProofFast Ix.Kernel.proofPW
      cases e with
      | lam _ _ _ => simp [Expr.getAppFn] at hfn
      | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
        dsimp only; rw [hfn, hHeadPrf]; rfl
    typeSortPropConst := fun hvis hpf har hnl hfn hna hdus =>
      hTypeSortProp hvis hpf har hnl hfn hna hdus
    indEta := fun _ _ _ hne hlt => by
      rw [hinv.noProjTbls] at hlt
      exact absurd (u32_eq_of_toNat_eq_is (show _ = (0 : UInt32).toNat by
        have : (0 : UInt32).toNat = 0 := rfl; omega)) hne
    indUnitLike := fun hvis _ hkd _ => by
      obtain ⟨t, ht, hcid, _, _⟩ := hVisStep hvis
      have hs := hinv.stepsSpec t ht
      dsimp only at hs; rw [hcid] at hs
      rw [hs.2.2.2.1, hs.2.2.2.2.1] at hkd
      unfold IxeDeclRec.ckind at hkd
      cases hkind : (steps[t]'ht).kind <;> rw [hkind] at hkd <;> exact absurd hkd (by decide)
  }, hinv.keyInj, ⟨hinv.envInv.lvlClosed, hinv.envInv.exprClosed⟩⟩

/-- Transfer `EnvSoAInv` across `scheduleEnvTasks` (which changes ONLY `.tasks`). -/
theorem envSoAInv_of_same_fields {ce₁ ce₂ : ConIxEnv} (hce : EnvSoAInv ce₁)
    (hclean : ConIxEnvKeysClean ce₁) (hem0 : ConIxEnvEmptyMetaZero ce₁)
    (hlv : ce₂.levels = ce₁.levels) (hex : ce₂.exprs = ce₁.exprs) (hcs : ce₂.consts = ce₁.consts)
    (hrr : ce₂.recRules = ce₁.recRules) (hpt : ce₂.projTbls = ce₁.projTbls)
    (hks : ce₂.constKeys = ce₁.constKeys) (hfl : ce₂.failed = ce₁.failed) :
    EnvSoAInv ce₂ := by
  rcases ce₁ with ⟨lv1, ex1, cs1, rr1, pt1, tk1, ks1, fl1⟩
  rcases ce₂ with ⟨lv2, ex2, cs2, rr2, pt2, tk2, ks2, fl2⟩
  dsimp only at hlv hex hcs hrr hpt hks hfl
  rw [hlv, hex, hcs, hrr, hpt, hks, hfl]
  have hExt : ConIxEnvExt ⟨lv1, ex1, cs1, rr1, pt1, tk1, ks1, fl1⟩ ⟨lv1, ex1, cs1, rr1, pt1, tk2, ks1, fl1⟩ :=
    { lvlsLe := Nat.le_refl _, lvlsAgree := fun _ _ => ⟨rfl, rfl, rfl⟩,
      exprsLe := Nat.le_refl _, exprsAgree := fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩,
      lvlSlicesLe := Nat.le_refl _, lvlSlicesAgree := fun _ _ => rfl,
      extraLe := Nat.le_refl _, extra1Le := Nat.le_refl _, extraAgree := fun _ _ => ⟨rfl, rfl⟩,
      natLe := Nat.le_refl _, natAgree := fun _ _ => rfl,
      strOffLe := Nat.le_refl _, strOffAgree := fun _ _ => rfl,
      strBytesLe := Nat.le_refl _, strBytesAgree := fun _ _ => rfl,
      constsLe := Nat.le_refl _, constsAgree := fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
      recRulesLe := Nat.le_refl _, recRulesAgree := fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩,
      projTblsLe := Nat.le_refl _, projBodiesLe := Nat.le_refl _, projGuardsLe := Nat.le_refl _,
      projTblsAgree := fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      projBodiesAgree := fun _ _ => rfl, projGuardsAgree := fun _ _ => rfl,
      keysAgree := fun _ _ => rfl }
  exact envSoAInv_of_same_lvls_exprs hce hExt hclean hem0 rfl rfl hce.wf.2.2.2.2.2.2.2

/-- Transfer `FastEnvSim` across `scheduleEnvTasks` (which changes ONLY `.tasks`). -/
theorem fastEnvSim_of_same_fields {ce₁ ce₂ : ConIxEnv} {envAt : UInt32 → Env .anon}
    (hsim : FastEnvSim ce₁ envAt) (hce₁ : EnvSoAInv ce₁) (hce₂ : EnvSoAInv ce₂)
    (hlv : ce₂.levels = ce₁.levels) (hex : ce₂.exprs = ce₁.exprs) (hcs : ce₂.consts = ce₁.consts)
    (hrr : ce₂.recRules = ce₁.recRules) (hpt : ce₂.projTbls = ce₁.projTbls)
    (hks : ce₂.constKeys = ce₁.constKeys) (hfl : ce₂.failed = ce₁.failed) :
    FastEnvSim ce₂ envAt := by
  rcases ce₁ with ⟨lv1, ex1, cs1, rr1, pt1, tk1, ks1, fl1⟩
  rcases ce₂ with ⟨lv2, ex2, cs2, rr2, pt2, tk2, ks2, fl2⟩
  dsimp only at hlv hex hcs hrr hpt hks hfl
  rw [hlv, hex, hcs, hrr, hpt, hks, hfl] at hce₂ ⊢
  have hExt : ConIxEnvExt ⟨lv1, ex1, cs1, rr1, pt1, tk1, ks1, fl1⟩ ⟨lv1, ex1, cs1, rr1, pt1, tk2, ks1, fl1⟩ :=
    { lvlsLe := Nat.le_refl _, lvlsAgree := fun _ _ => ⟨rfl, rfl, rfl⟩,
      exprsLe := Nat.le_refl _, exprsAgree := fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩,
      lvlSlicesLe := Nat.le_refl _, lvlSlicesAgree := fun _ _ => rfl,
      extraLe := Nat.le_refl _, extra1Le := Nat.le_refl _, extraAgree := fun _ _ => ⟨rfl, rfl⟩,
      natLe := Nat.le_refl _, natAgree := fun _ _ => rfl,
      strOffLe := Nat.le_refl _, strOffAgree := fun _ _ => rfl,
      strBytesLe := Nat.le_refl _, strBytesAgree := fun _ _ => rfl,
      constsLe := Nat.le_refl _, constsAgree := fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
      recRulesLe := Nat.le_refl _, recRulesAgree := fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩,
      projTblsLe := Nat.le_refl _, projBodiesLe := Nat.le_refl _, projGuardsLe := Nat.le_refl _,
      projTblsAgree := fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      projBodiesAgree := fun _ _ => rfl, projGuardsAgree := fun _ _ => rfl,
      keysAgree := fun _ _ => rfl }
  have hi1 := ConIxArena.ofEnv_arenaInv hce₁ (ec := 64) (lc := 64) (by decide) (by decide)
  have hDenTr : ∀ {a : ConIxArena} {e : ExprId} {E : Expr .anon},
      a.env = ⟨lv1, ex1, cs1, rr1, pt1, tk2, ks1, fl1⟩ →
      ExprDenotes (ConIxArena.ofEnv ⟨lv1, ex1, cs1, rr1, pt1, tk1, ks1, fl1⟩ 64 64) e E →
      ExprDenotes a e E := by
    intro a e E ha hd
    have hd2 := exprDenotes_of_envExt_sameKeys (a₁ := ConIxArena.ofEnv ⟨lv1, ex1, cs1, rr1, pt1, tk1, ks1, fl1⟩ 64 64)
      (a₂ := ConIxArena.ofEnv ⟨lv1, ex1, cs1, rr1, pt1, tk2, ks1, fl1⟩ 64 64)
      (by rw [env_ofEnv, env_ofEnv]; exact hExt) (by rw [env_ofEnv, env_ofEnv]) rfl rfl hd
    exact exprDenotes_of_ofEnv ha hd2
  have hLvlTr : ∀ {a : ConIxArena} {u : LevelId} {L : Level},
      a.env = ⟨lv1, ex1, cs1, rr1, pt1, tk2, ks1, fl1⟩ →
      LvlDenotes (ConIxArena.ofEnv ⟨lv1, ex1, cs1, rr1, pt1, tk1, ks1, fl1⟩ 64 64) u L →
      LvlDenotes a u L := by
    intro a u L ha hd
    have hd2 := lvlDenotes_of_envExt (a₁ := ConIxArena.ofEnv ⟨lv1, ex1, cs1, rr1, pt1, tk1, ks1, fl1⟩ 64 64)
      (a₂ := ConIxArena.ofEnv ⟨lv1, ex1, cs1, rr1, pt1, tk2, ks1, fl1⟩ 64 64)
      (by rw [env_ofEnv, env_ofEnv]; exact hExt) rfl hd
    exact lvlDenotes_of_ofEnv ha hd2
  refine ⟨{
    envMono := hsim.envMono
    storeNoLetE := hsim.storeNoLetE
    storeClosed := hsim.storeClosed
    pinnedRoles := hsim.pinnedRoles
    constInfo := fun hvis hty => by
      obtain ⟨ci, TyRaw, h1, h2, h3, h4, h5, h6⟩ := hsim.constInfo hvis hty
      have h5a := h5 (ConIxArena.ofEnv _ 64 64) (env_ofEnv _ 64 64) hi1
      exact ⟨ci, TyRaw, h1, h2, h3, h4, fun a ha _ => hDenTr ha h5a, h6⟩
    defnUnfold := fun hvis hk hu hv => by
      obtain ⟨cv, val, hint, ValRaw, h1, h2, h3, h4, h5⟩ := hsim.defnUnfold hvis hk hu hv
      have h4a := h4 (ConIxArena.ofEnv _ 64 64) (env_ofEnv _ 64 64) hi1
      exact ⟨cv, val, hint, ValRaw, h1, h2, h3, fun a ha _ => hDenTr ha h4a, h5⟩
    projTable := fun {structCid _ _} hvis hne hlt hfi => by
      obtain ⟨entry, BodyRaw, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hsim.projTable hvis hne hlt hfi
      obtain ⟨gL, hgL, hgZ⟩ := h7 (ConIxArena.ofEnv _ 64 64) (env_ofEnv _ 64 64) hi1
      have h9a := h9 (ConIxArena.ofEnv _ 64 64) (env_ofEnv _ 64 64) hi1
      refine ⟨entry, BodyRaw, h1, h2, h3, h4, h5, h6, fun a ha _ => ⟨gL, hLvlTr ha hgL, fun heq => ?_⟩,
        h8, fun a ha _ => hDenTr ha h9a, h10⟩
      obtain ⟨hz1, hz2⟩ := hgZ heq
      refine ⟨?_, hz2⟩
      unfold ConIxArena.lvlIsAlwaysZero ConIxArena.lvlFlags ConIxArena.lvlInfo at hz1 ⊢
      cases hs : isScratchHandle ((pt1.structSort.getD (cs1.aux1At structCid).toNat 0) ||| 0) with
      | false => simp only [hs, Bool.false_eq_true, ↓reduceIte, env_ofEnv, ha] at hz1 ⊢; exact hz1
      | true =>
        simp only [hs, ↓reduceIte] at hz1
        have hzero : ∀ n i, (mkFill32 n (0 : UInt32)).getD i (0 : UInt32) = (0 : UInt32) := by
          intro n i
          by_cases hlt' : i < (mkFill32 n (0 : UInt32)).size
          · rw [array_getD_eq_getElem! _ i _ hlt', mkFill32_getElem! _ (by rw [mkFill32_size] at hlt'; exact hlt')]
          · unfold Array.getD; simp [hlt']
        unfold ScratchLevelSoA.infoAt at hz1
        rw [show (ConIxArena.ofEnv ⟨lv1, ex1, cs1, rr1, pt1, tk1, ks1, fl1⟩ 64 64).scratchLvls.info =
            mkFill32 (if Nat.blt 64 64 = true then 64 else 64) 0 from rfl, hzero] at hz1
        exact absurd hz1 (by decide)
    projCtorInfo := fun hvis hne hlt hfi hcv => by
      obtain ⟨cvC, nP, nF, CtorTyRaw, h1, h2, h3, h4, h5⟩ := hsim.projCtorInfo hvis hne hlt hfi hcv
      have h4a := h4 (ConIxArena.ofEnv _ 64 64) (env_ofEnv _ 64 64) hi1
      exact ⟨cvC, nP, nF, CtorTyRaw, h1, h2, h3, fun a ha _ => hDenTr ha h4a, h5⟩
    recRulePlain := fun hvis hrec hge hlt hcv hi hp => by
      obtain ⟨cv, rules, rl, cvj, cnP, cnF, RecTyRaw, CtorTyRaw, RhsRaw, h1, h2, h3, h4, h5, h6, h7,
        h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22⟩ :=
        hsim.recRulePlain hvis hrec hge hlt hcv hi hp
      exact ⟨cv, rules, rl, cvj, cnP, cnF, RecTyRaw, CtorTyRaw, RhsRaw, h1, h2, h3, h4, h5, h6, h7,
        h8, h9, h10, h11, h12, h13, h14, fun a ha _ => hDenTr ha (h15 _ (env_ofEnv _ 64 64) hi1), h16,
        h17, fun a ha _ => hDenTr ha (h18 _ (env_ofEnv _ 64 64) hi1), h19,
        h20, fun a ha _ => hDenTr ha (h21 _ (env_ofEnv _ 64 64) hi1), h22⟩
    proofFastConst := hsim.proofFastConst
    typeSortPropConst := hsim.typeSortPropConst
    indEta := fun hvis hkd hbit hne hlt hcv hck hnp hnf hpos => by
      obtain ⟨cvT, caps, cvc, IndTyRaw, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
        hsim.indEta hvis hkd hbit hne hlt hcv hck hnp hnf hpos
      have h12a := h12 (ConIxArena.ofEnv _ 64 64) (env_ofEnv _ 64 64) hi1
      exact ⟨cvT, caps, cvc, IndTyRaw, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
        fun a ha _ => hDenTr ha h12a, h13⟩
    indUnitLike := fun hvis hneP hkd hbit => by
      obtain ⟨cvT, caps, IndTyRaw, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
        hsim.indUnitLike hvis hneP hkd hbit
      have h7a := h7 (ConIxArena.ofEnv _ 64 64) (env_ofEnv _ 64 64) hi1
      exact ⟨cvT, caps, IndTyRaw, h1, h2, h3, h4, h5, h6, fun a ha _ => hDenTr ha h7a, h8⟩
  }, hsim.keyInj, ⟨hce₂.lvlClosed, hce₂.exprClosed⟩⟩

/-! ## Section 4: Phase-B Soundness, Forward Replay, & ZFC+ω Capstones -/

/-- Provenance of a `CheckCache .anon` threaded across `.ixe` v6 Phase-B tasks up to `bound`. -/
inductive IxeCacheProv (ctxFinal : FinalHEnv .anon) (steps : List IxeDeclRec) (fuel : Nat) :
    Nat → CheckCache .anon → Prop where
  | emptySmall (b : Nat) : IxeCacheProv ctxFinal steps fuel b (mkFreshNativeCheckCache true)
  | emptyFull (b : Nat) : IxeCacheProv ctxFinal steps fuel b (mkFreshNativeCheckCache false)
  | emptyCap (b capHint : Nat) :
      IxeCacheProv ctxFinal steps fuel b (Ix.Kernel.nativeWorkerCacheEmpty capHint).cache
  | stepDefn {b t : Nat} {c0 c1 : CheckCache .anon}
      (ht : t < steps.length) (hdef : (steps[t]'ht).kind = .defn) (hle : t ≤ b)
      (hprev : IxeCacheProv ctxFinal steps fuel t c0)
      (hrun : checkHDeclPairCachedExpected fuel true true true true false true
        ctxFinal t (List.range (steps[t]'ht).numLvls)
        (steps[t]'ht).tyA (steps[t]'ht).valA (steps[t]'ht).tyA (steps[t]'ht).valA c0 = .ok true c1) :
      IxeCacheProv ctxFinal steps fuel b c1
  | stepNonDefn {b t : Nat} {c0 c1 : CheckCache .anon} {valH : HExpr .anon}
      (ht : t < steps.length) (hnd : (steps[t]'ht).kind ≠ .defn) (hle : t ≤ b)
      (hvalW : valH.Wf) (hprev : IxeCacheProv ctxFinal steps fuel t c0)
      (hrun : checkHDeclPairCachedExpected fuel true false true true (steps[t]'ht).isThm false
        ctxFinal t (List.range (steps[t]'ht).numLvls)
        (steps[t]'ht).tyA valH (steps[t]'ht).tyA valH c0 = .ok true c1) :
      IxeCacheProv ctxFinal steps fuel b c1

private theorem ixeCacheProv_mono {ctxFinal : FinalHEnv .anon} {steps : List IxeDeclRec}
    {fuel b₁ b₂ : Nat} {c : CheckCache .anon} (hle : b₁ ≤ b₂)
    (h : IxeCacheProv ctxFinal steps fuel b₁ c) : IxeCacheProv ctxFinal steps fuel b₂ c := by
  cases h with
  | emptySmall _ => exact .emptySmall b₂
  | emptyFull _ => exact .emptyFull b₂
  | emptyCap _ ch => exact .emptyCap b₂ ch
  | stepDefn ht hdef hle0 hprev hrun => exact .stepDefn ht hdef (Nat.le_trans hle0 hle) hprev hrun
  | stepNonDefn ht hnd hle0 hvalW hprev hrun => exact .stepNonDefn ht hnd (Nat.le_trans hle0 hle) hvalW hprev hrun

/-- Phase-B acceptance witness for original `.ixe` v6 task `t < steps.length`:
either `ConIx-KHM` fast-path accepted, OR verified `IxCK.Native` accepted with an `IxeCacheProv` cache! -/
def IxeTaskAccepted (ceFin : ConIxEnv) (ctxFinal : FinalHEnv .anon)
    (steps : List IxeDeclRec) (fuel : Nat) (t : Nat) (ht : t < steps.length) : Prop :=
  let d := steps[t]'ht
  let envAt := envAtOfSteps ceFin steps
  (d.okFast = true ∧
    ∃ (Val : Expr .anon),
      (d.kind = .defn → Val = exprMapKeys (ceMapKey ceFin) d.valA.toExpr) ∧
      Val.looseBVarsBounded 0 = true ∧
      Val.hasFvar = false ∧
      Val.allLevelParamsDefined (List.range d.numLvls) = true ∧
      Annot 0 Val (zeta Val) ∧
      (∃ (stype : Expr .anon) (u : Level),
        Infer (envAt (UInt32.ofNat t)) .full 0 (exprMapKeys (ceMapKey ceFin) d.tyA.toExpr) stype ∧
        Red (envAt (UInt32.ofNat t)) 0 stype (.sort u) ∧
        (d.isThm = true → ∀ φ : LevelParam → Nat, Level.eval φ u = 0)) ∧
      (∃ (vtype : Expr .anon),
        Infer (envAt (UInt32.ofNat t)) .full 0 (zeta Val) vtype ∧
        DefEq (envAt (UInt32.ofNat t)) 0 vtype (exprMapKeys (ceMapKey ceFin) d.tyA.toExpr)))
  ∨
  (∃ (cIn cOut : CheckCache .anon),
    IxeCacheProv ctxFinal steps fuel t cIn ∧
    if d.kind = .defn then
      checkHDeclPairCachedExpected fuel true true true true false true
        ctxFinal t (List.range d.numLvls) d.tyA d.valA d.tyA d.valA cIn = .ok true cOut
    else
      ∃ valH : HExpr .anon, valH.Wf ∧
        checkHDeclPairCachedExpected fuel true false true true d.isThm false
          ctxFinal t (List.range d.numLvls) d.tyA valH d.tyA valH cIn = .ok true cOut)

private theorem ixe_taskFlags_bits (d : IxeDeclRec) :
    ((d.taskFlags &&& taskFlagPhaseADecline) != (0 : UInt32)) = false ∧
    ((d.taskFlags &&& taskFlagSrcExport) != (0 : UInt32)) = false ∧
    ((d.taskFlags &&& taskFlagSrcOlean) != (0 : UInt32)) = false ∧
    ((d.taskFlags &&& taskFlagSrcIxeV6) != (0 : UInt32)) = true ∧
    ((d.taskFlags &&& taskFlagIsThm) != (0 : UInt32)) = d.isThm ∧
    ((d.taskFlags &&& taskFlagIsDefn) != (0 : UInt32)) = d.isDefn ∧
    ((d.taskFlags &&& taskFlagIsOpaque) != (0 : UInt32)) = (d.kind == .opaq) ∧
    ((d.taskFlags &&& taskFlagNeedsFallback) != (0 : UInt32)) = !d.okFast := by
  unfold IxeDeclRec.taskFlags IxeDeclRec.isThm IxeDeclRec.isDefn
  cases d.kind <;> cases d.okFast <;> decide

/-- Worker-cache invariant threaded across `checkConIxBatchLoop` on `.ixe` v6. -/
def IxeWorkerCacheInv (resEnv : ConIxEnv) (ctxFinal : FinalHEnv .anon)
    (steps : List IxeDeclRec) (envAt : UInt32 → Env .anon) (nativeFuel : Nat)
    (wc : ConIxWorkerCache) : Prop :=
  (∀ w, wc.worker = some w → WorkerInv envAt w ∧ w.arena.env = resEnv) ∧
  IxeCacheProv ctxFinal steps nativeFuel wc.nativeCache.limit wc.nativeCache.cache

private theorem bindWorkerCache_ixe_inv {resEnv : ConIxEnv} {ctxFinal : FinalHEnv .anon}
    {steps : List IxeDeclRec} {envAt : UInt32 → Env .anon} {nativeFuel : Nat}
    {wc : ConIxWorkerCache}
    (hce : EnvSoAInv resEnv) (hsim : FastEnvSim resEnv envAt)
    (hwc : IxeWorkerCacheInv resEnv ctxFinal steps envAt nativeFuel wc) :
    let (_, wPrev, _, ncPrev) := bindWorkerCache resEnv wc
    WorkerInv envAt wPrev ∧ wPrev.arena.env = resEnv ∧
    IxeCacheProv ctxFinal steps nativeFuel ncPrev.limit ncPrev.cache := by
  rcases wc with ⟨isSmall, isBound, wOpt, cfkOpt, nc⟩
  unfold bindWorkerCache; dsimp only
  cases wOpt with
  | some w =>
    exact ⟨(hwc.1 w rfl).1, (hwc.1 w rfl).2, hwc.2⟩
  | none =>
    refine ⟨?_, ?_, hwc.2⟩
    · cases isSmall <;> exact ConIxWorker.ofEnv_workerInv hce hsim (by decide)
    · cases isSmall <;> unfold ConIxWorker.ofEnv <;> dsimp only <;> exact env_ofEnv _ _ _

private theorem checkTaskFastWithIxeNativeCtx_ixe_sound
    {res : IxeV6LoadResult}
    {c0 : CheckCache .anon} {lc0 : LiftCache .anon} {uc0 : UnliftCache .anon}
    {ctx0 : FinalHEnv .anon} {stFin : IxeV6PhaseAState} {evts : List IxePhaseAEvent}
    (hinv : IxePhaseAInv c0 lc0 uc0 ctx0 stFin evts)
    (hks : res.env.constKeys = stFin.env.constKeys)
    (hctx : res.nativeCtx = stFin.nativeCtx)
    (hEnvExtRes : ConIxEnvExt stFin.env res.env)
    {origIdx fuel : Nat} (hoLt : origIdx < (declStepsOf evts).length)
    {wcSmall : Bool} {cfkOpt : Option CfkWorkerState}
    {ncLimit0 : Nat}
    {wDec : ConIxWorker} {valId : ExprId}
    (hwDec : WorkerInv (envAtOfSteps stFin.env (declStepsOf evts)) wDec)
    (hwDecEnv : wDec.arena.env = res.env)
    (hValDecOkD : isValidHandle32 valId = true →
      ((declStepsOf evts)[origIdx]'hoLt).kind = .defn →
        ((declStepsOf evts)[origIdx]'hoLt).okFast = true ∧ valId = ((declStepsOf evts)[origIdx]'hoLt).valIdA ∧
        ExprDenotes wDec.arena valId (exprMapKeys (ceMapKey stFin.env) ((declStepsOf evts)[origIdx]'hoLt).valA.toExpr) ∧
        (exprMapKeys (ceMapKey stFin.env) ((declStepsOf evts)[origIdx]'hoLt).valA.toExpr).allLevelParamsDefined
          (List.range ((declStepsOf evts)[origIdx]'hoLt).numLvls) = true)
    (hValDecOkN : isValidHandle32 valId = true →
      ((declStepsOf evts)[origIdx]'hoLt).kind ≠ .defn →
        ∃ Val : Expr .anon,
          ExprDenotes wDec.arena valId Val ∧
          Val.allLevelParamsDefined (List.range ((declStepsOf evts)[origIdx]'hoLt).numLvls) = true)
    (ncIn : CheckCache .anon)
    (hncInPrev : IxeCacheProv stFin.nativeCtx (declStepsOf evts)
      (if Nat.blt fuel 1000 then 100000 else fuel) ncLimit0 ncIn)
    (hncIn : IxeCacheProv stFin.nativeCtx (declStepsOf evts)
      (if Nat.blt fuel 1000 then 100000 else fuel) origIdx ncIn) :
    let r :=
      checkTaskFastWithIxeNativeCtx wDec ncIn res.nativeCtx (UInt32.ofNat origIdx) 0
        ((declStepsOf evts)[origIdx]'hoLt).numLvls
        ((declStepsOf evts)[origIdx]'hoLt).isThm
        ((declStepsOf evts)[origIdx]'hoLt).isDefn
        ((declStepsOf evts)[origIdx]'hoLt).tyIdA valId
        ((declStepsOf evts)[origIdx]'hoLt).tyA
        (if ((declStepsOf evts)[origIdx]'hoLt).kind == .defn then ((declStepsOf evts)[origIdx]'hoLt).valA else HExpr.mkBVar 0)
        (natMin 8192 (natMax 256 fuel))
        (if Nat.blt fuel 1000 then 100000 else fuel)
        (!((declStepsOf evts)[origIdx]'hoLt).okFast)
    r.verdict = fallbackAccept →
      IxeWorkerCacheInv res.env stFin.nativeCtx (declStepsOf evts)
        (envAtOfSteps stFin.env (declStepsOf evts))
        (if Nat.blt fuel 1000 then 100000 else fuel)
        ⟨wcSmall, true, some r.worker, cfkOpt,
          ⟨r.nativeCache, if r.usedFallback then (UInt32.ofNat origIdx).toNat else ncLimit0⟩⟩ ∧
      IxeTaskAccepted stFin.env stFin.nativeCtx (declStepsOf evts)
        (if Nat.blt fuel 1000 then 100000 else fuel) origIdx hoLt := by
  dsimp only
  rcases hRes : checkTaskFastWithIxeNativeCtx wDec ncIn res.nativeCtx (UInt32.ofNat origIdx) 0
      ((declStepsOf evts)[origIdx]'hoLt).numLvls
      ((declStepsOf evts)[origIdx]'hoLt).isThm
      ((declStepsOf evts)[origIdx]'hoLt).isDefn
      ((declStepsOf evts)[origIdx]'hoLt).tyIdA valId
      ((declStepsOf evts)[origIdx]'hoLt).tyA
      (if ((declStepsOf evts)[origIdx]'hoLt).kind == .defn then ((declStepsOf evts)[origIdx]'hoLt).valA else HExpr.mkBVar 0)
      (natMin 8192 (natMax 256 fuel))
      (if Nat.blt fuel 1000 then 100000 else fuel)
      (!((declStepsOf evts)[origIdx]'hoLt).okFast) with ⟨vOut, usedFb, wOut, ncOutCache⟩
  dsimp only
  let steps := declStepsOf evts
  let envAt := envAtOfSteps stFin.env steps
  let nativeFuel := if Nat.blt fuel 1000 then 100000 else fuel
  let d := steps[origIdx]'hoLt
  have hs := hinv.stepsSpec origIdx hoLt
  dsimp only at hs
  have ho32 : origIdx < 2 ^ 32 := by have := hinv.limitLt; rw [← hinv.stepsLen] at this; omega
  have hLimNat : (UInt32.ofNat origIdx).toNat = origIdx := u32_ofNat_toNat_is ho32
  unfold checkTaskFastWithIxeNativeCtx at hRes
  dsimp only at hRes
  have hCanFast : (!(!d.okFast) && !wDec.arena.needsReset && !wDec.fvars.needsReset &&
      isValidHandle32 d.tyIdA && isValidHandle32 valId &&
      arenaExprLvlsBounded wDec.arena (UInt32.ofNat d.numLvls) 4096 d.tyIdA &&
      arenaExprLvlsBounded wDec.arena (UInt32.ofNat d.numLvls) 4096 valId) = true →
      d.okFast = true ∧ wDec.arena.needsReset = false ∧ wDec.fvars.needsReset = false ∧
      isValidHandle32 d.tyIdA = true ∧ isValidHandle32 valId = true := fun hcf => by
    have ⟨h123456, _⟩ := Bool.and_eq_true_iff.mp hcf
    have ⟨h12345, _⟩ := Bool.and_eq_true_iff.mp h123456
    have ⟨h1234, hValV⟩ := Bool.and_eq_true_iff.mp h12345
    have ⟨h123, hTyV⟩ := Bool.and_eq_true_iff.mp h1234
    have ⟨h12, hFvNR⟩ := Bool.and_eq_true_iff.mp h123
    have ⟨hOkFB, hArNR⟩ := Bool.and_eq_true_iff.mp h12
    have hokF : d.okFast = true := by cases hb : d.okFast <;> simp [hb] at hOkFB ⊢
    have harNR : wDec.arena.needsReset = false := by cases hb : wDec.arena.needsReset <;> simp [hb] at hArNR ⊢
    have hfvNR : wDec.fvars.needsReset = false := by cases hb : wDec.fvars.needsReset <;> simp [hb] at hFvNR ⊢
    exact ⟨hokF, harNR, hfvNR, hTyV, hValV⟩
  have hFastRes :
      let (w1, fv) :=
        if (!(!(!d.okFast) && !wDec.arena.needsReset && !wDec.fvars.needsReset &&
            isValidHandle32 d.tyIdA && isValidHandle32 valId &&
            arenaExprLvlsBounded wDec.arena (UInt32.ofNat d.numLvls) 4096 d.tyIdA &&
            arenaExprLvlsBounded wDec.arena (UInt32.ofNat d.numLvls) 4096 valId)) = true then
          (wDec, fallbackVerdict32)
        else
          checkValTaskFast wDec (UInt32.ofNat origIdx) 0 d.isThm d.tyIdA valId (natMin 8192 (natMax 256 fuel))
      WorkerInv envAt w1 ∧ w1.arena.env = res.env ∧
      ((fv == acceptVerdict32) = true → IxeTaskAccepted stFin.env stFin.nativeCtx steps nativeFuel origIdx hoLt) := by
    cases hcf : (!(!d.okFast) && !wDec.arena.needsReset && !wDec.fvars.needsReset &&
        isValidHandle32 d.tyIdA && isValidHandle32 valId &&
        arenaExprLvlsBounded wDec.arena (UInt32.ofNat d.numLvls) 4096 d.tyIdA &&
        arenaExprLvlsBounded wDec.arena (UInt32.ofNat d.numLvls) 4096 valId) with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      exact ⟨hwDec, hwDecEnv, fun h => absurd h (by decide)⟩
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hokF, harNR, hfvNR, _, hValV⟩ := hCanFast hcf
      have ⟨hDenT0, _⟩ := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hokF
      have hDenTRes := exprDenotes_of_envExt_sameKeys
        (a₁ := ConIxArena.ofEnv stFin.env 64 64) (a₂ := ConIxArena.ofEnv res.env 64 64)
        (by rw [env_ofEnv, env_ofEnv]; exact hEnvExtRes)
        (by rw [env_ofEnv, env_ofEnv]; exact hks) rfl rfl hDenT0
      have hTyD : ExprDenotes wDec.arena d.tyIdA (exprMapKeys (ceMapKey stFin.env) d.tyA.toExpr) :=
        exprDenotes_of_ofEnv hwDecEnv hDenTRes
      have hValEx : ∃ Val : Expr .anon,
          (d.kind = .defn → Val = exprMapKeys (ceMapKey stFin.env) d.valA.toExpr) ∧
          ExprDenotes wDec.arena valId Val ∧
          Val.allLevelParamsDefined (List.range d.numLvls) = true := by
        cases hk : d.kind with
        | defn =>
          obtain ⟨_, _, hVD, hVLP⟩ := hValDecOkD hValV hk
          exact ⟨_, fun _ => rfl, hVD, hVLP⟩
        | thm | opaq =>
          obtain ⟨Val, hVD, hVLP⟩ := hValDecOkN hValV (by rw [hk]; intro h; exact nomatch h)
          exact ⟨Val, (fun h => nomatch h), hVD, hVLP⟩
      obtain ⟨Val, hValDef, hValD, hValLP⟩ := hValEx
      have hcs0 : CapsSound wDec.arena.env envAt (UInt32.ofNat origIdx) 0 :=
        hwDecEnv ▸ capsSound_zero res.env envAt (UInt32.ofNat origIdx)
      have hWInv := checkValTaskFast_workerInv (isThm := d.isThm) (fuel := natMin 8192 (natMax 256 fuel))
        hwDec hcs0 hTyD hValD (Or.inr ⟨harNR, hfvNR⟩) (Or.inr ⟨harNR, hfvNR⟩)
      rcases hCF : checkValTaskFast wDec (UInt32.ofNat origIdx) 0 d.isThm d.tyIdA valId
          (natMin 8192 (natMax 256 fuel)) with ⟨w1, fv⟩
      rw [hCF] at hWInv; dsimp only at hWInv ⊢
      refine ⟨hWInv.1, hWInv.2.trans hwDecEnv, fun haccB => ?_⟩
      have hacc : FastAcceptOutcome (checkValTaskFast wDec (UInt32.ofNat origIdx) 0 d.isThm d.tyIdA valId
          (natMin 8192 (natMax 256 fuel))).2 := by
        rw [hCF]; exact (beqU32_eq_true _ _).mp haccB
      have hSound := conIxFast_accept_sound hwDec hcs0 hTyD hValD
        (Or.inr ⟨harNR, hfvNR⟩) (Or.inr ⟨harNR, hfvNR⟩) hacc
      have ⟨_, _, hnlT, _, _, _, _, _⟩ := d.fastTy hokF
      have hZetaTy : zeta (exprMapKeys (ceMapKey stFin.env) d.tyA.toExpr) =
          exprMapKeys (ceMapKey stFin.env) d.tyA.toExpr :=
        zeta_of_noLetE (exprMapKeys_noLetE _ hnlT)
      rw [hZetaTy] at hSound
      exact Or.inl ⟨hokF, Val, hValDef, hSound.2.2.2.1, hSound.2.2.2.2.1, hValLP,
        hSound.2.2.2.2.2.2.1, hSound.2.2.2.2.2.2.2.1, hSound.2.2.2.2.2.2.2.2⟩
  rcases hFR : (if (!(!(!((declStepsOf evts)[origIdx]'hoLt).okFast) && !wDec.arena.needsReset && !wDec.fvars.needsReset &&
      isValidHandle32 ((declStepsOf evts)[origIdx]'hoLt).tyIdA && isValidHandle32 valId &&
      arenaExprLvlsBounded wDec.arena (UInt32.ofNat ((declStepsOf evts)[origIdx]'hoLt).numLvls) 4096 ((declStepsOf evts)[origIdx]'hoLt).tyIdA &&
      arenaExprLvlsBounded wDec.arena (UInt32.ofNat ((declStepsOf evts)[origIdx]'hoLt).numLvls) 4096 valId)) = true then
    (wDec, fallbackVerdict32)
  else
    checkValTaskFast wDec (UInt32.ofNat origIdx) 0 ((declStepsOf evts)[origIdx]'hoLt).isThm
      ((declStepsOf evts)[origIdx]'hoLt).tyIdA valId (natMin 8192 (natMax 256 fuel))) with ⟨w1, fv⟩
  rw [hFR] at hFastRes hRes; dsimp only at hFastRes hRes
  obtain ⟨hw1, hw1Env, hFastAcc⟩ := hFastRes
  cases hfvB : (fv == acceptVerdict32) with
  | true =>
    rw [hfvB] at hRes; simp only [↓reduceIte] at hRes
    cases hRes
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact fun _ => ⟨⟨fun _ hw => by cases hw; exact ⟨hw1, hw1Env⟩, hncInPrev⟩, hFastAcc hfvB⟩
  | false =>
    rw [hfvB] at hRes; simp only [Bool.false_eq_true, ↓reduceIte] at hRes
    have hCtxEq :
        FinalHEnv.mk res.nativeCtx.roles res.nativeCtx.table (capsHasNat 0) (capsHasStr 0)
          (capsHasPUnit 0) (((0 : UInt32) &&& capBitNatOps) != (0 : UInt32)) =
        stFin.nativeCtx := by
      rw [hctx]
      cases hC : stFin.nativeCtx with
      | mk rs tbl hn hs hp hno =>
        have hn' := hinv.ctxNoNat; rw [hC] at hn'
        have hs' := hinv.ctxNoStr; rw [hC] at hs'
        have hp' := hinv.ctxNoPUnit; rw [hC] at hp'
        have hno' := hinv.ctxNoNatOps; rw [hC] at hno'
        dsimp only at hn' hs' hp' hno'
        subst hn' hs' hp' hno'
        rfl
    rw [hCtxEq, hLimNat] at hRes
    unfold checkValPairIxeNativeCtx at hRes
    rw [mkLvlParamList_eq_range] at hRes
    cases hk : ((declStepsOf evts)[origIdx]'hoLt).kind with
    | defn =>
      have hdefT : ((declStepsOf evts)[origIdx]'hoLt).isDefn = true := by
        unfold IxeDeclRec.isDefn; rw [hk]; rfl
      rw [hdefT] at hRes
      simp only [hk, beq_self_eq_true, ↓reduceIte] at hRes
      cases hRun : checkHDeclPairCachedExpected nativeFuel true true true true false true
          stFin.nativeCtx origIdx (List.range ((declStepsOf evts)[origIdx]'hoLt).numLvls)
          ((declStepsOf evts)[origIdx]'hoLt).tyA ((declStepsOf evts)[origIdx]'hoLt).valA
          ((declStepsOf evts)[origIdx]'hoLt).tyA ((declStepsOf evts)[origIdx]'hoLt).valA ncIn with
      | err =>
        rw [hRun] at hRes; dsimp only at hRes; cases hRes
        exact fun h => absurd h (by decide)
      | ok b c1 =>
        rw [hRun] at hRes
        cases b with
        | false =>
          dsimp only at hRes; cases hRes
          exact fun h => absurd h (by decide)
        | true =>
          dsimp only at hRes; cases hRes
          simp only [↓reduceIte, hLimNat]
          exact fun _ => ⟨⟨fun _ hw => by cases hw; exact ⟨hw1, hw1Env⟩,
            .stepDefn hoLt hk (Nat.le_refl _) hncIn hRun⟩,
            Or.inr ⟨ncIn, ncOutCache, hncIn, by rw [ite_eq_left hk]; exact hRun⟩⟩
    | thm | opaq =>
      have hdefF : ((declStepsOf evts)[origIdx]'hoLt).isDefn = false := by
        unfold IxeDeclRec.isDefn; rw [hk]; rfl
      have hnd : ((declStepsOf evts)[origIdx]'hoLt).kind ≠ .defn := by
        rw [hk]; intro h; exact nomatch h
      rw [hdefF] at hRes
      simp only [Bool.false_eq_true, ↓reduceIte] at hRes
      cases hValV : isValidHandle32 valId with
      | false =>
        rw [hValV] at hRes; simp only [Bool.not_false, ↓reduceIte] at hRes; cases hRes
        exact fun h => absurd h (by decide)
      | true =>
        rw [hValV] at hRes; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hRes
        cases hToH : arenaToHExpr? 256 4096 w1.arena valId with
        | none =>
          rw [hToH] at hRes; dsimp only at hRes; cases hRes
          exact fun h => absurd h (by decide)
        | some valH =>
          rw [hToH] at hRes; dsimp only at hRes
          have hvalW : valH.Wf := arenaToHExpr?_wf 256 4096 w1.arena valId valH hToH
          cases hRun : checkHDeclPairCachedExpected nativeFuel true false true true
              ((declStepsOf evts)[origIdx]'hoLt).isThm false
              stFin.nativeCtx origIdx (List.range ((declStepsOf evts)[origIdx]'hoLt).numLvls)
              ((declStepsOf evts)[origIdx]'hoLt).tyA valH
              ((declStepsOf evts)[origIdx]'hoLt).tyA valH ncIn with
          | err =>
            rw [hRun] at hRes; dsimp only at hRes; cases hRes
            exact fun h => absurd h (by decide)
          | ok b c1 =>
            rw [hRun] at hRes
            cases b with
            | false =>
              dsimp only at hRes; cases hRes
              exact fun h => absurd h (by decide)
            | true =>
              dsimp only at hRes; cases hRes
              simp only [↓reduceIte, hLimNat]
              exact fun _ => ⟨⟨fun _ hw => by cases hw; exact ⟨hw1, hw1Env⟩,
                .stepNonDefn hoLt hnd (Nat.le_refl _) hvalW hncIn hRun⟩,
                Or.inr ⟨ncIn, ncOutCache, hncIn, by rw [ite_eq_right hnd]; exact ⟨valH, hvalW, hRun⟩⟩⟩

private theorem checkOneIxeTaskBody_okDecode_false
    (env : ConIxPhaseAEnv) (wcSmall : Bool) (w0 : ConIxWorker) (cfkOpt : Option CfkWorkerState)
    (ncCache0 : CheckCache .anon) (ncLimit0 : Nat)
    (cid lim caps flags pOff pLen tyEnvId m0 : UInt32) (numLvls fastFuel nativeFuel : Nat)
    (isThm isDefn needsFb : Bool)
    {ir : IxeV6LoadResult} (hir : env.ixeRes = some ir)
    (hsrc : ((flags &&& taskFlagSrcIxeV6) != (0 : UInt32)) = true)
    {okP : Bool} {ar1 : ConIxArena} {auxS valS : ExprId}
    (hdec : decodeIxeV6TaskProofToScratch env.rawBytes ir.index ir.rankToCid
      pOff.toNat pLen.toNat (cmetaNumLvls m0) w0.arena w0.curEpoch = (okP, ar1, auxS, valS))
    {wDec : ConIxWorker} {tyId valId : ExprId}
    (hdecPair : (if isDefn = true then (true, w0, tyEnvId, env.conixEnv.consts.valAt cid)
      else (okP, { w0 with arena := ar1 }, tyEnvId, valS)) = (false, wDec, tyId, valId)) :
    (checkOneIxeTaskBody env wcSmall w0 cfkOpt ncCache0 ncLimit0
      cid lim caps flags pOff pLen tyEnvId m0 numLvls fastFuel nativeFuel
      isThm isDefn true needsFb).1 = fallbackReject := by
  unfold checkOneIxeTaskBody
  cases w0
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsrc, hir, hdec]
  dsimp only at hdecPair
  rw [hdecPair]
  rfl

private theorem checkOneIxeTaskBody_step
    (env : ConIxPhaseAEnv) (wcSmall : Bool) (w0 : ConIxWorker) (cfkOpt : Option CfkWorkerState)
    (ncCache0 : CheckCache .anon) (ncLimit0 : Nat)
    (cid lim caps flags pOff pLen tyEnvId m0 : UInt32) (numLvls fastFuel nativeFuel : Nat)
    (isThm isDefn needsFb : Bool)
    {ir : IxeV6LoadResult} (hir : env.ixeRes = some ir)
    (hsrc : ((flags &&& taskFlagSrcIxeV6) != (0 : UInt32)) = true)
    {okP : Bool} {ar1 : ConIxArena} {auxS valS : ExprId}
    (hdec : decodeIxeV6TaskProofToScratch env.rawBytes ir.index ir.rankToCid
      pOff.toNat pLen.toNat (cmetaNumLvls m0) w0.arena w0.curEpoch = (okP, ar1, auxS, valS))
    {wDec : ConIxWorker} {tyId valId : ExprId}
    (hdecPair : (if isDefn = true then (true, w0, tyEnvId, env.conixEnv.consts.valAt cid)
      else (okP, { w0 with arena := ar1 }, tyEnvId, valS)) = (true, wDec, tyId, valId))
    {hci : HConstInfo .anon}
    {expTyH expValH : HExpr .anon}
    (hhci : (match hci with
      | .defnInfo cv vH _ => (isDefn, cv.type, vH)
      | .thmInfo cv _     => (isThm && !isDefn, cv.type, HExpr.mkBVar 0)
      | .axiomInfo cv     => (!isThm && !isDefn, cv.type, HExpr.mkBVar 0)
      | _                 => (false, HExpr.mkBVar 0, HExpr.mkBVar 0)) = (true, expTyH, expValH))
    (hfind : env.nativeEnv.ctx.indexedFind? (lim.toNat + 1) (env.conixEnv.keyOfCid cid) = some hci) :
    checkOneIxeTaskBody env wcSmall w0 cfkOpt ncCache0 ncLimit0
      cid lim caps flags pOff pLen tyEnvId m0 numLvls fastFuel nativeFuel
      isThm isDefn true needsFb =
      let ncIn := if Nat.ble ncLimit0 lim.toNat then ncCache0 else mkFreshNativeCheckCache wcSmall
      let r := checkTaskFastWithIxeNativeCtx wDec ncIn env.nativeEnv.ctx lim caps numLvls isThm isDefn
        tyId valId expTyH expValH fastFuel nativeFuel needsFb
      (r.verdict, ⟨wcSmall, true, some r.worker, cfkOpt,
        ⟨r.nativeCache, if r.usedFallback then lim.toNat else ncLimit0⟩⟩) := by
  unfold checkOneIxeTaskBody
  cases w0
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsrc, hir, hdec]
  dsimp only at hdecPair
  rw [hdecPair]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hfind]
  generalize (if Nat.ble ncLimit0 lim.toNat then ncCache0 else mkFreshNativeCheckCache wcSmall) = ncIn
  cases hci with
  | defnInfo cv vH _ =>
    dsimp only at hhci ⊢
    injection hhci with h1 h23; injection h23 with h2 h3; subst h2 h3
    simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  | thmInfo cv _ =>
    dsimp only at hhci ⊢
    injection hhci with h1 h23; injection h23 with h2 h3; subst h2 h3
    simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  | axiomInfo cv =>
    dsimp only at hhci ⊢
    injection hhci with h1 h23; injection h23 with h2 h3; subst h2 h3
    simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  | ctorInfo _ _ _ _ _ | indInfo _ _ | recInfo _ _ _ _ _ | projInfo _ =>
    dsimp only at hhci; cases hhci

private theorem checkOneConIxTask_ixe_sound
    {bs : Array UInt8} {nEnv : PhaseAEnv} {res : IxeV6LoadResult}
    {c0 : CheckCache .anon} {lc0 : LiftCache .anon} {uc0 : UnliftCache .anon}
    {ctx0 : FinalHEnv .anon} {stFin : IxeV6PhaseAState} {evts : List IxePhaseAEvent}
    (hinv : IxePhaseAInv c0 lc0 uc0 ctx0 stFin evts)
    (hlv : res.env.levels = stFin.env.levels) (hex : res.env.exprs = stFin.env.exprs)
    (hcs : res.env.consts = stFin.env.consts) (hrr : res.env.recRules = stFin.env.recRules)
    (hpt : res.env.projTbls = stFin.env.projTbls) (hks : res.env.constKeys = stFin.env.constKeys)
    (_hfl : res.env.failed = stFin.env.failed)
    (hctx : res.nativeCtx = stFin.nativeCtx) (_hlim : res.nativeLimit = stFin.nativeLimit)
    (hceRes : EnvSoAInv res.env)
    (hsimRes : FastEnvSim res.env (envAtOfSteps stFin.env (declStepsOf evts)))
    {i origIdx fuel : Nat} (hoLt : origIdx < (declStepsOf evts).length)
    (hTaskCid : res.env.tasks.taskCid.getD i 0 = stFin.env.tasks.taskCid.getD origIdx 0)
    (hTaskLim : res.env.tasks.taskDeclLimit.getD i 0 = stFin.env.tasks.taskDeclLimit.getD origIdx 0)
    (hTaskCap : res.env.tasks.taskCapsSnap.getD i 0 = stFin.env.tasks.taskCapsSnap.getD origIdx 0)
    (hTaskFlg : res.env.tasks.taskFlags.getD i 0 = stFin.env.tasks.taskFlags.getD origIdx 0)
    (hTaskOff : res.env.tasks.proofByteOff.getD i 0 = stFin.env.tasks.proofByteOff.getD origIdx 0)
    (hTaskLen : res.env.tasks.proofByteLen.getD i 0 = stFin.env.tasks.proofByteLen.getD origIdx 0)
    {wc : ConIxWorkerCache}
    (hwc : IxeWorkerCacheInv res.env stFin.nativeCtx (declStepsOf evts)
      (envAtOfSteps stFin.env (declStepsOf evts)) (if Nat.blt fuel 1000 then 100000 else fuel) wc) :
    let env : ConIxPhaseAEnv :=
      { mode := modeIxeV6, failed := false, declined := false,
        conixEnv := res.env,
        nativeEnv := { nEnv with ctx := res.nativeCtx, limit := res.nativeLimit, indTrie := res.nativeTrie },
        rawBytes := bs, streamMagic := 0, streamNext := 0, streamTotal := 0,
        ixeRes := some res, exportRes := none, oleanRes := none }
    let (v, wc1) := checkOneConIxTask env wc i fuel
    v = fallbackAccept →
      IxeWorkerCacheInv res.env stFin.nativeCtx (declStepsOf evts)
        (envAtOfSteps stFin.env (declStepsOf evts)) (if Nat.blt fuel 1000 then 100000 else fuel) wc1 ∧
      IxeTaskAccepted stFin.env stFin.nativeCtx (declStepsOf evts)
        (if Nat.blt fuel 1000 then 100000 else fuel) origIdx hoLt := by
  let steps := declStepsOf evts
  let envAt := envAtOfSteps stFin.env steps
  let nativeFuel := if Nat.blt fuel 1000 then 100000 else fuel
  let d := steps[origIdx]'hoLt
  have hs := hinv.stepsSpec origIdx hoLt
  dsimp only at hs
  have hbits := ixe_taskFlags_bits d
  have hEnvKey : ∀ c, res.env.keyOfCid c = stFin.env.keyOfCid c := fun c => by
    unfold ConIxEnv.keyOfCid; rw [hks]
  have hEnvExtRes : ConIxEnvExt stFin.env res.env :=
    { lvlsLe := by rw [hlv]; exact Nat.le_refl _, lvlsAgree := fun _ _ => by simp [hlv],
      exprsLe := by rw [hex]; exact Nat.le_refl _, exprsAgree := fun _ _ => by simp [hex],
      lvlSlicesLe := by rw [hex]; exact Nat.le_refl _, lvlSlicesAgree := fun _ _ => by simp [hex],
      extraLe := by rw [hex]; exact Nat.le_refl _, extra1Le := by rw [hex]; exact Nat.le_refl _,
      extraAgree := fun _ _ => by simp [hex],
      natLe := by rw [hex]; exact Nat.le_refl _, natAgree := fun _ _ => by simp [hex],
      strOffLe := by rw [hex]; exact Nat.le_refl _, strOffAgree := fun _ _ => by simp [hex],
      strBytesLe := by rw [hex]; exact Nat.le_refl _, strBytesAgree := fun _ _ => by simp [hex],
      constsLe := by rw [hcs]; exact Nat.le_refl _, constsAgree := fun _ _ _ => by simp [hcs],
      recRulesLe := by rw [hrr]; exact Nat.le_refl _, recRulesAgree := fun _ _ => by simp [hrr],
      projTblsLe := by rw [hpt]; exact Nat.le_refl _, projBodiesLe := by rw [hpt]; exact Nat.le_refl _,
      projGuardsLe := by rw [hpt]; exact Nat.le_refl _,
      projTblsAgree := fun _ _ => by simp [hpt],
      projBodiesAgree := fun _ _ => by simp [hpt], projGuardsAgree := fun _ _ => by simp [hpt],
      keysAgree := fun _ _ => hEnvKey _ }
  have ho32 : origIdx < 2 ^ 32 := by have := hinv.limitLt; rw [← hinv.stepsLen] at this; omega
  have hLimNat : (UInt32.ofNat origIdx).toNat = origIdx := u32_ofNat_toNat_is ho32
  have hOffNat : (UInt32.ofNat d.cOff).toNat = d.cOff := u32_ofNat_toNat_is d.cOffLt
  have hLenNat : (UInt32.ofNat d.cLen).toNat = d.cLen := u32_ofNat_toNat_is d.cLenLt
  have hNlNat : (cmetaNumLvls ((declStepsOf evts)[origIdx]'hoLt).meta0).toNat = d.numLvls := by
    have hnlLt : (declStepsOf evts)[origIdx].numLvls < 64 := d.numLvlsLt
    rw [hs.2.2.2.2.2.2.1, u32_ofNat_toNat_is (by omega)]
  have hBind := bindWorkerCache_ixe_inv hceRes hsimRes hwc
  rcases hB : bindWorkerCache res.env wc with ⟨wcSmall, wPrev, cfkOpt, ⟨ncCache0, ncLimit0⟩⟩
  rw [hB] at hBind; dsimp only at hBind
  obtain ⟨hwPrev, hwEnv, hncPrev⟩ := hBind
  unfold checkOneConIxTask
  dsimp only
  rw [hTaskCid, hTaskLim, hTaskCap, hTaskFlg, hTaskOff, hTaskLen,
      hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hbits.1, hbits.2.1, hbits.2.2.1, hbits.2.2.2.2.1, hbits.2.2.2.2.2.1,
      hbits.2.2.2.2.2.2.1, hbits.2.2.2.2.2.2.2]
  simp only [Bool.false_eq_true, Bool.or_self, ↓reduceIte]
  rw [hB]; dsimp only
  simp only [hcs, hs.2.2.2.1, hs.2.2.2.2.2.2.2.1, hNlNat]
  have hHasVal : (d.isThm || d.isDefn || (d.kind == .opaq)) = true := by
    unfold IxeDeclRec.isThm IxeDeclRec.isDefn; cases d.kind <;> decide
  rw [hHasVal]
  -- `beginTask` preserves `WorkerInv` and `arena.env = res.env`
  have hbt := beginTask_workerInv hwPrev (hwEnv ▸ capsSound_zero res.env envAt (UInt32.ofNat origIdx))
  generalize hw0Eq : wPrev.beginTask (UInt32.ofNat origIdx) 0 = w0 at hbt ⊢
  obtain ⟨hw0, hw0Env', _, _, _, _, _⟩ := hbt
  have hw0Env : w0.arena.env = res.env := hw0Env'.trans hwEnv
  unfold checkOneIxeTask checkOneIxeTaskGo
  -- Step 1: decode `(okDecode, wDec, tyId, valId)`
  have hspD := decodeIxeV6TaskProofToScratch_spec bs res.index res.rankToCid
    (UInt32.ofNat d.cOff).toNat (UInt32.ofNat d.cLen).toNat (cmetaNumLvls ((declStepsOf evts)[origIdx]'hoLt).meta0)
    w0.arena w0.curEpoch hw0.arenaInv
  rcases hD : decodeIxeV6TaskProofToScratch bs res.index res.rankToCid
    (UInt32.ofNat d.cOff).toNat (UInt32.ofNat d.cLen).toNat (cmetaNumLvls ((declStepsOf evts)[origIdx]'hoLt).meta0)
    w0.arena w0.curEpoch with ⟨okP, ar1, auxS, valS⟩
  rw [hD] at hspD; dsimp only at hspD
  have hDecSpec :
      let (okDecode, wDec, tyId, valId) :=
        if d.isDefn = true then (true, w0, d.tyIdA, stFin.env.consts.valAt d.cid)
        else (okP, { w0 with arena := ar1 }, d.tyIdA, valS)
      tyId = d.tyIdA ∧
      (okDecode = true →
        WorkerInv envAt wDec ∧ wDec.arena.env = res.env ∧
        (isValidHandle32 valId = true →
          (d.kind = .defn → d.okFast = true ∧ valId = d.valIdA ∧
            ExprDenotes wDec.arena valId (exprMapKeys (ceMapKey stFin.env) d.valA.toExpr) ∧
            (exprMapKeys (ceMapKey stFin.env) d.valA.toExpr).allLevelParamsDefined (List.range d.numLvls) = true) ∧
          (d.kind ≠ .defn → ∃ Val : Expr .anon,
            ExprDenotes wDec.arena valId Val ∧
            Val.allLevelParamsDefined (List.range d.numLvls) = true))) := by
    cases hk : d.kind with
    | defn =>
      have hdefT : d.isDefn = true := by unfold IxeDeclRec.isDefn; rw [hk]; rfl
      simp only [hdefT, ↓reduceIte]
      refine ⟨trivial, fun _ => ⟨hw0, hw0Env, fun hvalV => ⟨fun _ => ?_, fun hne => absurd rfl hne⟩⟩⟩
      have hvalAt := hs.2.2.2.2.2.2.2.2.1
      rw [hvalAt] at hvalV ⊢
      have hokF : d.okFast = true := by
        cases hb : d.okFast with
        | true => rfl
        | false =>
          have hfl0 : ((declStepsOf evts)[origIdx].kind == .defn && (declStepsOf evts)[origIdx].okFast) = false := by
            change (d.kind == .defn && d.okFast) = false; rw [hk, hb]; rfl
          rw [hfl0] at hvalV
          simp only [Bool.false_eq_true, ↓reduceIte] at hvalV
          exact absurd hvalV (by decide)
      have hvalEq : (if (d.kind == .defn && d.okFast) = true then d.valIdA else nullHandle) = d.valIdA := by
        rw [hk, hokF]; rfl
      rw [hvalEq]
      have ⟨_, hDenV⟩ := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hokF
      have hDenV2 := exprDenotes_of_envExt_sameKeys
        (a₁ := ConIxArena.ofEnv stFin.env 64 64) (a₂ := ConIxArena.ofEnv res.env 64 64)
        (by rw [env_ofEnv, env_ofEnv]; exact hEnvExtRes)
        (by rw [env_ofEnv, env_ofEnv]; exact hks) rfl rfl (hDenV hk)
      have ⟨_, _, _, _, _, hlpV, _, _⟩ := d.fastVal hokF hk
      exact ⟨hokF, rfl, exprDenotes_of_ofEnv hw0Env hDenV2,
        by rw [exprMapKeys_allLevelParamsDefined]; exact hlpV⟩
    | thm | opaq =>
      have hdefF : d.isDefn = false := by unfold IxeDeclRec.isDefn; rw [hk]; rfl
      simp only [hdefF, Bool.false_eq_true, ↓reduceIte]
      cases okP with
      | false =>
        exact ⟨trivial, fun h => Bool.noConfusion h⟩
      | true =>
        obtain ⟨hext1, hi1, hValOk⟩ := hspD rfl
        refine ⟨trivial, fun _ => ⟨hw0.withArena hext1 hi1, hext1.env_eq_get.trans hw0Env, fun hvalV =>
          ⟨(fun h => nomatch h), (fun _ => by
            obtain ⟨Val, hVD, hVLP⟩ := hValOk hvalV
            rw [hNlNat] at hVLP
            exact ⟨Val, hVD, hVLP⟩)⟩⟩⟩
  rcases hDec : (if d.isDefn = true then (true, w0, d.tyIdA, stFin.env.consts.valAt d.cid)
      else (okP, { w0 with arena := ar1 }, d.tyIdA, valS)) with ⟨okDecode, wDec, tyId, valId⟩
  rw [hDec] at hDecSpec
  dsimp only at hDecSpec
  have hDecEnv : (if d.isDefn = true then (true, w0, d.tyIdA, res.env.consts.valAt d.cid)
      else (okP, { w0 with arena := ar1 }, d.tyIdA, valS)) = (okDecode, wDec, tyId, valId) := by
    rw [hcs]; exact hDec
  cases okDecode with
  | false =>
    have hF := checkOneIxeTaskBody_okDecode_false
      { mode := modeIxeV6, failed := false, declined := false, conixEnv := res.env,
        nativeEnv := { nEnv with ctx := res.nativeCtx, limit := res.nativeLimit, indTrie := res.nativeTrie },
        rawBytes := bs, streamMagic := 0, streamNext := 0, streamTotal := 0,
        ixeRes := some res, exportRes := none, oleanRes := none }
      wcSmall w0 cfkOpt ncCache0 ncLimit0 d.cid (UInt32.ofNat origIdx) 0 d.taskFlags
      (UInt32.ofNat d.cOff) (UInt32.ofNat d.cLen) d.tyIdA ((declStepsOf evts)[origIdx]'hoLt).meta0
      d.numLvls (natMin 8192 (natMax 256 fuel)) nativeFuel d.isThm d.isDefn (!d.okFast)
      rfl hbits.2.2.2.1 hD hDecEnv
    rw [hF]
    exact fun h => absurd h (by decide)
  | true =>
    obtain ⟨rfl, hDecOk⟩ := hDecSpec
    obtain ⟨hwDec, hwDecEnv, hValDecOk⟩ := hDecOk rfl
    have hFindSlot : res.nativeCtx.findSlot? (res.env.keyOfCid d.cid) =
        some (UInt32.ofNat (origIdx + 1), d.hci) := by
      rw [hctx, hEnvKey, hs.2.2.1]; exact hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hIdxFind : res.nativeCtx.indexedFind? ((UInt32.ofNat origIdx).toNat + 1) (res.env.keyOfCid d.cid) =
        some d.hci := by
      unfold FinalHEnv.indexedFind?; rw [hFindSlot, hLimNat]
      have hle : (UInt32.ofNat (origIdx + 1)).toNat ≤ origIdx + 1 := by
        rw [u32_ofNat_toNat_is (by have := hinv.limitLt; rw [← hinv.stepsLen] at this; omega)]
        exact Nat.le_refl _
      dsimp only; rw [Nat.ble_eq_true_of_le hle]; rfl
    have hOkHci :
        (match d.hci with
        | .defnInfo cv vH _ => (d.isDefn, cv.type, vH)
        | .thmInfo cv _     => (d.isThm && !d.isDefn, cv.type, HExpr.mkBVar 0)
        | .axiomInfo cv     => (!d.isThm && !d.isDefn, cv.type, HExpr.mkBVar 0)
        | _                 => (false, HExpr.mkBVar 0, HExpr.mkBVar 0)) =
        (true, d.tyA, if d.kind == .defn then d.valA else HExpr.mkBVar 0) := by
      unfold IxeDeclRec.hci IxeDeclRec.isThm IxeDeclRec.isDefn
      cases d.kind <;> rfl
    have hStep := checkOneIxeTaskBody_step
      { mode := modeIxeV6, failed := false, declined := false, conixEnv := res.env,
        nativeEnv := { nEnv with ctx := res.nativeCtx, limit := res.nativeLimit, indTrie := res.nativeTrie },
        rawBytes := bs, streamMagic := 0, streamNext := 0, streamTotal := 0,
        ixeRes := some res, exportRes := none, oleanRes := none }
      wcSmall w0 cfkOpt ncCache0 ncLimit0 d.cid (UInt32.ofNat origIdx) 0 d.taskFlags
      (UInt32.ofNat d.cOff) (UInt32.ofNat d.cLen) d.tyIdA ((declStepsOf evts)[origIdx]'hoLt).meta0
      d.numLvls (natMin 8192 (natMax 256 fuel)) nativeFuel d.isThm d.isDefn (!d.okFast)
      rfl hbits.2.2.2.1 hD hDecEnv hOkHci hIdxFind
    rw [hStep]
    exact checkTaskFastWithIxeNativeCtx_ixe_sound hinv hks hctx hEnvExtRes hoLt
      hwDec hwDecEnv (fun h => (hValDecOk h).1) (fun h => (hValDecOk h).2)
      (if Nat.ble ncLimit0 (UInt32.ofNat origIdx).toNat then ncCache0 else mkFreshNativeCheckCache wcSmall)
      (by
        rw [hLimNat]
        cases hb : Nat.ble ncLimit0 origIdx with
        | true => exact hncPrev
        | false =>
          cases wcSmall with
          | false => exact .emptyFull ncLimit0
          | true => exact .emptySmall ncLimit0)
      (by
        rw [hLimNat]
        cases hb : Nat.ble ncLimit0 origIdx with
        | true => exact ixeCacheProv_mono (Nat.le_of_ble_eq_true hb) hncPrev
        | false =>
          cases wcSmall with
          | false => exact .emptyFull origIdx
          | true => exact .emptySmall origIdx)

private theorem checkConIxBatchLoop_ixe_sound
    {bs : Array UInt8} {nEnv : PhaseAEnv} {res : IxeV6LoadResult}
    {c0 : CheckCache .anon} {lc0 : LiftCache .anon} {uc0 : UnliftCache .anon}
    {ctx0 : FinalHEnv .anon} {stFin : IxeV6PhaseAState} {evts : List IxePhaseAEvent}
    (hinv : IxePhaseAInv c0 lc0 uc0 ctx0 stFin evts)
    (hlv : res.env.levels = stFin.env.levels) (hex : res.env.exprs = stFin.env.exprs)
    (hcs : res.env.consts = stFin.env.consts) (hrr : res.env.recRules = stFin.env.recRules)
    (hpt : res.env.projTbls = stFin.env.projTbls) (hks : res.env.constKeys = stFin.env.constKeys)
    (hfl : res.env.failed = stFin.env.failed)
    (hctx : res.nativeCtx = stFin.nativeCtx) (hlim : res.nativeLimit = stFin.nativeLimit)
    (hceRes : EnvSoAInv res.env)
    (hsimRes : FastEnvSim res.env (envAtOfSteps stFin.env (declStepsOf evts)))
    (hTaskBack : ∀ j, j < res.env.tasks.size →
      ∃ origIdx, origIdx < stFin.env.tasks.size ∧
        res.env.tasks.taskCid.getD j 0 = stFin.env.tasks.taskCid.getD origIdx 0 ∧
        res.env.tasks.taskDeclLimit.getD j 0 = stFin.env.tasks.taskDeclLimit.getD origIdx 0 ∧
        res.env.tasks.taskCapsSnap.getD j 0 = stFin.env.tasks.taskCapsSnap.getD origIdx 0 ∧
        res.env.tasks.taskFlags.getD j 0 = stFin.env.tasks.taskFlags.getD origIdx 0 ∧
        res.env.tasks.proofByteOff.getD j 0 = stFin.env.tasks.proofByteOff.getD origIdx 0 ∧
        res.env.tasks.proofByteLen.getD j 0 = stFin.env.tasks.proofByteLen.getD origIdx 0)
    (hi fuel : Nat) :
    let env : ConIxPhaseAEnv :=
      { mode := modeIxeV6, failed := false, declined := false,
        conixEnv := res.env,
        nativeEnv := { nEnv with ctx := res.nativeCtx, limit := res.nativeLimit, indTrie := res.nativeTrie },
        rawBytes := bs, streamMagic := 0, streamNext := 0, streamTotal := 0,
        ixeRes := some res, exportRes := none, oleanRes := none }
    ∀ (rem i checked : Nat) (wc : ConIxWorkerCache),
      IxeWorkerCacheInv res.env stFin.nativeCtx (declStepsOf evts)
        (envAtOfSteps stFin.env (declStepsOf evts)) (if Nat.blt fuel 1000 then 100000 else fuel) wc →
      i ≤ hi → hi ≤ res.env.tasks.size → hi - i ≤ rem →
      let r := checkConIxBatchLoop env hi fuel rem i checked wc
      r.result < conixDeclineBit →
      IxeWorkerCacheInv res.env stFin.nativeCtx (declStepsOf evts)
        (envAtOfSteps stFin.env (declStepsOf evts)) (if Nat.blt fuel 1000 then 100000 else fuel) r.cache ∧
      ∀ j, i ≤ j → j < hi →
        ∀ origIdx (hoLt : origIdx < (declStepsOf evts).length),
          res.env.tasks.taskCid.getD j 0 = stFin.env.tasks.taskCid.getD origIdx 0 →
          res.env.tasks.taskDeclLimit.getD j 0 = stFin.env.tasks.taskDeclLimit.getD origIdx 0 →
          res.env.tasks.taskCapsSnap.getD j 0 = stFin.env.tasks.taskCapsSnap.getD origIdx 0 →
          res.env.tasks.taskFlags.getD j 0 = stFin.env.tasks.taskFlags.getD origIdx 0 →
          res.env.tasks.proofByteOff.getD j 0 = stFin.env.tasks.proofByteOff.getD origIdx 0 →
          res.env.tasks.proofByteLen.getD j 0 = stFin.env.tasks.proofByteLen.getD origIdx 0 →
          IxeTaskAccepted stFin.env stFin.nativeCtx (declStepsOf evts)
            (if Nat.blt fuel 1000 then 100000 else fuel) origIdx hoLt := by
  intro env rem
  induction rem with
  | zero =>
    intro i checked wc hwc hle _ hsub
    dsimp only
    intro _
    refine ⟨hwc, fun j h1 h2 => ?_⟩; omega
  | succ rem ih =>
    intro i checked wc hwc hle hhi hsub
    dsimp only
    intro hres
    unfold checkConIxBatchLoop at hres ⊢
    cases hdone : Nat.ble hi i with
    | true =>
      simp only [hdone, ↓reduceIte] at hres ⊢
      have heq : hi ≤ i := Nat.le_of_ble_eq_true hdone
      exact ⟨hwc, fun j h1 h2 => by omega⟩
    | false =>
      simp only [hdone, Bool.false_eq_true, ↓reduceIte] at hres ⊢
      have hilt : i < hi := Classical.byContradiction fun h => by
        have : Nat.ble hi i = true := Nat.ble_eq_true_of_le (by omega)
        rw [this] at hdone; exact Bool.noConfusion hdone
      have hiSz : i < res.env.tasks.size := Nat.lt_of_lt_of_le hilt hhi
      rcases hOne : checkOneConIxTask env wc i fuel with ⟨v, wc1⟩
      rw [hOne] at hres
      have hfst : (v, wc1).fst = v := rfl
      have hsnd : (v, wc1).snd = wc1 := rfl
      rw [hfst, hsnd] at hres ⊢
      cases hAccB : (v == fallbackAccept) with
      | false =>
        rw [hAccB] at hres
        simp only [Bool.false_eq_true, ↓reduceIte] at hres ⊢
        cases hDecB : (v == fallbackDecline) with
        | true =>
          rw [hDecB] at hres
          simp only [↓reduceIte] at hres; omega
        | false =>
          rw [hDecB] at hres
          simp only [Bool.false_eq_true, ↓reduceIte] at hres
          have : conixDeclineBit ≤ conixCheckErrBit := by decide
          omega
      | true =>
        rw [hAccB] at hres
        simp only [↓reduceIte] at hres ⊢
        have hvAcc : v = fallbackAccept := (beqU32_eq_true _ _).mp hAccB
        obtain ⟨origI, hoI, hc1, hc2, hc3, hc4, hc5, hc6⟩ := hTaskBack i hiSz
        have hoILen : origI < (declStepsOf evts).length := by
          rw [hinv.stepsLen, ← hinv.tasksLen]; exact hoI
        have hStepI := checkOneConIxTask_ixe_sound (bs := bs) (nEnv := nEnv) hinv hlv hex hcs hrr hpt hks hfl hctx hlim
          hceRes hsimRes hoILen hc1 hc2 hc3 hc4 hc5 hc6 hwc
        change (checkOneConIxTask env wc i fuel).1 = fallbackAccept →
          IxeWorkerCacheInv res.env stFin.nativeCtx (declStepsOf evts)
            (envAtOfSteps stFin.env (declStepsOf evts)) (if Nat.blt fuel 1000 then 100000 else fuel)
            (checkOneConIxTask env wc i fuel).2 ∧
          IxeTaskAccepted stFin.env stFin.nativeCtx (declStepsOf evts)
            (if Nat.blt fuel 1000 then 100000 else fuel) origI hoILen at hStepI
        rw [hOne] at hStepI
        have ⟨hwc1, _⟩ := hStepI hvAcc
        have ⟨hwcFin, hRest⟩ := ih (i + 1) (checked + 1) wc1 hwc1 (by omega) hhi (by omega) hres
        refine ⟨hwcFin, fun j h1 h2 origIdx hoLt k1 k2 k3 k4 k5 k6 => ?_⟩
        by_cases hji : j = i
        · subst hji
          have hStepJ := checkOneConIxTask_ixe_sound (bs := bs) (nEnv := nEnv) hinv hlv hex hcs hrr hpt hks hfl hctx hlim
            hceRes hsimRes hoLt k1 k2 k3 k4 k5 k6 hwc
          change (checkOneConIxTask env wc j fuel).1 = fallbackAccept →
            IxeWorkerCacheInv res.env stFin.nativeCtx (declStepsOf evts)
              (envAtOfSteps stFin.env (declStepsOf evts)) (if Nat.blt fuel 1000 then 100000 else fuel)
              (checkOneConIxTask env wc j fuel).2 ∧
            IxeTaskAccepted stFin.env stFin.nativeCtx (declStepsOf evts)
              (if Nat.blt fuel 1000 then 100000 else fuel) origIdx hoLt at hStepJ
          rw [hOne] at hStepJ
          exact (hStepJ hvAcc).2
        · exact hRest j (by omega) h2 origIdx hoLt k1 k2 k3 k4 k5 k6

/-! ### Forward Replay of `IxeEventChain` into ZFC+ω `EnvModelTU` -/

private theorem ixeEventChain_stepsLen {ctx0 ctxF : FinalHEnv .anon} {lim0 limF : Nat}
    {c0 cF : CheckCache .anon} {lc0 lcF : LiftCache .anon} {uc0 ucF : UnliftCache .anon}
    {evts : List IxePhaseAEvent}
    (hchain : IxeEventChain ctx0 lim0 c0 lc0 uc0 evts ctxF limF cF lcF ucF) :
    limF = lim0 + (declStepsOf evts).length := by
  induction hchain with
  | nil => rfl
  | snocDecl _ _ _ _ _ _ hlimEq _ _ _ ih =>
    rw [declStepsOf_append]; simp [declStepsOf]; omega
  | snocSorry _ _ _ _ _ ih =>
    rw [declStepsOf_append]; simp [declStepsOf]; exact ih

private theorem noIndCtorRec_of_agree {ctx : FinalHEnv .anon} {lim : Nat} {env : Env .anon}
    (hag : HEnvAgree ctx lim env)
    (hbd : ∀ k p, ctx.findSlot? k = some p → p.1.toNat ≤ lim)
    (hEnvNo : ∀ ci ∈ env.consts,
      (∃ cv v, ci = .thmInfo cv v) ∨ (∃ cv, ci = .axiomInfo cv) ∨ (∃ cv v h, ci = .defnInfo cv v h)) :
    NoIndCtorRec ctx := by
  intro k p hfp
  have hle := hbd k p hfp
  have hidx : ctx.indexedFind? lim k = some p.2 := by
    unfold FinalHEnv.indexedFind?; rw [hfp]; dsimp only
    rw [Nat.ble_eq_true_of_le hle]; rfl
  have hf := hag.1 k
  rw [hidx, Option.map_some] at hf
  have hmem : p.2.toConstInfo ∈ env.consts := List.mem_of_find?_eq_some hf.symm
  cases hci : p.2 with
  | thmInfo cv v => exact Or.inl ⟨cv, v, rfl⟩
  | axiomInfo cv => exact Or.inr (Or.inl ⟨cv, rfl⟩)
  | defnInfo cv v h => exact Or.inr (Or.inr ⟨cv, v, h, rfl⟩)
  | indInfo _ _ | ctorInfo _ _ _ _ _ | recInfo _ _ _ _ _ | projInfo _ =>
    rw [hci] at hmem
    rcases hEnvNo _ hmem with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> exact nomatch h

private theorem ixe_finalHEnvAgree_of_prefix {ctx ctxFinal : FinalHEnv .anon}
    {limit : Nat} {envCtx : Env .anon}
    (hag : HEnvAgree ctx limit envCtx)
    (hbd : ∀ k p, ctx.findSlot? k = some p → p.1.toNat ≤ limit)
    (hcaps : FinalHCapsMatch ctx envCtx)
    (hpref : FinalHEnvPrefix ctx limit ctxFinal)
    (hn1 : ctx.hasNat = false) (hs1 : ctx.hasStr = false) (hp1 : ctx.hasPUnit = false)
    (hn2 : ctxFinal.hasNat = false) (hs2 : ctxFinal.hasStr = false)
    (hp2 : ctxFinal.hasPUnit = false) (hno2 : ctxFinal.natOps = false) :
    FinalHEnvAgree envCtx ctxFinal ∧
    ∀ k, ctxFinal.indexedFind? limit k = ctx.indexedFind? limit k := by
  let tDummy : HDeclTask .anon :=
    .valTask false false false false false false limit false false false 0 []
      (HExpr.mkBVar 0) (HExpr.mkBVar 0) (HExpr.mkBVar 0) (HExpr.mkBVar 0)
  have h := finalHEnvAgree_of_prefix (envNatOpCount := 0) hag hbd hcaps hpref tDummy
    (by simp [tDummy, HDeclTask.hasNat, hn1])
    (by simp [tDummy, HDeclTask.hasStr, hs1])
    (by simp [tDummy, HDeclTask.hasPUnit, hp1])
  have hTaskEq : cfTaskCtx ctxFinal 0 tDummy = ctxFinal := by
    unfold cfTaskCtx; dsimp only [tDummy]
    cases ctxFinal with
    | mk tbl hn hs hp hno =>
      dsimp only at hn2 hs2 hp2 hno2
      subst hn2 hs2 hp2 hno2
      simp [HDeclTask.hasNat, HDeclTask.hasStr, HDeclTask.hasPUnit, Ix.Kernel.boolEqFO]
  rw [hTaskEq] at h
  exact h

private theorem replayIxeEvents (V : Type w) [SetTheory V]
    {c0 : CheckCache .anon} {lc0 : LiftCache .anon} {uc0 : UnliftCache .anon}
    {ctx0 : FinalHEnv .anon} {stFin : IxeV6PhaseAState} {evtsAll : List IxePhaseAEvent}
    (hinvFin : IxePhaseAInv c0 lc0 uc0 ctx0 stFin evtsAll)
    (hctxInv0 : FinalHEnvInv ctx0) (hnone0 : ∀ k, ctx0.findSlot? k = none)
    (hN0 : ctx0.hasNat = false) (hS0 : ctx0.hasStr = false)
    (hP0 : ctx0.hasPUnit = false) (hNO0 : ctx0.natOps = false)
    (hLen0 : ctx0.table.len.toNat = 0)
    (hc0 : c0.Ok Env.empty) (hlc0 : lc0.Sound) (huc0 : uc0.Sound)
    {nativeFuel : Nat}
    (hacc : ∀ t (ht : t < (declStepsOf evtsAll).length),
      IxeTaskAccepted stFin.env stFin.nativeCtx (declStepsOf evtsAll) nativeFuel t ht) :
    ∃ envCtx envMod : Env .anon,
      (∀ k, (stFin.nativeCtx.find? k).map HConstInfo.toConstInfo = envCtx.find? k) ∧
      HEnvAgree stFin.nativeCtx stFin.nativeLimit envCtx ∧
      FinalHCapsMatch stFin.nativeCtx envCtx ∧
      EnvThmEquiv envCtx envMod ∧
      EnvModelT V .verified envMod := by
  let stepsAll := declStepsOf evtsAll
  let envAt := envAtOfSteps stFin.env stepsAll
  have hgo : ∀ {evts : List IxePhaseAEvent} {ctx0' ctx : FinalHEnv .anon} {lim0 lim : Nat}
      {c0' c : CheckCache .anon} {lc0' lc : LiftCache .anon} {uc0' uc : UnliftCache .anon},
      IxeEventChain ctx0' lim0 c0' lc0' uc0' evts ctx lim c lc uc →
      FinalHEnvInv ctx0' → (∀ k, ctx0'.findSlot? k = none) →
      ctx0'.hasNat = false → ctx0'.hasStr = false → ctx0'.hasPUnit = false → ctx0'.natOps = false →
      ctx0'.table.len.toNat = 0 →
      c0'.Ok Env.empty → lc0'.Sound → uc0'.Sound →
      lim0 = 0 →
      lim ≤ stFin.nativeLimit →
      FinalHEnvPrefix ctx lim stFin.nativeCtx →
      (∀ t (ht : t < (declStepsOf evts).length),
        ∃ htAll : t < stepsAll.length, (declStepsOf evts)[t]'ht = stepsAll[t]'htAll) →
      ∃ envCtx envMod : Env .anon,
        FinalHEnvInv ctx ∧
        (∀ k p, ctx.findSlot? k = some p → p.1.toNat ≤ lim) ∧
        ctx.table.len.toNat ≤ lim ∧
        ctx.hasNat = false ∧ ctx.hasStr = false ∧ ctx.hasPUnit = false ∧ ctx.natOps = false ∧
        NoIndCtorRec ctx ∧
        (∀ ci ∈ envCtx.consts,
          (∃ cv v, ci = .thmInfo cv v) ∨ (∃ cv, ci = .axiomInfo cv) ∨ (∃ cv v h, ci = .defnInfo cv v h)) ∧
        HEnvAgree ctx lim envCtx ∧
        FinalHCapsMatch ctx envCtx ∧
        RecCtorsResolved envCtx ∧
        (∀ k, (envCtx.find? k).isSome = true → ¬ isConIxEmptyKey k) ∧
        (∀ sn i, envCtx.findProj? sn i = none) ∧
        envAt (UInt32.ofNat lim) = envCtx ∧
        EnvThmSub envCtx envMod ∧
        EnvModelTU V .verified envMod ∧
        c.Ok envCtx ∧ lc.Sound ∧ uc.Sound ∧
        (∀ b c', b < lim → IxeCacheProv stFin.nativeCtx stepsAll nativeFuel b c' → c'.Ok envCtx) := by
    intro evts ctx0' ctx lim0 lim c0' c lc0' lc uc0' uc hchain
    induction hchain with
    | nil =>
      intro hctxI0 hnn0 hN0' hS0' hP0' hNO0' hL0' hc0' hlc0' huc0' h0 _ _ _
      subst h0
      refine ⟨Env.empty, Env.empty, hctxI0,
        (fun k p hp => nomatch (hnn0 k ▸ hp)), Nat.le_of_eq hL0',
        hN0', hS0', hP0', hNO0', (fun k p hp => nomatch (hnn0 k ▸ hp)),
        fun _ h => by simp [Env.empty] at h,
        ⟨fun k => by unfold FinalHEnv.indexedFind?; rw [hnn0 k]; rfl,
         fun k _ h => by rw [FinalHEnv.find?_eq, hnn0 k] at h; exact nomatch h⟩,
        ⟨hN0', hS0', hP0'⟩,
        RecCtorsResolved.empty,
        (fun _ h => by change Option.isSome none = true at h; exact Bool.noConfusion h),
        fun _ _ => rfl,
        rfl, EnvThmSub.refl _, EnvModelTU.empty, hc0', hlc0', huc0',
        fun _ _ hb => absurd hb (Nat.not_lt_zero _)⟩
    | snocSorry hch hrun hc2 hlc2 huc2 ih =>
      rename_i evtsS _ _
      intro hctxI0 hnn0 hN0' hS0' hP0' hNO0' hL0' hc0' hlc0' huc0' h0 hlimLe hpref hstepsP
      have hstepsP1 : ∀ t (ht : t < (declStepsOf evtsS).length),
          ∃ htAll : t < stepsAll.length, (declStepsOf evtsS)[t]'ht = stepsAll[t]'htAll := by
        intro t ht
        have hlenEq : (declStepsOf (evtsS ++ [.sorrySkip _ _ _ _ _ _ _ _ _ _ hrun hc2 hlc2 huc2])).length =
            (declStepsOf evtsS).length := by rw [declStepsOf_append]; simp [declStepsOf]
        obtain ⟨htAll, heq⟩ := hstepsP t (by omega)
        refine ⟨htAll, ?_⟩
        rw [← heq]
        simp only [declStepsOf_append, declStepsOf, List.append_nil]
      obtain ⟨envCtx1, envMod1, hinv1, hbd1, hlen1, hN1, hS1, hP1, hNO1, hno1, hEnvNo1,
        hag1, hcaps1, hrc1, hne1, hnp1, henvAt1, hsub1, hm1, hc1, hlc1, huc1, hcp1⟩ :=
        ih hctxI0 hnn0 hN0' hS0' hP0' hNO0' hL0' hc0' hlc0' huc0' h0 hlimLe hpref hstepsP1
      obtain ⟨⟨u1, hT1⟩, hE1⟩ := hm1
      have hwf1 : EnvWF envCtx1 := hsub1.envWF u1.mp.base2.wf
      have hfa1 : FinalHEnvAgree envCtx1 _ :=
        FinalHEnvAgree.of_caps hag1 (HNoLateAux.of_bound hbd1) hcaps1
      obtain ⟨_, _, _, _, hc2', hlc2', huc2', _⟩ :=
        checkConstantValCached_rulesJ Ix.Kernel.rulesPack_rulesJ hfa1 hag1 hwf1 hrc1
          (fun h => by rw [hNO1] at h; exact Bool.noConfusion h) hc1 hlc1 huc1 hrun
      subst hc2 hlc2 huc2
      exact ⟨envCtx1, envMod1, hinv1, hbd1, hlen1, hN1, hS1, hP1, hNO1, hno1, hEnvNo1,
        hag1, hcaps1, hrc1, hne1, hnp1, henvAt1, hsub1, ⟨⟨u1, hT1⟩, hE1⟩, hc2', hlc2', huc2', hcp1⟩
    | snocDecl hch hctx hidx hc huc hctxF hlimEq hcF hlcF hucF ih =>
      intro hctxI0 hnn0 hN0' hS0' hP0' hNO0' hL0' hc0' hlc0' huc0' h0 hlimLe hpref2 hstepsP2
      subst h0 hctx hidx hc huc hctxF hlimEq hcF hlcF hucF
      rename_i evts d
      have hlim1Lt : d.idx < 1073741823 := by have := hinvFin.limitLt; omega
      have hsteps1Len : (declStepsOf evts).length = d.idx := by
        have := ixeEventChain_stepsLen hch; omega
      have hlim1LtAll : d.idx < stepsAll.length := by
        have := hinvFin.stepsLen; dsimp only [stepsAll]; omega
      have hdEqAll : d = stepsAll[d.idx]'hlim1LtAll := by
        have ht2 : d.idx < (declStepsOf (evts ++ [.decl d])).length := by
          rw [declStepsOf_append]; simp [declStepsOf]; omega
        obtain ⟨_, heq⟩ := hstepsP2 d.idx ht2
        rw [← heq]
        simp only [declStepsOf_append, declStepsOf]
        have h1 : (declStepsOf evts).length ≤ d.idx := by omega
        rw [List.getElem_append_right h1]
        have h2 : d.idx - (declStepsOf evts).length = 0 := by omega
        simp [h2]
      have hpref1 : FinalHEnvPrefix d.ctxBefore d.idx stFin.nativeCtx := by
        have hsAll := hinvFin.stepsSpec d.idx hlim1LtAll
        dsimp only at hsAll
        have hpAll := hsAll.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        change FinalHEnvPrefix (stepsAll[d.idx]'hlim1LtAll).ctxBefore d.idx stFin.nativeCtx at hpAll
        rwa [← hdEqAll] at hpAll
      have hstepsP1 : ∀ t (ht : t < (declStepsOf evts).length),
          ∃ htAll : t < stepsAll.length, (declStepsOf evts)[t]'ht = stepsAll[t]'htAll := by
        intro t ht
        have ht2 : t < (declStepsOf (evts ++ [.decl d])).length := by
          rw [declStepsOf_append]; simp [declStepsOf]; omega
        obtain ⟨htAll, heq⟩ := hstepsP2 t ht2
        refine ⟨htAll, ?_⟩
        rw [← heq]
        simp only [declStepsOf_append, declStepsOf, List.getElem_append_left ht]
      obtain ⟨envCtx1, envMod1, hinv1, hbd1, hlen1, hN1, hS1, hP1, hNO1, hno1, hEnvNo1,
        hag1, hcaps1, hrc1, hne1, hnp1, henvAt1, hsub1, hm1, hc1, hlc1, huc1, hcp1⟩ :=
        ih hctxI0 hnn0 hN0' hS0' hP0' hNO0' hL0' hc0' hlc0' huc0' rfl (by omega) hpref1 hstepsP1
      obtain ⟨⟨u1, hT1⟩, hE1⟩ := hm1
      have hwf1 : EnvWF envCtx1 := hsub1.envWF u1.mp.base2.wf
      have hnoLate1 : HNoLateAux d.ctxBefore d.idx := HNoLateAux.of_bound hbd1
      have hfa1 : FinalHEnvAgree envCtx1 d.ctxBefore := FinalHEnvAgree.of_caps hag1 hnoLate1 hcaps1
      have hnop1 : d.ctxBefore.natOps = true → NatOpGuardInv envCtx1 := fun h => by
        rw [hNO1] at h; exact Bool.noConfusion h
      -- Annotation soundness for `tyA` (and `valA` if `defn`)
      obtain ⟨htyAW, _, hAnnT, htyAL, htyARes, hcMid_ok, hucMid_ok⟩ :=
        d.annotTy.sound hfa1 hag1 hcaps1 hwf1 hrc1 hnop1 d.tyHWf d.tyNoFV d.tyLP hc1 huc1
      have htyAFV : d.tyA.toExpr.hasFvar = false := annot_hasFvar_false hAnnT d.tyNoFV
      have htyANoLet : NoLetE d.tyA.toExpr := rules_annot_noLetE d.tyNoFV hAnnT
      have htyAMap : exprMapKeys (ceMapKey stFin.env) d.tyA.toExpr = d.tyA.toExpr :=
        exprMapKeys_eq_self_of_noEmptyKeys stFin.env
          (exprNoEmptyKeys_of_constsResolve hne1 htyARes htyAFV)
      have hvalAfter :
          d.cAfter.Ok envCtx1 ∧ d.ucAfter.Sound ∧
          (d.kind = .defn →
            d.valA.Wf ∧ Annot 0 d.valH.toExpr d.valA.toExpr ∧
            d.valA.toExpr.allLevelParamsDefined (List.range d.numLvls) = true ∧
            d.valA.toExpr.constsResolve envCtx1 = true ∧
            d.valA.toExpr.hasFvar = false ∧ NoLetE d.valA.toExpr ∧
            exprMapKeys (ceMapKey stFin.env) d.valA.toExpr = d.valA.toExpr) := by
        cases hk : d.kind with
        | defn =>
          obtain ⟨hvW, _, hvF, hvL, hvAnn⟩ := d.valProps hk
          obtain ⟨hvAW, _, hAnnV, hvAL, hvARes, hcA_ok, hucA_ok⟩ :=
            hvAnn.sound hfa1 hag1 hcaps1 hwf1 hrc1 hnop1 hvW hvF hvL hcMid_ok hucMid_ok
          have hvAFV := annot_hasFvar_false hAnnV hvF
          have hvANoLet := rules_annot_noLetE hvF hAnnV
          have hvAMap : exprMapKeys (ceMapKey stFin.env) d.valA.toExpr = d.valA.toExpr :=
            exprMapKeys_eq_self_of_noEmptyKeys stFin.env
              (exprNoEmptyKeys_of_constsResolve hne1 hvARes hvAFV)
          exact ⟨hcA_ok, hucA_ok, fun _ => ⟨hvAW, hAnnV, hvAL, hvARes, hvAFV, hvANoLet, hvAMap⟩⟩
        | thm | opaq =>
          have hnd : d.kind ≠ .defn := by rw [hk]; intro h; exact nomatch h
          obtain ⟨hce, huce⟩ := d.nonDefnEq hnd
          exact ⟨hce ▸ hcMid_ok, huce ▸ hucMid_ok, fun h => nomatch h⟩
      obtain ⟨hcAfter_ok, hucAfter_ok, hvalDefOk⟩ := hvalAfter
      -- Crucial bridge: `ciAt stFin.env d = d.ci`!
      have hciAtEq : ciAt stFin.env d = d.ci := by
        unfold ciAt
        cases hokF : d.okFast with
        | true =>
          simp only [↓reduceIte]
          unfold IxeDeclRec.ci
          cases hk : d.kind with
          | thm => rw [htyAMap]
          | opaq => rw [htyAMap]
          | defn =>
            obtain ⟨_, _, _, _, _, _, hvAMap⟩ := hvalDefOk hk
            rw [htyAMap, hvAMap]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hokS : ConstOkStore d.ci := by
            unfold ConstOkStore IxeDeclRec.ci
            cases hk : d.kind with
            | thm | opaq => exact ⟨htyANoLet, htyAFV, fun _ _ _ h => nomatch h⟩
            | defn =>
              obtain ⟨_, _, _, _, hvAFV, hvANoLet, _⟩ := hvalDefOk hk
              exact ⟨htyANoLet, htyAFV, fun _ _ _ h => by cases h; exact ⟨hvANoLet, hvAFV⟩⟩
          exact ite_eq_left hokS
      -- Prefix agreement between `d.ctxBefore` and `stFin.nativeCtx` at `lim1`
      obtain ⟨hfaT, hidxT⟩ := ixe_finalHEnvAgree_of_prefix hag1 hbd1 hcaps1 hpref1
        hN1 hS1 hP1 hinvFin.ctxNoNat hinvFin.ctxNoStr hinvFin.ctxNoPUnit hinvFin.ctxNoNatOps
      have hnopT : stFin.nativeCtx.natOps = true → NatOpGuardInv envCtx1 := fun h => by
        rw [hinvFin.ctxNoNatOps] at h; exact Bool.noConfusion h
      -- Upgrade `IxeCacheProv` up to `b ≤ lim1`
      have hcp_le : ∀ b c', b ≤ d.idx →
          IxeCacheProv stFin.nativeCtx stepsAll nativeFuel b c' → c'.Ok envCtx1 := by
        intro b c' hb hcp
        induction hcp with
        | emptySmall _ => exact CheckCache.Ok.empty _
        | emptyFull _ => exact CheckCache.Ok.empty _
        | emptyCap _ ch => unfold nativeWorkerCacheEmpty; split <;> exact CheckCache.Ok.empty _
        | @stepDefn _ t cPrev cNext ht hdef hle0 hprev hrunJ ihc =>
          by_cases htlt : t < d.idx
          · exact hcp1 t cNext htlt (.stepDefn ht hdef (Nat.le_refl _) hprev hrunJ)
          · have hteq : t = d.idx := by omega
            subst hteq
            have hcPrev_ok := ihc (Nat.le_refl _)
            rw [← hdEqAll] at hdef hrunJ
            obtain ⟨hvAW, _, _, hvARes, _, _, _⟩ := hvalDefOk hdef
            exact (checkHDeclPairCachedExpected_sound_prefix hfaT hag1 hcaps1 hidxT hwf1 hrc1 hnopT
              htyAW hvAW htyAW hvAW (fun _ h => absurd h (by decide)) (fun _ h => absurd h (by decide))
              hcPrev_ok hrunJ).1
        | @stepNonDefn _ t cPrev cNext valH ht hnd hle0 hvalW hprev hrunJ ihc =>
          by_cases htlt : t < d.idx
          · exact hcp1 t cNext htlt (.stepNonDefn ht hnd (Nat.le_refl _) hvalW hprev hrunJ)
          · have hteq : t = d.idx := by omega
            subst hteq
            have hcPrev_ok := ihc (Nat.le_refl _)
            rw [← hdEqAll] at hnd hrunJ
            exact (checkHDeclPairCachedExpected_sound_prefix hfaT hag1 hcaps1 hidxT hwf1 hrc1 hnopT
              htyAW hvalW htyAW hvalW (fun _ h => absurd h (by decide)) (fun _ h => absurd h (by decide))
              hcPrev_ok hrunJ).1
      -- Extract `stype, u, ValRaw, ValA, vtype` from `IxeTaskAccepted` (fast path OR fallback path)!
      have haccD := hacc d.idx hlim1LtAll
      dsimp only [IxeTaskAccepted] at haccD
      rw [← hdEqAll] at haccD
      have hDeclWitness :
          ∃ (stype : Expr .anon) (u : Level) (ValRaw ValA vtype : Expr .anon),
            Infer envCtx1 .full 0 d.tyA.toExpr stype ∧
            Red envCtx1 0 stype (.sort u) ∧
            (d.isThm = true → ∀ φ, Level.eval φ u = 0) ∧
            (d.kind = .defn → ValRaw = d.valH.toExpr ∧ ValA = d.valA.toExpr) ∧
            ValRaw.looseBVarsBounded 0 = true ∧
            ValRaw.hasFvar = false ∧
            Annot 0 ValRaw ValA ∧
            ValA.allLevelParamsDefined (List.range d.numLvls) = true ∧
            ValA.constsResolve envCtx1 = true ∧
            Infer envCtx1 .full 0 ValA vtype ∧
            DefEq envCtx1 0 vtype d.tyA.toExpr := by
        rcases haccD with hFast | hFb
        · obtain ⟨_, Val, hValDef, hValB, hValF, hValLP, hValAnn, ⟨stype, u, hInfT, hRedT, hThmZ⟩,
            ⟨vtype, hInfV, hDefV⟩⟩ := hFast
          change envAt (UInt32.ofNat d.idx) = envCtx1 at henvAt1
          dsimp only [envAt, stepsAll] at henvAt1
          rw [henvAt1] at hInfT hRedT hInfV hDefV
          rw [htyAMap] at hInfT hDefV
          have hValZetaLP : (zeta Val).allLevelParamsDefined (List.range d.numLvls) = true :=
            allLevelParamsDefined_zeta (List.range d.numLvls) hValLP
          have hValZetaRes : (zeta Val).constsResolve envCtx1 = true :=
            rules_infer_full_constsResolve (fun sn i _ h => by rw [hnp1 sn i] at h; exact nomatch h)
              hInfV (annot_hasFvar_false hValAnn hValF)
          cases hk : d.kind with
          | defn =>
            obtain ⟨_, hValB0, hValF0, _, _⟩ := d.valProps hk
            obtain ⟨_, hAnnV0, hvAL0, hvARes0, _, hvANoLet, hvAMap⟩ := hvalDefOk hk
            have hValEq : Val = d.valA.toExpr := (hValDef hk).trans hvAMap
            have hZetaEq : zeta Val = d.valA.toExpr := by rw [hValEq]; exact zeta_of_noLetE hvANoLet
            rw [hZetaEq] at hInfV
            exact ⟨stype, u, d.valH.toExpr, d.valA.toExpr, vtype, hInfT, hRedT, hThmZ,
              fun _ => ⟨rfl, rfl⟩, hValB0, hValF0, hAnnV0, hvAL0, hvARes0, hInfV, hDefV⟩
          | thm | opaq =>
            exact ⟨stype, u, Val, zeta Val, vtype, hInfT, hRedT, hThmZ,
              (fun h => nomatch h),
              hValB, hValF, hValAnn, hValZetaLP, hValZetaRes, hInfV, hDefV⟩
        · obtain ⟨cIn, cOut, hprovIn, hrunT⟩ := hFb
          have hcIn_ok : cIn.Ok envCtx1 := hcp_le d.idx cIn (Nat.le_refl _) hprovIn
          cases hk : d.kind with
          | defn =>
            simp only [hk, ↓reduceIte] at hrunT
            obtain ⟨_, hValB0, hValF0, _, _⟩ := d.valProps hk
            obtain ⟨hvAW, hAnnV0, hvAL0, hvARes0, _, _, _⟩ := hvalDefOk hk
            obtain ⟨_, tyA', stype, u, _, htyEq, _, _, hInfT, hSortT, _,
              valA', vtype, _, hvalEq, _, _, hInfV, hDefV⟩ :=
              checkHDeclPairCachedExpected_sound_prefix hfaT hag1 hcaps1 hidxT hwf1 hrc1 hnopT
                htyAW hvAW htyAW hvAW (fun _ h => absurd h (by decide)) (fun _ h => absurd h (by decide))
                hcIn_ok hrunT
            have h1 : tyA' = d.tyA := htyEq rfl
            have h2 : valA' = d.valA := hvalEq rfl
            subst h1 h2
            have hThmF : d.isThm = false := by unfold IxeDeclRec.isThm; rw [hk]; rfl
            exact ⟨stype, u, d.valH.toExpr, d.valA.toExpr, vtype, hInfT, hSortT,
              fun h => by rw [hThmF] at h; exact Bool.noConfusion h,
              fun _ => ⟨rfl, rfl⟩, hValB0, hValF0, hAnnV0, hvAL0, hvARes0, hInfV, hDefV⟩
          | thm | opaq =>
            have hnd : d.kind ≠ .defn := by rw [hk]; intro h; exact nomatch h
            rw [ite_eq_right hnd] at hrunT
            obtain ⟨valH, hvalW, hrunT⟩ := hrunT
            obtain ⟨_, tyA', stype, u, _, htyEq, _, _, hInfT, hSortT, hThmZ,
              valA', vtype, _, _, hvalPre, hvalARes, hInfV, hDefV⟩ :=
              checkHDeclPairCachedExpected_sound_prefix hfaT hag1 hcaps1 hidxT hwf1 hrc1 hnopT
                htyAW hvalW htyAW hvalW (fun _ h => absurd h (by decide)) (fun hf _ => Bool.noConfusion hf)
                hcIn_ok hrunT
            have h1 : tyA' = d.tyA := htyEq rfl
            subst h1
            obtain ⟨hlbV, hfvV, _, _, hlpVA, hAnnV, _⟩ := hvalPre rfl
            exact ⟨stype, u, valH.toExpr, valA'.toExpr, vtype, hInfT, hSortT, hThmZ,
              (fun h => nomatch h),
              hlbV, hfvV, hAnnV, hlpVA, hvalARes, hInfV, hDefV⟩
      obtain ⟨stype, u, ValRaw, ValA, vtype, hInfT, hRedT, hThmZ, hDefEq,
        hValB, hValF, hValAnn, hValLP, hValRes, hInfV, hDefV⟩ := hDeclWitness
      -- Construct `ConstantValRunJ`, `ValueFrontRunJ`, `DeclRunJ`, and step `EnvModelTU`!
      have hnoneE : (envCtx1.find? d.key).isNone = true := by
        have := hag1.1 d.key
        rw [Option.isNone_iff_eq_none.mp d.freshBefore] at this
        rw [← this]; rfl
      have hnoneM : (envMod1.find? d.key).isNone = true := by
        rw [← hsub1.equiv.find?_isNone d.key]; exact hnoneE
      have hNodupRange : LevelParam.nodup (List.range d.numLvls) = true := by
        have hgoR : ∀ (a n : Nat), LevelParam.nodup (List.range' a n) = true := by
          intro a n
          induction n generalizing a with
          | zero => rfl
          | succ n ih =>
            simp only [List.range', LevelParam.nodup, Bool.and_eq_true]
            refine ⟨?_, ih (a + 1)⟩
            cases hb : (List.range' (a + 1) n).contains a with
            | false => rfl
            | true =>
              have hmem : a ∈ List.range' (a + 1) n := List.contains_iff_mem.mp hb
              obtain ⟨i, _, hi⟩ := List.mem_range'.mp hmem
              omega
        rw [List.range_eq_range']; exact hgoR 0 d.numLvls
      let cv : ConstantVal .anon := ⟨d.key, List.range d.numLvls, d.tyH.toExpr⟩
      have hcvJ : ConstantValRunJ rulesJ envMod1 cv d.tyA.toExpr :=
        ⟨hnoneM, d.keyNotRes, d.keyNotProj, hNodupRange,
         d.tyBnd, d.tyNoFV, hAnnT, htyAL,
         hsub1.equiv.constsResolve_eq _ |>.symm ▸ htyARes,
         stype, u, Ix.Kernel.infer_of_thmSub hsub1 hInfT, Ix.Kernel.red_of_thmSub hsub1 hRedT⟩
      have hvfJ : ValueFrontRunJ rulesJ envMod1 cv ValRaw d.tyA.toExpr ValA :=
        ⟨hValB, hValF, hValAnn, hValLP,
         hsub1.equiv.constsResolve_eq _ |>.symm ▸ hValRes,
         vtype, Ix.Kernel.infer_of_thmSub hsub1 hInfV, Ix.Kernel.defEq_of_thmSub hsub1 hDefV⟩
      let ciMod : ConstantInfo .anon :=
        match d.kind with
        | .thm  => .thmInfo ⟨d.key, List.range d.numLvls, d.tyA.toExpr⟩ ValA
        | .opaq => .axiomInfo ⟨d.key, List.range d.numLvls, d.tyA.toExpr⟩
        | .defn => .defnInfo ⟨d.key, List.range d.numLvls, d.tyA.toExpr⟩ d.valA.toExpr (.regular 1)
      have hciName : d.ci.name = d.key := by unfold IxeDeclRec.ci; cases d.kind <;> rfl
      have hciWf : d.hci.Wf := by
        unfold IxeDeclRec.hci; cases hk : d.kind with
        | thm => exact ⟨htyAW, .bvar 0⟩
        | opaq => exact htyAW
        | defn => exact ⟨htyAW, (hvalDefOk hk).1⟩
      have hciTo : d.hci.toConstInfo = d.ci := by
        unfold IxeDeclRec.hci IxeDeclRec.ci; cases d.kind <;> rfl
      have hextCtx : EnvExt envCtx1 ⟨d.ci :: envCtx1.consts⟩ :=
        EnvExt.cons (by rw [hciName]; exact Option.isNone_iff_eq_none.mp hnoneE)
          (fun {T _ _} _ => by rw [hciName]; exact Ix.Kernel.Semantics.ne_projTableName_of_shape d.keyNotProj T)
      obtain ⟨hinv', _, hbd', hlen', hag', hcaps'⟩ :=
        FinalHCapsMatch.refresh_of_insertSlot hinv1 hag1 hbd1 (by omega) (by omega)
          (ci := d.ci) (hci := d.hci) (by rw [hciName]; exact hnoneE) hciWf hciTo hcaps1
      have hEnvNo' : ∀ ci ∈ ({ consts := d.ci :: envCtx1.consts } : Env .anon).consts,
          (∃ cv v, ci = .thmInfo cv v) ∨ (∃ cv, ci = .axiomInfo cv) ∨ (∃ cv v h, ci = .defnInfo cv v h) := by
        intro ci hmem
        rcases List.mem_cons.mp hmem with rfl | hmem1
        · unfold IxeDeclRec.ci; cases d.kind
          · exact Or.inl ⟨_, _, rfl⟩
          · exact Or.inr (Or.inl ⟨_, rfl⟩)
          · exact Or.inr (Or.inr ⟨_, _, _, rfl⟩)
        · exact hEnvNo1 ci hmem1
      have hno' : NoIndCtorRec ((d.ctxBefore.insertSlot (UInt32.ofNat (d.idx + 1)) d.hci).refreshCaps (d.idx + 1)) :=
        noIndCtorRec_of_agree hag' hbd' hEnvNo'
      have hInsN : (d.ctxBefore.insertSlot (UInt32.ofNat (d.idx + 1)) d.hci).hasNat = false := by
        unfold FinalHEnv.insertSlot; cases hc : d.ctxBefore; rw [hc] at hN1; cases d.hci.name <;> exact hN1
      have hInsS : (d.ctxBefore.insertSlot (UInt32.ofNat (d.idx + 1)) d.hci).hasStr = false := by
        unfold FinalHEnv.insertSlot; cases hc : d.ctxBefore; rw [hc] at hS1; cases d.hci.name <;> exact hS1
      have hInsP : (d.ctxBefore.insertSlot (UInt32.ofNat (d.idx + 1)) d.hci).hasPUnit = false := by
        unfold FinalHEnv.insertSlot; cases hc : d.ctxBefore; rw [hc] at hP1; cases d.hci.name <;> exact hP1
      have hInsNO : (d.ctxBefore.insertSlot (UInt32.ofNat (d.idx + 1)) d.hci).natOps = false := by
        unfold FinalHEnv.insertSlot; cases hc : d.ctxBefore; rw [hc] at hNO1; cases d.hci.name <;> exact hNO1
      have hCapsEq : ((d.ctxBefore.insertSlot (UInt32.ofNat (d.idx + 1)) d.hci).refreshCaps (d.idx + 1)) =
          d.ctxBefore.insertSlot (UInt32.ofNat (d.idx + 1)) d.hci := by
        have hnoIns : NoIndCtorRec (d.ctxBefore.insertSlot (UInt32.ofNat (d.idx + 1)) d.hci) := by
          intro k p hfp
          have hfp' : ((d.ctxBefore.insertSlot (UInt32.ofNat (d.idx + 1)) d.hci).refreshCaps (d.idx + 1)).findSlot? k = some p := by
            rw [FinalHEnv.refreshCaps_findSlot?]; exact hfp
          exact hno' k p hfp'
        exact refreshCaps_eq_of_noIndCtorRec hnoIns hInsN hInsS hInsP (d.idx + 1)
      have hN' : ((d.ctxBefore.insertSlot (UInt32.ofNat (d.idx + 1)) d.hci).refreshCaps (d.idx + 1)).hasNat = false := by
        rw [hCapsEq]; exact hInsN
      have hS' : ((d.ctxBefore.insertSlot (UInt32.ofNat (d.idx + 1)) d.hci).refreshCaps (d.idx + 1)).hasStr = false := by
        rw [hCapsEq]; exact hInsS
      have hP' : ((d.ctxBefore.insertSlot (UInt32.ofNat (d.idx + 1)) d.hci).refreshCaps (d.idx + 1)).hasPUnit = false := by
        rw [hCapsEq]; exact hInsP
      have hNO' : ((d.ctxBefore.insertSlot (UInt32.ofNat (d.idx + 1)) d.hci).refreshCaps (d.idx + 1)).natOps = false := by
        rw [hCapsEq]; exact hInsNO
      have hsub' : EnvThmSub ⟨d.ci :: envCtx1.consts⟩ ⟨ciMod :: envMod1.consts⟩ := by
        unfold IxeDeclRec.ci; dsimp only [ciMod]
        cases d.kind with
        | thm  => exact hsub1.cons_thm_bvar _ _
        | opaq => exact hsub1.cons_same _
        | defn => exact hsub1.cons_same _
      have hm' : EnvModelTU V .verified ⟨ciMod :: envMod1.consts⟩ := by
        cases hk : d.kind with
        | thm =>
          have hThmT : d.isThm = true := by unfold IxeDeclRec.isThm; rw [hk]; rfl
          have hciE : ciMod = .thmInfo ⟨cv.name, cv.levelParams, d.tyA.toExpr⟩ ValA := by
            dsimp only [ciMod, cv]; rw [hk]
          have hrunM : DeclRunJ rulesJ (DeclUniformRunJ rulesJ Red envMod1)
              envMod1 (.thmDecl cv ValRaw) ⟨ciMod :: envMod1.consts⟩ :=
            ⟨d.tyA.toExpr, ValA, hcvJ,
             ⟨stype, u, Ix.Kernel.infer_of_thmSub hsub1 hInfT, Ix.Kernel.red_of_thmSub hsub1 hRedT, hThmZ hThmT⟩,
             hvfJ, by rw [hciE]; simp [rulesJ_thmValue]⟩
          exact declStep_preservesTU rulesJ_thmValue u1 hT1 (judgeSound_rulesJ_of u1.mp)
            (axiomBits_rulesJ envMod1) hE1 (fun hI => Ix.Kernel.uniformStepSound V .verified u1 hT1 hE1 hI) hrunM
        | opaq =>
          have hciE : ciMod = .axiomInfo ⟨cv.name, cv.levelParams, d.tyA.toExpr⟩ := by
            dsimp only [ciMod, cv]; rw [hk]
          have hrunM : DeclRunJ rulesJ (DeclUniformRunJ rulesJ Red envMod1)
              envMod1 (.opaqueDecl cv ValRaw) ⟨ciMod :: envMod1.consts⟩ :=
            ⟨d.tyA.toExpr, ValA, hcvJ, hvfJ, by rw [hciE]⟩
          exact declStep_preservesTU rulesJ_thmValue u1 hT1 (judgeSound_rulesJ_of u1.mp)
            (axiomBits_rulesJ envMod1) hE1 (fun hI => Ix.Kernel.uniformStepSound V .verified u1 hT1 hE1 hI) hrunM
        | defn =>
          obtain ⟨hVR, hVA⟩ := hDefEq hk
          have hciE : ciMod = .defnInfo ⟨cv.name, cv.levelParams, d.tyA.toExpr⟩ d.valA.toExpr (.regular 1) := by
            dsimp only [ciMod, cv]; rw [hk]
          have hrunM : DeclRunJ rulesJ (DeclUniformRunJ rulesJ Red envMod1)
              envMod1 (.defnDecl cv d.valH.toExpr (.regular 1)) ⟨ciMod :: envMod1.consts⟩ :=
            ⟨d.tyA.toExpr, d.valA.toExpr, hcvJ, hVR ▸ hVA ▸ hvfJ, by rw [hciE],
             (fun h => by rw [d.keyNotNatOp] at h; exact nomatch h),
             (fun h => by rw [d.keyNotDivMod] at h; exact nomatch h)⟩
          exact declStep_preservesTU rulesJ_thmValue u1 hT1 (judgeSound_rulesJ_of u1.mp)
            (axiomBits_rulesJ envMod1) hE1 (fun hI => Ix.Kernel.uniformStepSound V .verified u1 hT1 hE1 hI) hrunM
      have hrc' : RecCtorsResolved ⟨d.ci :: envCtx1.consts⟩ :=
        hrc1.cons_nonRec (by unfold IxeDeclRec.ci; cases d.kind <;> simp)
      have hne' : ∀ k, (({ consts := d.ci :: envCtx1.consts } : Env .anon).find? k).isSome = true →
          ¬ isConIxEmptyKey k := by
        intro k hk
        unfold Env.find? List.find? at hk
        cases hbeq : (d.ci.name == k) with
        | true =>
          have hkeq : d.key = k := hciName ▸ (eq_of_beq hbeq)
          rw [← hkeq]; exact d.keyNonEmpty
        | false =>
          simp only [hbeq] at hk; exact hne1 k hk
      have hnp' : ∀ sn i, ({ consts := d.ci :: envCtx1.consts } : Env .anon).findProj? sn i = none := by
        intro sn i
        unfold Env.findProj? Env.find? List.find?
        have hneP : (d.ci.name == Ix.Kernel.projTableName sn) = false :=
          beq_false_of_ne (by rw [hciName]; exact Ix.Kernel.Semantics.ne_projTableName_of_shape d.keyNotProj sn)
        simp only [hneP]
        exact hnp1 sn i
      have henvAt' : envAt (UInt32.ofNat (d.idx + 1)) = ⟨d.ci :: envCtx1.consts⟩ := by
        have h1 : (UInt32.ofNat (d.idx + 1)).toNat = d.idx + 1 := u32_ofNat_toNat_is (by omega)
        have h0 : (UInt32.ofNat d.idx).toNat = d.idx := u32_ofNat_toNat_is (by omega)
        unfold envAt envAtOfSteps at henvAt1 ⊢
        rw [h1, List.take_succ_eq_append_getElem hlim1LtAll, List.map_append, List.map_singleton,
            List.reverse_append, List.reverse_singleton, List.singleton_append, ← hdEqAll, hciAtEq]
        rw [h0] at henvAt1
        rw [← henvAt1]
      exact ⟨⟨d.ci :: envCtx1.consts⟩, ⟨ciMod :: envMod1.consts⟩,
        hinv', hbd', Nat.le_trans hlen' (Nat.succ_le_succ hlen1),
        hN', hS', hP', hNO', hno', hEnvNo', hag', hcaps', hrc', hne', hnp', henvAt',
        hsub', hm', hcAfter_ok.weaken hextCtx, hlc1, hucAfter_ok,
        fun b c' hb hcp => (hcp_le b c' (Nat.le_of_lt_succ hb) hcp).weaken hextCtx⟩
  obtain ⟨envCtx, envMod, _, hbd, _, _, _, _, _, _, _, hag, hcaps, _, _, _, _, hsub, hm, _, _, _, _⟩ :=
    hgo hinvFin.chain hctxInv0 hnone0 hN0 hS0 hP0 hNO0 hLen0 hc0 hlc0 huc0 rfl (Nat.le_refl _)
      (FinalHEnvPrefix.refl hinvFin.ctxBound) (fun t ht => ⟨ht, rfl⟩)
  have hfind_eq : ∀ k, (stFin.nativeCtx.find? k).map HConstInfo.toConstInfo = envCtx.find? k := by
    intro k
    rw [FinalHEnv.find?_eq, ← hag.1 k]
    unfold FinalHEnv.indexedFind?
    cases hs : stFin.nativeCtx.findSlot? k with
    | none => rfl
    | some p =>
      dsimp only
      rw [ite_eq_left (Nat.ble_eq_true_of_le (hbd k p hs))]
      rfl
  exact ⟨envCtx, envMod, hfind_eq, hag, hcaps, hsub.equiv, hm.toT⟩

/-! ## Section 5: Headline End-to-End ZFC+ω Capstones for Live `.ixe` v6 `ConIxABI` -/

private theorem finalizeStreamedIxe_ok_of_not_failed {nEnv : PhaseAEnv} {bs : Array UInt8}
    (hNotFail : (finalizeStreamedIxe nEnv bs).failed = false) :
    (loadIxeV6Bytes bs true false).ok = true := by
  unfold finalizeStreamedIxe at hNotFail
  dsimp only at hNotFail
  cases hok : (loadIxeV6Bytes bs true false).ok with
  | true => rfl
  | false =>
    rw [hok] at hNotFail
    simp only [Bool.not_false, ↓reduceIte, mkFailedConIxEnv] at hNotFail
    exact Bool.noConfusion hNotFail

private theorem finalizeStreamedIxe_eq_of_ok (nEnv : PhaseAEnv) (bs : Array UInt8)
    (res : IxeV6LoadResult) (hLoad : loadIxeV6Bytes bs true false = res) (hok : res.ok = true) :
    finalizeStreamedIxe nEnv bs =
      { mode := modeIxeV6, failed := false, declined := false, conixEnv := res.env,
        nativeEnv := { nEnv with ctx := res.nativeCtx, limit := res.nativeLimit, indTrie := res.nativeTrie },
        rawBytes := bs, streamMagic := 0, streamNext := 0, streamTotal := 0,
        ixeRes := some res, exportRes := none, oleanRes := none } := by
  unfold finalizeStreamedIxe
  dsimp only
  rw [hLoad]
  simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

private theorem conix_check_batch_cached_ixe_eq
    (env : ConIxPhaseAEnv) (wc0 : ConIxWorkerCache) (fuel : Nat)
    (hNotFail : env.failed = false) (hMode : env.mode = modeIxeV6)
    (hPos : 0 < env.conixEnv.tasks.size) :
    conix_check_batch_cached env wc0 0 env.conixEnv.tasks.size fuel =
      checkConIxBatchLoop env env.conixEnv.tasks.size fuel env.conixEnv.tasks.size 0 0 wc0 := by
  unfold conix_check_batch_cached
  have hm1 : (modeIxeV6 == modeStreaming) = false := by decide
  have hm2 : (modeIxeV6 == modeCfk1) = false := by decide
  have hposB : Nat.ble env.conixEnv.tasks.size 0 = false := by
    cases h0 : Nat.ble env.conixEnv.tasks.size 0 with
    | false => rfl
    | true => have := Nat.le_of_ble_eq_true h0; omega
  rw [hNotFail, hMode, hm1, hm2]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.ble_eq_true_of_le (Nat.le_refl _), hposB, Nat.sub_zero]

private theorem conix_check_batch_cached_ixe_zero
    (env : ConIxPhaseAEnv) (wc0 : ConIxWorkerCache) (fuel : Nat)
    (hNotFail : env.failed = false) (hMode : env.mode = modeIxeV6)
    (hZero : env.conixEnv.tasks.size = 0) :
    conix_check_batch_cached env wc0 0 0 fuel = ⟨0, wc0⟩ := by
  unfold conix_check_batch_cached
  have hm1 : (modeIxeV6 == modeStreaming) = false := by decide
  have hm2 : (modeIxeV6 == modeCfk1) = false := by decide
  rw [hNotFail, hMode, hm1, hm2, hZero]
  rfl

private theorem finalizeStreamedIxe_checkBatch_cached_has_model_aux (V : Type w) [SetTheory V]
    {nEnv : PhaseAEnv} {bs : Array UInt8} {small fuel : Nat} {wc0 wc' : ConIxWorkerCache}
    (res : IxeV6LoadResult) (hLoad : loadIxeV6Bytes bs true false = res) (hok : res.ok = true)
    (hwc0Eq : wc0 = conix_worker_cache_empty small)
    (hchk : res.env.tasks.size < conixDeclineBit)
    (hpass : conix_check_batch_cached
        { mode := modeIxeV6, failed := false, declined := false, conixEnv := res.env,
          nativeEnv := { nEnv with ctx := res.nativeCtx, limit := res.nativeLimit, indTrie := res.nativeTrie },
          rawBytes := bs, streamMagic := 0, streamNext := 0, streamTotal := 0,
          ixeRes := some res, exportRes := none, oleanRes := none }
        wc0 0 res.env.tasks.size fuel =
      ⟨res.env.tasks.size, wc'⟩) :
    ∃ envCtx envMod : Env .anon,
      (∀ k, (res.nativeCtx.find? k).map HConstInfo.toConstInfo = envCtx.find? k) ∧
      HEnvAgree res.nativeCtx res.nativeLimit envCtx ∧
      FinalHCapsMatch res.nativeCtx envCtx ∧
      EnvThmEquiv envCtx envMod ∧
      EnvModelT V .verified envMod := by
  obtain ⟨cInit, lcInit, ucInit, ctxInit, stFin, evts,
    hinvFin, hctxInv0, hnone0, hN0, hS0, hP0, hNO0, hLen0, hc0, hlc0, huc0,
    hlv, hex, hcs, hrr, hpt, hks, hfl, htsz, hctx, hlim, hSurj, hBack⟩ :=
    loadIxeV6Bytes_inv hLoad hok
  have hceRes : EnvSoAInv res.env :=
    envSoAInv_of_same_fields hinvFin.envInv hinvFin.keysClean hinvFin.emptyMeta0 hlv hex hcs hrr hpt hks hfl
  have hsimRes : FastEnvSim res.env (envAtOfSteps stFin.env (declStepsOf evts)) :=
    fastEnvSim_of_same_fields (ixePhaseA_fastEnvSim hinvFin) hinvFin.envInv hceRes hlv hex hcs hrr hpt hks hfl
  have hwc0 : IxeWorkerCacheInv res.env stFin.nativeCtx (declStepsOf evts)
      (envAtOfSteps stFin.env (declStepsOf evts)) (if Nat.blt fuel 1000 then 100000 else fuel) wc0 := by
    rw [hwc0Eq]
    unfold conix_worker_cache_empty
    refine ⟨(fun _ h => nomatch h), ?_⟩
    have hlim0 : (nativeWorkerCacheEmpty small).limit = 0 := by
      unfold nativeWorkerCacheEmpty; split <;> rfl
    change IxeCacheProv stFin.nativeCtx (declStepsOf evts) _ (nativeWorkerCacheEmpty small).limit
      (nativeWorkerCacheEmpty small).cache
    rw [hlim0]
    exact .emptyCap 0 small
  have haccAll : ∀ t (ht : t < (declStepsOf evts).length),
      IxeTaskAccepted stFin.env stFin.nativeCtx (declStepsOf evts)
        (if Nat.blt fuel 1000 then 100000 else fuel) t ht := by
    intro t ht
    have htTasks : t < stFin.env.tasks.size := by rw [hinvFin.tasksLen, ← hinvFin.stepsLen]; exact ht
    obtain ⟨j, hjLt, _, kc1, kc2, kc3, kc4, kc5, kc6⟩ := hSurj t htTasks
    have hPos : 0 < res.env.tasks.size := by omega
    rw [conix_check_batch_cached_ixe_eq _ wc0 fuel rfl rfl hPos] at hpass
    have hresLt : (checkConIxBatchLoop
        { mode := modeIxeV6, failed := false, declined := false, conixEnv := res.env,
          nativeEnv := { nEnv with ctx := res.nativeCtx, limit := res.nativeLimit, indTrie := res.nativeTrie },
          rawBytes := bs, streamMagic := 0, streamNext := 0, streamTotal := 0,
          ixeRes := some res, exportRes := none, oleanRes := none }
        res.env.tasks.size fuel res.env.tasks.size 0 0 wc0).result < conixDeclineBit := by
      rw [hpass]; exact hchk
    have hLoop := checkConIxBatchLoop_ixe_sound hinvFin hlv hex hcs hrr hpt hks hfl hctx hlim
      hceRes hsimRes hBack res.env.tasks.size fuel res.env.tasks.size 0 0
      wc0 hwc0 (Nat.zero_le _) (Nat.le_refl _) (by omega) hresLt
    exact hLoop.2 j (Nat.zero_le _) hjLt t ht kc1 kc2 kc3 kc4 kc5 kc6
  obtain ⟨envCtx, envMod, hfind, hag, hcaps, heq, hMT⟩ :=
    replayIxeEvents V hinvFin hctxInv0 hnone0 hN0 hS0 hP0 hNO0 hLen0 hc0 hlc0 huc0 haccAll
  rw [← hctx] at hfind hag hcaps
  rw [← hlim] at hag
  exact ⟨envCtx, envMod, hfind, hag, hcaps, heq, hMT⟩

/-- **Headline ZFC+ω Model Existence for `finalizeStreamedIxe` + `conix_check_batch_cached`:**
Covers BOTH raw single-batch `.ixe` v6 payloads AND multi-chunk 16-byte-framed `.ixe` v6 streams!
Whenever `finalizeStreamedIxe nEnv bs` succeeds (`env.failed = false`) and
`conix_check_batch_cached` accepts all `env.conixEnv.tasks.size < conixDeclineBit` tasks
(whether via `ConIx-KHM` fast path or `IxCK.Native` fallback), there exists a full ZFC+ω
set-theoretic model `EnvModelT V .verified envMod` AND `Nonempty (StrongModel V envMod)`
whose environment agrees with `env.nativeEnv.ctx` on every constant! -/
theorem finalizeStreamedIxe_checkBatch_cached_has_model (V : Type w) [SetTheory V]
    {nEnv : PhaseAEnv} {bs : Array UInt8} {small fuel : Nat} {wc' : ConIxWorkerCache}
    (hNotFail : (finalizeStreamedIxe nEnv bs).failed = false)
    (hchk : (finalizeStreamedIxe nEnv bs).conixEnv.tasks.size < conixDeclineBit)
    (hpass : conix_check_batch_cached (finalizeStreamedIxe nEnv bs)
        (conix_worker_cache_empty small) 0 (finalizeStreamedIxe nEnv bs).conixEnv.tasks.size fuel =
      ⟨(finalizeStreamedIxe nEnv bs).conixEnv.tasks.size, wc'⟩) :
    let env := finalizeStreamedIxe nEnv bs
    ∃ envCtx envMod : Env .anon,
      (∀ k, (env.nativeEnv.ctx.find? k).map HConstInfo.toConstInfo = envCtx.find? k) ∧
      HEnvAgree env.nativeEnv.ctx env.nativeEnv.limit envCtx ∧
      FinalHCapsMatch env.nativeEnv.ctx envCtx ∧
      EnvThmEquiv envCtx envMod ∧
      EnvModelT V .verified envMod := by
  intro env
  have hok : (loadIxeV6Bytes bs true false).ok = true :=
    finalizeStreamedIxe_ok_of_not_failed hNotFail
  have hEnvEq := finalizeStreamedIxe_eq_of_ok nEnv bs (loadIxeV6Bytes bs true false) rfl hok
  dsimp only [env] at hchk hpass ⊢
  rw [hEnvEq] at hchk hpass ⊢
  exact finalizeStreamedIxe_checkBatch_cached_has_model_aux V _ rfl hok rfl hchk hpass

/-- **Headline ZFC+ω Model Existence for `finalizeStreamedIxe` + `conix_check_batch` (Root 3):** -/
theorem finalizeStreamedIxe_checkBatch_has_model (V : Type w) [SetTheory V]
    {nEnv : PhaseAEnv} {bs : Array UInt8} {fuel : Nat}
    (hNotFail : (finalizeStreamedIxe nEnv bs).failed = false)
    (hchk : (finalizeStreamedIxe nEnv bs).conixEnv.tasks.size < conixDeclineBit)
    (hpass : conix_check_batch (finalizeStreamedIxe nEnv bs)
        0 (finalizeStreamedIxe nEnv bs).conixEnv.tasks.size fuel =
      (finalizeStreamedIxe nEnv bs).conixEnv.tasks.size) :
    let env := finalizeStreamedIxe nEnv bs
    ∃ envCtx envMod : Env .anon,
      (∀ k, (env.nativeEnv.ctx.find? k).map HConstInfo.toConstInfo = envCtx.find? k) ∧
      HEnvAgree env.nativeEnv.ctx env.nativeEnv.limit envCtx ∧
      FinalHCapsMatch env.nativeEnv.ctx envCtx ∧
      EnvThmEquiv envCtx envMod ∧
      EnvModelT V .verified envMod := by
  intro env
  have hok : (loadIxeV6Bytes bs true false).ok = true :=
    finalizeStreamedIxe_ok_of_not_failed hNotFail
  have hmode : env.mode = modeIxeV6 := by
    have hE := finalizeStreamedIxe_eq_of_ok nEnv bs (loadIxeV6Bytes bs true false) rfl hok
    dsimp only [env]; rw [hE]
  let small := if Nat.ble (env.conixEnv.tasks.size - 0) 8 then 1 else 0
  have hPassC : (conix_check_batch_cached env (conix_worker_cache_empty small) 0 env.conixEnv.tasks.size fuel).result =
      env.conixEnv.tasks.size := by
    unfold conix_check_batch at hpass
    rw [hNotFail, hmode] at hpass
    have hm1 : (modeIxeV6 == modeStreaming) = false := by decide
    have hm2 : (modeIxeV6 == modeCfk1) = false := by decide
    rw [hm1, hm2] at hpass
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.ble_eq_true_of_le (Nat.le_refl _)] at hpass
    cases h0 : Nat.ble env.conixEnv.tasks.size 0 with
    | true =>
      have hz : env.conixEnv.tasks.size = 0 := Nat.le_zero.mp (Nat.le_of_ble_eq_true h0)
      rw [hz, conix_check_batch_cached_ixe_zero env _ fuel hNotFail hmode hz]
    | false =>
      rw [h0] at hpass
      simp only [Bool.false_eq_true, ↓reduceIte] at hpass
      exact hpass
  rcases hRes : conix_check_batch_cached env (conix_worker_cache_empty small) 0 env.conixEnv.tasks.size fuel with ⟨r, wc'⟩
  rw [hRes] at hPassC; dsimp only at hPassC; subst hPassC
  exact finalizeStreamedIxe_checkBatch_cached_has_model V hNotFail hchk hRes

private theorem conix_add_batch_ixeV6_eq (capHint : Nat) (words : Array UInt32) (byteLen : Nat)
    (hLenGe4 : 4 ≤ byteLen) (hWords : byteLen ≤ words.size * 4)
    (hMagic : ((words.getD 0 (0 : UInt32)) ||| (0 : UInt32)) = ixeV6MagicWordLE)
    (hNotFramed : isFramedStreamChunk0 words byteLen = false) :
    conix_env_add_batch (conix_env_empty capHint) words byteLen =
      finalizeStreamedIxe (nativeEnvEmpty capHint) (wordsToBytes words byteLen) := by
  unfold conix_env_add_batch conix_env_empty
  dsimp only
  have hNe0 : Nat.beq byteLen 0 = false := by
    cases hb : Nat.beq byteLen 0 with
    | false => rfl
    | true => have := Nat.eq_of_beq_eq_true hb; omega
  have hNotLtW : Nat.blt (words.size * 4) byteLen = false := by
    cases hb : Nat.blt (words.size * 4) byteLen with
    | false => rfl
    | true => have := Nat.le_of_ble_eq_true (by simpa [Nat.blt] using hb); omega
  have hNotLt4 : Nat.blt byteLen 4 = false := by
    cases hb : Nat.blt byteLen 4 with
    | false => rfl
    | true => have := Nat.le_of_ble_eq_true (by simpa [Nat.blt] using hb); omega
  have hmS : (modeEmpty == modeStreaming) = false := by decide
  have hNeCfk : (ixeV6MagicWordLE == cfk1Magic) = false := by decide
  have hEqIxe : (ixeV6MagicWordLE == ixeV6MagicWordLE) = true := by decide
  have hmE : (modeEmpty != modeEmpty) = false := by decide
  rw [hNe0, hNotLtW, hmS, hNotLt4, hMagic, hNeCfk, hNotFramed, hEqIxe, hmE]
  simp only [Bool.false_eq_true, Bool.and_false, ↓reduceIte]

/-- **Live 7-Root `ConIxABI` Persistent-Cache ZFC+ω Capstone for `.ixe` v6 (`conIxABI_ixeV6_cached_has_model`):**
Starting from `conix_env_empty capHint`, ingesting a raw `.ixe` v6 batch via `conix_env_add_batch`,
and verifying all tasks via `conix_check_batch_cached` directly implies a full ZFC+ω `StrongModel`! -/
theorem conIxABI_ixeV6_cached_has_model (V : Type w) [SetTheory V]
    {capHint fuel small : Nat} {words : Array UInt32} {byteLen : Nat}
    {env : ConIxPhaseAEnv} {wc' : ConIxWorkerCache}
    (hLenGe4 : 4 ≤ byteLen) (hWords : byteLen ≤ words.size * 4)
    (hMagic : ((words.getD 0 (0 : UInt32)) ||| (0 : UInt32)) = ixeV6MagicWordLE)
    (hNotFramed : isFramedStreamChunk0 words byteLen = false)
    (hload : conix_env_add_batch (conix_env_empty capHint) words byteLen = env)
    (hNotFail : env.failed = false)
    (hchk : env.conixEnv.tasks.size < conixDeclineBit)
    (hpass : conix_check_batch_cached env (conix_worker_cache_empty small) 0 env.conixEnv.tasks.size fuel =
      ⟨env.conixEnv.tasks.size, wc'⟩) :
    ∃ envCtx envMod : Env .anon,
      (∀ k, (env.nativeEnv.ctx.find? k).map HConstInfo.toConstInfo = envCtx.find? k) ∧
      HEnvAgree env.nativeEnv.ctx env.nativeEnv.limit envCtx ∧
      FinalHCapsMatch env.nativeEnv.ctx envCtx ∧
      EnvThmEquiv envCtx envMod ∧
      EnvModelT V .verified envMod := by
  have heq : env = finalizeStreamedIxe (nativeEnvEmpty capHint) (wordsToBytes words byteLen) := by
    rw [← hload]; exact conix_add_batch_ixeV6_eq capHint words byteLen hLenGe4 hWords hMagic hNotFramed
  subst heq
  exact finalizeStreamedIxe_checkBatch_cached_has_model V hNotFail hchk hpass

/-- **Live 7-Root `ConIxABI` ZFC+ω Capstone for `.ixe` v6 (`conIxABI_ixeV6_has_model`):** -/
theorem conIxABI_ixeV6_has_model (V : Type w) [SetTheory V]
    {capHint fuel : Nat} {words : Array UInt32} {byteLen : Nat}
    {env : ConIxPhaseAEnv}
    (hLenGe4 : 4 ≤ byteLen) (hWords : byteLen ≤ words.size * 4)
    (hMagic : ((words.getD 0 (0 : UInt32)) ||| (0 : UInt32)) = ixeV6MagicWordLE)
    (hNotFramed : isFramedStreamChunk0 words byteLen = false)
    (hload : conix_env_add_batch (conix_env_empty capHint) words byteLen = env)
    (hNotFail : env.failed = false)
    (hchk : env.conixEnv.tasks.size < conixDeclineBit)
    (hpass : conix_check_batch env 0 env.conixEnv.tasks.size fuel = env.conixEnv.tasks.size) :
    ∃ envCtx envMod : Env .anon,
      (∀ k, (env.nativeEnv.ctx.find? k).map HConstInfo.toConstInfo = envCtx.find? k) ∧
      HEnvAgree env.nativeEnv.ctx env.nativeEnv.limit envCtx ∧
      FinalHCapsMatch env.nativeEnv.ctx envCtx ∧
      EnvThmEquiv envCtx envMod ∧
      EnvModelT V .verified envMod := by
  have heq : env = finalizeStreamedIxe (nativeEnvEmpty capHint) (wordsToBytes words byteLen) := by
    rw [← hload]; exact conix_add_batch_ixeV6_eq capHint words byteLen hLenGe4 hWords hMagic hNotFramed
  subst heq
  exact finalizeStreamedIxe_checkBatch_has_model V hNotFail hchk hpass

/-- **Live 7-Root `ConIxABI` Consistency — No Proof of `False` on `.ixe` v6 (`conIxABI_ixeV6_no_proof_of_False`):** -/
theorem conIxABI_ixeV6_no_proof_of_False (V : Type w) [SetTheory V]
    {capHint fuel : Nat} {words : Array UInt32} {byteLen : Nat}
    {env : ConIxPhaseAEnv}
    (hLenGe4 : 4 ≤ byteLen) (hWords : byteLen ≤ words.size * 4)
    (hMagic : ((words.getD 0 (0 : UInt32)) ||| (0 : UInt32)) = ixeV6MagicWordLE)
    (hNotFramed : isFramedStreamChunk0 words byteLen = false)
    (hload : conix_env_add_batch (conix_env_empty capHint) words byteLen = env)
    (hNotFail : env.failed = false)
    (hchk : env.conixEnv.tasks.size < conixDeclineBit)
    (hpass : conix_check_batch env 0 env.conixEnv.tasks.size fuel = env.conixEnv.tasks.size) :
    ∀ (k : Key .anon) (hci : HConstInfo .anon),
      env.nativeEnv.ctx.find? k = some hci →
      hci.toConstInfo.toConstantVal.type = .const Ix.Kernel.falseName [] → False := by
  obtain ⟨envCtx, envMod, hfind, _, _, heq, ⟨⟨mp, _⟩, _⟩⟩ :=
    conIxABI_ixeV6_has_model V hLenGe4 hWords hMagic hNotFramed hload hNotFail hchk hpass
  intro k hci hfk hty
  have hfc : envCtx.find? k = some hci.toConstInfo := by rw [← hfind k, hfk]; rfl
  have he := heq k
  rw [hfc] at he
  cases h2 : envMod.find? k with
  | none => rw [h2] at he; exact nomatch he
  | some c' =>
    rw [h2] at he
    have he' : hci.toConstInfo.eraseThmVal = c'.eraseThmVal := Option.some.inj he
    have hcv : c'.toConstantVal = hci.toConstInfo.toConstantVal := by
      generalize hci.toConstInfo = c0 at he' ⊢
      cases c0 <;> cases c' <;>
        simp_all [ConstantInfo.eraseThmVal, ConstantInfo.toConstantVal]
    exact Ix.Kernel.Model.no_constant_of_False mp c' (List.mem_of_find?_eq_some h2) (by rw [hcv]; exact hty)

/-- **Live 7-Root `ConIxABI` Consistency — No Proof of `Empty` on `.ixe` v6 (`conIxABI_ixeV6_no_proof_of_Empty`):** -/
theorem conIxABI_ixeV6_no_proof_of_Empty (V : Type w) [SetTheory V]
    {capHint fuel : Nat} {words : Array UInt32} {byteLen : Nat}
    {env : ConIxPhaseAEnv}
    (hLenGe4 : 4 ≤ byteLen) (hWords : byteLen ≤ words.size * 4)
    (hMagic : ((words.getD 0 (0 : UInt32)) ||| (0 : UInt32)) = ixeV6MagicWordLE)
    (hNotFramed : isFramedStreamChunk0 words byteLen = false)
    (hload : conix_env_add_batch (conix_env_empty capHint) words byteLen = env)
    (hNotFail : env.failed = false)
    (hchk : env.conixEnv.tasks.size < conixDeclineBit)
    (hpass : conix_check_batch env 0 env.conixEnv.tasks.size fuel = env.conixEnv.tasks.size) :
    ∀ (k : Key .anon) (hci : HConstInfo .anon),
      env.nativeEnv.ctx.find? k = some hci →
      hci.toConstInfo.toConstantVal.type = .const Ix.Kernel.emptyName [] → False := by
  obtain ⟨envCtx, envMod, hfind, _, _, heq, ⟨⟨mp, _⟩, _⟩⟩ :=
    conIxABI_ixeV6_has_model V hLenGe4 hWords hMagic hNotFramed hload hNotFail hchk hpass
  intro k hci hfk hty
  have hfc : envCtx.find? k = some hci.toConstInfo := by rw [← hfind k, hfk]; rfl
  have he := heq k
  rw [hfc] at he
  cases h2 : envMod.find? k with
  | none => rw [h2] at he; exact nomatch he
  | some c' =>
    rw [h2] at he
    have he' : hci.toConstInfo.eraseThmVal = c'.eraseThmVal := Option.some.inj he
    have hcv : c'.toConstantVal = hci.toConstInfo.toConstantVal := by
      generalize hci.toConstInfo = c0 at he' ⊢
      cases c0 <;> cases c' <;>
        simp_all [ConstantInfo.eraseThmVal, ConstantInfo.toConstantVal]
    exact Ix.Kernel.Model.no_constant_of_Empty mp c' (List.mem_of_find?_eq_some h2) (by rw [hcv]; exact hty)

end Ix.ConIx.Verify
