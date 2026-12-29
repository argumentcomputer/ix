module

public import IxCK.ConIx.Verify.CfkFastTask
public import IxCK.ConIx.ABI
public import IxCK.Kernel.Verify.Cached.NativeABIRef
import IxCK.Kernel.Model.Inductives.WrapModel
import IxCK.Kernel.Model.Inductives.Uniform.BlockRunAdapter
import IxCK.Kernel.Model.Capstone
import IxCK.Kernel.Verify.Rules.StoreClosed
import IxCK.Kernel.BasisA
import all IxCK.ConIx.Verify.EnvBuildExt
import all IxCK.Kernel.Verify.Cached.NativeABIRef
import all IxCK.Kernel.Checker.NativeABI

public section

/-!
# End-to-End ZFC+ω Soundness of `CFK1` `ConIx-KHM` Fast Path (`IxCK.ConIx.Verify.CfkFastSound`)

Completes the machine-checked ZFC+ω soundness proof for the live `modeCfk1` fast path in
`IxCK.ConIx.ABI` (`conix_check_batch` / `conix_check_batch_cached` → `checkCfkBatchLoop` →
`checkCfkValTaskFast` + `IxCK.Native` fallback) covering **ALL** task counts
(`tasks.size < cfCheckErrBit`, both `≤ 8` and `> 8`!):
* **Section 6 (`cfkMirrorConst_prefix_eq` & `checkCfkBatchLoop_sound`):** Exact
  `FinalHEnvPrefix` invariance of `cfkMirrorConst`, `cfkTranslateToScratchGo`,
  `computeCfkCapsSnap`, `cfkEagerNatSuccStep`, and `checkCfkValTaskFast`, plus non-circular
  task-index provenance `CfkStateProv` and full `checkCfkBatchLoop` soundness.
* **Section 7 (`cfkEnvAtOfCtx` & `phaseATrace_replay_cfk_envModelT`):** Zero-circularity
  prefix timeline `cfkEnvAtOfCtx gFinal.ctx` + forward `PhaseATrace` replay accepting BOTH
  `ConIx-KHM` fast-path (`CfkFastTaskAccepted`) AND verified `IxCK.Native` (`TaskAccepted`)
  tasks into `EnvModelT V .verified envMod`.
* **Section 8 (Headline All-Task-Count Capstones & Axiom Fences):**
  `cfkFastABI_of_tasksAccepted`, `cfkFastABI_batchLoop_has_model`,
  `conIxABI_cfk1_has_model_all`, `conIxABI_cfk1_cached_has_model_all`,
  `conIxABI_cfk1_no_proof_of_False_all`, and `conIxABI_cfk1_no_proof_of_Empty_all`,
  fenced strictly to `⊆ [propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Ix.ConIx.Verify

open Ix.ConIx
open Ix.Kernel (CheckMode Env Expr HExpr Key Role Level LevelParam Literal BinderMeta PropWhen
  ConstantVal ConstantInfo Declaration ReducibilityHint RecRule ProjTable ProjEntry
  PhaseAEnv PhaseAGhost PhaseAStep PhaseATrace FinalHEnv HConstInfo HConstantVal HRecRule HProjTable
  HDeclTask WorkerCache CheckCache cfTaskCtx FinalHEnvInv FinalHEnvShapeInv FinalHEnvPrefix HNoLateAux
  HEnvAgree FinalHCapsMatch FinalHEnvAgree EnvWF RecCtorsResolved NatOpGuardInv
  EnvThmSub EnvThmEquiv EnvExt StoreClosed EtaFamiliesClosed CacheProv TaskAccepted
  SetTheory reservedBasisNames falseName emptyName natOpNames natDivModNames
  projTableName projFnName cfCheckErrBit cfPhaseAFuel cfk1Magic
  natLitSupported strLitSupported punitReady BasisKind
  checkDeclNativeSeq checkHDeclPairCachedExpected checkIndBlockTaskCached
  nativeEnvEmpty nativeEnvAddBatch nativeLoadChunks nativeCheckBatch nativeCheckBatchCached nativeWorkerCacheEmpty
  nativeLoadChunks_trace nativeWorkerCacheEmpty_prov nativeCheckBatch_sound nativeCheckBatchCached_sound
  phaseATrace_prefix_props phaseAStep_prefix_props finalHEnvAgree_of_prefix
  checkHDeclPairCachedExpected_sound_prefix checkIndBlockTaskCached_sound_prefix
  checkDeclNativeSeq_env_irrel checkDeclNativeSeq_step checkDeclNativeSeq_indDecl_rulesJND
  declRunJ_rulesJ_of_thmSub declUniformRunJ_rulesJND_of_thmEquiv
  seqInstallList_env_irrel seqInstallList_spec seqInstallList_limit_eq
  red_of_thmSub defEq_of_thmSub infer_of_thmSub
  nextPow2Loop_le_31 array_getD_push_spec
  keyListContainsFO_eq keyIsProjFnShapeFO_eq basisPinHitFO_eq
  rulesPack_rulesJ uniformStepOk
  natLitSupportedAt_eq strLitSupportedAt_eq punitReadyAt_eq
  BlockParts BlockShape MemberShape RecShape TargetMajor ClassGen ClassCtor
  consBlockInds consBlockCtors consBlockRecsT tgtStoredRules sumRules)
open Ix.Kernel.Rules (Grade Annot Infer Red DefEq)
open Ix.Kernel.Semantics (Judgements ConstantValRunJ ConstantValCheckJ ValueFrontRunJ
  DeclRunJ DeclUniformRunJ DeclBasisRun BasisInstallRun BlockTablesRunJ
  DeclDefnRunJ DeclThmRunJ DeclOpaqueRunJ)
open Ix.Kernel.Model (rulesJ rulesJ_thmValue judgeSound_rulesJ_of axiomBits_rulesJ
  EnvModel EnvModelM EnvModelT EnvModelTU ThmValOk
  declStep_preservesTU no_constant_of_False no_constant_of_Empty
  annot_wscoped annot_bounded)
open Ix.Kernel.Model.Uniform (EnvModelU instantiateLevelParams_param_self rules_annot_output_letFree)

universe w

private local instance (priority := high) : BEq UInt8 := ⟨beqU8⟩
private local instance (priority := high) : BEq UInt32 := ⟨beqU32⟩
private local instance (priority := high) : BEq UInt64 := ⟨beqU64⟩
private local instance (priority := high) : BEq Nat := ⟨Nat.beq⟩
private local instance (priority := high) : BEq Bool := ⟨beqBool⟩

private theorem ne_projTableName_of_shape {k : Key .anon} (h : k.isProjFnShape = false) (T : Key .anon) :
    k ≠ projTableName T := fun heq => by
  rw [heq] at h; simp [projTableName, Ix.Kernel.auxKey, Key.isProjFnShape] at h

private theorem cfkS_if_pos {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]
  · exact absurd h hc

private theorem cfkS_if_neg {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  by_cases hc : c
  · exact absurd hc h
  · simp only [hc, ↓reduceIte]

private theorem ite_congr_else {α : Type _} (c : Bool) (t e₁ e₂ : α) (h : e₁ = e₂) :
    (if c = true then t else e₁) = (if c = true then t else e₂) := by
  cases c <;> simp only [Bool.false_eq_true, ↓reduceIte, h]

private theorem ite_congr_then {α : Type _} (c : Bool) (t₁ t₂ e : α) (h : t₁ = t₂) :
    (if c = true then t₁ else e) = (if c = true then t₂ else e) := by
  cases c <;> simp only [Bool.false_eq_true, ↓reduceIte, h]

private theorem cfkS_ble_false_of_gt {a b : Nat} (h : b < a) : Nat.ble a b = false := by
  cases hb : Nat.ble a b with
  | false => rfl
  | true => have := Nat.le_of_ble_eq_true hb; omega

private theorem cfkS_u32_ofNat_toNat {n : Nat} (h : n < 2 ^ 32) : (UInt32.ofNat n).toNat = n := by
  simp only [UInt32.toNat_ofNat', Nat.mod_eq_of_lt h]

private theorem cfkS_u32_eq_of_toNat {a b : UInt32} (h : a.toNat = b.toNat) : a = b :=
  UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem cfkS_beqU32_eq_true (a b : UInt32) : (a == b) = true ↔ a = b := by
  change beqU32 a b = true ↔ a = b
  unfold beqU32
  constructor
  · intro h; exact cfkS_u32_eq_of_toNat (Nat.eq_of_beq_eq_true h)
  · intro h; subst h; exact Nat.beq_refl _

/-! ## Section 6: `FinalHEnvPrefix` Invariance & `checkCfkBatchLoop_sound` -/

private theorem hConstInfo_toConstInfo_name (hci : HConstInfo .anon) :
    hci.toConstInfo.name = hci.name := by
  cases hci <;> rfl

theorem finalHEnv_hasAt_prefix_eq {ctx₁ ctx₂ : FinalHEnv .anon} {lim₁ ceilLim : Nat}
    (hpref : FinalHEnvPrefix ctx₁ lim₁ ctx₂) (hle : ceilLim ≤ lim₁) (k : Key .anon) :
    ctx₂.hasAt ceilLim k = ctx₁.hasAt ceilLim k := by
  have hfsEq : ∀ (ctx : FinalHEnv .anon),
      ctx.hasAt ceilLim k = match ctx.findSlot? k with | some p => Nat.ble p.1.toNat ceilLim | none => false := by
    intro ctx; unfold FinalHEnv.hasAt FinalHEnv.findSlot?
    cases k with
    | role r => dsimp only; cases ctx.roles.getD r.toIdx none <;> rfl
    | id i => dsimp only; rw [Ix.Kernel.KeyTable.hasWithin_eq]; cases ctx.table.findSlot? (.id i) <;> rfl
    | aux b d => dsimp only; rw [Ix.Kernel.KeyTable.hasWithin_eq]; cases ctx.table.findSlot? (.aux b d) <;> rfl
  rw [hfsEq ctx₁, hfsEq ctx₂]
  cases hf1 : ctx₁.findSlot? k with
  | some p => rw [hpref.findSlot_eq k p hf1]
  | none =>
    cases hf2 : ctx₂.findSlot? k with
    | none => rfl
    | some p =>
      have hgt := hpref.findSlot_new_gt k p hf1 hf2
      exact cfkS_ble_false_of_gt (by omega)

/-- Four-way mutual `FinalHEnvPrefix` invariance for `cfkMirrorConst`, `cfkInternProjBodies`,
`cfkInternRecRules`, and `cfkInternEnvExpr` at ANY `ceilLim ≤ lim₁`! -/
theorem cfkMirror_prefix_mutual {ctx₁ ctx₂ : FinalHEnv .anon} {lim₁ : Nat}
    (hpref : FinalHEnvPrefix ctx₁ lim₁ ctx₂) :
    ∀ (fuel : Nat),
      (∀ (ceilLim : Nat), ceilLim ≤ lim₁ → ∀ k env km nuc enm,
        cfkMirrorConst ctx₂ ceilLim fuel k env km nuc enm =
        cfkMirrorConst ctx₁ ceilLim fuel k env km nuc enm) ∧
      (∀ (ceilLim : Nat), ceilLim ≤ lim₁ → ∀ lps lpsTag bodies i env km nuc enm acc,
        cfkInternProjBodies ctx₂ ceilLim lps lpsTag bodies fuel i env km nuc enm acc =
        cfkInternProjBodies ctx₁ ceilLim lps lpsTag bodies fuel i env km nuc enm acc) ∧
      (∀ (ceilLim : Nat), ceilLim ≤ lim₁ → ∀ lps lpsTag rP rules env km nuc enm buf,
        cfkInternRecRules ctx₂ ceilLim lps lpsTag rP fuel rules env km nuc enm buf =
        cfkInternRecRules ctx₁ ceilLim lps lpsTag rP fuel rules env km nuc enm buf) ∧
      (∀ (ceilLim : Nat), ceilLim ≤ lim₁ → ∀ lps lpsTag e env km nuc enm budget,
        cfkInternEnvExpr ctx₂ ceilLim lps lpsTag fuel e env km nuc enm budget =
        cfkInternEnvExpr ctx₁ ceilLim lps lpsTag fuel e env km nuc enm budget)
  | 0 => ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ => rfl,
          fun _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl⟩
  | fuel' + 1 => by
    obtain ⟨ihM, ihP, ihR, ihE⟩ := cfkMirror_prefix_mutual hpref fuel'
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ceilLim hle k env km nuc enm
      unfold cfkMirrorConst; dsimp only
      apply ite_congr_else; apply ite_congr_else
      cases hf1 : ctx₁.findSlot? k with
      | none =>
        cases hf2 : ctx₂.findSlot? k with
        | none => rfl
        | some p =>
          rcases p with ⟨slot, hci⟩
          have hgt := hpref.findSlot_new_gt k (slot, hci) hf1 hf2
          have hbf : Nat.ble slot.toNat ceilLim = false := cfkS_ble_false_of_gt (by dsimp only at hgt; omega)
          simp only [hbf, Bool.not_false, Bool.true_or, ↓reduceIte]
      | some p =>
        rcases p with ⟨slot, hci⟩
        rw [hpref.findSlot_eq k (slot, hci) hf1]
        dsimp only
        cases hbd : (!Nat.ble slot.toNat ceilLim || slot == (0 : UInt32) ||
            isReservedCfkEmptyKey k || !u32Lt nuc (0x10000000 : UInt32)) with
        | true => simp only [↓reduceIte]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hSlotLe : slot.toNat ≤ ceilLim := by
            obtain ⟨h123, _⟩ := Bool.or_eq_false_iff.mp hbd
            obtain ⟨h12, _⟩ := Bool.or_eq_false_iff.mp h123
            obtain ⟨h1, _⟩ := Bool.or_eq_false_iff.mp h12
            cases hb : Nat.ble slot.toNat ceilLim with
            | true => exact Nat.le_of_ble_eq_true hb
            | false => rw [hb] at h1; exact Bool.noConfusion h1
          cases hci with
          | projInfo _ => rfl
          | axiomInfo cv =>
            dsimp only; apply ite_congr_else
            rw [ihE ceilLim hle]
          | thmInfo cv _ =>
            dsimp only; apply ite_congr_else
            rw [ihE ceilLim hle]
          | defnInfo cv valH hint =>
            simp only [Ix.Kernel.HConstInfo.toConstantVal]
            apply ite_congr_else
            obtain ⟨okT, env1, km2, nuc2, enm1, tyId, bT, hT1⟩ :
                ∃ a b c d e u v, cfkInternEnvExpr ctx₁ ceilLim cv.levelParams (cfkPackLpsTag cv.levelParams) fuel' cv.type
                  (reserveCfkCid env km nuc k).1 (reserveCfkCid env km nuc k).2.1
                  (reserveCfkCid env km nuc k).2.2.1 enm cfkEnvInternBudget = (a, b, c, d, e, u, v) :=
              ⟨_, _, _, _, _, _, _, rfl⟩
            simp only [ihE ceilLim hle, hT1]
          | ctorInfo cv nP nF _ _ =>
            simp only [Ix.Kernel.HConstInfo.toConstantVal]
            apply ite_congr_else
            simp only [ihE ceilLim hle]; rfl
          | indInfo cv caps =>
            simp only [Ix.Kernel.HConstInfo.toConstantVal]
            apply ite_congr_else
            obtain ⟨okT, env1, km2, nuc2, enm1, tyId, bT, hT1⟩ :
                ∃ a b c d e u v, cfkInternEnvExpr ctx₁ ceilLim cv.levelParams (cfkPackLpsTag cv.levelParams) fuel' cv.type
                  (reserveCfkCid env km nuc k).1 (reserveCfkCid env km nuc k).2.1
                  (reserveCfkCid env km nuc k).2.2.1 enm cfkEnvInternBudget = (a, b, c, d, e, u, v) :=
              ⟨_, _, _, _, _, _, _, rfl⟩
            simp only [ihE ceilLim hle, hT1]
            apply ite_congr_else
            cases hpf1 : ctx₁.findSlot? (projTableName cv.name) with
            | none =>
              cases hpf2 : ctx₂.findSlot? (projTableName cv.name) with
              | none => rfl
              | some q =>
                rcases q with ⟨pSlot, hciP⟩
                have hgtP := hpref.findSlot_new_gt _ (pSlot, hciP) hpf1 hpf2
                cases hciP with
                | projInfo tbl =>
                  have hbf : Nat.ble pSlot.toNat ceilLim = false := cfkS_ble_false_of_gt (by dsimp only at hgtP; omega)
                  simp only [hbf, Bool.not_false, Bool.true_or, ↓reduceIte]
                | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ _ _ | recInfo _ _ _ _ _ => rfl
            | some q =>
              rcases q with ⟨pSlot, hciP⟩
              rw [hpref.findSlot_eq _ (pSlot, hciP) hpf1]
              cases hciP with
              | projInfo tbl =>
                dsimp only
                cases hcf1 : ctx₁.findSlot? tbl.ctor with
                | some rc =>
                  rw [hpref.findSlot_eq _ rc hcf1]
                  apply ite_congr_else
                  rw [ihM ceilLim hle]
                  rcases cfkMirrorConst ctx₁ ceilLim fuel' tbl.ctor _ km2 nuc2 enm1 with ⟨okC, env2, km3, nuc3, enm2, cCid⟩
                  dsimp only; apply ite_congr_else
                  rcases env2 with ⟨el0, ex0, cs0, rr0, pt0, tk0, ck0, fl0⟩
                  dsimp only; apply ite_congr_else
                  rw [ihP ceilLim hle]
                | none =>
                  cases hcf2 : ctx₂.findSlot? tbl.ctor with
                  | none => simp only [Bool.not_false, Bool.or_true, Bool.true_or, ↓reduceIte]
                  | some rc =>
                    rcases rc with ⟨cs, hciC⟩
                    have hgtC := hpref.findSlot_new_gt _ (cs, hciC) hcf1 hcf2
                    cases hciC with
                    | ctorInfo cvC _ _ _ _ =>
                      dsimp only
                      have hbf : Nat.ble cs.toNat ceilLim = false := cfkS_ble_false_of_gt (by dsimp only at hgtC; omega)
                      simp only [hbf, Bool.false_and, Bool.not_false, Bool.or_true, Bool.true_or, ↓reduceIte]
                    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | recInfo _ _ _ _ _ | projInfo _ =>
                      simp only [Bool.not_false, Bool.or_true, Bool.true_or, ↓reduceIte]
              | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ _ _ | recInfo _ _ _ _ _ => rfl
          | recInfo cv mI rP rules isK =>
            simp only [Ix.Kernel.HConstInfo.toConstantVal]
            apply ite_congr_else
            obtain ⟨okT, env1, km2, nuc2, enm1, tyId, bT, hT1⟩ :
                ∃ a b c d e u v, cfkInternEnvExpr ctx₁ ceilLim cv.levelParams (cfkPackLpsTag cv.levelParams) fuel' cv.type
                  (reserveCfkCid env km nuc k).1 (reserveCfkCid env km nuc k).2.1
                  (reserveCfkCid env km nuc k).2.2.1 enm cfkEnvInternBudget = (a, b, c, d, e, u, v) :=
              ⟨_, _, _, _, _, _, _, rfl⟩
            simp only [ihE ceilLim hle, hT1]
            apply ite_congr_else
            apply ite_congr_else
            have hRecEq :
                (if Nat.ble rP mI && cfkRecRulesUniqueCtors rules then
                  cfkInternRecRules ctx₂ slot.toNat cv.levelParams (cfkPackLpsTag cv.levelParams) rP fuel' rules env1 km2 nuc2 enm1 (RecRuleSoA.empty 4)
                 else (false, env1, km2, nuc2, enm1, RecRuleSoA.empty 0)) =
                (if Nat.ble rP mI && cfkRecRulesUniqueCtors rules then
                  cfkInternRecRules ctx₁ slot.toNat cv.levelParams (cfkPackLpsTag cv.levelParams) rP fuel' rules env1 km2 nuc2 enm1 (RecRuleSoA.empty 4)
                 else (false, env1, km2, nuc2, enm1, RecRuleSoA.empty 0)) :=
              ite_congr_then _ _ _ _ (ihR slot.toNat (by omega) _ _ _ _ _ _ _ _ _)
            rw [hRecEq]
    · intro ceilLim hle lps lpsTag bodies i env km nuc enm acc
      unfold cfkInternProjBodies; dsimp only
      apply ite_congr_else
      rw [ihE ceilLim hle]
      rcases cfkInternEnvExpr ctx₁ ceilLim lps lpsTag fuel' (bodies.getD i HExpr.dummy) env km nuc enm cfkEnvInternBudget with
        ⟨okB, env1, km1, nuc1, enm1, bid, _⟩
      dsimp only; apply ite_congr_else
      exact ihP ceilLim hle _ _ _ _ _ _ _ _ _
    · intro ceilLim hle lps lpsTag rP rules env km nuc enm buf
      unfold cfkInternRecRules; dsimp only
      cases rules with
      | nil => rfl
      | cons rl rest =>
        dsimp only
        cases hf1 : ctx₁.findSlot? rl.ctor with
        | some p =>
          rw [hpref.findSlot_eq _ p hf1]
          apply ite_congr_else
          rw [ihM ceilLim hle]
          rcases cfkMirrorConst ctx₁ ceilLim fuel' rl.ctor env km nuc enm with ⟨okC, env1, km1, nuc1, enm1, cCid⟩
          dsimp only; apply ite_congr_else
          rw [ihE ceilLim hle]
          rcases cfkInternEnvExpr ctx₁ ceilLim lps lpsTag fuel' rl.rhs env1 km1 nuc1 enm1 cfkEnvInternBudget with
            ⟨okR, env2, km2, nuc2, enm2, rhsId, _⟩
          dsimp only; apply ite_congr_else
          exact ihR ceilLim hle _ _ _ _ _ _ _ _ _
        | none =>
          cases hf2 : ctx₂.findSlot? rl.ctor with
          | none => simp only [Bool.not_false, Bool.or_true, ↓reduceIte]
          | some p =>
            rcases p with ⟨cSlot, hciC⟩
            have hgt := hpref.findSlot_new_gt _ (cSlot, hciC) hf1 hf2
            cases hciC with
            | ctorInfo cvC _ _ _ _ =>
              dsimp only
              have hbf : Nat.ble cSlot.toNat ceilLim = false := cfkS_ble_false_of_gt (by dsimp only at hgt; omega)
              simp only [hbf, Bool.false_and, Bool.not_false, Bool.or_true, ↓reduceIte]
            | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | recInfo _ _ _ _ _ | projInfo _ =>
              simp only [Bool.not_false, Bool.or_true, ↓reduceIte]
    · intro ceilLim hle lps lpsTag e env km nuc enm budget
      unfold cfkInternEnvExpr; dsimp only
      apply ite_congr_else; apply ite_congr_else
      cases e with
      | bvar _ _ _ | fvar _ _ _ _ | sort _ _ _ | letE _ _ _ _ _ _ => rfl
      | lit _ _ lv => cases lv <;> rfl
      | const _ _ k us =>
        dsimp only; rw [ihM ceilLim hle]
      | app _ _ f a =>
        dsimp only; rw [ihE ceilLim hle]
        rcases cfkInternEnvExpr ctx₁ ceilLim lps lpsTag fuel' f env km nuc enm (budget - 1) with
          ⟨ok1, e1, km1, nuc1, enm1, fid, b1⟩
        dsimp only; apply ite_congr_else
        rw [ihE ceilLim hle]
      | lam _ _ ty bd bm =>
        dsimp only; apply ite_congr_else
        rw [ihE ceilLim hle]
        rcases cfkInternEnvExpr ctx₁ ceilLim lps lpsTag fuel' ty env km nuc enm (budget - 1) with
          ⟨ok1, e1, km1, nuc1, enm1, tid, b1⟩
        dsimp only; apply ite_congr_else
        rw [ihE ceilLim hle]
      | forallE _ _ ty bd bm =>
        dsimp only; apply ite_congr_else
        rw [ihE ceilLim hle]
        rcases cfkInternEnvExpr ctx₁ ceilLim lps lpsTag fuel' ty env km nuc enm (budget - 1) with
          ⟨ok1, e1, km1, nuc1, enm1, tid, b1⟩
        dsimp only; apply ite_congr_else
        rw [ihE ceilLim hle]
      | proj _ _ sn i sub =>
        dsimp only; apply ite_congr_else
        rw [ihM ceilLim hle]
        rcases cfkMirrorConst ctx₁ ceilLim fuel' sn env km nuc enm with ⟨okC, e1, km1, nuc1, enm1, scid⟩
        dsimp only; apply ite_congr_else
        rw [ihE ceilLim hle]

theorem cfkMirrorConst_prefix_eq {ctx₁ ctx₂ : FinalHEnv .anon} {lim₁ ceilLim : Nat}
    (hpref : FinalHEnvPrefix ctx₁ lim₁ ctx₂) (hle : ceilLim ≤ lim₁)
    (fuel : Nat) (k : Key .anon) (env : ConIxEnv) (km : CfkKeyMap) (nuc : ConstId) (enm : HExprScratchMemo) :
    cfkMirrorConst ctx₂ ceilLim fuel k env km nuc enm =
    cfkMirrorConst ctx₁ ceilLim fuel k env km nuc enm :=
  (cfkMirror_prefix_mutual hpref fuel).1 ceilLim hle k env km nuc enm

theorem cfkLookupMirrorConst_prefix_eq {ctx₁ ctx₂ : FinalHEnv .anon} {lim₁ taskLimit : Nat}
    (hpref : FinalHEnvPrefix ctx₁ lim₁ ctx₂) (hle : taskLimit ≤ lim₁)
    (fuelM : Nat) (a : ConIxArena) (km : CfkKeyMap) (nuc : ConstId) (enm : HExprScratchMemo) (k : Key .anon) :
    cfkLookupMirrorConst ctx₂ taskLimit fuelM a km nuc enm k =
    cfkLookupMirrorConst ctx₁ taskLimit fuelM a km nuc enm k := by
  unfold cfkLookupMirrorConst; dsimp only
  apply ite_congr_else; apply ite_congr_else
  rcases a with ⟨eb0, sl0, se0⟩
  dsimp only
  rw [cfkMirrorConst_prefix_eq hpref hle fuelM k eb0.get km nuc enm]

theorem cfkTranslateToScratchGo_prefix_eq {ctx₁ ctx₂ : FinalHEnv .anon} {lim₁ taskLimit : Nat}
    (hpref : FinalHEnvPrefix ctx₁ lim₁ ctx₂) (hle : taskLimit ≤ lim₁)
    (lps : List Nat) (synthPw trustHash : Bool) (arEpoch memoEpoch : UInt32) :
    ∀ (fuel : Nat) (e : HExpr .anon) (expectProp : Bool) (bvMask predMask : UInt64)
      (a : ConIxArena) (km : CfkKeyMap) (nuc : ConstId) (memo enm : HExprScratchMemo),
      cfkTranslateToScratchGo ctx₂ taskLimit lps synthPw trustHash arEpoch memoEpoch fuel
        e expectProp bvMask predMask a km nuc memo enm =
      cfkTranslateToScratchGo ctx₁ taskLimit lps synthPw trustHash arEpoch memoEpoch fuel
        e expectProp bvMask predMask a km nuc memo enm
  | 0, _, _, _, _, _, _, _, _, _ => rfl
  | fuel + 1, e, expectProp, bvMask, predMask, a, km, nuc, memo, enm => by
    have ih := cfkTranslateToScratchGo_prefix_eq hpref hle lps synthPw trustHash arEpoch memoEpoch fuel
    cases e with
    | fvar _ _ _ _ => rw [cfkTranslateToScratchGo_succ_fvar, cfkTranslateToScratchGo_succ_fvar]
    | bvar _ _ _ => rw [cfkTranslateToScratchGo_succ_bvar, cfkTranslateToScratchGo_succ_bvar]
    | sort _ _ _ => rw [cfkTranslateToScratchGo_succ_sort, cfkTranslateToScratchGo_succ_sort]
    | const _ _ k us =>
      rw [cfkTranslateToScratchGo_succ_const, cfkTranslateToScratchGo_succ_const]
      dsimp only; apply ite_congr_else
      rw [cfkLookupMirrorConst_prefix_eq hpref hle 256 a km nuc enm k]
    | app _ _ f arg =>
      rw [cfkTranslateToScratchGo_succ_app, cfkTranslateToScratchGo_succ_app]
      dsimp only; apply ite_congr_else
      rw [ih f expectProp bvMask predMask a km nuc memo enm]
      rcases cfkTranslateToScratchGo ctx₁ taskLimit lps synthPw trustHash arEpoch memoEpoch fuel f expectProp bvMask predMask a km nuc memo enm with
        ⟨ok1, a1, km1, nuc1, m1, enm1, fid⟩
      dsimp only; apply ite_congr_else
      rw [ih arg (synthPw && appArgIsProofSlot a1 fid) bvMask predMask a1 km1 nuc1 m1 enm1]
    | lam _ _ ty bd bm =>
      rw [cfkTranslateToScratchGo_succ_lam, cfkTranslateToScratchGo_succ_lam]
      dsimp only; apply ite_congr_else
      rw [ih ty false bvMask predMask a km nuc memo enm]
      rcases cfkTranslateToScratchGo ctx₁ taskLimit lps synthPw trustHash arEpoch memoEpoch fuel ty false bvMask predMask a km nuc memo enm with
        ⟨ok1, a1, km1, nuc1, m1, enm1, tid⟩
      dsimp only; apply ite_congr_else
      rw [ih bd expectProp _ _ a1 km1 nuc1 m1 enm1]
    | forallE _ _ ty bd bm =>
      rw [cfkTranslateToScratchGo_succ_forallE, cfkTranslateToScratchGo_succ_forallE]
      dsimp only; apply ite_congr_else
      rw [ih ty false bvMask predMask a km nuc memo enm]
      rcases cfkTranslateToScratchGo ctx₁ taskLimit lps synthPw trustHash arEpoch memoEpoch fuel ty false bvMask predMask a km nuc memo enm with
        ⟨ok1, a1, km1, nuc1, m1, enm1, tid⟩
      dsimp only; apply ite_congr_else
      rw [ih bd false _ _ a1 km1 nuc1 m1 enm1]
    | letE _ _ ty vl bd lm =>
      rw [cfkTranslateToScratchGo_succ_letE, cfkTranslateToScratchGo_succ_letE]
      dsimp only; apply ite_congr_else
      rw [ih ty false bvMask predMask a km nuc memo enm]
      rcases cfkTranslateToScratchGo ctx₁ taskLimit lps synthPw trustHash arEpoch memoEpoch fuel ty false bvMask predMask a km nuc memo enm with
        ⟨ok1, a1, km1, nuc1, m1, enm1, tid⟩
      dsimp only; apply ite_congr_else
      rw [ih vl _ bvMask predMask a1 km1 nuc1 m1 enm1]
      rcases cfkTranslateToScratchGo ctx₁ taskLimit lps synthPw trustHash arEpoch memoEpoch fuel vl _ bvMask predMask a1 km1 nuc1 m1 enm1 with
        ⟨ok2, a2, km2, nuc2, m2, enm2, vid⟩
      dsimp only; apply ite_congr_else
      rw [ih bd expectProp _ _ a2 km2 nuc2 m2 enm2]
    | lit _ _ lv =>
      cases lv with
      | natVal _ => rw [cfkTranslateToScratchGo_succ_natLit, cfkTranslateToScratchGo_succ_natLit]
      | strVal _ => rw [cfkTranslateToScratchGo_succ_strLit, cfkTranslateToScratchGo_succ_strLit]
    | proj _ _ sn i sub =>
      rw [cfkTranslateToScratchGo_succ_proj, cfkTranslateToScratchGo_succ_proj]
      dsimp only; apply ite_congr_else; apply ite_congr_else
      rw [cfkLookupMirrorConst_prefix_eq hpref hle 256 a km nuc enm sn]
      rcases cfkLookupMirrorConst ctx₁ taskLimit 256 a km nuc enm sn with ⟨okC, a1, km1, nuc1, enm1, scid⟩
      dsimp only; apply ite_congr_else
      rw [ih sub false bvMask predMask a1 km1 nuc1 memo enm1]

private theorem computeCfkNatOpBitsLoop_prefix_eq {ctx₁ ctx₂ : FinalHEnv .anon} {lim₁ tLim : Nat}
    (hpref : FinalHEnvPrefix ctx₁ lim₁ ctx₂) (hle : tLim ≤ lim₁) :
    ∀ (rem : Nat) (acc : UInt32),
      computeCfkNatOpBitsLoop ctx₂ tLim rem acc = computeCfkNatOpBitsLoop ctx₁ tLim rem acc
  | 0, _ => rfl
  | rem + 1, acc => by
    unfold computeCfkNatOpBitsLoop; dsimp only
    cases hcr : cidToRole? (cidNatPred + UInt32.ofNat rem) with
    | none => exact computeCfkNatOpBitsLoop_prefix_eq hpref hle rem acc
    | some r =>
      dsimp only
      cases hf1 : ctx₁.findSlot? (.role r) with
      | some p =>
        rw [hpref.findSlot_eq _ p hf1]
        exact computeCfkNatOpBitsLoop_prefix_eq hpref hle rem _
      | none =>
        cases hf2 : ctx₂.findSlot? (.role r) with
        | none => exact computeCfkNatOpBitsLoop_prefix_eq hpref hle rem acc
        | some p =>
          rcases p with ⟨slot, hci⟩
          have hgt := hpref.findSlot_new_gt _ (slot, hci) hf1 hf2
          cases hci with
          | defnInfo _ _ _ =>
            dsimp only
            have hbf : Nat.ble slot.toNat tLim = false := cfkS_ble_false_of_gt (by dsimp only at hgt; omega)
            simp only [hbf, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            exact computeCfkNatOpBitsLoop_prefix_eq hpref hle rem acc
          | axiomInfo _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ _ _ | recInfo _ _ _ _ _ | projInfo _ =>
            exact computeCfkNatOpBitsLoop_prefix_eq hpref hle rem acc

theorem computeCfkCapsSnap_prefix_eq {ctx₁ ctx₂ : FinalHEnv .anon} {lim₁ tLim : Nat}
    (hpref : FinalHEnvPrefix ctx₁ lim₁ ctx₂) (hle : tLim ≤ lim₁)
    (envNatOpCount : Nat) (hN hS hP : Bool) (tNatOpCount : Nat) :
    computeCfkCapsSnap ctx₂ envNatOpCount tLim hN hS hP tNatOpCount =
    computeCfkCapsSnap ctx₁ envNatOpCount tLim hN hS hP tNatOpCount := by
  unfold computeCfkCapsSnap
  rw [finalHEnv_hasAt_prefix_eq hpref hle, finalHEnv_hasAt_prefix_eq hpref hle,
      finalHEnv_hasAt_prefix_eq hpref hle, hpref.natOps_eq,
      computeCfkNatOpBitsLoop_prefix_eq hpref hle 15 0]

theorem cfkEagerNatSuccStep_prefix_eq {ctx₁ ctx₂ : FinalHEnv .anon} {lim₁ tLim : Nat}
    (hpref : FinalHEnvPrefix ctx₁ lim₁ ctx₂) (hle : tLim ≤ lim₁)
    (fuelNS : Nat) (w0 : ConIxWorker) (km0a : CfkKeyMap) (nuc0a : ConstId) (enm0a : HExprScratchMemo) :
    cfkEagerNatSuccStep ctx₂ tLim fuelNS w0 km0a nuc0a enm0a =
    cfkEagerNatSuccStep ctx₁ tLim fuelNS w0 km0a nuc0a enm0a := by
  unfold cfkEagerNatSuccStep; dsimp only
  rw [finalHEnv_hasAt_prefix_eq hpref hle]
  apply ite_congr_then
  rw [cfkMirrorConst_prefix_eq hpref hle (fuelNS + 1) (.role .natSucc) w0.arena.envBox.get km0a nuc0a enm0a]

private theorem checkCfkValTaskFastParam_prefix_eq {ctx₁ ctx₂ : FinalHEnv .anon} {lim₁ tLim : Nat}
    (hpref : FinalHEnvPrefix ctx₁ lim₁ ctx₂) (hle : tLim ≤ lim₁)
    (envNatOpCount : Nat) (st : CfkWorkerState) (isThm checkValEq preAnn valPreAnn : Bool)
    (hN hS hP : Bool) (tNatOpCount : Nat)
    (lps : List LevelParam) (tyH valH expectedTyH expectedValH : HExpr .anon)
    (fastFuel fuelNS fuelT fuelA : Nat) :
    checkCfkValTaskFastParam ctx₂ envNatOpCount st isThm checkValEq preAnn valPreAnn
      tLim hN hS hP tNatOpCount lps tyH valH expectedTyH expectedValH fastFuel fuelNS fuelT fuelA =
    checkCfkValTaskFastParam ctx₁ envNatOpCount st isThm checkValEq preAnn valPreAnn
      tLim hN hS hP tNatOpCount lps tyH valH expectedTyH expectedValH fastFuel fuelNS fuelT fuelA := by
  unfold checkCfkValTaskFastParam; dsimp -zeta only
  apply ite_congr_else; apply ite_congr_else; apply ite_congr_else
  rcases st.bumpMemoEpoch with ⟨w0, km0a, nuc0a, em0, enm0a, am0, mEp⟩
  dsimp only
  rw [cfkEagerNatSuccStep_prefix_eq hpref hle fuelNS w0 km0a nuc0a enm0a]
  rcases cfkEagerNatSuccStep ctx₁ tLim fuelNS w0 km0a nuc0a enm0a with ⟨w0a, km0, nuc0, enm0⟩
  dsimp only
  rw [computeCfkCapsSnap_prefix_eq hpref hle]
  rcases cfkBeginWithReset w0a (UInt32.ofNat tLim)
      (computeCfkCapsSnap ctx₁ envNatOpCount tLim (hN && w0a.arena.env.consts.isVisibleAt cidNatSucc (UInt32.ofNat tLim)) hS hP tNatOpCount) with
    ⟨ar1, wm1, fv1, wcc1, wc1, rwc1, dc1, ic1, inf1, iio1, deq1, dfc1, ll1, ep1, te1, tl1, tc1, mrl1⟩
  dsimp only
  rw [cfkTranslateToScratchGo_prefix_eq hpref hle]
  rcases cfkTranslateToScratchGo ctx₁ tLim lps false false ep1 mEp fuelT tyH false 0 0 ar1 km0 nuc0 em0 enm0 with
    ⟨okTy, ar2, km2, nuc2, em2, enm2, tyId⟩
  dsimp only; apply ite_congr_else
  rcases cfkBumpValMemo em2 am0 mEp with ⟨em2', am2', mEp2⟩
  dsimp only
  rw [cfkTranslateToScratchGo_prefix_eq hpref hle]

/-- Exact `FinalHEnvPrefix` invariance of `checkCfkValTaskFast` at any `tLim ≤ lim₁`. -/
theorem checkCfkValTaskFast_prefix_eq {ctx₁ ctx₂ : FinalHEnv .anon} {lim₁ tLim : Nat}
    (hpref : FinalHEnvPrefix ctx₁ lim₁ ctx₂) (hle : tLim ≤ lim₁)
    (envNatOpCount : Nat) (st : CfkWorkerState) (isThm checkValEq preAnn valPreAnn : Bool)
    (hN hS hP : Bool) (tNatOpCount : Nat)
    (lps : List LevelParam) (tyH valH expectedTyH expectedValH : HExpr .anon)
    (fastFuel : Nat) :
    checkCfkValTaskFast ctx₂ envNatOpCount st isThm checkValEq preAnn valPreAnn
      tLim hN hS hP tNatOpCount lps tyH valH expectedTyH expectedValH fastFuel =
    checkCfkValTaskFast ctx₁ envNatOpCount st isThm checkValEq preAnn valPreAnn
      tLim hN hS hP tNatOpCount lps tyH valH expectedTyH expectedValH fastFuel := by
  unfold checkCfkValTaskFast
  exact checkCfkValTaskFastParam_prefix_eq hpref hle envNatOpCount st isThm checkValEq preAnn valPreAnn
    hN hS hP tNatOpCount lps tyH valH expectedTyH expectedValH fastFuel 63 4096 512

private theorem cfkS_checkValTaskFast_eq_sound {ctx : FinalHEnv .anon} {envAt : UInt32 → Env .anon}
    {envNatOpCount tLim tNatOpCount fastFuel : Nat}
    {st st' : CfkWorkerState} {v : UInt32} {isThm checkValEq preAnn valPreAnn hN hS hP : Bool}
    {lps : List LevelParam} {tyH valH expectedTyH expectedValH : HExpr .anon}
    (hctx : CfkCtxSpec ctx envAt) (hst : CfkWorkerStateInv ctx envAt st)
    (hN_ok : tLim < 2 ^ 32 → hN = true → natLitSupported (envAt (UInt32.ofNat tLim)) = true)
    (hS_ok : tLim < 2 ^ 32 → hS = true → strLitSupported (envAt (UInt32.ofNat tLim)) = true)
    (hP_ok : tLim < 2 ^ 32 → hP = true → punitReady (envAt (UInt32.ofNat tLim)) = true)
    (hrun : checkCfkValTaskFast ctx envNatOpCount st isThm checkValEq preAnn valPreAnn
      tLim hN hS hP tNatOpCount lps tyH valH expectedTyH expectedValH fastFuel = (st', v)) :
    CfkWorkerStateInv ctx envAt st' ∧
    (v = acceptVerdict32 →
      CfkFastValAccepted envAt isThm checkValEq preAnn valPreAnn tLim lps tyH valH expectedTyH expectedValH) := by
  have h := checkCfkValTaskFast_sound (envNatOpCount := envNatOpCount) (tNatOpCount := tNatOpCount)
    (fastFuel := fastFuel) (isThm := isThm) (checkValEq := checkValEq) (preAnn := preAnn)
    (valPreAnn := valPreAnn) (lps := lps) (tyH := tyH) (valH := valH)
    (expectedTyH := expectedTyH) (expectedValH := expectedValH) hctx hst hN_ok hS_ok hP_ok
  rw [hrun] at h; exact h

/-- `CfkWorkerStateInv` is covariant in `FinalHEnvPrefix` (since ONLY `ProjCtorSpec` and
`RecRuleEntrySpec` mention `ctx`, both positive in `ctx.findSlot?`). -/
theorem cfkWorkerStateInv_prefix_mono {ctx₁ ctx₂ : FinalHEnv .anon} {lim₁ : Nat}
    {envAt : UInt32 → Env .anon} {st : CfkWorkerState}
    (hpref : FinalHEnvPrefix ctx₁ lim₁ ctx₂) (hst : CfkWorkerStateInv ctx₁ envAt st) :
    CfkWorkerStateInv ctx₂ envAt st where
  workerInv := hst.workerInv
  mirrorInv := { hst.mirrorInv with
    projCtorSp := fun ti h1 h2 =>
      let ⟨slotC, cvC, nP, nF, indO, slO, hfs, hne, hnl⟩ := hst.mirrorInv.projCtorSp ti h1 h2
      ⟨slotC, cvC, nP, nF, indO, slO, hpref.findSlot_eq _ _ hfs, hne, hnl⟩
    recRuleSp := fun hrec hlo hhi hni hpl =>
      let ⟨cv, rules, rl, slotC, cvC, cnP, cnF, indO, slO, RecTyRaw, RhsRaw,
           hvis, hnl, hfsC, hneC, hrf, hcp, hnf, hle1, hle2, hlt32, hfire, hpb, hsub,
           hnlT, hneT, hTD, hTI, hnlR, hneR, hRD, hRI⟩ :=
        hst.mirrorInv.recRuleSp hrec hlo hhi hni hpl
      ⟨cv, rules, rl, slotC, cvC, cnP, cnF, indO, slO, RecTyRaw, RhsRaw,
       hvis, hnl, hpref.findSlot_eq _ _ hfsC, hneC, hrf, hcp, hnf, hle1, hle2, hlt32, hfire, hpb, hsub,
       hnlT, hneT, hTD, hTI, hnlR, hneR, hRD, hRI⟩
    indEtaSp := fun hkind heta =>
      let ⟨h1, hlt, slotI, cvT, caps, slotC, cvC, indO, slO, hfsI, hEta, hEtaC, hEtaP, hEtaF, hNR1, hNR2, hfsC, hLps⟩ :=
        hst.mirrorInv.indEtaSp hkind heta
      ⟨h1, hlt, slotI, cvT, caps, slotC, cvC, indO, slO, hpref.findSlot_eq _ _ hfsI,
       hEta, hEtaC, hEtaP, hEtaF, hNR1, hNR2, hpref.findSlot_eq _ _ hfsC, hLps⟩ }
  emSizes := hst.emSizes
  emBounded := hst.emBounded
  amWF := hst.amWF
  amBounded := hst.amBounded
  epNe0 := hst.epNe0

/-- `CfkWorkerStateInv` is invariant under `FinalHEnv.refreshCaps`. -/
theorem cfkWorkerStateInv_refreshCaps {ctx : FinalHEnv .anon} {lim : Nat}
    {envAt : UInt32 → Env .anon} {st : CfkWorkerState}
    (hst : CfkWorkerStateInv ctx envAt st) :
    CfkWorkerStateInv (ctx.refreshCaps lim) envAt st where
  workerInv := hst.workerInv
  mirrorInv := { hst.mirrorInv with
    projCtorSp := fun ti h1 h2 =>
      let ⟨slotC, cvC, nP, nF, indO, slO, hfs, hne, hnl⟩ := hst.mirrorInv.projCtorSp ti h1 h2
      ⟨slotC, cvC, nP, nF, indO, slO, by rw [FinalHEnv.refreshCaps_findSlot?]; exact hfs, hne, hnl⟩
    recRuleSp := fun hrec hlo hhi hni hpl =>
      let ⟨cv, rules, rl, slotC, cvC, cnP, cnF, indO, slO, RecTyRaw, RhsRaw,
           hvis, hnl, hfsC, hneC, hrf, hcp, hnf, hle1, hle2, hlt32, hfire, hpb, hsub,
           hnlT, hneT, hTD, hTI, hnlR, hneR, hRD, hRI⟩ :=
        hst.mirrorInv.recRuleSp hrec hlo hhi hni hpl
      ⟨cv, rules, rl, slotC, cvC, cnP, cnF, indO, slO, RecTyRaw, RhsRaw,
       hvis, hnl, by rw [FinalHEnv.refreshCaps_findSlot?]; exact hfsC,
       hneC, hrf, hcp, hnf, hle1, hle2, hlt32, hfire, hpb, hsub,
       hnlT, hneT, hTD, hTI, hnlR, hneR, hRD, hRI⟩
    indEtaSp := fun hkind heta =>
      let ⟨h1, hlt, slotI, cvT, caps, slotC, cvC, indO, slO, hfsI, hEta, hEtaC, hEtaP, hEtaF, hNR1, hNR2, hfsC, hLps⟩ :=
        hst.mirrorInv.indEtaSp hkind heta
      ⟨h1, hlt, slotI, cvT, caps, slotC, cvC, indO, slO,
       by rw [FinalHEnv.refreshCaps_findSlot?]; exact hfsI,
       hEta, hEtaC, hEtaP, hEtaF, hNR1, hNR2,
       by rw [FinalHEnv.refreshCaps_findSlot?]; exact hfsC, hLps⟩ }
  emSizes := hst.emSizes
  emBounded := hst.emBounded
  amWF := hst.amWF
  amBounded := hst.amBounded
  epNe0 := hst.epNe0

/-- Finite non-circular provenance of a `CfkWorkerState` over task indices `< bound`. -/
inductive CfkStateProv (ctx : FinalHEnv .anon) (envNatOpCount : Nat)
    (tasks : Array (HDeclTask .anon)) (fuel : Nat) : Nat → CfkWorkerState → Prop where
  | init (bound : Nat) (isSmall : Bool) :
      CfkStateProv ctx envNatOpCount tasks fuel bound (CfkWorkerState.init isSmall)
  | stepVal {bound j : Nat} {cfkIn cfkOut : CfkWorkerState} {v : UInt32}
      {isThm chkVal preA valPreA cT cV : Bool} {tLim : Nat} {hN hS hP : Bool} {tNO : Nat}
      {lps : List LevelParam} {tyH valH expTyH expValH : HExpr .anon}
      (hj : j < tasks.size)
      (ht : tasks.getD j default =
        .valTask isThm chkVal preA valPreA cT cV tLim hN hS hP tNO lps tyH valH expTyH expValH)
      (hlim : j < bound)
      (hprev : CfkStateProv ctx envNatOpCount tasks fuel j cfkIn)
      (hrun : checkCfkValTaskFast ctx envNatOpCount cfkIn isThm chkVal preA valPreA
        tLim hN hS hP tNO lps tyH valH expTyH expValH (natMin 4096 (natMax 256 fuel)) = (cfkOut, v)) :
      CfkStateProv ctx envNatOpCount tasks fuel bound cfkOut

theorem CfkStateProv.mono {ctx : FinalHEnv .anon} {envNatOpCount : Nat}
    {tasks : Array (HDeclTask .anon)} {fuel b₁ b₂ : Nat} {cfk : CfkWorkerState}
    (h : CfkStateProv ctx envNatOpCount tasks fuel b₁ cfk) (hle : b₁ ≤ b₂) :
    CfkStateProv ctx envNatOpCount tasks fuel b₂ cfk := by
  cases h with
  | init _ isSmall => exact .init b₂ isSmall
  | stepVal hj ht hlt hp hr => exact .stepVal hj ht (Nat.lt_of_lt_of_le hlt hle) hp hr

/-- Acceptance of task `i` by the `ConIx-KHM` fast path (`checkCfkValTaskFast = acceptVerdict32`)
starting from a valid `CfkStateProv` state over earlier tasks `< i`. -/
def CfkFastTaskAccepted (ctx : FinalHEnv .anon) (envNatOpCount : Nat)
    (tasks : Array (HDeclTask .anon)) (fuel i : Nat) : Prop :=
  ∃ (isThm chkVal preA valPreA cT cV : Bool) (tLim : Nat) (hN hS hP : Bool) (tNO : Nat)
    (lps : List LevelParam) (tyH valH expTyH expValH : HExpr .anon)
    (cfkIn cfkOut : CfkWorkerState),
    tasks.getD i default =
      .valTask isThm chkVal preA valPreA cT cV tLim hN hS hP tNO lps tyH valH expTyH expValH ∧
    CfkStateProv ctx envNatOpCount tasks fuel i cfkIn ∧
    checkCfkValTaskFast ctx envNatOpCount cfkIn isThm chkVal preA valPreA
      tLim hN hS hP tNO lps tyH valH expTyH expValH (natMin 4096 (natMax 256 fuel)) =
      (cfkOut, acceptVerdict32)

/-- Fuel-polymorphic provenance of a `CheckCache .anon` for the 3-stage `modeCfk1` hybrid loop
(allowing both bounded fast-fuel `Native` probes and full-fuel `Native` fallbacks). -/
inductive CfkCacheProv (ctx : FinalHEnv .anon) (envNatOpCount : Nat)
    (tasks : Array (HDeclTask .anon)) : Nat → CheckCache .anon → Prop where
  | emptySmall (bound : Nat) : CfkCacheProv ctx envNatOpCount tasks bound (CheckCache.empty 256 512 512 128)
  | emptyFull  (bound : Nat) : CfkCacheProv ctx envNatOpCount tasks bound (CheckCache.empty 16384 32768 32768 8192)
  | stepVal {bound j fuelV : Nat} {cPrev cNext : CheckCache .anon}
      {isThm checkValEq preAnn valPreAnn chkTyRes chkValRes : Bool}
      {tLim : Nat} {hNat hStr hPU : Bool} {nO : Nat}
      {lps : List LevelParam} {tyH valH expTyH expValH : HExpr .anon}
      (hj : j < tasks.size)
      (ht : tasks.getD j default =
        .valTask isThm checkValEq preAnn valPreAnn chkTyRes chkValRes tLim hNat hStr hPU nO lps tyH valH expTyH expValH)
      (hlim : tLim ≤ bound)
      (hprev : CfkCacheProv ctx envNatOpCount tasks tLim cPrev)
      (hrun : checkHDeclPairCachedExpected fuelV preAnn valPreAnn chkTyRes chkValRes isThm checkValEq
        (cfTaskCtx ctx envNatOpCount (tasks.getD j default)) tLim lps tyH valH expTyH expValH
        cPrev = .ok true cNext) :
      CfkCacheProv ctx envNatOpCount tasks bound cNext
  | stepInd {bound j : Nat} {cPrev cNext : CheckCache .anon}
      {tLim : Nat} {hNat hStr hPU : Bool} {nO nP : Nat}
      {indTrie : Ix.Kernel.FinalTrie .anon} {block plannedAdded : List (ConstantInfo .anon)}
      (hj : j < tasks.size)
      (ht : tasks.getD j default = .indTask tLim hNat hStr hPU nO nP indTrie block plannedAdded)
      (hlim : tLim ≤ bound)
      (hprev : CfkCacheProv ctx envNatOpCount tasks tLim cPrev)
      (hrun : checkIndBlockTaskCached
        (cfTaskCtx ctx envNatOpCount (tasks.getD j default)) tLim nP indTrie block plannedAdded
        cPrev = .ok true cNext) :
      CfkCacheProv ctx envNatOpCount tasks bound cNext

theorem CfkCacheProv.mono {ctx : FinalHEnv .anon} {envNatOpCount : Nat}
    {tasks : Array (HDeclTask .anon)} {b₁ b₂ : Nat} {c : CheckCache .anon}
    (h : CfkCacheProv ctx envNatOpCount tasks b₁ c) (hle : b₁ ≤ b₂) :
    CfkCacheProv ctx envNatOpCount tasks b₂ c := by
  cases h with
  | emptySmall _ => exact .emptySmall b₂
  | emptyFull _ => exact .emptyFull b₂
  | stepVal hj ht hlim hprev hrun => exact .stepVal hj ht (Nat.le_trans hlim hle) hprev hrun
  | stepInd hj ht hlim hprev hrun => exact .stepInd hj ht (Nat.le_trans hlim hle) hprev hrun

theorem CfkCacheProv.ofCacheProv {ctx : FinalHEnv .anon} {envNatOpCount : Nat}
    {tasks : Array (HDeclTask .anon)} {fuel b : Nat} {c : CheckCache .anon}
    (h : CacheProv ctx envNatOpCount tasks fuel b c) :
    CfkCacheProv ctx envNatOpCount tasks b c := by
  induction h with
  | emptySmall b => exact .emptySmall b
  | emptyFull b => exact .emptyFull b
  | stepVal hj ht hlim _ hrun ih => exact .stepVal hj ht hlim ih hrun
  | stepInd hj ht hlim _ hrun ih => exact .stepInd hj ht hlim ih hrun

theorem cfkNativeWorkerCacheEmpty_prov (ctx : FinalHEnv .anon) (envNatOpCount : Nat)
    (tasks : Array (HDeclTask .anon)) (small : Nat) :
    let wc := nativeWorkerCacheEmpty small
    CfkCacheProv ctx envNatOpCount tasks wc.limit wc.cache := by
  unfold nativeWorkerCacheEmpty
  split
  · exact .emptyFull 0
  · exact .emptySmall 0

/-- Fuel-polymorphic verified `IxCK.Native` acceptance of task `i`. -/
def CfkNativeTaskAccepted (ctx : FinalHEnv .anon) (envNatOpCount : Nat)
    (tasks : Array (HDeclTask .anon)) (i : Nat) : Prop :=
  match tasks.getD i default with
  | .valTask isThm checkValEq preAnn valPreAnn chkTyRes chkValRes tLim _ _ _ _ lps tyH valH expTyH expValH =>
    ∃ (fuelV : Nat) (cIn c1 : CheckCache .anon),
      CfkCacheProv ctx envNatOpCount tasks tLim cIn ∧
      checkHDeclPairCachedExpected fuelV preAnn valPreAnn chkTyRes chkValRes isThm checkValEq
        (cfTaskCtx ctx envNatOpCount (tasks.getD i default)) tLim lps tyH valH expTyH expValH
        cIn = .ok true c1
  | .indTask tLim _ _ _ _ nP indTrie block plannedAdded =>
    ∃ (cIn c1 : CheckCache .anon),
      CfkCacheProv ctx envNatOpCount tasks tLim cIn ∧
      checkIndBlockTaskCached
        (cfTaskCtx ctx envNatOpCount (tasks.getD i default)) tLim nP indTrie block plannedAdded
        cIn = .ok true c1

theorem CfkNativeTaskAccepted.ofTaskAccepted {ctx : FinalHEnv .anon} {envNatOpCount : Nat}
    {tasks : Array (HDeclTask .anon)} {fuel i : Nat}
    (h : TaskAccepted ctx envNatOpCount tasks fuel i) :
    CfkNativeTaskAccepted ctx envNatOpCount tasks i := by
  unfold TaskAccepted at h; unfold CfkNativeTaskAccepted
  cases ht : tasks.getD i default with
  | valTask _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    rw [ht] at h
    rcases h with ⟨cIn, c1, hcp, hrun⟩
    exact ⟨fuel, cIn, c1, CfkCacheProv.ofCacheProv hcp, hrun⟩
  | indTask _ _ _ _ _ _ _ _ _ =>
    rw [ht] at h
    rcases h with ⟨cIn, c1, hcp, hrun⟩
    exact ⟨cIn, c1, CfkCacheProv.ofCacheProv hcp, hrun⟩

/-- Optional `CfkStateProv` invariant for lazy `Option CfkWorkerState`. -/
def CfkOptStateProv (ctx : FinalHEnv .anon) (envNatOpCount : Nat)
    (tasks : Array (HDeclTask .anon)) (fuel bound : Nat) : Option CfkWorkerState → Prop
  | none => True
  | some cfk => CfkStateProv ctx envNatOpCount tasks fuel bound cfk

theorem CfkOptStateProv.mono {ctx : FinalHEnv .anon} {envNatOpCount : Nat}
    {tasks : Array (HDeclTask .anon)} {fuel b₁ b₂ : Nat} {cfkOpt : Option CfkWorkerState}
    (h : CfkOptStateProv ctx envNatOpCount tasks fuel b₁ cfkOpt) (hle : b₁ ≤ b₂) :
    CfkOptStateProv ctx envNatOpCount tasks fuel b₂ cfkOpt := by
  cases cfkOpt with
  | none => trivial
  | some cfk => exact CfkStateProv.mono h hle

/-- Hybrid acceptance of task `i`: either verified `IxCK.Native` (`CfkNativeTaskAccepted`) OR
`ConIx-KHM` fast path (`CfkFastTaskAccepted`). -/
def CfkTaskAccepted (ctx : FinalHEnv .anon) (envNatOpCount : Nat)
    (tasks : Array (HDeclTask .anon)) (fuel i : Nat) : Prop :=
  CfkNativeTaskAccepted ctx envNatOpCount tasks i ∨ CfkFastTaskAccepted ctx envNatOpCount tasks fuel i

private theorem nativeCheckBatchCached_one_cases (nEnv : PhaseAEnv) (nc : WorkerCache .anon)
    {i : Nat} (hi : i < nEnv.tasks.size) (fuel : Nat) :
    let res := nativeCheckBatchCached nEnv nc i (i + 1) fuel
    res.result = 1 ∨ cfCheckErrBit ≤ res.result := by
  unfold nativeCheckBatchCached
  cases hf : nEnv.failed with
  | true => simp only [↓reduceIte]; exact Or.inr (Nat.le_refl _)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hcl : (if Nat.ble nEnv.tasks.size (i + 1) = true then nEnv.tasks.size else i + 1) = i + 1 := by
      split
      · next hb => exact Nat.le_antisymm (Nat.le_of_ble_eq_true hb) (Nat.succ_le_of_lt hi)
      · rfl
    rw [hcl, cfkS_ble_false_of_gt (Nat.lt_succ_self i)]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left]
    unfold Ix.Kernel.checkBatchLoopKeep
    rw [cfkS_ble_false_of_gt (Nat.lt_succ_self i)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases nEnv.tasks.getD i default with
    | valTask _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      dsimp only
      split
      · unfold Ix.Kernel.checkBatchLoopKeep; exact Or.inl rfl
      · exact Or.inr (Nat.le_add_right _ _)
      · exact Or.inr (Nat.le_add_right _ _)
    | indTask _ _ _ _ _ _ _ _ _ =>
      dsimp only
      split
      · unfold Ix.Kernel.checkBatchLoopKeep; exact Or.inl rfl
      · exact Or.inr (Nat.le_add_right _ _)
      · exact Or.inr (Nat.le_add_right _ _)

private theorem nativeCheckBatchCached_one_cfkSound {nEnv : PhaseAEnv} {nc nc1 : WorkerCache .anon}
    {i f : Nat} (hi : i < nEnv.tasks.size)
    (hnc : CfkCacheProv nEnv.ctx nEnv.natOpCount nEnv.tasks nc.limit nc.cache)
    (hrun : nativeCheckBatchCached nEnv nc i (i + 1) f = ⟨1, nc1⟩) :
    CfkCacheProv nEnv.ctx nEnv.natOpCount nEnv.tasks nc1.limit nc1.cache ∧
    CfkNativeTaskAccepted nEnv.ctx nEnv.natOpCount nEnv.tasks i := by
  unfold nativeCheckBatchCached at hrun
  cases hf : nEnv.failed with
  | true =>
    rw [hf] at hrun; simp only [↓reduceIte] at hrun
    have h1 : cfCheckErrBit = 1 := (Ix.Kernel.WorkerBatchRes.mk.inj hrun).1
    unfold cfCheckErrBit at h1; omega
  | false =>
    rw [hf] at hrun; simp only [Bool.false_eq_true, ↓reduceIte] at hrun
    have hcl : (if Nat.ble nEnv.tasks.size (i + 1) = true then nEnv.tasks.size else i + 1) = i + 1 := by
      split
      · next hb => exact Nat.le_antisymm (Nat.le_of_ble_eq_true hb) (Nat.succ_le_of_lt hi)
      · rfl
    rw [hcl, cfkS_ble_false_of_gt (Nat.lt_succ_self i)] at hrun
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left] at hrun
    unfold Ix.Kernel.checkBatchLoopKeep at hrun
    rw [cfkS_ble_false_of_gt (Nat.lt_succ_self i)] at hrun
    simp only [Bool.false_eq_true, ↓reduceIte] at hrun
    have hcIn : CfkCacheProv nEnv.ctx nEnv.natOpCount nEnv.tasks (nEnv.tasks.getD i default).limit
        (if Nat.ble nc.limit (nEnv.tasks.getD i default).limit = true then nc.cache
         else CheckCache.empty 16384 32768 32768 8192) := by
      cases hble : Nat.ble nc.limit (nEnv.tasks.getD i default).limit with
      | true =>
        simp only [↓reduceIte]
        exact hnc.mono (Nat.le_of_ble_eq_true hble)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact .emptyFull _
    generalize hcInEq : (if Nat.ble nc.limit (nEnv.tasks.getD i default).limit = true then nc.cache
        else CheckCache.empty 16384 32768 32768 8192) = cIn at hrun hcIn
    cases ht : nEnv.tasks.getD i default with
    | valTask isThm checkValEq preAnn valPreAnn chkTyRes chkValRes tLim hNat hStr hPU nO lps tyH valH expTyH expValH =>
      rw [ht] at hcIn; dsimp only [HDeclTask.limit] at hcIn
      simp only [ht] at hrun
      cases hChk : checkHDeclPairCachedExpected f preAnn valPreAnn chkTyRes chkValRes isThm checkValEq
          (cfTaskCtx nEnv.ctx nEnv.natOpCount (.valTask isThm checkValEq preAnn valPreAnn chkTyRes chkValRes tLim hNat hStr hPU nO lps tyH valH expTyH expValH))
          tLim lps tyH valH expTyH expValH cIn with
      | ok b c1 =>
        cases b with
        | true =>
          rw [hChk] at hrun; dsimp only at hrun
          unfold Ix.Kernel.checkBatchLoopKeep at hrun
          have hncEq : (⟨c1, tLim⟩ : WorkerCache .anon) = nc1 := (Ix.Kernel.WorkerBatchRes.mk.inj hrun).2
          subst hncEq
          have hChk' : checkHDeclPairCachedExpected f preAnn valPreAnn chkTyRes chkValRes isThm checkValEq
              (cfTaskCtx nEnv.ctx nEnv.natOpCount (nEnv.tasks.getD i default))
              tLim lps tyH valH expTyH expValH cIn = .ok true c1 := by rw [ht]; exact hChk
          refine ⟨.stepVal hi ht (Nat.le_refl _) hcIn hChk', ?_⟩
          unfold CfkNativeTaskAccepted; rw [ht]
          exact ⟨f, cIn, c1, hcIn, hChk⟩
        | false =>
          rw [hChk] at hrun; dsimp only at hrun
          have h1 : cfCheckErrBit + i = 1 := (Ix.Kernel.WorkerBatchRes.mk.inj hrun).1
          unfold cfCheckErrBit at h1; omega
      | err =>
        rw [hChk] at hrun; dsimp only at hrun
        have h1 : cfCheckErrBit + i = 1 := (Ix.Kernel.WorkerBatchRes.mk.inj hrun).1
        unfold cfCheckErrBit at h1; omega
    | indTask tLim hNat hStr hPU nO nP indTrie block plannedAdded =>
      rw [ht] at hcIn; dsimp only [HDeclTask.limit] at hcIn
      simp only [ht] at hrun
      cases hChk : checkIndBlockTaskCached
          (cfTaskCtx nEnv.ctx nEnv.natOpCount (.indTask tLim hNat hStr hPU nO nP indTrie block plannedAdded))
          tLim nP indTrie block plannedAdded cIn with
      | ok b c1 =>
        cases b with
        | true =>
          rw [hChk] at hrun; dsimp only at hrun
          unfold Ix.Kernel.checkBatchLoopKeep at hrun
          have hncEq : (⟨c1, tLim⟩ : WorkerCache .anon) = nc1 := (Ix.Kernel.WorkerBatchRes.mk.inj hrun).2
          subst hncEq
          have hChk' : checkIndBlockTaskCached
              (cfTaskCtx nEnv.ctx nEnv.natOpCount (nEnv.tasks.getD i default))
              tLim nP indTrie block plannedAdded cIn = .ok true c1 := by rw [ht]; exact hChk
          refine ⟨.stepInd hi ht (Nat.le_refl _) hcIn hChk', ?_⟩
          unfold CfkNativeTaskAccepted; rw [ht]
          exact ⟨cIn, c1, hcIn, hChk⟩
        | false =>
          rw [hChk] at hrun; dsimp only at hrun
          have h1 : cfCheckErrBit + i = 1 := (Ix.Kernel.WorkerBatchRes.mk.inj hrun).1
          unfold cfCheckErrBit at h1; omega
      | err =>
        rw [hChk] at hrun; dsimp only at hrun
        have h1 : cfCheckErrBit + i = 1 := (Ix.Kernel.WorkerBatchRes.mk.inj hrun).1
        unfold cfCheckErrBit at h1; omega

/-- **Soundness of `checkCfkBatchLoop`:** whenever `checkCfkBatchLoop` returns
`checked + rem < cfCheckErrBit`, every task `k ∈ [i, i + rem)` is accepted via
`CfkTaskAccepted` (either 3-stage `IxCK.Native` OR `ConIx-KHM` fast-path), and both
`CfkOptStateProv` and `CfkCacheProv` advance cleanly! -/
theorem checkCfkBatchLoop_sound (isSmall : Bool) (nEnv : PhaseAEnv) (hi fuel : Nat) :
    ∀ (rem i checked : Nat) (cfkOpt cfkOpt' : Option CfkWorkerState) (nc nc' : WorkerCache .anon),
      CfkOptStateProv nEnv.ctx nEnv.natOpCount nEnv.tasks fuel i cfkOpt →
      CfkCacheProv nEnv.ctx nEnv.natOpCount nEnv.tasks nc.limit nc.cache →
      checked + rem < cfCheckErrBit →
      i + rem ≤ nEnv.tasks.size →
      i + rem ≤ hi →
      checkCfkBatchLoop isSmall nEnv hi fuel rem i checked cfkOpt nc = (checked + rem, cfkOpt', nc') →
      CfkOptStateProv nEnv.ctx nEnv.natOpCount nEnv.tasks fuel (i + rem) cfkOpt' ∧
      CfkCacheProv nEnv.ctx nEnv.natOpCount nEnv.tasks nc'.limit nc'.cache ∧
      ∀ k, i ≤ k → k < i + rem → CfkTaskAccepted nEnv.ctx nEnv.natOpCount nEnv.tasks fuel k
  | 0, i, checked, cfkOpt, cfkOpt', nc, nc', hcfk, hnc, _, _, _, h => by
    unfold checkCfkBatchLoop at h; cases h
    exact ⟨hcfk, hnc, fun _ h1 h2 => by omega⟩
  | rem + 1, i, checked, cfkOpt, cfkOpt', nc, nc', hcfk, hnc, hltE, hsz, hhi, h => by
    unfold checkCfkBatchLoop at h
    rw [cfkS_ble_false_of_gt (by omega)] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hiLt : i < nEnv.tasks.size := by omega
    have hOneEq : checkCfkOneTask isSmall nEnv cfkOpt nc i fuel =
        checkCfkOneTaskBody isSmall nEnv cfkOpt nc i fuel := rfl
    rw [hOneEq] at h
    unfold checkCfkOneTaskBody at h
    cases ht : nEnv.tasks.getD i default with
    | valTask isThm chkVal preA valPreA cT cV tLim hN hS hP tNO lps tyH valH expTyH expValH =>
      simp only [ht] at h
      have hCases1 := nativeCheckBatchCached_one_cases nEnv nc hiLt (natMin 160 fuel)
      rcases hNat1 : nativeCheckBatchCached nEnv nc i (i + 1) (natMin 160 fuel) with ⟨r1, nc1⟩
      simp only [hNat1] at h hCases1
      cases hEq1 : Nat.beq r1 1 with
      | true =>
        simp only [hEq1, ↓reduceIte, Nat.beq_refl] at h
        have hr1 : r1 = 1 := Nat.eq_of_beq_eq_true hEq1
        obtain ⟨hnc1, hAcc1⟩ := nativeCheckBatchCached_one_cfkSound hiLt hnc (hr1 ▸ hNat1)
        obtain ⟨hcfk', hnc', hrest⟩ :=
          checkCfkBatchLoop_sound isSmall nEnv hi fuel rem (i + 1) (checked + 1) cfkOpt cfkOpt' nc1 nc'
            (hcfk.mono (Nat.le_succ i)) hnc1 (by omega) (by omega) (by omega)
            (by rw [show checked + 1 + rem = checked + (rem + 1) by omega]; exact h)
        refine ⟨by rwa [show i + (rem + 1) = i + 1 + rem by omega], hnc', fun k hk1 hk2 => ?_⟩
        by_cases heq : k = i
        · exact heq ▸ Or.inl hAcc1
        · exact hrest k (by omega) (by omega)
      | false =>
        simp only [hEq1, Bool.false_eq_true, ↓reduceIte] at h
        let cfk0 :=
          match cfkOpt with
          | some c =>
            if !u32Lt c.worker.arena.env.exprs.totalSize (327680 : UInt32) then
              CfkWorkerState.init isSmall
            else c
          | none => CfkWorkerState.init isSmall
        have hcfk0 : CfkStateProv nEnv.ctx nEnv.natOpCount nEnv.tasks fuel i cfk0 := by
          cases cfkOpt with
          | none => exact .init i isSmall
          | some c =>
            dsimp only [cfk0]
            split
            · exact .init i isSmall
            · exact hcfk
        rcases hFast : checkCfkValTaskFast nEnv.ctx nEnv.natOpCount cfk0 isThm chkVal preA valPreA
            tLim hN hS hP tNO lps tyH valH expTyH expValH (natMin 4096 (natMax 256 fuel)) with ⟨cfk1, vFast⟩
        have hFast' := hFast
        dsimp only [cfk0] at hFast'
        erw [hFast'] at h
        dsimp only at h
        have hcfk1 : CfkOptStateProv nEnv.ctx nEnv.natOpCount nEnv.tasks fuel (i + 1) (some cfk1) :=
          .stepVal hiLt ht (Nat.lt_succ_self i) hcfk0 hFast
        have hFreshProv : CfkCacheProv nEnv.ctx nEnv.natOpCount nEnv.tasks
            (nativeWorkerCacheEmpty (if isSmall then 1 else 0)).limit
            (nativeWorkerCacheEmpty (if isSmall then 1 else 0)).cache :=
          cfkNativeWorkerCacheEmpty_prov nEnv.ctx nEnv.natOpCount nEnv.tasks (if isSmall then 1 else 0)
        cases hv : (vFast == acceptVerdict32) with
        | true =>
          simp only [hv, ↓reduceIte, Nat.beq_refl] at h
          have hvEq : vFast = acceptVerdict32 := (cfkS_beqU32_eq_true _ _).mp hv
          have hiAcc : CfkTaskAccepted nEnv.ctx nEnv.natOpCount nEnv.tasks fuel i :=
            Or.inr ⟨isThm, chkVal, preA, valPreA, cT, cV, tLim, hN, hS, hP, tNO,
              lps, tyH, valH, expTyH, expValH, cfk0, cfk1, ht, hcfk0, hvEq ▸ hFast⟩
          obtain ⟨hcfk', hnc', hrest⟩ :=
            checkCfkBatchLoop_sound isSmall nEnv hi fuel rem (i + 1) (checked + 1) (some cfk1) cfkOpt'
              (nativeWorkerCacheEmpty (if isSmall then 1 else 0)) nc'
              hcfk1 hFreshProv (by omega) (by omega) (by omega)
              (by rw [show checked + 1 + rem = checked + (rem + 1) by omega]; exact h)
          refine ⟨by rwa [show i + (rem + 1) = i + 1 + rem by omega], hnc', fun k hk1 hk2 => ?_⟩
          by_cases heq : k = i
          · exact heq ▸ hiAcc
          · exact hrest k (by omega) (by omega)
        | false =>
          simp only [hv, Bool.false_eq_true, ↓reduceIte] at h
          cases hSmallFuel : Nat.ble fuel (natMin 160 fuel) with
          | true =>
            simp only [hSmallFuel, ↓reduceIte, hEq1, Bool.false_eq_true] at h
            have hrEq : r1 = checked + (rem + 1) := congrArg Prod.fst h
            rcases hCases1 with h1 | hge
            · rw [h1] at hEq1; exact absurd hEq1 (by decide)
            · omega
          | false =>
            simp only [hSmallFuel, Bool.false_eq_true, ↓reduceIte] at h
            have hCases3 := nativeCheckBatchCached_one_cases nEnv
              (nativeWorkerCacheEmpty (if isSmall then 1 else 0)) hiLt fuel
            rcases hNat3 : nativeCheckBatchCached nEnv
                (nativeWorkerCacheEmpty (if isSmall then 1 else 0)) i (i + 1) fuel with ⟨r3, nc3⟩
            simp only [hNat3] at h hCases3
            cases hEq3 : Nat.beq r3 1 with
            | false =>
              simp only [hEq3, Bool.false_eq_true, ↓reduceIte] at h
              have hrEq : r3 = checked + (rem + 1) := congrArg Prod.fst h
              rcases hCases3 with h1 | hge
              · rw [h1] at hEq3; exact absurd hEq3 (by decide)
              · omega
            | true =>
              simp only [hEq3, ↓reduceIte] at h
              have hr3 : r3 = 1 := Nat.eq_of_beq_eq_true hEq3
              obtain ⟨hnc3, hAcc3⟩ := nativeCheckBatchCached_one_cfkSound hiLt hFreshProv (hr3 ▸ hNat3)
              obtain ⟨hcfk', hnc', hrest⟩ :=
                checkCfkBatchLoop_sound isSmall nEnv hi fuel rem (i + 1) (checked + 1) (some cfk1) cfkOpt' nc3 nc'
                  hcfk1 hnc3 (by omega) (by omega) (by omega)
                  (by rw [show checked + 1 + rem = checked + (rem + 1) by omega]; exact h)
              refine ⟨by rwa [show i + (rem + 1) = i + 1 + rem by omega], hnc', fun k hk1 hk2 => ?_⟩
              by_cases heq : k = i
              · exact heq ▸ Or.inl hAcc3
              · exact hrest k (by omega) (by omega)
    | indTask _ _ _ _ _ _ _ _ _ =>
      simp only [ht] at h
      have hCases := nativeCheckBatchCached_one_cases nEnv nc hiLt fuel
      rcases hNat : nativeCheckBatchCached nEnv nc i (i + 1) fuel with ⟨rNat, nc1⟩
      simp only [hNat] at h hCases
      cases hEq1 : Nat.beq rNat 1 with
      | false =>
        simp only [hEq1, Bool.false_eq_true, ↓reduceIte] at h
        have hrEq : rNat = checked + (rem + 1) := congrArg Prod.fst h
        rcases hCases with h1 | hge
        · rw [h1] at hEq1; exact absurd hEq1 (by decide)
        · omega
      | true =>
        simp only [hEq1, ↓reduceIte] at h
        have hr1 : rNat = 1 := Nat.eq_of_beq_eq_true hEq1
        obtain ⟨hnc1, hAcc1⟩ := nativeCheckBatchCached_one_cfkSound hiLt hnc (hr1 ▸ hNat)
        obtain ⟨hcfk', hnc', hrest⟩ :=
          checkCfkBatchLoop_sound isSmall nEnv hi fuel rem (i + 1) (checked + 1) cfkOpt cfkOpt' nc1 nc'
            (hcfk.mono (Nat.le_succ i)) hnc1 (by omega) (by omega) (by omega)
            (by rw [show checked + 1 + rem = checked + (rem + 1) by omega]; exact h)
        refine ⟨by rwa [show i + (rem + 1) = i + 1 + rem by omega], hnc', fun k hk1 hk2 => ?_⟩
        by_cases heq : k = i
        · exact heq ▸ Or.inl hAcc1
        · exact hrest k (by omega) (by omega)

/-! ## Section 7: Zero-Circularity `cfkEnvAtOfCtx`, `ConstOkCfk`, & `phaseATrace_replay_cfk_envModelT` -/

private theorem noLetE_of_letFree_noFvar :
    ∀ (e : Expr .anon), Ix.Kernel.Semantics.letFree e = true → e.hasFvar = false → NoLetE e
  | .bvar _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => trivial
  | .fvar _ _, _, hfv => by simp [Expr.hasFvar] at hfv
  | .app f a, hlf, hfv | .lam f a _, hlf, hfv | .forallE f a _, hlf, hfv => by
    simp only [Ix.Kernel.Semantics.letFree, Bool.and_eq_true] at hlf
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    exact ⟨noLetE_of_letFree_noFvar f hlf.1 hfv.1, noLetE_of_letFree_noFvar a hlf.2 hfv.2⟩
  | .letE _ _ _ _, hlf, _ => by simp [Ix.Kernel.Semantics.letFree] at hlf
  | .proj _ _ s, hlf, hfv => noLetE_of_letFree_noFvar s hlf hfv

private theorem letFree_of_noLetE :
    ∀ (e : Expr .anon), NoLetE e → Ix.Kernel.Semantics.letFree e = true
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ | .fvar _ _, _ => rfl
  | .app f a, ⟨h1, h2⟩ | .lam f a _, ⟨h1, h2⟩ | .forallE f a _, ⟨h1, h2⟩ => by
    simp only [Ix.Kernel.Semantics.letFree, letFree_of_noLetE f h1, letFree_of_noLetE a h2, Bool.and_self]
  | .letE _ _ _ _, h => False.elim h
  | .proj _ _ s, h => letFree_of_noLetE s h

private def ExprFvarsBelowShallow (d : Nat) : Expr .anon → Prop
  | .bvar _ | .sort _ | .const _ _ | .lit _ => True
  | .fvar idx _ => idx < d
  | .app f a | .lam f a _ | .forallE f a _ =>
      ExprFvarsBelowShallow d f ∧ ExprFvarsBelowShallow d a
  | .letE t v b _ =>
      ExprFvarsBelowShallow d t ∧ ExprFvarsBelowShallow d v ∧ ExprFvarsBelowShallow d b
  | .proj _ _ s => ExprFvarsBelowShallow d s

private theorem exprFvarsBelowShallow_abstract1 :
    ∀ (x : Expr .anon) (d k : Nat),
      ExprFvarsBelowShallow (d + 1) x → ExprFvarsBelowShallow d (x.abstract1 d k)
  | .bvar _, _, _, _ | .sort _, _, _, _ | .const _ _, _, _, _ | .lit _, _, _, _ => trivial
  | .fvar idx ty, d, k, h => by
    unfold Expr.abstract1
    by_cases hEq : idx = d
    · rw [cfkS_if_pos hEq]; trivial
    · rw [cfkS_if_neg hEq]; change idx < d; change idx < d + 1 at h; omega
  | .app f a, d, k, ⟨h1, h2⟩ =>
    ⟨exprFvarsBelowShallow_abstract1 f d k h1, exprFvarsBelowShallow_abstract1 a d k h2⟩
  | .lam t b _, d, k, ⟨h1, h2⟩ | .forallE t b _, d, k, ⟨h1, h2⟩ =>
    ⟨exprFvarsBelowShallow_abstract1 t d k h1, exprFvarsBelowShallow_abstract1 b d (k + 1) h2⟩
  | .letE t v b _, d, k, ⟨h1, h2, h3⟩ =>
    ⟨exprFvarsBelowShallow_abstract1 t d k h1, exprFvarsBelowShallow_abstract1 v d k h2,
     exprFvarsBelowShallow_abstract1 b d (k + 1) h3⟩
  | .proj _ _ s, d, k, h => exprFvarsBelowShallow_abstract1 s d k h

private theorem annot_fvarsBelowShallow :
    ∀ {d : Nat} {e e' : Expr .anon}, Annot d e e' → ExprFvarsBelowShallow d e'
  | _, _, _, .bvar | _, _, _, .sort | _, _, _, .const | _, _, _, .lit => trivial
  | _, _, _, .fvar h => h
  | _, _, _, .app hf ha => ⟨annot_fvarsBelowShallow hf, annot_fvarsBelowShallow ha⟩
  | _, _, _, .lam ht hb | _, _, _, .forallE ht hb =>
    ⟨annot_fvarsBelowShallow ht, exprFvarsBelowShallow_abstract1 _ _ 0 (annot_fvarsBelowShallow hb)⟩
  | _, _, _, .proj h => by unfold ExprFvarsBelowShallow; exact annot_fvarsBelowShallow h
  | _, _, _, .letE h | _, _, _, .letE' _ h => annot_fvarsBelowShallow h

private theorem not_hasFvar_of_fvarsBelowShallow_zero :
    ∀ (e : Expr .anon), ExprFvarsBelowShallow 0 e → e.hasFvar = false
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .fvar _ _, h => absurd h (Nat.not_lt_zero _)
  | .app f a, ⟨h1, h2⟩ | .lam f a _, ⟨h1, h2⟩ | .forallE f a _, ⟨h1, h2⟩ => by
    simp only [Expr.hasFvar, not_hasFvar_of_fvarsBelowShallow_zero f h1,
               not_hasFvar_of_fvarsBelowShallow_zero a h2, Bool.or_self]
  | .letE t v b _, ⟨h1, h2, h3⟩ => by
    simp only [Expr.hasFvar, not_hasFvar_of_fvarsBelowShallow_zero t h1,
               not_hasFvar_of_fvarsBelowShallow_zero v h2,
               not_hasFvar_of_fvarsBelowShallow_zero b h3, Bool.or_self]
  | .proj _ _ s, h => not_hasFvar_of_fvarsBelowShallow_zero s h

private theorem annot_zero_noLetE {e e' : Expr .anon} (h : Annot 0 e e') : NoLetE e' :=
  noLetE_of_letFree_noFvar e' (rules_annot_output_letFree h)
    (not_hasFvar_of_fvarsBelowShallow_zero e' (annot_fvarsBelowShallow h))

private theorem letFree_of_stripPis :
    ∀ (n : Nat) {e : Expr .anon} {pre : List (Expr .anon × BinderMeta)} {body : Expr .anon},
      Ix.Kernel.Semantics.letFree e = true → e.stripPis n = some (pre, body) →
      Ix.Kernel.Semantics.letFree body = true
  | 0, _, _, _, hlf, hsp => by simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hsp; exact hsp.2 ▸ hlf
  | n + 1, .forallE d b m, pre, body, hlf, hsp => by
    simp only [Ix.Kernel.Semantics.letFree, Bool.and_eq_true] at hlf
    simp only [Expr.stripPis, Option.map_eq_some_iff] at hsp
    obtain ⟨⟨pre', body'⟩, hsp', hEq⟩ := hsp
    cases hEq
    exact letFree_of_stripPis n hlf.2 hsp'
  | _ + 1, .bvar _, _, _, _, hsp | _ + 1, .fvar _ _, _, _, _, hsp | _ + 1, .sort _, _, _, _, hsp
  | _ + 1, .const _ _, _, _, _, hsp | _ + 1, .app _ _, _, _, _, hsp | _ + 1, .lam _ _ _, _, _, _, hsp
  | _ + 1, .letE _ _ _ _, _, _, _, hsp | _ + 1, .lit _, _, _, _, hsp | _ + 1, .proj _ _ _, _, _, _, hsp =>
    nomatch hsp

private theorem letFree_of_getAppArgs :
    ∀ {e : Expr .anon}, Ix.Kernel.Semantics.letFree e = true →
      ∀ a ∈ e.getAppArgs, Ix.Kernel.Semantics.letFree a = true
  | .app f a, hlf, x, hx => by
    simp only [Ix.Kernel.Semantics.letFree, Bool.and_eq_true] at hlf
    simp only [Expr.getAppArgs] at hx
    rcases List.mem_append.mp hx with hf | ha
    · exact letFree_of_getAppArgs hlf.1 x hf
    · rcases List.mem_singleton.mp ha with rfl; exact hlf.2
  | .bvar _, _, _, hx | .fvar _ _, _, _, hx | .sort _, _, _, hx | .const _ _, _, _, hx
  | .lam _ _ _, _, _, hx | .forallE _ _ _, _, _, hx | .letE _ _ _ _, _, _, hx
  | .lit _, _, _, hx | .proj _ _ _, _, _, hx => by simp [Expr.getAppArgs] at hx

private theorem letFree_of_liftLooseBVars (amt : Nat) :
    ∀ (e : Expr .anon) (cut : Nat),
      Ix.Kernel.Semantics.letFree (e.liftLooseBVars amt cut) = true →
      Ix.Kernel.Semantics.letFree e = true
  | .bvar _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .fvar _ _, _, h => h
  | .app f a, cut, h => by
    simp only [Expr.liftLooseBVars, Ix.Kernel.Semantics.letFree, Bool.and_eq_true] at h ⊢
    exact ⟨letFree_of_liftLooseBVars amt f cut h.1, letFree_of_liftLooseBVars amt a cut h.2⟩
  | .lam t b _, cut, h | .forallE t b _, cut, h => by
    simp only [Expr.liftLooseBVars, Ix.Kernel.Semantics.letFree, Bool.and_eq_true] at h ⊢
    exact ⟨letFree_of_liftLooseBVars amt t cut h.1, letFree_of_liftLooseBVars amt b (cut + 1) h.2⟩
  | .letE _ _ _ _, _, h => by simp [Expr.liftLooseBVars, Ix.Kernel.Semantics.letFree] at h
  | .proj _ _ s, cut, h => letFree_of_liftLooseBVars amt s cut h

private theorem letFree_of_projTele :
    ∀ (k : Nat) {b : Expr .anon},
      Ix.Kernel.Semantics.letFree (Ix.Kernel.projTele k b) = true →
      Ix.Kernel.Semantics.letFree b = true
  | 0, _, h => h
  | k + 1, _, h => by
    simp only [Ix.Kernel.projTele, Ix.Kernel.Semantics.letFree, Bool.and_eq_true] at h
    exact letFree_of_projTele k h.2

private theorem not_isConIxEmptyKey_of_not_isProjFnShape {k : Key .anon}
    (h : k.isProjFnShape = false) : ¬ isConIxEmptyKey k := by
  cases k with
  | role _ | id _ => intro hc; exact hc
  | aux outer inner =>
    cases inner with
    | projFn _ => simp [Key.isProjFnShape] at h
    | _ =>
      cases outer with
      | role _ | id _ => intro hc; exact hc
      | aux a0 tag0 =>
        cases a0 with
        | role _ | aux _ _ => intro hc; exact hc
        | id _ => cases tag0 <;> (intro hc; exact hc)

private theorem not_isConIxEmptyKey_projTableName (k : Key .anon) :
    ¬ isConIxEmptyKey (projTableName k) := by
  intro h; simp [projTableName, Ix.Kernel.auxKey, isConIxEmptyKey] at h

private theorem cfkS_exprNoEmptyKeys_of_constsResolve {env : Env .anon}
    (hne : ∀ c ∈ env.consts, ¬ isConIxEmptyKey c.name)
    {e : Expr .anon} (h : e.constsResolve env = true) (hfv : e.hasFvar = false) : ExprNoEmptyKeys e :=
  exprNoEmptyKeys_of_constsResolve (env := env) (fun k hk => by
    cases hf : env.find? k with
    | none => rw [hf] at hk; exact nomatch hk
    | some ci =>
      have hnm : ci.name = k := by unfold Env.find? at hf; simpa using List.find?_some hf
      exact hnm ▸ hne ci (List.mem_of_find?_eq_some hf)) h hfv

private theorem exprNoEmptyKeys_bvar0 : ExprNoEmptyKeys (.bvar 0) :=
  cfkS_exprNoEmptyKeys_of_constsResolve (env := Env.empty) (fun _ h => nomatch h) rfl rfl

/-- Per-constant syntactic well-formedness required by `StoreNoLetE`, `StoreClosed`,
`StoreNoEmptyKeys`, and `cfkEnvAtOfCtx` (`EnvExt.tables`). -/
def ConstOkCfk (ci : ConstantInfo .anon) : Prop :=
  NoLetE ci.toConstantVal.type ∧
  ci.toConstantVal.type.hasFvar = false ∧
  ¬ isConIxEmptyKey ci.name ∧
  ExprNoEmptyKeys ci.toConstantVal.type ∧
  (∀ cv caps, ci = .indInfo cv caps → ci.name.isProjFnShape = false) ∧
  (∀ cv v h, ci = .defnInfo cv v h → NoLetE v ∧ v.hasFvar = false ∧ ExprNoEmptyKeys v) ∧
  (∀ cv v, ci = .thmInfo cv v → ExprNoEmptyKeys v) ∧
  (∀ cv mI rP rules, ci = .recInfo cv mI rP rules → ∀ rl ∈ rules,
    NoLetE rl.rhs ∧ rl.rhs.hasFvar = false ∧ ExprNoEmptyKeys rl.rhs ∧ ¬ isConIxEmptyKey rl.ctor ∧
    ∀ lvls pins, rl.fire = .nested lvls pins → ∀ p ∈ pins, NoLetE p ∧ p.hasFvar = false ∧ ExprNoEmptyKeys p) ∧
  (∀ tbl, ci = .projInfo tbl →
    ¬ isConIxEmptyKey tbl.structName ∧ ¬ isConIxEmptyKey tbl.ctor ∧
    ∀ b ∈ tbl.bodies, NoLetE b ∧ b.hasFvar = false ∧ ExprNoEmptyKeys b)

/-- Minimal lightweight inductive invariant maintained along `PhaseATrace` alongside
`EnvModelTU` (discharged in a few lines per `PhaseAStep`!). -/
def ConstExtraOk (ci : ConstantInfo .anon) : Prop :=
  ¬ isConIxEmptyKey ci.name ∧
  (∀ cv caps, ci = .indInfo cv caps → ci.name.isProjFnShape = false) ∧
  (∀ cv v, ci = .thmInfo cv v → ExprNoEmptyKeys v) ∧
  (∀ tbl, ci = .projInfo tbl → ¬ isConIxEmptyKey tbl.structName ∧ ¬ isConIxEmptyKey tbl.ctor) ∧
  (∀ cv mI rP rules, ci = .recInfo cv mI rP rules → ∀ rl ∈ rules, rl.fire = .inert → NoLetE rl.rhs)

/-- Derive full `ConstOkCfk ci` for EVERY constant reachable via `envCtx.find? k = some ci`
directly from `EnvModelM V .verified envMod`, `EnvThmSub envCtx envMod`, `RecCtorsResolved envCtx`,
and `∀ c ∈ envCtx.consts, ConstExtraOk c`! -/
private theorem constOkCfk_of_envModel {V : Type w} [SetTheory V]
    {envCtx envMod : Env .anon}
    (mp : EnvModelM V .verified envMod)
    (hsub : EnvThmSub envCtx envMod)
    (hrc : RecCtorsResolved envCtx)
    (hex : ∀ c ∈ envCtx.consts, ConstExtraOk c)
    {k : Key .anon} {ci : ConstantInfo .anon}
    (hf : envCtx.find? k = some ci) : ConstOkCfk ci := by
  have hwf : EnvWF envCtx := hsub.envWF mp.base2.wf
  have hmem : ci ∈ envCtx.consts := List.mem_of_find?_eq_some hf
  have hcw := hwf ci hmem
  have hexC := hex ci hmem
  have hneAll : ∀ c ∈ envCtx.consts, ¬ isConIxEmptyKey c.name := fun c hc => (hex c hc).1
  have htyNoLet : NoLetE ci.toConstantVal.type := by
    obtain ⟨ci', hci'Find, hcvEq, _, _⟩ := hsub.find?_any_same_cv hf
    obtain ⟨ta, hta⟩ := mp.type_reads ci' (List.mem_of_find?_eq_some hci'Find) (fun _ => 0)
    have hlf := Ix.Kernel.Model.letFree_of_denoteMeta _ _ (Nat.lt_succ_self _) 0 ta hta
    exact noLetE_of_letFree_noFvar _ (hcvEq ▸ hlf) hcw.1
  refine ⟨htyNoLet, hcw.1, hexC.1, cfkS_exprNoEmptyKeys_of_constsResolve hneAll hcw.2.2.1 hcw.1, hexC.2.1,
    ?_, hexC.2.2.1, ?_, ?_⟩
  · intro cv v hint hEq; subst hEq
    have hdm := hcw.2.2.2.2.1 cv v hint rfl
    have hfMod := hsub.find?_nonThm hf rfl
    have hden := mp.defn_reads (fun _ => 0) cv v ⟨hint, List.mem_of_find?_eq_some hfMod⟩
    have hlf := Ix.Kernel.Model.letFree_of_denoteMeta _ _ (Nat.lt_succ_self _) 0 _ hden
    exact ⟨noLetE_of_letFree_noFvar _ hlf hdm.1, hdm.1, cfkS_exprNoEmptyKeys_of_constsResolve hneAll hdm.2.2.1 hdm.1⟩
  · intro cv mI rP rules hEq rl hrl; subst hEq
    have hrm := hcw.2.2.2.2.2.1 cv mI rP rules rfl rl hrl
    have hrhsNoLet : NoLetE rl.rhs := by
      cases hfr : rl.fire with
      | inert => exact hexC.2.2.2.2 cv mI rP rules rfl rl hrl hfr
      | plain =>
        have hfMod := hsub.find?_nonThm hf rfl
        have hlaw := mp.rec_rules (fun _ => 0) k cv mI rP rules hfMod rl hrl (by rw [hfr]; intro hc; cases hc)
        obtain ⟨Ra, hRa, _⟩ := hlaw.2 (cv.levelParams.map Level.param) (List.length_map ..)
        rw [instantiateLevelParams_param_self] at hRa
        exact noLetE_of_letFree_noFvar _ (Ix.Kernel.Model.letFree_of_denoteMeta _ _ (Nat.lt_succ_self _) 0 Ra hRa) hrm.1
      | nested lvls pins =>
        have hfMod := hsub.find?_nonThm hf rfl
        have hlaw := mp.rec_rules (fun _ => 0) k cv mI rP rules hfMod rl hrl (by rw [hfr]; intro hc; cases hc)
        obtain ⟨Ra, hRa, _⟩ := hlaw.2 (cv.levelParams.map Level.param) (List.length_map ..)
        rw [instantiateLevelParams_param_self] at hRa
        exact noLetE_of_letFree_noFvar _ (Ix.Kernel.Model.letFree_of_denoteMeta _ _ (Nat.lt_succ_self _) 0 Ra hRa) hrm.1
    have hctorNE : ¬ isConIxEmptyKey rl.ctor := by
      have hs := hrc _ hmem cv mI rP rules rfl rl hrl
      cases hfc : envCtx.find? rl.ctor with
      | none => rw [hfc] at hs; exact nomatch hs
      | some ciC =>
        have hnm : ciC.name = rl.ctor := by unfold Env.find? at hfc; simpa using List.find?_some hfc
        exact hnm ▸ hneAll ciC (List.mem_of_find?_eq_some hfc)
    refine ⟨hrhsNoLet, hrm.1, cfkS_exprNoEmptyKeys_of_constsResolve hneAll hrm.2.2.1 hrm.1, hctorNE, fun lvls pins hfire p hp => ?_⟩
    obtain ⟨_, _, hpinsWF, pre, dom, body, bm, D, hsp, _, hargs⟩ := hrm.2.2.2.2 lvls pins hfire
    have hpWF := hpinsWF p hp
    have hlfTy : Ix.Kernel.Semantics.letFree cv.type = true := letFree_of_noLetE _ htyNoLet
    have hlfForall := letFree_of_stripPis mI hlfTy hsp
    simp only [Ix.Kernel.Semantics.letFree, Bool.and_eq_true] at hlfForall
    have hmemArg : p.liftLooseBVars (mI - rP) 0 ∈ dom.getAppArgs := by
      rw [hargs]; exact List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
    have hlfLift := letFree_of_getAppArgs hlfForall.1 _ hmemArg
    exact ⟨noLetE_of_letFree_noFvar _ (letFree_of_liftLooseBVars (mI - rP) p 0 hlfLift) hpWF.1,
           hpWF.1, cfkS_exprNoEmptyKeys_of_constsResolve hneAll hpWF.2.2.1 hpWF.1⟩
  · intro tbl hEq; subst hEq
    obtain ⟨hsz, hbd⟩ := hcw.2.2.2.2.2.2.1 tbl rfl
    refine ⟨(hexC.2.2.2.1 tbl rfl).1, (hexC.2.2.2.1 tbl rfl).2, fun b hb => ?_⟩
    obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem hb
    have hbi := hbd i tbl.bodies[i] (by simp [hi])
    have hkEq : k = projTableName tbl.structName := by
      unfold Env.find? at hf; have hp := List.find?_some hf
      have h1 : projTableName tbl.structName = k := by simpa [ConstantInfo.name, ConstantInfo.toConstantVal] using hp
      exact h1.symm
    have hfMod : envMod.find? (projTableName tbl.structName) = some (.projInfo tbl) :=
      hsub.find?_nonThm (hkEq ▸ hf) rfl
    have hfpMod : envMod.findProj? tbl.structName i = some (tbl.entry i) := by
      unfold Env.findProj?; rw [hfMod]; dsimp only; rw [cfkS_if_pos (by omega)]
    have htw := mp.tower_ok (fun _ => 0) tbl.structName i (tbl.entry i) hfpMod
    obtain ⟨_, _, _, _, _, cvC, _, _, hLaws, _⟩ := htw
    obtain ⟨⟨Ta, hTa, _⟩, _⟩ := hLaws (tbl.levelParams.map Level.param) (List.length_map ..)
    have hbodyEq : (tbl.entry i).body = tbl.bodies[i] := by simp [ProjTable.entry, hi]
    have hlpEq : (tbl.entry i).levelParams = tbl.levelParams := rfl
    rw [hbodyEq, hlpEq, instantiateLevelParams_param_self] at hTa
    have hlfProj := Ix.Kernel.Model.letFree_of_denoteMeta _ _ (Nat.lt_succ_self _) 0 Ta hTa
    exact ⟨noLetE_of_letFree_noFvar _ (letFree_of_projTele _ hlfProj) hbi.1,
           hbi.1, cfkS_exprNoEmptyKeys_of_constsResolve hneAll hbi.2.2.1 hbi.1⟩

private theorem constExtraOk_of_basisDecl {env env' : Env .anon} {kind : BasisKind}
    (hex : ∀ c ∈ env.consts, ConstExtraOk c) (hb : DeclBasisRun env kind env') :
    ∀ c ∈ env'.consts, ConstExtraOk c := by
  have hStep : ∀ {env1 env2 : Env .anon} {ds : List (ConstantInfo .anon)},
      (∀ c ∈ env1.consts, ConstExtraOk c) →
      (∀ c ∈ ds, ConstExtraOk c) →
      BasisInstallRun env1 ds env2 →
      ∀ c ∈ env2.consts, ConstExtraOk c := by
    intro env1 env2 ds h1 hds hbi
    induction ds generalizing env1 with
    | nil => cases hbi; exact h1
    | cons ci rest ih =>
      obtain ⟨_, hrest⟩ := hbi
      exact ih (fun c hc => by
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact hds _ List.mem_cons_self
        · exact h1 c hc') (fun c hc => hds c (List.mem_cons_of_mem _ hc)) hrest
  refine hStep hex ?_ hb.2
  have hMkRole : ∀ (ci : ConstantInfo .anon),
      (∃ r : Role, ci.name = .role r) →
      (∀ cv v, ci = .thmInfo cv v → False) →
      (∀ tbl, ci = .projInfo tbl → False) →
      (∀ cv mI rP rules, ci = .recInfo cv mI rP rules →
        rules.all (fun rl => Ix.Kernel.Semantics.letFree rl.rhs && !rl.rhs.hasFvar) = true) →
      ConstExtraOk ci := by
    intro ci ⟨r, hr⟩ hnt hnp hnr
    refine ⟨by rw [hr]; intro hc; exact hc,
      fun cv caps _ => by rw [hr]; rfl,
      fun cv v hEq => False.elim (hnt cv v hEq),
      fun tbl hEq => False.elim (hnp tbl hEq),
      fun cv mI rP rules hEq rl hrl _ => by
        have ha := List.all_eq_true.mp (hnr cv mI rP rules hEq) rl hrl
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at ha
        exact noLetE_of_letFree_noFvar _ ha.1 ha.2⟩
  cases kind with
  | eqK =>
    intro c hc; simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact hMkRole _ ⟨.eq, rfl⟩ (fun _ _ h => nomatch h) (fun _ h => nomatch h) (fun _ _ _ _ h => nomatch h)
    · exact hMkRole _ ⟨.eqRefl, rfl⟩ (fun _ _ h => nomatch h) (fun _ h => nomatch h) (fun _ _ _ _ h => nomatch h)
    · exact hMkRole _ ⟨.eqRec, rfl⟩ (fun _ _ h => nomatch h) (fun _ h => nomatch h) (fun _ _ _ _ h => by cases h; decide)
  | natK =>
    intro c hc; simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact hMkRole _ ⟨.nat, rfl⟩ (fun _ _ h => nomatch h) (fun _ h => nomatch h) (fun _ _ _ _ h => nomatch h)
    · exact hMkRole _ ⟨.natZero, rfl⟩ (fun _ _ h => nomatch h) (fun _ h => nomatch h) (fun _ _ _ _ h => nomatch h)
    · exact hMkRole _ ⟨.natSucc, rfl⟩ (fun _ _ h => nomatch h) (fun _ h => nomatch h) (fun _ _ _ _ h => nomatch h)
    · exact hMkRole _ ⟨.natRec, rfl⟩ (fun _ _ h => nomatch h) (fun _ h => nomatch h) (fun _ _ _ _ h => by cases h; decide)
  | punitK =>
    intro c hc; simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact hMkRole _ ⟨.punit, rfl⟩ (fun _ _ h => nomatch h) (fun _ h => nomatch h) (fun _ _ _ _ h => nomatch h)
    · exact hMkRole _ ⟨.punitUnit, rfl⟩ (fun _ _ h => nomatch h) (fun _ h => nomatch h) (fun _ _ _ _ h => nomatch h)
    · exact hMkRole _ ⟨.punitRec, rfl⟩ (fun _ _ h => nomatch h) (fun _ h => nomatch h) (fun _ _ _ _ h => by cases h; decide)
  | emptyK =>
    intro c hc; simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hMkRole _ ⟨.empty, rfl⟩ (fun _ _ h => nomatch h) (fun _ h => nomatch h) (fun _ _ _ _ h => nomatch h)
    · exact hMkRole _ ⟨.emptyRec, rfl⟩ (fun _ _ h => nomatch h) (fun _ h => nomatch h) (fun _ _ _ _ h => by cases h; decide)
  | falseK =>
    intro c hc; simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hMkRole _ ⟨.false, rfl⟩ (fun _ _ h => nomatch h) (fun _ h => nomatch h) (fun _ _ _ _ h => nomatch h)
    · exact hMkRole _ ⟨.falseRec, rfl⟩ (fun _ _ h => nomatch h) (fun _ h => nomatch h) (fun _ _ _ _ h => by cases h; decide)
  | quotK =>
    intro c hc; simp only [BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact hMkRole _ ⟨.quot, rfl⟩ (fun _ _ h => nomatch h) (fun _ h => nomatch h) (fun _ _ _ _ h => nomatch h)
    · exact hMkRole _ ⟨.quotMk, rfl⟩ (fun _ _ h => nomatch h) (fun _ h => nomatch h) (fun _ _ _ _ h => nomatch h)
    · exact hMkRole _ ⟨.quotLift, rfl⟩ (fun _ _ h => nomatch h) (fun _ h => nomatch h) (fun _ _ _ _ h => by cases h; decide)
    · exact hMkRole _ ⟨.quotInd, rfl⟩ (fun _ _ h => nomatch h) (fun _ h => nomatch h) (fun _ _ _ _ h => by cases h; decide)
    · exact hMkRole _ ⟨.quotSound, rfl⟩ (fun _ _ h => nomatch h) (fun _ h => nomatch h) (fun _ _ _ _ h => nomatch h)

private theorem mem_sumRules_rhs {find? : Key .anon → Option (ConstantInfo .anon)}
    {recName : Key .anon} {nP mI rP : Nat} {recTy : Expr .anon} :
    ∀ {cs : List (ConstantVal .anon × Nat)} {rhss : List (Expr .anon)} {rl : RecRule .anon},
      rl ∈ sumRules find? recName nP mI rP recTy cs rhss → rl.rhs ∈ rhss
  | [], _, _, h => by simp [sumRules] at h
  | _ :: _, [], _, h => by simp [sumRules] at h
  | _ :: cs, rhs :: rhss, rl, h => by
    simp only [sumRules, List.mem_cons] at h
    rcases h with rfl | h'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_sumRules_rhs h')

private theorem mem_tgtStoredRules_rhs {find? : Key .anon → Option (ConstantInfo .anon)}
    {resolves : Expr .anon → Bool} {cv : ConstantVal .anon} {mI rP : Nat}
    {M : TargetMajor .anon} {rhss : List (Expr .anon)} {rl : RecRule .anon}
    (h : rl ∈ tgtStoredRules find? resolves cv mI rP M rhss) : rl.rhs ∈ rhss := by
  unfold tgtStoredRules at h
  cases hm : M.member with
  | some _ => rw [hm] at h; exact mem_sumRules_rhs h
  | none =>
    rw [hm] at h
    obtain ⟨rl0, hrl0, rfl⟩ := List.mem_map.mp h
    exact mem_sumRules_rhs (rl := rl0) hrl0

private theorem constExtraOk_of_declUniformRunJ {J : Judgements .anon}
    {W : Env .anon → Nat → Expr .anon → Expr .anon → Prop}
    (hAnnot : ∀ {env d e e'}, J.annot env d e e' → Annot d e e')
    {env env' : Env .anon} {block : List (ConstantInfo .anon)} {nP : Nat}
    (hex : ∀ c ∈ env.consts, ConstExtraOk c)
    (hu : DeclUniformRunJ J W env block nP env') :
    ∀ c ∈ env'.consts, ConstExtraOk c := by
  obtain ⟨w, hw⟩ := hu
  have hpMemEq : w.p₁.members = w.p₀.members := by rw [hw.inds_ok.head_sort]; rfl
  -- 1. Inds (`w.env₁ = consBlockInds w.p₁ ... w.cvTas 0 env`)
  have hCvTaShape : ∀ cvTa ∈ w.cvTas, cvTa.name.isProjFnShape = false := by
    intro cvTa hmem
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
    have hmi : i < w.p₀.members.length := by rw [← hw.inds_ok.len_eq]; exact hi
    have hsi : i < w.sorts.length := by rw [hw.inds_ok.sorts_len]; exact hmi
    obtain ⟨_, _, ⟨_, hcvr, hEq⟩, _, _⟩ :=
      hw.inds_ok.members_ok i w.p₀.members[i] w.cvTas[i] w.sorts[i]
        (by simp [hmi]) (by simp [hi]) (by simp [hsi])
    have hnm : w.cvTas[i].name = w.p₀.members[i].cvT.name := by rw [hEq]
    rw [hnm]; exact hcvr.2.2.1
  have hInds : ∀ c ∈ w.env₁.consts, ConstExtraOk c := by
    have hgo : ∀ (cvTas : List (ConstantVal .anon)) (i : Nat) (e : Env .anon),
        (∀ c ∈ e.consts, ConstExtraOk c) →
        (∀ cv ∈ cvTas, cv.name.isProjFnShape = false) →
        ∀ c ∈ (consBlockInds w.p₁ (Ix.Kernel.blockRawRec w.p₀) cvTas i e).consts, ConstExtraOk c := by
      intro cvTas; induction cvTas with
      | nil => intro _ e he _; exact he
      | cons cv rest ih =>
        intro i e he hsh
        unfold consBlockInds
        refine ih (i + 1) _ (fun c hc => ?_) (fun x hx => hsh x (List.mem_cons_of_mem _ hx))
        rcases List.mem_cons.mp hc with rfl | hc'
        · have hsh0 := hsh cv List.mem_cons_self
          exact ⟨not_isConIxEmptyKey_of_not_isProjFnShape hsh0, (fun _ _ _ => hsh0),
            (fun _ _ h => nomatch h), (fun _ h => nomatch h), (fun _ _ _ _ h => nomatch h)⟩
        · exact he c hc'
    rw [hw.inds_ok.env_eq]; exact hgo w.cvTas 0 env hex hCvTaShape
  -- 2. Ctors (`envC = consBlockCtors w.p₁.nP w.ctorsAs w.env₁`)
  have hCtorShape : ∀ (mi : Nat) (csA : List (ConstantVal .anon × Nat)),
      w.ctorsAs[mi]? = some csA → ∀ cA ∈ csA, cA.1.name.isProjFnShape = false := by
    intro mi csA hcs cA hcA
    have hmi : mi < w.ctorsAs.length := by
      cases hlt : Nat.blt mi w.ctorsAs.length with
      | true => exact Nat.le_of_ble_eq_true (by simpa [Nat.blt] using hlt)
      | false =>
        have hge : w.ctorsAs.length ≤ mi := by
          apply Classical.byContradiction; intro h; exact Bool.noConfusion (hlt.symm.trans (Nat.ble_eq_true_of_le (by omega)))
        rw [List.getElem?_eq_none hge] at hcs; exact nomatch hcs
    have hml : mi < w.p₁.members.length := by rw [← hw.ctors_ok.1]; exact hmi
    have hcl : mi < w.cvTas.length := by rw [hw.inds_ok.len_eq, ← hpMemEq]; exact hml
    have hsl : mi < w.sortsss.length := by rw [hw.ctors_ok.2.1]; exact hml
    obtain ⟨hl1, hl2, hall⟩ := hw.ctors_ok.2.2 mi w.p₁.members[mi] w.cvTas[mi] csA w.sortsss[mi]
      (by simp [hml]) (by simp [hcl]) hcs (by simp [hsl])
    obtain ⟨ci, hci, rfl⟩ := List.getElem_of_mem hcA
    have hcm : ci < w.p₁.members[mi].ctors.length := by omega
    have hcs' : ci < w.sortsss[mi].length := by omega
    obtain ⟨_, _, _, ⟨⟨_, hcvr, hEq⟩, _⟩⟩ := hall ci w.p₁.members[mi].ctors[ci] csA[ci] w.sortsss[mi][ci]
      (by simp [hcm]) (by simp [hci]) (by simp [hcs'])
    have hnm : csA[ci].1.name = w.p₁.members[mi].ctors[ci].1.name := by rw [hEq]
    rw [hnm]; exact hcvr.2.2.1
  let envC := consBlockCtors w.p₁.nP w.ctorsAs w.env₁
  have hCtors : ∀ c ∈ envC.consts, ConstExtraOk c := by
    have hgs : ∀ (cs : List (ConstantVal .anon × Nat)) (e : Env .anon),
        (∀ c ∈ e.consts, ConstExtraOk c) → (∀ cA ∈ cs, cA.1.name.isProjFnShape = false) →
        ∀ c ∈ (Ix.Kernel.consSumCtors w.p₁.nP cs e).consts, ConstExtraOk c := by
      intro cs; induction cs with
      | nil => intro e he _; exact he
      | cons cA rest ih =>
        intro e he hsh; unfold Ix.Kernel.consSumCtors
        refine ih _ (fun c hc => ?_) (fun x hx => hsh x (List.mem_cons_of_mem _ hx))
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact ⟨not_isConIxEmptyKey_of_not_isProjFnShape (hsh cA List.mem_cons_self),
            (fun _ _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ h => nomatch h), (fun _ _ _ _ h => nomatch h)⟩
        · exact he c hc'
    have hgb : ∀ (css : List (List (ConstantVal .anon × Nat))) (e : Env .anon),
        (∀ c ∈ e.consts, ConstExtraOk c) →
        (∀ cs ∈ css, ∀ cA ∈ cs, cA.1.name.isProjFnShape = false) →
        ∀ c ∈ (consBlockCtors w.p₁.nP css e).consts, ConstExtraOk c := by
      intro css; induction css with
      | nil => intro e he _; exact he
      | cons cs rest ih =>
        intro e he hsh; unfold consBlockCtors
        exact ih _ (hgs cs e he (hsh cs List.mem_cons_self))
          (fun cs' hcs' => hsh cs' (List.mem_cons_of_mem _ hcs'))
    refine hgb w.ctorsAs w.env₁ hInds (fun cs hcs => ?_)
    obtain ⟨mi, hmi, rfl⟩ := List.getElem_of_mem hcs
    exact hCtorShape mi w.ctorsAs[mi] (by simp [hmi])
  -- 3. Recs (`envR = consBlockRecsT envC.find? ... w.p₁ 0 w.out envC`)
  let envR := consBlockRecsT envC.find? (fun e => e.constsResolve envC) w.p₁ 0 w.out envC
  have hOutOk : ∀ entry ∈ w.out,
      entry.1.name.isProjFnShape = false ∧ ∀ rhs ∈ entry.2.2, NoLetE rhs := by
    intro entry hmem
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
    have hRecsLen : i < w.p₁.recs.length := by rw [← hw.recs_ok.gen.out_len]; exact hi
    have hCvGsLen : i < w.cvGs.length := by rw [hw.recs_ok.gen.cvGs_len]; exact hRecsLen
    have hCvRisLen : i < w.cvRis.length := by rw [hw.recs_ok.gen.cvRis_len]; exact hRecsLen
    have hClsLen : i < w.rd.recCls.length := by rw [hw.recs_ok.gen.recCls_len]; exact hRecsLen
    obtain ⟨h1, _, h3, hall⟩ := hw.recs_ok.gen.out_ok i w.cvGs[i] w.rd.recCls[i] w.out[i]
      (by simp [hCvGsLen]) (by simp [hClsLen]) (by simp [hi])
    obtain ⟨_, _, _, _, _, ⟨_, hcvr, hEqG⟩, _, _, _⟩ :=
      hw.recs_ok.gen.recTys_ok i w.p₁.recs[i] w.cvRis[i] w.rd.recCls[i] w.cvGs[i]
        (by simp [hRecsLen]) (by simp [hCvRisLen]) (by simp [hClsLen]) (by simp [hCvGsLen])
    have hnmG : w.cvGs[i].name = w.p₁.recs[i].cvR.name := by rw [hEqG]
    refine ⟨by rw [h1, hnmG]; exact hcvr.2.2.1, fun rhs hrhs => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrhs
    have hxj : j < (w.g.ctors.getD w.rd.recCls[i] []).length := by omega
    obtain ⟨gen, _, _, _, hAnn, _⟩ := hall j (w.g.ctors.getD w.rd.recCls[i] [])[j] w.out[i].2.2[j]
      (by simp) (by simp [hj])
    exact annot_zero_noLetE (hAnnot hAnn)
  have hRecs : ∀ c ∈ envR.consts, ConstExtraOk c := by
    have hgr : ∀ (m : Nat) (out : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))) (e : Env .anon),
        (∀ c ∈ e.consts, ConstExtraOk c) →
        (∀ entry ∈ out, entry.1.name.isProjFnShape = false ∧ ∀ rhs ∈ entry.2.2, NoLetE rhs) →
        ∀ c ∈ (consBlockRecsT envC.find? (fun e => e.constsResolve envC) w.p₁ m out e).consts, ConstExtraOk c := by
      intro m out; induction out generalizing m with
      | nil => intro e he _; exact he
      | cons entry rest ih =>
        intro e he ho; rcases entry with ⟨cv, M, rhss⟩
        unfold consBlockRecsT
        have h0 := ho (cv, M, rhss) List.mem_cons_self
        refine ih (m + 1) _ (fun c hc => ?_) (fun x hx => ho x (List.mem_cons_of_mem _ hx))
        rcases List.mem_cons.mp hc with rfl | hc'
        · refine ⟨not_isConIxEmptyKey_of_not_isProjFnShape h0.1,
            (fun _ _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ h => nomatch h),
            (fun _ _ _ _ hEq rl hrl _ => ?_)⟩
          cases hEq
          exact h0.2 rl.rhs (mem_tgtStoredRules_rhs hrl)
        · exact he c hc'
    exact hgr 0 w.out envC hCtors hOutOk
  -- 4. Tables (`BlockTablesRunJ`)
  have hTbls : ∀ {xs : List (MemberShape .anon × List (ConstantVal .anon × Nat) × List (List Level))}
      {e1 e2 : Env .anon},
      (∀ c ∈ e1.consts, ConstExtraOk c) →
      (∀ item ∈ xs, item.1.cvT.name.isProjFnShape = false ∧ ∀ cA ∈ item.2.1, cA.1.name.isProjFnShape = false) →
      BlockTablesRunJ w.p₁ xs e1 e2 →
      ∀ c ∈ e2.consts, ConstExtraOk c := by
    intro xs e1 e2 he1 hxs ht
    induction ht with
    | nil => exact he1
    | @cons_table ms cA sorts rest envT envT' bodies _ _ _ _ _ _ _ ih =>
      have h0 := hxs (ms, [cA], [sorts]) List.mem_cons_self
      refine ih (fun c hc => ?_) (fun x hx => hxs x (List.mem_cons_of_mem _ hx))
      rcases List.mem_cons.mp hc with rfl | hc'
      · refine ⟨not_isConIxEmptyKey_projTableName _,
          (fun _ _ h => nomatch h), (fun _ _ h => nomatch h),
          (fun tbl hEq => by
            cases hEq
            exact ⟨not_isConIxEmptyKey_of_not_isProjFnShape h0.1,
                   not_isConIxEmptyKey_of_not_isProjFnShape (h0.2 cA List.mem_cons_self)⟩),
          (fun _ _ _ _ h => nomatch h)⟩
      · exact he1 c hc'
    | cons_skip _ _ ih => exact ih he1 (fun x hx => hxs x (List.mem_cons_of_mem _ hx))
  refine hTbls hRecs ?_ hw.tables_ok
  intro item hmem
  obtain ⟨mi, hmi, rfl⟩ := List.getElem_of_mem hmem
  have hml : mi < w.p₁.members.length := by
    simp only [List.length_zip] at hmi; omega
  have hml0 : mi < w.p₀.members.length := by rw [← hpMemEq]; exact hml
  have hcl : mi < w.ctorsAs.length := by rw [hw.ctors_ok.1]; exact hml
  have hsl : mi < w.sortsss.length := by rw [hw.ctors_ok.2.1]; exact hml
  have hget : (w.p₁.members.zip (w.ctorsAs.zip w.sortsss))[mi] =
      (w.p₁.members[mi], w.ctorsAs[mi], w.sortsss[mi]) := by
    simp [List.getElem_zip]
  rw [hget]
  have hcvl : mi < w.cvTas.length := by rw [hw.inds_ok.len_eq]; exact hml0
  have hs0l : mi < w.sorts.length := by rw [hw.inds_ok.sorts_len]; exact hml0
  obtain ⟨_, _, ⟨_, hcvr, _⟩, _, _⟩ :=
    hw.inds_ok.members_ok mi w.p₀.members[mi] w.cvTas[mi] w.sorts[mi]
      (by simp [hml0]) (by simp [hcvl]) (by simp [hs0l])
  have hmemEq : w.p₁.members[mi] = w.p₀.members[mi] := by simp [hpMemEq]
  exact ⟨by rw [hmemEq]; exact hcvr.2.2.1, hCtorShape mi w.ctorsAs[mi] (by simp [hcl])⟩

private theorem constExtraOk_of_declRunJ {env env' : Env .anon} {d : Declaration .anon}
    (hex : ∀ c ∈ env.consts, ConstExtraOk c)
    (hr : DeclRunJ rulesJ (DeclUniformRunJ rulesJ Red env) env d env') :
    ∀ c ∈ env'.consts, ConstExtraOk c := by
  have hneAll : ∀ c ∈ env.consts, ¬ isConIxEmptyKey c.name := fun c hc => (hex c hc).1
  cases d with
  | defnDecl cv val hint =>
    obtain ⟨ty', val', hcv, _, rfl, _, _⟩ := hr
    intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
    · exact ⟨not_isConIxEmptyKey_of_not_isProjFnShape hcv.2.2.1,
        (fun _ _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ h => nomatch h), (fun _ _ _ _ h => nomatch h)⟩
    · exact hex c hc'
  | thmDecl cv val =>
    obtain ⟨ty', val', hcv, _, hvf, rfl⟩ := hr
    intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
    · exact ⟨not_isConIxEmptyKey_of_not_isProjFnShape hcv.2.2.1,
        (fun _ _ h => nomatch h),
        (fun _ _ hEq => by
          cases hEq
          exact cfkS_exprNoEmptyKeys_of_constsResolve hneAll hvf.2.2.2.2.1
            (not_hasFvar_of_fvarsBelowShallow_zero _ (annot_fvarsBelowShallow hvf.2.2.1))),
        (fun _ h => nomatch h), (fun _ _ _ _ h => nomatch h)⟩
    · exact hex c hc'
  | opaqueDecl cv val =>
    obtain ⟨ty', val', hcv, _, rfl⟩ := hr
    intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
    · exact ⟨not_isConIxEmptyKey_of_not_isProjFnShape hcv.2.2.1,
        (fun _ _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ h => nomatch h), (fun _ _ _ _ h => nomatch h)⟩
    · exact hex c hc'
  | axiomDecl cv =>
    rcases hr with ⟨_, rfl⟩ | ⟨ty', hcv, harm⟩
    · exact hex
    · rcases harm with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩
      · intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
        · exact ⟨not_isConIxEmptyKey_of_not_isProjFnShape hcv.2.2.1,
            (fun _ _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ h => nomatch h), (fun _ _ _ _ h => nomatch h)⟩
        · exact hex c hc'
      · exact hex
  | basisDecl kind => exact constExtraOk_of_basisDecl hex hr
  | quotDecl k _ =>
    cases k with
    | type => exact constExtraOk_of_basisDecl hex hr
    | ctor | lift | ind | sound => exact hr ▸ hex
  | indDecl block nP =>
    simp only [DeclRunJ] at hr
    cases hpin : Ix.Kernel.basisPinHit block with
    | some kind => rw [hpin] at hr; exact constExtraOk_of_basisDecl hex hr
    | none => rw [hpin] at hr; exact constExtraOk_of_declUniformRunJ id hex hr

/-! ### Zero-Circularity Prefix Timeline `cfkEnvAtOfCtx` -/

/-- Slot `s` (`1 ≤ s < 2^32`) of `ctx` holds primary constant `(k, hci)` satisfying `ConstOkCfk`. -/
def CfkPrimaryAt (ctx : FinalHEnv .anon) (s : Nat) (k : Key .anon) (hci : HConstInfo .anon) : Prop :=
  1 ≤ s ∧ s < 2 ^ 32 ∧ ctx.findSlot? k = some (UInt32.ofNat s, hci) ∧
  hci.name = k ∧ ConstOkCfk hci.toConstInfo

/-- `k = projTableName sn` stored at slot `s` is co-emitted at the earlier inductive slot `s0 < s`
so `EnvExt.tables` holds unconditionally at every prefix `lim : UInt32`! -/
def CfkIsShifted (ctx : FinalHEnv .anon) (s : Nat) (k : Key .anon) : Prop :=
  ∃ sn s0 cv0 caps0, k = projTableName sn ∧ CfkPrimaryAt ctx s0 sn (.indInfo cv0 caps0) ∧ s0 < s

/-- Secondary projection table co-emitted at inductive slot `s` of `k`. -/
def CfkSecondaryOf (ctx : FinalHEnv .anon) (s : Nat) (k : Key .anon) (hciP : HConstInfo .anon) : Prop :=
  (∃ cv0 caps0, CfkPrimaryAt ctx s k (.indInfo cv0 caps0)) ∧
  ∃ pSlot : UInt32, ctx.findSlot? (projTableName k) = some (pSlot, hciP) ∧
    s < pSlot.toNat ∧ hciP.name = projTableName k ∧ ConstOkCfk hciP.toConstInfo

/-- Noncomputable list of constants emitted at slot `s` of `ctx`. -/
noncomputable def cfkSlotItems (ctx : FinalHEnv .anon) (s : Nat) : List (ConstantInfo .anon) :=
  open Classical in
  if h : ∃ k hci, CfkPrimaryAt ctx s k hci then
    let k := Classical.choose h
    let hci := Classical.choose (Classical.choose_spec h)
    let pItem : List (ConstantInfo .anon) :=
      if CfkIsShifted ctx s k then [] else [hci.toConstInfo]
    let sItem : List (ConstantInfo .anon) :=
      if hs : ∃ hciP, CfkSecondaryOf ctx s k hciP then
        [(Classical.choose hs).toConstInfo]
      else []
    pItem ++ sItem
  else []

/-- Fixed logical prefix timeline derived solely from final `PhaseAEnv.ctx`:
unconditionally satisfies `EnvExt`, `StoreNoLetE`, `StoreClosed`, and `StoreNoEmptyKeys`
at EVERY `lim : UInt32`! -/
noncomputable def cfkEnvAtOfCtx (ctx : FinalHEnv .anon) (lim : UInt32) : Env .anon :=
  ⟨(List.range lim.toNat).flatMap (fun i => cfkSlotItems ctx (i + 1))⟩

private theorem cfkPrimaryAt_unique {ctx : FinalHEnv .anon} (hshape : FinalHEnvShapeInv ctx)
    {s : Nat} {k₁ k₂ : Key .anon} {hci₁ hci₂ : HConstInfo .anon}
    (h1 : CfkPrimaryAt ctx s k₁ hci₁) (h2 : CfkPrimaryAt ctx s k₂ hci₂) :
    k₁ = k₂ ∧ hci₁ = hci₂ := by
  have hk : k₁ = k₂ := hshape.unique k₁ k₂ _ _ h1.2.2.1 h2.2.2.1 rfl
  subst hk
  have h2f := h2.2.2.1
  rw [h1.2.2.1] at h2f
  have hp := Option.some.inj h2f
  exact ⟨rfl, (Prod.mk.inj hp).2⟩

private theorem cfkSlotItems_mem_spec {ctx : FinalHEnv .anon} {s : Nat} {ci : ConstantInfo .anon}
    (hmem : ci ∈ cfkSlotItems ctx s) :
    ConstOkCfk ci ∧
    ((∃ hci, CfkPrimaryAt ctx s ci.name hci ∧ ¬ CfkIsShifted ctx s ci.name ∧ ci = hci.toConstInfo) ∨
     (∃ k hciP, ci.name = projTableName k ∧ CfkSecondaryOf ctx s k hciP ∧ ci = hciP.toConstInfo)) := by
  unfold cfkSlotItems at hmem
  dsimp only at hmem
  split at hmem
  · next h =>
    have hp := Classical.choose_spec (Classical.choose_spec h)
    rcases List.mem_append.mp hmem with hmP | hmS
    · split at hmP
      · cases hmP
      · next hns =>
        rcases List.mem_singleton.mp hmP with rfl
        have hnm : (Classical.choose (Classical.choose_spec h)).toConstInfo.name = Classical.choose h := by
          rw [hConstInfo_toConstInfo_name]; exact hp.2.2.2.1
        exact ⟨hp.2.2.2.2, Or.inl ⟨_, hnm.symm ▸ hp, hnm.symm ▸ hns, rfl⟩⟩
    · split at hmS
      · next hs =>
        rcases List.mem_singleton.mp hmS with rfl
        have hsec := Classical.choose_spec hs
        have ⟨_, pSlot, _, _, hnmP, hokP⟩ := hsec
        have hnm : (Classical.choose hs).toConstInfo.name = projTableName (Classical.choose h) := by
          rw [hConstInfo_toConstInfo_name]; exact hnmP
        exact ⟨hokP, Or.inr ⟨Classical.choose h, Classical.choose hs, hnm, hsec, rfl⟩⟩
      · cases hmS
  · cases hmem

private theorem cfkEnvAtOfCtx_mem_spec {ctx : FinalHEnv .anon} {lim : UInt32} {ci : ConstantInfo .anon}
    (hmem : ci ∈ (cfkEnvAtOfCtx ctx lim).consts) :
    ConstOkCfk ci ∧
    ∃ (slot : UInt32) (hci : HConstInfo .anon),
      ctx.findSlot? ci.name = some (slot, hci) ∧ ci = hci.toConstInfo ∧
      ∃ s, 1 ≤ s ∧ s ≤ lim.toNat ∧ ci ∈ cfkSlotItems ctx s := by
  unfold cfkEnvAtOfCtx at hmem
  obtain ⟨i, hi, hci⟩ := List.mem_flatMap.mp hmem
  have hilt : i < lim.toNat := List.mem_range.mp hi
  obtain ⟨hok, hcase⟩ := cfkSlotItems_mem_spec hci
  refine ⟨hok, ?_⟩
  rcases hcase with ⟨hci0, hp, _, rfl⟩ | ⟨k, hciP, hnm, ⟨_, pSlot, hfsP, _, _, _⟩, rfl⟩
  · exact ⟨UInt32.ofNat (i + 1), hci0, hp.2.2.1, rfl, i + 1, by omega, by omega, hci⟩
  · exact ⟨pSlot, hciP, hnm ▸ hfsP, rfl, i + 1, by omega, by omega, hci⟩

private theorem cfkEnvAtOfCtx_envExt {ctx : FinalHEnv .anon} (_hshape : FinalHEnvShapeInv ctx)
    {l₁ l₂ : UInt32} (hle : l₁.toNat ≤ l₂.toNat) :
    EnvExt (cfkEnvAtOfCtx ctx l₁) (cfkEnvAtOfCtx ctx l₂) := by
  have hRange : List.range l₂.toNat =
      List.range l₁.toNat ++ (List.range (l₂.toNat - l₁.toNat)).map (fun j => l₁.toNat + j) := by
    have hEq : l₂.toNat = l₁.toNat + (l₂.toNat - l₁.toNat) := by omega
    conv => lhs; rw [hEq]
    rw [List.range_add]
  have hApp : (cfkEnvAtOfCtx ctx l₂).consts =
      (cfkEnvAtOfCtx ctx l₁).consts ++
      ((List.range (l₂.toNat - l₁.toNat)).map (fun j => l₁.toNat + j)).flatMap (fun i => cfkSlotItems ctx (i + 1)) := by
    unfold cfkEnvAtOfCtx; rw [hRange, List.flatMap_append]
  refine ⟨fun {k c} hf => ?_, fun {T cv caps} hT => ?_⟩
  · unfold Env.find? at hf ⊢
    rw [hApp, List.find?_append, hf]; rfl
  · cases hf1 : (cfkEnvAtOfCtx ctx l₁).find? (projTableName T) with
    | some c =>
      unfold Env.find? at hf1 ⊢
      rw [hApp, List.find?_append, hf1]; rfl
    | none =>
      unfold Env.find? at hf1 ⊢
      rw [hApp, List.find?_append, hf1]
      -- Must show no item in the tail (`s > l₁.toNat`) has name `projTableName T`!
      have hmemT : ConstantInfo.indInfo cv caps ∈ (cfkEnvAtOfCtx ctx l₁).consts := List.mem_of_find?_eq_some hT
      obtain ⟨hokT, _, _, _, _, s0, hs0Pos, hs0Le, hs0Mem⟩ := cfkEnvAtOfCtx_mem_spec hmemT
      have hTName : (ConstantInfo.indInfo cv caps).name = T := by
        unfold Env.find? at hT; simpa using List.find?_some hT
      have hPrimT : ∃ cv0, CfkPrimaryAt ctx s0 T (.indInfo cv0 caps) := by
        obtain ⟨_, hcase⟩ := cfkSlotItems_mem_spec hs0Mem
        rcases hcase with ⟨hci0, hp0, _, hEq0⟩ | ⟨k0, _, hnm0, _, _⟩
        · cases hci0 with
          | indInfo cv0 caps0 =>
            simp only [HConstInfo.toConstInfo, ConstantInfo.indInfo.injEq] at hEq0
            obtain ⟨_, rfl⟩ := hEq0
            exact ⟨cv0, hTName ▸ hp0⟩
          | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | ctorInfo _ _ _ _ _ | recInfo _ _ _ _ _ | projInfo _ =>
            cases hEq0
        · have hsh := hokT.2.2.2.2.1 cv caps rfl
          rw [hnm0] at hsh; simp [projTableName, Ix.Kernel.auxKey, Key.isProjFnShape] at hsh
      obtain ⟨cv0, hPrimT⟩ := hPrimT
      dsimp only [Option.or]
      rw [List.find?_eq_none]
      intro c hc hbeq
      have hcnm : c.name = projTableName T := by simpa using hbeq
      obtain ⟨i, hi, hci⟩ := List.mem_flatMap.mp hc
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
      obtain ⟨_, hcase⟩ := cfkSlotItems_mem_spec hci
      rcases hcase with ⟨_, hp, hns, _⟩ | ⟨k, _, hnm, ⟨⟨cvK, capsK, hpK⟩, _⟩, _⟩
      · exact hns ⟨T, s0, cv0, caps, hcnm, hPrimT, by omega⟩
      · have hkEq : k = T := by
          have h1 : projTableName k = projTableName T := hnm.symm.trans hcnm
          unfold projTableName at h1; cases h1; rfl
        subst hkEq
        have hEqSlot : UInt32.ofNat (l₁.toNat + j + 1) = UInt32.ofNat s0 := by
          have hf0 := hPrimT.2.2.1
          rw [hpK.2.2.1] at hf0
          exact (Prod.mk.inj (Option.some.inj hf0)).1
        have hEqNat : l₁.toNat + j + 1 = s0 := by
          have h := congrArg UInt32.toNat hEqSlot
          rw [cfkS_u32_ofNat_toNat hpK.2.1, cfkS_u32_ofNat_toNat hPrimT.2.1] at h; exact h
        omega

private theorem cfkEnvAtOfCtx_storeNoLetE (ctx : FinalHEnv .anon) (lim : UInt32) :
    StoreNoLetE (cfkEnvAtOfCtx ctx lim) where
  type := fun hf => (cfkEnvAtOfCtx_mem_spec (List.mem_of_find?_eq_some hf)).1.1
  defn := fun hf => ((cfkEnvAtOfCtx_mem_spec (List.mem_of_find?_eq_some hf)).1.2.2.2.2.2.1 _ _ _ rfl).1
  rhs := fun hf rl hrl =>
    let h := (cfkEnvAtOfCtx_mem_spec (List.mem_of_find?_eq_some hf)).1.2.2.2.2.2.2.2.1 _ _ _ _ rfl rl hrl
    ⟨h.1, fun lvls pins hfi p hp => (h.2.2.2.2 lvls pins hfi p hp).1⟩
  proj := fun {sn i entry} hfp => by
    unfold Env.findProj? at hfp
    cases hf : (cfkEnvAtOfCtx ctx lim).find? (projTableName sn) with
    | none => rw [hf] at hfp; exact nomatch hfp
    | some ci =>
      rw [hf] at hfp
      cases ci with
      | projInfo tbl =>
        dsimp only at hfp; split at hfp
        · cases hfp
          have hok := (cfkEnvAtOfCtx_mem_spec (List.mem_of_find?_eq_some hf)).1.2.2.2.2.2.2.2.2 tbl rfl
          unfold ProjTable.entry; dsimp only
          by_cases hlt : i < tbl.bodies.size
          · simp only [Array.getD, hlt, ↓reduceDIte]
            exact (hok.2.2 tbl.bodies[i] (Array.getElem_mem hlt)).1
          · simp only [Array.getD, hlt, ↓reduceDIte]; trivial
        · exact nomatch hfp
      | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ =>
        exact nomatch hfp

private theorem cfkEnvAtOfCtx_storeClosed (ctx : FinalHEnv .anon) (lim : UInt32) :
    StoreClosed (cfkEnvAtOfCtx ctx lim) where
  type := fun hf => (cfkEnvAtOfCtx_mem_spec (List.mem_of_find?_eq_some hf)).1.2.1
  defn := fun hf => ((cfkEnvAtOfCtx_mem_spec (List.mem_of_find?_eq_some hf)).1.2.2.2.2.2.1 _ _ _ rfl).2.1
  rhs := fun hf rl hrl =>
    let h := (cfkEnvAtOfCtx_mem_spec (List.mem_of_find?_eq_some hf)).1.2.2.2.2.2.2.2.1 _ _ _ _ rfl rl hrl
    ⟨h.2.1, fun lvls pins hfi p hp => (h.2.2.2.2 lvls pins hfi p hp).2.1⟩
  proj := fun {sn i entry} hfp => by
    unfold Env.findProj? at hfp
    cases hf : (cfkEnvAtOfCtx ctx lim).find? (projTableName sn) with
    | none => rw [hf] at hfp; exact nomatch hfp
    | some ci =>
      rw [hf] at hfp
      cases ci with
      | projInfo tbl =>
        dsimp only at hfp; split at hfp
        · cases hfp
          have hok := (cfkEnvAtOfCtx_mem_spec (List.mem_of_find?_eq_some hf)).1.2.2.2.2.2.2.2.2 tbl rfl
          unfold ProjTable.entry; dsimp only
          by_cases hlt : i < tbl.bodies.size
          · simp only [Array.getD, hlt, ↓reduceDIte]
            exact (hok.2.2 tbl.bodies[i] (Array.getElem_mem hlt)).2.1
          · simp only [Array.getD, hlt, ↓reduceDIte]; rfl
        · exact nomatch hfp
      | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ =>
        exact nomatch hfp

private theorem cfkEnvAtOfCtx_storeNoEmpty (ctx : FinalHEnv .anon) (lim : UInt32) :
    StoreNoEmptyKeys (cfkEnvAtOfCtx ctx lim) := by
  intro ci hmem
  have hok := (cfkEnvAtOfCtx_mem_spec hmem).1
  cases ci with
  | axiomInfo _ | indInfo _ _ | ctorInfo _ _ _ => exact ⟨hok.2.2.1, hok.2.2.2.1⟩
  | defnInfo cv v hint => exact ⟨hok.2.2.1, hok.2.2.2.1, (hok.2.2.2.2.2.1 cv v hint rfl).2.2⟩
  | thmInfo cv v => exact ⟨hok.2.2.1, hok.2.2.2.1, hok.2.2.2.2.2.2.1 cv v rfl⟩
  | recInfo cv mI rP rules =>
    refine ⟨hok.2.2.1, hok.2.2.2.1, fun rl hrl => ?_⟩
    have hr := hok.2.2.2.2.2.2.2.1 cv mI rP rules rfl rl hrl
    refine ⟨hr.2.2.2.1, hr.2.2.1, ?_⟩
    cases hfi : rl.fire with
    | inert | plain => trivial
    | nested lvls pins => exact fun p hp => (hr.2.2.2.2 lvls pins hfi p hp).2.2
  | projInfo tbl =>
    have hp := hok.2.2.2.2.2.2.2.2 tbl rfl
    exact ⟨hp.1, hp.2.1, fun b hb => (hp.2.2 b hb).2.2⟩

/-- Helper: if `CfkPrimaryAt ctxF s k hci` holds with `s ≤ lim.toNat`, then
`(cfkEnvAtOfCtx ctxF lim).find? k = some hci.toConstInfo`! -/
private theorem cfkEnvAtOfCtx_find?_of_primary {ctxF : FinalHEnv .anon}
    (hshape : FinalHEnvShapeInv ctxF) {s : Nat} {k : Key .anon} {hci : HConstInfo .anon}
    (hp : CfkPrimaryAt ctxF s k hci) {lim : UInt32} (hle : s ≤ lim.toNat) :
    (cfkEnvAtOfCtx ctxF lim).find? k = some hci.toConstInfo := by
  open Classical in
  have hEmit : hci.toConstInfo ∈ (cfkEnvAtOfCtx ctxF lim).consts := by
    by_cases hsh : CfkIsShifted ctxF s k
    · obtain ⟨sn, s0, cv0, caps0, rfl, hp0, hs0Lt⟩ := hsh
      have hsec : CfkSecondaryOf ctxF s0 sn hci :=
        ⟨⟨cv0, caps0, hp0⟩, UInt32.ofNat s, hp.2.2.1,
         by rw [cfkS_u32_ofNat_toNat hp.2.1]; exact hs0Lt, hp.2.2.2.1, hp.2.2.2.2⟩
      unfold cfkEnvAtOfCtx
      refine List.mem_flatMap.mpr ⟨s0 - 1, List.mem_range.mpr (by have := hp0.1; omega), ?_⟩
      rw [show s0 - 1 + 1 = s0 by have := hp0.1; omega]
      unfold cfkSlotItems; dsimp only
      have hexP : ∃ k' hci', CfkPrimaryAt ctxF s0 k' hci' := ⟨sn, .indInfo cv0 caps0, hp0⟩
      simp only [hexP, ↓reduceDIte]
      have hPk := Classical.choose_spec (Classical.choose_spec hexP)
      have ⟨hkEq, _⟩ := cfkPrimaryAt_unique hshape hPk hp0
      refine List.mem_append_right _ ?_
      have hexS : ∃ hciP, CfkSecondaryOf ctxF s0 (Classical.choose hexP) hciP := ⟨hci, hkEq.symm ▸ hsec⟩
      simp only [hexS, ↓reduceDIte]
      have hSc := Classical.choose_spec hexS
      obtain ⟨_, pSlot', hfs', _, _, _⟩ := hSc
      have hfs2 : ctxF.findSlot? (projTableName sn) = some (pSlot', Classical.choose hexS) := by
        rw [← hkEq]; exact hfs'
      rw [hp.2.2.1] at hfs2
      have hEqHci : Classical.choose hexS = hci := (Prod.mk.inj (Option.some.inj hfs2)).2.symm
      rw [hEqHci]; exact List.mem_singleton_self _
    · unfold cfkEnvAtOfCtx
      refine List.mem_flatMap.mpr ⟨s - 1, List.mem_range.mpr (by have := hp.1; omega), ?_⟩
      rw [show s - 1 + 1 = s by have := hp.1; omega]
      unfold cfkSlotItems; dsimp only
      have hexP : ∃ k' hci', CfkPrimaryAt ctxF s k' hci' := ⟨k, hci, hp⟩
      simp only [hexP, ↓reduceDIte]
      have hPk := Classical.choose_spec (Classical.choose_spec hexP)
      have ⟨hkEq, hciEq⟩ := cfkPrimaryAt_unique hshape hPk hp
      refine List.mem_append_left _ ?_
      rw [cfkS_if_neg (hkEq.symm ▸ hsh), hciEq]; exact List.mem_singleton_self _
  have hname : hci.toConstInfo.name = k := by
    rw [hConstInfo_toConstInfo_name]; exact hp.2.2.2.1
  unfold Env.find?
  cases hf : (cfkEnvAtOfCtx ctxF lim).consts.find? (·.name == k) with
  | none =>
    have hnone := List.find?_eq_none.mp hf hci.toConstInfo hEmit
    simp [hname] at hnone
  | some c =>
    have hcMem := List.mem_of_find?_eq_some hf
    have hcNm : c.name = k := by simpa using List.find?_some hf
    obtain ⟨_, _, hci', hfs', rfl, _⟩ := cfkEnvAtOfCtx_mem_spec hcMem
    rw [hcNm, hp.2.2.1] at hfs'
    have hEq := (Prod.mk.inj (Option.some.inj hfs')).2
    rw [hEq]

/-- `CfkCtxSpec g.ctx (cfkEnvAtOfCtx gFinal.ctx)` at ANY prefix `g` along `PhaseATrace`! -/
private theorem cfkEnvAtOfCtx_ctxSpec {ctx ctxF : FinalHEnv .anon} {limG : Nat} {envCtx : Env .anon}
    (hshapeF : FinalHEnvShapeInv ctxF)
    (hinv : FinalHEnvInv ctx)
    (hbd : ∀ k p, ctx.findSlot? k = some p → p.1.toNat ≤ limG)
    (hag : HEnvAgree ctx limG envCtx)
    (hpref : FinalHEnvPrefix ctx limG ctxF)
    (hok : ∀ k ci, envCtx.find? k = some ci → ConstOkCfk ci) :
    CfkCtxSpec ctx (cfkEnvAtOfCtx ctxF) where
  envMono := fun hle => cfkEnvAtOfCtx_envExt hshapeF hle
  storeNoLetE := fun lim => cfkEnvAtOfCtx_storeNoLetE ctxF lim
  storeClosed := fun lim => cfkEnvAtOfCtx_storeClosed ctxF lim
  storeNoEmpty := fun lim => cfkEnvAtOfCtx_storeNoEmpty ctxF lim
  findSlot_find := fun {k slot hci} hfs _ {lim} hle => by
    have hSlotLe : slot.toNat ≤ limG := hbd k (slot, hci) hfs
    have hfEnv : envCtx.find? k = some hci.toConstInfo := by
      rw [← hag.1 k]; unfold FinalHEnv.indexedFind?
      rw [hfs]; dsimp only; rw [cfkS_if_pos (Nat.ble_eq_true_of_le hSlotLe)]; rfl
    have hnm : hci.name = k := by
      have h1 : hci.toConstInfo.name = k := by unfold Env.find? at hfEnv; simpa using List.find?_some hfEnv
      rwa [hConstInfo_toConstInfo_name] at h1
    have hPrim : CfkPrimaryAt ctxF slot.toNat k hci :=
      ⟨hinv.pos k (slot, hci) hfs, UInt32.toNat_lt slot,
       by rw [UInt32.ofNat_toNat]; exact hpref.findSlot_eq k (slot, hci) hfs,
       hnm, hok k hci.toConstInfo hfEnv⟩
    exact cfkEnvAtOfCtx_find?_of_primary hshapeF hPrim hle
  findSlot_name := fun {k slot hci} hfs _ => by
    have hSlotLe : slot.toNat ≤ limG := hbd k (slot, hci) hfs
    have hfEnv : envCtx.find? k = some hci.toConstInfo := by
      rw [← hag.1 k]; unfold FinalHEnv.indexedFind?
      rw [hfs]; dsimp only; rw [cfkS_if_pos (Nat.ble_eq_true_of_le hSlotLe)]; rfl
    have h1 : hci.toConstInfo.name = k := by unfold Env.find? at hfEnv; simpa using List.find?_some hfEnv
    rwa [hConstInfo_toConstInfo_name] at h1
  findSlot_agree := fun {k slot hci lim ci} hfs hfind => by
    have hcMem := List.mem_of_find?_eq_some hfind
    have hcNm : ci.name = k := by unfold Env.find? at hfind; simpa using List.find?_some hfind
    obtain ⟨_, _, hci', hfs', rfl, _⟩ := cfkEnvAtOfCtx_mem_spec hcMem
    rw [hcNm, hpref.findSlot_eq k (slot, hci) hfs] at hfs'
    have hEq := (Prod.mk.inj (Option.some.inj hfs')).2
    rw [hEq]

/-- Exact lookup equality `(cfkEnvAtOfCtx ctxF (UInt32.ofNat limG)).find? k = envCtx.find? k`
for every prefix `g` with `limG < 2^32`! -/
private theorem cfkEnvAtOfCtx_find?_eq {ctx ctxF : FinalHEnv .anon} {limG : Nat} {envCtx : Env .anon}
    (hshapeF : FinalHEnvShapeInv ctxF)
    (hinv : FinalHEnvInv ctx)
    (hbd : ∀ k p, ctx.findSlot? k = some p → p.1.toNat ≤ limG)
    (hag : HEnvAgree ctx limG envCtx)
    (hpref : FinalHEnvPrefix ctx limG ctxF)
    (hok : ∀ k ci, envCtx.find? k = some ci → ConstOkCfk ci)
    (hlim32 : limG < 2 ^ 32) (k : Key .anon) :
    (cfkEnvAtOfCtx ctxF (UInt32.ofNat limG)).find? k = envCtx.find? k := by
  have hctx := cfkEnvAtOfCtx_ctxSpec hshapeF hinv hbd hag hpref hok
  have hLimNat : (UInt32.ofNat limG).toNat = limG := cfkS_u32_ofNat_toNat hlim32
  cases hfE : envCtx.find? k with
  | some ci =>
    have hfI := hag.1 k; rw [hfE] at hfI
    unfold FinalHEnv.indexedFind? at hfI
    cases hfs : ctx.findSlot? k with
    | none => rw [hfs] at hfI; exact nomatch hfI
    | some p =>
      rcases p with ⟨slot, hci⟩; rw [hfs] at hfI; dsimp only at hfI
      split at hfI
      · next hle =>
        have hciEq : hci.toConstInfo = ci := Option.some.inj hfI
        have hpos := hinv.pos k (slot, hci) hfs
        have hne0 : slot ≠ (0 : UInt32) := fun hz => by
          rw [hz] at hpos; simp only [UInt32.toNat_zero] at hpos; omega
        rw [← hciEq]
        exact hctx.findSlot_find hfs hne0 (by rw [hLimNat]; exact Nat.le_of_ble_eq_true hle)
      · exact nomatch hfI
  | none =>
    cases hfA : (cfkEnvAtOfCtx ctxF (UInt32.ofNat limG)).find? k with
    | none => rfl
    | some ci =>
      exfalso
      have hcMem := List.mem_of_find?_eq_some hfA
      have hcNm : ci.name = k := by unfold Env.find? at hfA; simpa using List.find?_some hfA
      obtain ⟨_, slot, hci, hfsF, _, s, hsPos, hsLe, hsMem⟩ := cfkEnvAtOfCtx_mem_spec hcMem
      rw [hLimNat] at hsLe
      have hSlotLe : slot.toNat ≤ limG := by
        obtain ⟨_, hcase⟩ := cfkSlotItems_mem_spec hsMem
        rcases hcase with ⟨hci0, hp0, _, _⟩ | ⟨T, hciP, hnmP, ⟨⟨cv0, caps0, hpT⟩, pSlot, hfsP, _, _, _⟩, _⟩
        · rw [hcNm] at hp0 hfsF
          rw [hp0.2.2.1] at hfsF
          have hEq := (Prod.mk.inj (Option.some.inj hfsF)).1
          rw [← hEq, cfkS_u32_ofNat_toNat hp0.2.1]; exact hsLe
        · have hTIdx : (ctxF.indexedFind? limG T).isSome = true := by
            unfold FinalHEnv.indexedFind?; rw [hpT.2.2.1]; dsimp only
            rw [cfkS_u32_ofNat_toNat hpT.2.1, cfkS_if_pos (Nat.ble_eq_true_of_le hsLe)]; rfl
          have hNoLate := (hpref.noLateAux T hTIdx).1 (pSlot, hciP) hfsP
          dsimp only at hNoLate
          have hkT : k = projTableName T := hcNm.symm.trans hnmP
          rw [hcNm, hkT] at hfsF
          rw [hfsP] at hfsF
          have hEq := (Prod.mk.inj (Option.some.inj hfsF)).1
          rw [← hEq]; exact hNoLate
      rw [hcNm] at hfsF
      cases hfsG : ctx.findSlot? k with
      | none =>
        have hgt := hpref.findSlot_new_gt k (slot, hci) hfsG hfsF
        dsimp only at hgt; omega
      | some p =>
        have hEq := hpref.findSlot_eq k p hfsG
        rw [hfsF] at hEq; obtain rfl := Option.some.inj hEq
        have hfI := hag.1 k
        unfold FinalHEnv.indexedFind? at hfI
        rw [hfsG] at hfI; dsimp only at hfI
        rw [cfkS_if_pos (Nat.ble_eq_true_of_le hSlotLe), hfE] at hfI
        exact nomatch hfI

/-- Direct `EnvThmSub` bridge from `cfkEnvAtOfCtx ctxF (UInt32.ofNat limG)` into `envMod`! -/
private theorem cfkEnvAtOfCtx_thmSub {ctx ctxF : FinalHEnv .anon} {limG : Nat} {envCtx envMod : Env .anon}
    (hshapeF : FinalHEnvShapeInv ctxF)
    (hinv : FinalHEnvInv ctx)
    (hbd : ∀ k p, ctx.findSlot? k = some p → p.1.toNat ≤ limG)
    (hag : HEnvAgree ctx limG envCtx)
    (hpref : FinalHEnvPrefix ctx limG ctxF)
    (hok : ∀ k ci, envCtx.find? k = some ci → ConstOkCfk ci)
    (hlim32 : limG < 2 ^ 32)
    (hsub : EnvThmSub envCtx envMod) :
    EnvThmSub (cfkEnvAtOfCtx ctxF (UInt32.ofNat limG)) envMod := by
  have hfe := cfkEnvAtOfCtx_find?_eq hshapeF hinv hbd hag hpref hok hlim32
  refine {
    equiv := fun k => by rw [hfe k]; exact hsub.equiv k
    mem_erase := fun c hc => by
      have hfA : (cfkEnvAtOfCtx ctxF (UInt32.ofNat limG)).find? c.name = some c := by
        obtain ⟨_, slot, hci, hfsF, rfl, _⟩ := cfkEnvAtOfCtx_mem_spec hc
        unfold Env.find?
        cases hf : (cfkEnvAtOfCtx ctxF (UInt32.ofNat limG)).consts.find? (·.name == hci.toConstInfo.name) with
        | none =>
          have hnone := List.find?_eq_none.mp hf hci.toConstInfo hc
          simp at hnone
        | some c' =>
          have hc'Mem := List.mem_of_find?_eq_some hf
          have hc'Nm : c'.name = hci.toConstInfo.name := by simpa using List.find?_some hf
          obtain ⟨_, _, hci', hfs', rfl, _⟩ := cfkEnvAtOfCtx_mem_spec hc'Mem
          rw [hc'Nm, hfsF] at hfs'
          rw [(Prod.mk.inj (Option.some.inj hfs')).2]
      rw [hfe c.name] at hfA
      exact hsub.mem_erase c (List.mem_of_find?_eq_some hfA)
    find_thm := fun {k cv v} hf hvb => hsub.find_thm (by rwa [← hfe k]) hvb
  }

/-- Factor out `mode2Defn` fast-accept `EnvModelTU` step (keeps `phaseATrace_replay_cfk_envModelT` tiny!). -/
private theorem cfkFast_mode2Defn_step {V : Type w} [SetTheory V]
    {envAt : UInt32 → Env .anon} {envCtx1 envMod1 : Env .anon}
    {lim1 : Nat} {cv : ConstantVal .anon} {val : Expr .anon} {hint : ReducibilityHint}
    {tyA valA : HExpr .anon}
    (u1 : EnvModelU V .verified envMod1) (hT1 : ThmValOk u1.mp) (hE1 : EtaFamiliesClosed envMod1)
    (hsub1 : EnvThmSub envCtx1 envMod1)
    (hsubAt : EnvThmSub (envAt (UInt32.ofNat lim1)) envMod1)
    (hnoneE : (envCtx1.find? cv.name).isNone = true)
    (hres : reservedBasisNames.contains cv.name = false)
    (hproj : cv.name.isProjFnShape = false)
    (hnat : natOpNames.contains cv.name = false ∧ natDivModNames.contains cv.name = false)
    (hnd : LevelParam.nodup cv.levelParams = true)
    (htyB : cv.type.looseBVarsBounded 0 = true) (htyF : cv.type.hasFvar = false)
    (hAnnT : Annot 0 cv.type tyA.toExpr) (htyAL : tyA.toExpr.allLevelParamsDefined cv.levelParams = true)
    (hvalB : val.looseBVarsBounded 0 = true) (hvalF : val.hasFvar = false)
    (hAnnV : Annot 0 val valA.toExpr) (hvalAL : valA.toExpr.allLevelParamsDefined cv.levelParams = true)
    (hAcc : CfkFastValAccepted envAt false false true true lim1 cv.levelParams tyA valA tyA valA) :
    EnvModelTU V .verified ⟨.defnInfo ⟨cv.name, cv.levelParams, tyA.toExpr⟩ valA.toExpr hint :: envMod1.consts⟩ := by
  have hnoneM : (envMod1.find? cv.name).isNone = true := by
    rw [← hsub1.equiv.find?_isNone cv.name]; exact hnoneE
  have hProjRes : ∀ sn i entry, envMod1.findProj? sn i = some entry → (envMod1.find? sn).isSome = true := by
    intro sn i entry hfp
    obtain ⟨_, _, _, ⟨cvT, capsT, hfT, _⟩, _⟩ := u1.mp.tower_ok (fun _ => 0) sn i entry hfp
    rw [hfT]; rfl
  obtain ⟨Ty, stype, u, hTyEq, _, hTyFV, _, hInfT, hSortT, _,
    Val, vtype, _, _, hValFV, _, hInfV, hDefV, hValEx, _⟩ := hAcc.tyCert
  have hTyNL : NoLetE tyA.toExpr := annot_zero_noLetE hAnnT
  have hValNL : NoLetE valA.toExpr := annot_zero_noLetE hAnnV
  have hTyE : Ty = cfkRenExpr cv.levelParams tyA.toExpr := hTyEq hTyNL
  have hValE : Val = cfkRenExpr cv.levelParams valA.toExpr := (hValEx ⟨rfl, Or.inl rfl⟩).2 hValNL
  have hZTy : zeta Ty = Ty := zeta_eq_of_noLetE (hTyE ▸ cfkRenExpr_noLetE hTyNL)
  have hZVal : zeta Val = Val := zeta_eq_of_noLetE (hValE ▸ cfkRenExpr_noLetE hValNL)
  have hUnTy : cfkUnrenExpr cv.levelParams Ty = tyA.toExpr := hTyE ▸ cfkUnrenExpr_cfkRenExpr hnd htyAL
  have hUnVal : cfkUnrenExpr cv.levelParams Val = valA.toExpr := hValE ▸ cfkUnrenExpr_cfkRenExpr hnd hvalAL
  rw [hZTy] at hInfT hDefV; rw [hZVal] at hInfV
  have hInfTm := infer_of_thmSub hsubAt hInfT
  have hSortTm := red_of_thmSub hsubAt hSortT
  have hInfVm := infer_of_thmSub hsubAt hInfV
  have hDefVm := defEq_of_thmSub hsubAt hDefV
  have hTyRes : tyA.toExpr.constsResolve envMod1 = true :=
    hUnTy ▸ cfkUnren_constsResolve_of_infer hProjRes hInfTm hTyFV
  have hValRes : valA.toExpr.constsResolve envMod1 = true :=
    hUnVal ▸ cfkUnren_constsResolve_of_infer hProjRes hInfVm hValFV
  have hcvJ : ConstantValRunJ (cfkRenJ cv.levelParams) envMod1 cv tyA.toExpr :=
    ⟨hnoneM, hres, hproj, hnd, htyB, htyF, Or.inl hAnnT, htyAL, hTyRes,
     cfkUnrenExpr cv.levelParams stype, cfkUnrenLvl cv.levelParams u,
     ⟨Ty, stype, hUnTy, rfl, hInfTm⟩, ⟨stype, u, rfl, rfl, hSortTm⟩⟩
  have hvfJ : ValueFrontRunJ (cfkRenJ cv.levelParams) envMod1 cv val tyA.toExpr valA.toExpr :=
    ⟨hvalB, hvalF, Or.inl hAnnV, hvalAL, hValRes,
     cfkUnrenExpr cv.levelParams vtype,
     ⟨Val, vtype, hUnVal, rfl, hInfVm⟩, ⟨vtype, Ty, rfl, hUnTy, hDefVm⟩⟩
  have hrunM : DeclRunJ (cfkRenJ cv.levelParams) (fun _ _ _ => False) envMod1 (.defnDecl cv val hint)
      ⟨.defnInfo ⟨cv.name, cv.levelParams, tyA.toExpr⟩ valA.toExpr hint :: envMod1.consts⟩ :=
    ⟨tyA.toExpr, valA.toExpr, hcvJ, hvfJ, rfl,
     (fun hc => by rw [hnat.1] at hc; exact nomatch hc),
     (fun hc => by rw [hnat.2] at hc; exact nomatch hc)⟩
  exact (declStep_val_preservesTU (cfkRenJ_thmValue cv.levelParams) u1 hT1
    (judgeSound_cfkRenJ u1.mp cv.levelParams) hE1).1 hrunM

/-- Factor out `mode2NonDefn` fast-accept `EnvModelTU` step (for BOTH `thm` and `opaque`). -/
private theorem cfkFast_mode2NonDefn_step {V : Type w} [SetTheory V]
    {envAt : UInt32 → Env .anon} {envCtx1 envMod1 : Env .anon}
    {lim1 : Nat} {isThm : Bool} {cv : ConstantVal .anon}
    {tyA valH : HExpr .anon}
    (u1 : EnvModelU V .verified envMod1) (hT1 : ThmValOk u1.mp) (hE1 : EtaFamiliesClosed envMod1)
    (hsub1 : EnvThmSub envCtx1 envMod1)
    (hsubAt : EnvThmSub (envAt (UInt32.ofNat lim1)) envMod1)
    (hnoneE : (envCtx1.find? cv.name).isNone = true)
    (hres : reservedBasisNames.contains cv.name = false)
    (hproj : cv.name.isProjFnShape = false)
    (hnd : LevelParam.nodup cv.levelParams = true)
    (htyB : cv.type.looseBVarsBounded 0 = true) (htyF : cv.type.hasFvar = false)
    (hAnnT : Annot 0 cv.type tyA.toExpr) (htyAL : tyA.toExpr.allLevelParamsDefined cv.levelParams = true)
    (hAcc : CfkFastValAccepted envAt isThm false true false lim1 cv.levelParams tyA valH tyA valH) :
    ∃ valStored : Expr .anon,
      let ciMod : ConstantInfo .anon :=
        if isThm then .thmInfo ⟨cv.name, cv.levelParams, tyA.toExpr⟩ valStored
        else .axiomInfo ⟨cv.name, cv.levelParams, tyA.toExpr⟩
      EnvModelTU V .verified ⟨ciMod :: envMod1.consts⟩ := by
  have hnoneM : (envMod1.find? cv.name).isNone = true := by
    rw [← hsub1.equiv.find?_isNone cv.name]; exact hnoneE
  have hProjRes : ∀ sn i entry, envMod1.findProj? sn i = some entry → (envMod1.find? sn).isSome = true := by
    intro sn i entry hfp
    obtain ⟨_, _, _, ⟨cvT, capsT, hfT, _⟩, _⟩ := u1.mp.tower_ok (fun _ => 0) sn i entry hfp
    rw [hfT]; rfl
  obtain ⟨Ty, stype, u, hTyEq, _, hTyFV, _, hInfT, hSortT, hThmZ,
    Val, vtype, hValLP, hValB, hValFV, hAnnV, hInfV, hDefV, _, _⟩ := hAcc.tyCert
  have hTyNL : NoLetE tyA.toExpr := annot_zero_noLetE hAnnT
  have hTyE : Ty = cfkRenExpr cv.levelParams tyA.toExpr := hTyEq hTyNL
  have hZTy : zeta Ty = Ty := zeta_eq_of_noLetE (hTyE ▸ cfkRenExpr_noLetE hTyNL)
  have hUnTy : cfkUnrenExpr cv.levelParams Ty = tyA.toExpr := hTyE ▸ cfkUnrenExpr_cfkRenExpr hnd htyAL
  rw [hZTy] at hInfT hDefV
  have hInfTm := infer_of_thmSub hsubAt hInfT
  have hSortTm := red_of_thmSub hsubAt hSortT
  have hInfVm := infer_of_thmSub hsubAt hInfV
  have hDefVm := defEq_of_thmSub hsubAt hDefV
  have hTyRes : tyA.toExpr.constsResolve envMod1 = true :=
    hUnTy ▸ cfkUnren_constsResolve_of_infer hProjRes hInfTm hTyFV
  have hZValFV : (zeta Val).hasFvar = false :=
    Expr.not_hasFvar_of_fvarsBelow_zero ((annot_wscoped hAnnV (Expr.WScoped.of_not_hasFvar hValFV)).fvarsBelow)
  let valDummy := cfkUnrenExpr cv.levelParams Val
  let valStored := cfkUnrenExpr cv.levelParams (zeta Val)
  have hcvJ : ConstantValRunJ (cfkRenJ cv.levelParams) envMod1 cv tyA.toExpr :=
    ⟨hnoneM, hres, hproj, hnd, htyB, htyF, Or.inl hAnnT, htyAL, hTyRes,
     cfkUnrenExpr cv.levelParams stype, cfkUnrenLvl cv.levelParams u,
     ⟨Ty, stype, hUnTy, rfl, hInfTm⟩, ⟨stype, u, rfl, rfl, hSortTm⟩⟩
  have hvfJ : ValueFrontRunJ (cfkRenJ cv.levelParams) envMod1 cv valDummy tyA.toExpr valStored :=
    ⟨by unfold valDummy cfkUnrenExpr; rw [instLevels_looseBVarsBounded]; exact hValB,
     by unfold valDummy cfkUnrenExpr; rw [instLevels_hasFvar]; exact hValFV,
     Or.inr ⟨Val, zeta Val, rfl, rfl, hAnnV⟩,
     cfkUnrenExpr_allLevelParamsDefined (zeta Val) (zeta_allLevelParamsDefined _ Val hValLP),
     cfkUnren_constsResolve_of_infer hProjRes hInfVm hZValFV,
     cfkUnrenExpr cv.levelParams vtype,
     ⟨zeta Val, vtype, rfl, rfl, hInfVm⟩, ⟨vtype, Ty, rfl, hUnTy, hDefVm⟩⟩
  refine ⟨valStored, ?_⟩
  cases isThm with
  | true =>
    have hZUn : ∀ φ : LevelParam → Nat, Level.eval φ (cfkUnrenLvl cv.levelParams u) = 0 := by
      intro φ; unfold cfkUnrenLvl; rw [Level.eval_subst]; exact hThmZ rfl _
    have hrunM : DeclRunJ (cfkRenJ cv.levelParams) (fun _ _ _ => False) envMod1 (.thmDecl cv valDummy)
        ⟨.thmInfo ⟨cv.name, cv.levelParams, tyA.toExpr⟩ valStored :: envMod1.consts⟩ :=
      ⟨tyA.toExpr, valStored, hcvJ,
       ⟨cfkUnrenExpr cv.levelParams stype, cfkUnrenLvl cv.levelParams u,
        ⟨Ty, stype, hUnTy, rfl, hInfTm⟩, ⟨stype, u, rfl, rfl, hSortTm⟩, hZUn⟩,
       hvfJ, rfl⟩
    exact (declStep_val_preservesTU (cfkRenJ_thmValue cv.levelParams) u1 hT1
      (judgeSound_cfkRenJ u1.mp cv.levelParams) hE1).2.1 hrunM
  | false =>
    have hrunM : DeclRunJ (cfkRenJ cv.levelParams) (fun _ _ _ => False) envMod1 (.opaqueDecl cv valDummy)
        ⟨.axiomInfo ⟨cv.name, cv.levelParams, tyA.toExpr⟩ :: envMod1.consts⟩ :=
      ⟨tyA.toExpr, valStored, hcvJ, hvfJ, rfl⟩
    exact (declStep_val_preservesTU (cfkRenJ_thmValue cv.levelParams) u1 hT1
      (judgeSound_cfkRenJ u1.mp cv.levelParams) hE1).2.2 hrunM

/-- **Main Hybrid Forward Replay over `PhaseATrace`:**
Given Phase-B acceptance of every task `i < gFinal.tasks.size` via EITHER `IxCK.Native`
(`TaskAccepted`) OR `ConIx-KHM` fast-path (`CfkFastTaskAccepted`), produces certified
`envCtx envMod : Env .anon` with `EnvThmSub envCtx envMod` and `EnvModelT V .verified envMod`! -/
theorem phaseATrace_replay_cfk_envModelT {V : Type w} [SetTheory V]
    {g₀ gFinal : PhaseAGhost} {ds : List (Declaration .anon)} {fuel : Nat}
    (htr : PhaseATrace g₀ ds gFinal)
    (hinv₀ : FinalHEnvInv g₀.ctx)
    (hbd₀ : ∀ k p, g₀.ctx.findSlot? k = some p → p.1.toNat ≤ g₀.limit)
    (hlen₀ : g₀.ctx.table.len.toNat ≤ g₀.limit)
    (hlim₀ : g₀.limit = 0)
    (hnone₀ : ∀ k, g₀.ctx.findSlot? k = none)
    (htrie₀ : g₀.indTrie = Ix.Kernel.KeyTrie.empty)
    (hcaps₀ : g₀.ctx.hasNat = false ∧ g₀.ctx.hasStr = false ∧ g₀.ctx.hasPUnit = false)
    (htasks₀ : g₀.tasks = #[])
    (hc₀ : g₀.cache.Ok Env.empty)
    (hlc₀ : g₀.lc.Sound) (huc₀ : g₀.uc.Sound)
    (htasks_acc : ∀ i, i < gFinal.tasks.size →
      CfkTaskAccepted gFinal.ctx gFinal.natOpCount gFinal.tasks fuel i) :
    ∃ envCtx envMod : Env .anon,
      (∀ k, (gFinal.ctx.find? k).map HConstInfo.toConstInfo = envCtx.find? k) ∧
      HEnvAgree gFinal.ctx gFinal.limit envCtx ∧
      FinalHCapsMatch gFinal.ctx envCtx ∧
      gFinal.indTrie = Ix.Kernel.mkTrieOfEnv envCtx ∧
      EnvThmSub envCtx envMod ∧
      EnvModelT V .verified envMod := by
  have hshapeF : FinalHEnvShapeInv gFinal.ctx :=
    (phaseATrace_prefix_props htr hinv₀.toShape hbd₀ hlen₀).1
  let envAt := cfkEnvAtOfCtx gFinal.ctx
  have hgo : ∀ {g : PhaseAGhost} {ds' : List (Declaration .anon)},
      PhaseATrace g₀ ds' g →
      FinalHEnvPrefix g.ctx g.limit gFinal.ctx →
      g.tasks.size ≤ gFinal.tasks.size →
      (∀ i, i < g.tasks.size → gFinal.tasks.getD i default = g.tasks.getD i default) →
      (∀ i, g.tasks.size ≤ i → i < gFinal.tasks.size → g.limit ≤ (gFinal.tasks.getD i default).limit) →
      ∃ envCtx envMod : Env .anon,
        FinalHEnvInv g.ctx ∧
        (∀ k p, g.ctx.findSlot? k = some p → p.1.toNat ≤ g.limit) ∧
        g.ctx.table.len.toNat ≤ g.limit ∧
        HEnvAgree g.ctx g.limit envCtx ∧
        g.indTrie = Ix.Kernel.mkTrieOfEnv envCtx ∧
        FinalHCapsMatch g.ctx envCtx ∧
        RecCtorsResolved envCtx ∧
        (∀ c ∈ envCtx.consts, ConstExtraOk c) ∧
        EnvThmSub envCtx envMod ∧
        EnvModelTU V .verified envMod ∧
        g.cache.Ok envCtx ∧ g.lc.Sound ∧ g.uc.Sound ∧
        (∀ i, i < g.tasks.size → (g.tasks.getD i default).limit < g.limit) ∧
        (∀ b c, b < g.limit →
          CfkCacheProv gFinal.ctx gFinal.natOpCount gFinal.tasks b c → c.Ok envCtx) ∧
        (∀ cfk, CfkStateProv gFinal.ctx gFinal.natOpCount gFinal.tasks fuel g.tasks.size cfk →
          CfkWorkerStateInv g.ctx envAt cfk) := by
    intro g ds' htr'
    induction htr' with
    | nil =>
      intro hpref₀ _ _ _
      have hag₀ : HEnvAgree g₀.ctx g₀.limit Env.empty :=
        ⟨fun k => by unfold FinalHEnv.indexedFind?; rw [hnone₀ k]; rfl,
         fun k _ hf => by rw [FinalHEnv.find?_eq, hnone₀ k] at hf; exact nomatch hf⟩
      have hctx₀ : CfkCtxSpec g₀.ctx envAt :=
        cfkEnvAtOfCtx_ctxSpec hshapeF hinv₀ hbd₀ hag₀ hpref₀ (fun _ _ h => nomatch h)
      refine ⟨Env.empty, Env.empty, hinv₀, hbd₀, hlen₀, hag₀, htrie₀,
        ⟨hcaps₀.1, hcaps₀.2.1, hcaps₀.2.2⟩, Ix.Kernel.RecCtorsResolved.empty,
        (fun _ h => nomatch h), EnvThmSub.refl _, EnvModelTU.empty, hc₀, hlc₀, huc₀,
        (by intro i hi; rw [htasks₀] at hi; exact nomatch hi),
        (by intro b c hb _; omega), ?_⟩
      intro cfk hcfk
      cases hcfk with
      | init _ isSmall => exact CfkWorkerState.init_inv hctx₀ isSmall
      | stepVal _ _ hlt _ _ => rw [htasks₀] at hlt; exact nomatch hlt
    | @refresh g1 ds1 htr1 ih =>
      intro hpref htle hteq htge
      dsimp only at hpref htle hteq htge
      have hpref1 : FinalHEnvPrefix g1.ctx g1.limit gFinal.ctx :=
        ⟨fun k p hp => hpref.findSlot_eq k p (by rw [FinalHEnv.refreshCaps_findSlot?]; exact hp),
         fun k p hn hp => hpref.findSlot_new_gt k p (by rw [FinalHEnv.refreshCaps_findSlot?]; exact hn) hp,
         by rw [hpref.natOps_eq, FinalHEnv.refreshCaps_natOps],
         fun T hT => hpref.noLateAux T hT⟩
      obtain ⟨envCtx, envMod, hinv1, hbd1, hlen1, hag1, htrie1, hcaps1, hrc1, hex1, hsub1, hm1,
        hc1, hlc1, huc1, htlim1, hcp1, hcfk1⟩ := ih hpref1 htle hteq htge
      have hag1' : HEnvAgree (g1.ctx.refreshCaps g1.limit) g1.limit envCtx := hag1.refreshCaps g1.limit
      have hcaps1' : FinalHCapsMatch (g1.ctx.refreshCaps g1.limit) envCtx := by
        refine ⟨?_, ?_, ?_⟩
        · unfold FinalHEnv.refreshCaps; dsimp only; split
          · exact hcaps1.1
          · split
            · exact hcaps1.1
            · rw [hcaps1.1, natLitSupportedAt_eq hag1]; simp
        · unfold FinalHEnv.refreshCaps; dsimp only; split
          · exact hcaps1.2.1
          · split
            · exact hcaps1.2.1
            · rw [hcaps1.2.1, strLitSupportedAt_eq hag1]; simp
        · unfold FinalHEnv.refreshCaps; dsimp only; split
          · exact hcaps1.2.2
          · split
            · exact hcaps1.2.2
            · rw [hcaps1.2.2, punitReadyAt_eq hag1]; simp
      exact ⟨envCtx, envMod, FinalHEnv.refreshCaps_inv hinv1 _,
        fun k p hp => hbd1 k p (by rwa [FinalHEnv.refreshCaps_findSlot?] at hp),
        by rw [FinalHEnv.refreshCaps_table]; exact hlen1,
        hag1', htrie1, hcaps1', hrc1, hex1, hsub1, hm1, hc1, hlc1, huc1, htlim1, hcp1,
        fun cfk hcfk => cfkWorkerStateInv_refreshCaps (hcfk1 cfk hcfk)⟩
    | @snoc g1 g2 ds1 d htr1 hs ih =>
      intro hpref2 htle2 hteq2 htge2
      have hpr1 := phaseATrace_prefix_props htr1 hinv₀.toShape hbd₀ hlen₀
      obtain ⟨_, hle12, _, _, _, hp12, hts12, hget12, hlim12⟩ :=
        phaseAStep_prefix_props hs hpr1.1 hpr1.2.2.2.1 hpr1.2.2.2.2.1
      have hpref1 : FinalHEnvPrefix g1.ctx g1.limit gFinal.ctx :=
        FinalHEnvPrefix.trans hpr1.2.2.2.1 hle12 hp12 hpref2
      have htle1 : g1.tasks.size ≤ gFinal.tasks.size := Nat.le_trans hts12 htle2
      have hteq1 : ∀ i, i < g1.tasks.size → gFinal.tasks.getD i default = g1.tasks.getD i default :=
        fun i hi => (hteq2 i (Nat.lt_of_lt_of_le hi hts12)).trans (hget12 i hi)
      have htge1 : ∀ i, g1.tasks.size ≤ i → i < gFinal.tasks.size →
          g1.limit ≤ (gFinal.tasks.getD i default).limit := by
        intro i h1 h2
        by_cases hlt : i < g2.tasks.size
        · rw [hteq2 i hlt, hlim12 i h1 hlt]; exact Nat.le_refl _
        · exact Nat.le_trans hle12 (htge2 i (by omega) h2)
      obtain ⟨envCtx1, envMod1, hinv1, hbd1, hlen1, hag1, htrie1, hcaps1, hrc1, hex1, hsub1, hm1,
        hc1, hlc1, huc1, htlim1, hcp1, hcfk1⟩ := ih hpref1 htle1 hteq1 htge1
      obtain ⟨⟨u1, hT1⟩, hE1⟩ := hm1
      have hwf1 : EnvWF envCtx1 := hsub1.envWF u1.mp.base2.wf
      have hnop1 : NatOpGuardInv envCtx1 := hsub1.natOpGuardInv u1.mp.toEnvFacts.nat_op_guard
      have hnoLate1 : HNoLateAux g1.ctx g1.limit := HNoLateAux.of_bound hbd1
      have hfa1 : FinalHEnvAgree envCtx1 g1.ctx := FinalHEnvAgree.of_caps hag1 hnoLate1 hcaps1
      have hok1 : ∀ k ci, envCtx1.find? k = some ci → ConstOkCfk ci :=
        fun _ _ hf => constOkCfk_of_envModel u1.mp hsub1 hrc1 hex1 hf
      have hctx1 : CfkCtxSpec g1.ctx envAt :=
        cfkEnvAtOfCtx_ctxSpec hshapeF hinv1 hbd1 hag1 hpref1 hok1
      cases hs with
      | sync ev d _ st' hrun =>
        dsimp only at *
        obtain ⟨added, _, hrunCtx⟩ := checkDeclNativeSeq_env_irrel cfPhaseAFuel false ev
          g1.ctx g1.limit Env.empty envCtx1 g1.indTrie g1.cache g1.lc g1.uc (Ix.Kernel.DualArena.ofEmpty 128) d st' hrun
        obtain ⟨hinv', _, hle', hbd', hlen', hag', htrie', hcaps', hrc', hc', hlc', huc', hstep⟩ :=
          checkDeclNativeSeq_step rulesPack_rulesJ hinv1 hbd1 hlen1 hag1 htrie1 hcaps1
            hwf1 hrc1 (fun _ => hnop1) hc1 hlc1 huc1 hrunCtx
        have hcp_sync : ∀ b c, b < st'.limit →
            CfkCacheProv gFinal.ctx gFinal.natOpCount gFinal.tasks b c → c.Ok envCtx1 := by
          intro b c hb hcp
          cases hcp with
          | emptySmall _ => exact Ix.Kernel.CheckCache.Ok.empty _
          | emptyFull _ => exact Ix.Kernel.CheckCache.Ok.empty _
          | @stepVal _ j _ cPrev _ _ _ _ _ _ _ tLim _ _ _ _ _ _ _ _ _ hj ht hjl hprev hrunJ =>
            have hjlt : j < g1.tasks.size := by
              by_cases h : j < g1.tasks.size
              · exact h
              · have := htge2 j (Nat.le_of_not_lt h) hj; rw [ht] at this; change st'.limit ≤ tLim at this; omega
            have hlimj : tLim < g1.limit := by
              have h0 := htlim1 j hjlt; rw [← hteq1 j hjlt, ht] at h0; exact h0
            exact hcp1 _ c hlimj (.stepVal hj ht (Nat.le_refl _) hprev hrunJ)
          | @stepInd _ j cPrev _ tLim _ _ _ _ _ _ _ _ hj ht hjl hprev hrunJ =>
            have hjlt : j < g1.tasks.size := by
              by_cases h : j < g1.tasks.size
              · exact h
              · have := htge2 j (Nat.le_of_not_lt h) hj; rw [ht] at this; change st'.limit ≤ tLim at this; omega
            have hlimj : tLim < g1.limit := by
              have h0 := htlim1 j hjlt; rw [← hteq1 j hjlt, ht] at h0; exact h0
            exact hcp1 _ c hlimj (.stepInd hj ht (Nat.le_refl _) hprev hrunJ)
        have htlim_sync : ∀ i, i < g1.tasks.size → (g1.tasks.getD i default).limit < st'.limit :=
          fun i hi => Nat.lt_of_lt_of_le (htlim1 i hi) hle'
        have hcfk_sync : ∀ cfk, CfkStateProv gFinal.ctx gFinal.natOpCount gFinal.tasks fuel g1.tasks.size cfk →
            CfkWorkerStateInv st'.ctx envAt cfk :=
          fun cfk hc => cfkWorkerStateInv_prefix_mono hp12 (hcfk1 cfk hc)
        rcases hstep with heq | hrunJ
        · rw [heq] at hag' htrie' hcaps' hrc' hc'
          exact ⟨envCtx1, envMod1, hinv', hbd', hlen', hag', htrie', hcaps',
            hrc', hex1, hsub1, ⟨⟨u1, hT1⟩, hE1⟩, hc', hlc', huc', htlim_sync, hcp_sync, hcfk_sync⟩
        · have hU_nd : ∀ {block nP}, d = .indDecl block nP → Ix.Kernel.basisPinHit block = none →
              ∃ added', ({ consts := added ++ envCtx1.consts } : Env .anon) = ⟨added' ++ envCtx1.consts⟩ ∧
                DeclUniformRunJ Ix.Kernel.Semantics.rulesJND Ix.Kernel.Rules.RedND envCtx1 block nP ⟨added' ++ envCtx1.consts⟩ := by
            intro block nP hd hpin; subst hd
            exact checkDeclNativeSeq_indDecl_rulesJND htrie1 (StoreClosed.of_envWF hwf1) hpin hrunCtx
          have hex' : ∀ c ∈ ({ consts := added ++ envCtx1.consts } : Env .anon).consts, ConstExtraOk c :=
            constExtraOk_of_declRunJ hex1 hrunJ
          rcases declRunJ_rulesJ_of_thmSub hsub1 hrunJ hU_nd with ⟨heq0, _⟩ | ⟨added', haddEq, hrunMod⟩
          · rw [heq0] at hag' htrie' hcaps' hrc' hc'
            exact ⟨envCtx1, envMod1, hinv', hbd', hlen', hag', htrie', hcaps',
              hrc', hex1, hsub1, ⟨⟨u1, hT1⟩, hE1⟩, hc', hlc', huc', htlim_sync, hcp_sync, hcfk_sync⟩
          · have hsub2 : EnvThmSub ⟨added' ++ envCtx1.consts⟩ ⟨added' ++ envMod1.consts⟩ :=
              hsub1.append_same added'
            have hm2 : EnvModelTU V .verified ⟨added' ++ envMod1.consts⟩ :=
              declStep_preservesTU rulesJ_thmValue u1 hT1 (judgeSound_rulesJ_of u1.mp)
                (axiomBits_rulesJ envMod1) hE1
                (fun hI => uniformStepOk V .anon u1 hT1 hE1 hI) hrunMod
            have hext : EnvExt envCtx1 ⟨added' ++ envCtx1.consts⟩ :=
              Ix.Kernel.Semantics.declRunJ_envExt (fun hb => Ix.Kernel.Model.basisRun_envExt hb)
                (fun hI => DeclUniformRunJ.envExt hI) (haddEq ▸ hrunJ)
            dsimp only at haddEq
            rw [haddEq] at hag' htrie' hcaps' hrc' hc' hex'
            exact ⟨⟨added' ++ envCtx1.consts⟩, ⟨added' ++ envMod1.consts⟩,
              hinv', hbd', hlen', hag', htrie', hcaps', hrc', hex', hsub2, hm2, hc', hlc', huc',
              htlim_sync, fun b c hb hcp => (hcp_sync b c hb hcp).weaken hext, hcfk_sync⟩
      | mode1 _ isDefn isThm cv val hint tyH valH pTyH pValH hlim hnotBoth hanc hct hnat
          hfresh hres hproj hnd htyW hvalW hpTyW hpValW htyE hvalE hpTyB hpTyF hpValB hpValF =>
        dsimp only at *
        let tidx := g1.tasks.size
        have htidx_lt : tidx < gFinal.tasks.size := Nat.lt_of_lt_of_le (by simp [tidx]) htle2
        let tVal : HDeclTask .anon :=
          .valTask isThm isDefn false false false false g1.limit
            g1.ctx.hasNat g1.ctx.hasStr g1.ctx.hasPUnit g1.natOpCount
            cv.levelParams tyH valH pTyH (if isDefn then pValH else valH)
        have hteq_t : gFinal.tasks.getD tidx default = tVal := by
          rw [hteq2 tidx (by simp [tidx]), array_getD_push_spec g1.tasks _ default tidx (by simp [tidx]),
              cfkS_if_neg (Nat.lt_irrefl _)]
        have hlim32 : g1.limit < 2 ^ 32 := by omega
        have hsubAt : EnvThmSub (envAt (UInt32.ofNat g1.limit)) envMod1 :=
          cfkEnvAtOfCtx_thmSub hshapeF hinv1 hbd1 hag1 hpref1 hok1 hlim32 hsub1
        have hfeAt := cfkEnvAtOfCtx_find?_eq hshapeF hinv1 hbd1 hag1 hpref1 hok1 hlim32
        have hsubAtCtx : EnvThmSub (envAt (UInt32.ofNat g1.limit)) envCtx1 :=
          cfkEnvAtOfCtx_thmSub hshapeF hinv1 hbd1 hag1 hpref1 hok1 hlim32 (EnvThmSub.refl envCtx1)
        have hN_ok : g1.limit < 2 ^ 32 → g1.ctx.hasNat = true → natLitSupported (envAt (UInt32.ofNat g1.limit)) = true :=
          fun _ h => by rw [← hsubAtCtx.natLitSupported_eq, ← hcaps1.1]; exact h
        have hS_ok : g1.limit < 2 ^ 32 → g1.ctx.hasStr = true → strLitSupported (envAt (UInt32.ofNat g1.limit)) = true :=
          fun _ h => by rw [← hsubAtCtx.strLitSupported_eq, ← hcaps1.2.1]; exact h
        have hP_ok : g1.limit < 2 ^ 32 → g1.ctx.hasPUnit = true → punitReady (envAt (UInt32.ofNat g1.limit)) = true :=
          fun _ h => by rw [← hsubAtCtx.punitReady_eq, ← hcaps1.2.2]; exact h
        have hcfk_next : ∀ cfk, CfkStateProv gFinal.ctx gFinal.natOpCount gFinal.tasks fuel (tidx + 1) cfk →
            CfkWorkerStateInv g1.ctx envAt cfk := by
          intro cfk hcfk
          cases hcfk with
          | init _ isSmall => exact CfkWorkerState.init_inv hctx1 isSmall
          | @stepVal _ j _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj ht hlt hprev hrun =>
            by_cases hjlt : j < tidx
            · exact hcfk1 cfk (.stepVal hj ht hjlt hprev hrun)
            · have hjeq : j = tidx := by omega
              subst hjeq
              rw [hteq_t] at ht; dsimp only [tVal] at ht; cases ht
              rw [checkCfkValTaskFast_prefix_eq hpref1 (Nat.le_refl _)] at hrun
              have hst := cfkS_checkValTaskFast_eq_sound hctx1 (hcfk1 _ hprev) hN_ok hS_ok hP_ok hrun
              exact hst.1
        have haccI := htasks_acc tidx htidx_lt
        have hNatAcc : CfkNativeTaskAccepted gFinal.ctx gFinal.natOpCount gFinal.tasks tidx := by
          rcases haccI with hNat | hFast
          · exact hNat
          · exfalso
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, cfkIn, cfkOut, ht, hprev, hrun⟩ := hFast
            rw [hteq_t] at ht; dsimp only [tVal] at ht; cases ht
            rw [checkCfkValTaskFast_prefix_eq hpref1 (Nat.le_refl _)] at hrun
            have hst := cfkS_checkValTaskFast_eq_sound hctx1 (hcfk1 _ hprev) hN_ok hS_ok hP_ok hrun
            exact Bool.noConfusion (hst.2 rfl).preAnnT
        dsimp only [CfkNativeTaskAccepted] at hNatAcc
        rw [hteq_t] at hNatAcc
        obtain ⟨fuelV, cIn, cOut, hprovIn, hrunT⟩ := hNatAcc
        obtain ⟨hfaT, hidxT⟩ := finalHEnvAgree_of_prefix (envNatOpCount := gFinal.natOpCount) hag1 hbd1 hcaps1 hpref1
          tVal rfl rfl rfl
        have hexpVW : (if isDefn then pValH else valH).Wf := by cases isDefn <;> assumption
        have hcp_le : ∀ b c, b ≤ g1.limit →
            CfkCacheProv gFinal.ctx gFinal.natOpCount gFinal.tasks b c → c.Ok envCtx1 := by
          intro b c hb hcp
          induction hcp with
          | emptySmall _ => exact Ix.Kernel.CheckCache.Ok.empty _
          | emptyFull _ => exact Ix.Kernel.CheckCache.Ok.empty _
          | @stepVal _ j _ cPrev cNext _ _ _ _ _ _ tLim _ _ _ _ _ _ _ _ _ hj ht hjl hprev hrunJ ihc =>
            by_cases hjlt : j < tidx
            · have hlimj : tLim < g1.limit := by
                have h0 := htlim1 j hjlt; rw [← hteq1 j hjlt, ht] at h0; exact h0
              exact hcp1 _ cNext hlimj (.stepVal hj ht (Nat.le_refl _) hprev hrunJ)
            · have hjeq : j = tidx := by
                by_cases h : j = tidx
                · exact h
                · have hge : (g1.tasks.push tVal).size ≤ j := by rw [Array.size_push]; simp only [tidx] at hjlt; omega
                  have := htge2 j hge hj; rw [ht] at this; change g1.limit + 1 ≤ tLim at this; omega
              subst hjeq; rw [hteq_t] at ht; dsimp only [tVal] at ht; cases ht
              have hcPrev_ok : cPrev.Ok envCtx1 := ihc (Nat.le_refl _)
              rw [hteq_t] at hrunJ
              exact (checkHDeclPairCachedExpected_sound_prefix hfaT hag1 hcaps1 hidxT hwf1 hrc1 (fun _ => hnop1)
                htyW hvalW hpTyW hexpVW (fun hf _ => False.elim (Bool.noConfusion hf))
                (fun hf _ => False.elim (Bool.noConfusion hf)) hcPrev_ok hrunJ).1
          | @stepInd _ j cPrev cNext tLim _ _ _ _ _ _ _ _ hj ht hjl hprev hrunJ _ =>
            by_cases hjlt : j < tidx
            · have hlimj : tLim < g1.limit := by
                have h0 := htlim1 j hjlt; rw [← hteq1 j hjlt, ht] at h0; exact h0
              exact hcp1 _ cNext hlimj (.stepInd hj ht (Nat.le_refl _) hprev hrunJ)
            · have hjeq : j = tidx := by
                by_cases h : j = tidx
                · exact h
                · have hge : (g1.tasks.push tVal).size ≤ j := by rw [Array.size_push]; simp only [tidx] at hjlt; omega
                  have := htge2 j hge hj; rw [ht] at this; change g1.limit + 1 ≤ tLim at this; omega
              subst hjeq; rw [hteq_t] at ht; dsimp only [tVal] at ht; cases ht
        have hcIn_ok : cIn.Ok envCtx1 := hcp_le g1.limit cIn (Nat.le_refl _) hprovIn
        obtain ⟨_, tyA, stype, u, htyAW, _, htyPre, htyARes, hInfT, hSortT, hthmZ,
          valA, vtype, hvalAW, _, hvalPre, hvalARes, hInfV, hDefV⟩ :=
          checkHDeclPairCachedExpected_sound_prefix hfaT hag1 hcaps1 hidxT hwf1 hrc1 (fun _ => hnop1)
            htyW hvalW hpTyW hexpVW (fun hf _ => False.elim (Bool.noConfusion hf))
            (fun hf _ => False.elim (Bool.noConfusion hf)) hcIn_ok hrunT
        obtain ⟨_, hlbT, hfvT, _, _, hlpTA, hAnnT, htyEq⟩ := htyPre rfl
        obtain ⟨hlbV, hfvV, _, _, hlpVA, hAnnV, hvalEq⟩ := hvalPre rfl
        have hnoneE : (envCtx1.find? cv.name).isNone = true := by
          have := hag1.1 cv.name; rw [Option.isNone_iff_eq_none.mp hfresh] at this; rw [← this]; rfl
        have hnoneM : (envMod1.find? cv.name).isNone = true := by
          rw [← hsub1.equiv.find?_isNone cv.name]; exact hnoneE
        have hcvJ : ConstantValRunJ rulesJ envMod1 cv tyA.toExpr :=
          ⟨hnoneM, by rw [keyListContainsFO_eq] at hres; exact hres,
           by rw [keyIsProjFnShapeFO_eq] at hproj; exact hproj,
           hnd, htyE ▸ hlbT, htyE ▸ hfvT, htyE ▸ hAnnT, hlpTA,
           hsub1.equiv.constsResolve_eq _ |>.symm ▸ htyARes,
           stype, u, infer_of_thmSub hsub1 hInfT, red_of_thmSub hsub1 hSortT⟩
        have hvfJ : ValueFrontRunJ rulesJ envMod1 cv val tyA.toExpr valA.toExpr :=
          ⟨hvalE ▸ hlbV, hvalE ▸ hfvV, hvalE ▸ hAnnV, hlpVA,
           hsub1.equiv.constsResolve_eq _ |>.symm ▸ hvalARes,
           vtype, infer_of_thmSub hsub1 hInfV, defEq_of_thmSub hsub1 hDefV⟩
        have htyEqE : pTyH.toExpr = tyA.toExpr := by rw [← htyEq]
        let hci : HConstInfo .anon :=
          if isDefn then .defnInfo ⟨cv.name, cv.levelParams, pTyH⟩ pValH hint
          else if isThm then .thmInfo ⟨cv.name, cv.levelParams, pTyH⟩ (HExpr.mkBVar 0)
          else .axiomInfo ⟨cv.name, cv.levelParams, pTyH⟩
        let ciCtx : ConstantInfo .anon :=
          if isDefn then .defnInfo ⟨cv.name, cv.levelParams, pTyH.toExpr⟩ pValH.toExpr hint
          else if isThm then .thmInfo ⟨cv.name, cv.levelParams, pTyH.toExpr⟩ (.bvar 0)
          else .axiomInfo ⟨cv.name, cv.levelParams, pTyH.toExpr⟩
        let ciMod : ConstantInfo .anon :=
          if isDefn then .defnInfo ⟨cv.name, cv.levelParams, tyA.toExpr⟩ valA.toExpr hint
          else if isThm then .thmInfo ⟨cv.name, cv.levelParams, tyA.toExpr⟩ valA.toExpr
          else .axiomInfo ⟨cv.name, cv.levelParams, tyA.toExpr⟩
        have hciW : hci.Wf := by
          cases isDefn <;> cases isThm
          · exact hpTyW
          · exact ⟨hpTyW, .bvar 0⟩
          · exact ⟨hpTyW, hpValW⟩
          · exact ⟨hpTyW, hpValW⟩
        have hciTo : hci.toConstInfo = ciCtx := by cases isDefn <;> cases isThm <;> rfl
        have hname : ciCtx.name = cv.name := by cases isDefn <;> cases isThm <;> rfl
        have hextCtx : EnvExt envCtx1 ⟨ciCtx :: envCtx1.consts⟩ :=
          EnvExt.cons (by rw [hname]; exact Option.isNone_iff_eq_none.mp hnoneE)
            (fun _ => ne_projTableName_of_shape (by rw [hname, ← keyIsProjFnShapeFO_eq]; exact hproj) _)
        obtain ⟨hinv', _, hbd', hlen', hag', hcaps'⟩ :=
          FinalHCapsMatch.refresh_of_insertSlot hinv1 hag1 hbd1 (by omega) (by omega)
            (by rw [hname]; exact hnoneE) hciW hciTo hcaps1
        have hsub' : EnvThmSub ⟨ciCtx :: envCtx1.consts⟩ ⟨ciMod :: envMod1.consts⟩ := by
          cases isDefn with
          | true =>
            have hve := hvalEq rfl; simp only [↓reduceIte] at hve
            simp only [ciCtx, ciMod, ↓reduceIte, htyEqE, hve]; exact hsub1.cons_same _
          | false =>
            cases isThm with
            | true => simp only [ciCtx, ciMod, ↓reduceIte, Bool.false_eq_true, htyEqE]; exact hsub1.cons_thm_bvar _ _
            | false => simp only [ciCtx, ciMod, ↓reduceIte, Bool.false_eq_true, htyEqE]; exact hsub1.cons_same _
        have hrunM : DeclRunJ rulesJ (DeclUniformRunJ rulesJ Red envMod1) envMod1
            (if isDefn then .defnDecl cv val hint else if isThm then .thmDecl cv val else .opaqueDecl cv val)
            ⟨ciMod :: envMod1.consts⟩ := by
          cases isDefn with
          | true =>
            obtain ⟨hnoF, hdmF⟩ := hnat rfl; simp only [ciMod, ↓reduceIte]
            exact ⟨tyA.toExpr, valA.toExpr, hcvJ, hvfJ, rfl,
              (fun hc0 => by rw [keyListContainsFO_eq] at hnoF; rw [hnoF] at hc0; exact nomatch hc0),
              (fun hc0 => by rw [keyListContainsFO_eq] at hdmF; rw [hdmF] at hc0; exact nomatch hc0)⟩
          | false =>
            cases isThm with
            | true =>
              simp only [ciMod, ↓reduceIte, Bool.false_eq_true]
              exact ⟨tyA.toExpr, valA.toExpr, hcvJ,
                ⟨stype, u, infer_of_thmSub hsub1 hInfT, red_of_thmSub hsub1 hSortT, hthmZ rfl⟩,
                hvfJ, by simp [rulesJ_thmValue]⟩
            | false =>
              simp only [ciMod, ↓reduceIte, Bool.false_eq_true]
              exact ⟨tyA.toExpr, valA.toExpr, hcvJ, hvfJ, rfl⟩
        have hm' : EnvModelTU V .verified ⟨ciMod :: envMod1.consts⟩ :=
          declStep_preservesTU rulesJ_thmValue u1 hT1 (judgeSound_rulesJ_of u1.mp)
            (axiomBits_rulesJ envMod1) hE1 (fun hI => uniformStepOk V .anon u1 hT1 hE1 hI) hrunM
        have hrc' : RecCtorsResolved ⟨ciCtx :: envCtx1.consts⟩ :=
          hrc1.cons_nonRec (by cases isDefn <;> cases isThm <;> simp [ciCtx])
        have hex' : ∀ c ∈ (⟨ciCtx :: envCtx1.consts⟩ : Env .anon).consts, ConstExtraOk c := by
          intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
          · have hsh : cv.name.isProjFnShape = false := by rw [← keyIsProjFnShapeFO_eq]; exact hproj
            refine ⟨by rw [hname]; exact not_isConIxEmptyKey_of_not_isProjFnShape hsh,
              by cases isDefn <;> cases isThm <;> (intro _ _ h; dsimp only [ciCtx] at h; cases h),
              by intro _ _ h; cases isDefn <;> cases isThm <;> (dsimp only [ciCtx] at h; cases h); exact exprNoEmptyKeys_bvar0,
              by cases isDefn <;> cases isThm <;> (intro _ h; dsimp only [ciCtx] at h; cases h),
              by cases isDefn <;> cases isThm <;> (intro _ _ _ _ h; dsimp only [ciCtx] at h; cases h)⟩
          · exact hex1 c hc'
        exact ⟨⟨ciCtx :: envCtx1.consts⟩, ⟨ciMod :: envMod1.consts⟩,
          hinv', hbd', Nat.le_trans hlen' (Nat.succ_le_succ hlen1), hag', by rw [htrie1]; rfl, hcaps', hrc', hex',
          hsub', hm', hc1.weaken hextCtx, hlc1, huc1,
          fun i hi => by
            by_cases hlt : i < g1.tasks.size
            · rw [array_getD_push_spec g1.tasks _ default i (by omega), cfkS_if_pos hlt]
              exact Nat.lt_trans (htlim1 i hlt) (Nat.lt_succ_self _)
            · have heqi : i = g1.tasks.size := by rw [Array.size_push] at hi; omega
              subst heqi; rw [array_getD_push_spec g1.tasks _ default _ (Nat.lt_succ_self _), cfkS_if_neg (Nat.lt_irrefl _)]
              exact Nat.lt_succ_self _,
          fun b c hb hcp => (hcp_le b c (Nat.le_of_lt_succ hb) hcp).weaken hextCtx,
          fun cfk hc => cfkWorkerStateInv_prefix_mono hp12 (hcfk_next cfk (by simpa [Array.size_push, tidx] using hc))⟩
      | mode2Defn _ cv val hint tyH valH tyA valA tyRawA valRawA chkTyRes chkValRes
          c1' c2 uc1 uc2 hlim hanc hct hnat hfresh hres hproj hnd htyW hvalW htyE hvalE
          htyB htyF htyL hvalB hvalF hvalL hTyStep hValStep =>
        dsimp only at *
        obtain ⟨htyAW, htyRawE, hAnnT, htyAL, htyResPre, hc1_ok, huc1_ok⟩ :=
          hTyStep.sound hfa1 hag1 hcaps1 hwf1 hrc1 (fun _ => hnop1) htyW htyE htyB htyF htyL hc1 huc1
        obtain ⟨hvalAW, hvalRawE, hAnnV, hvalAL, hvalResPre, hc2_ok, huc2_ok⟩ :=
          hValStep.sound hfa1 hag1 hcaps1 hwf1 hrc1 (fun _ => hnop1) hvalW hvalE hvalB hvalF hvalL hc1_ok huc1_ok
        let tidx := g1.tasks.size
        have htidx_lt : tidx < gFinal.tasks.size := Nat.lt_of_lt_of_le (by simp [tidx]) htle2
        let tVal : HDeclTask .anon :=
          .valTask false false true true chkTyRes chkValRes g1.limit
            g1.ctx.hasNat g1.ctx.hasStr g1.ctx.hasPUnit g1.natOpCount
            cv.levelParams tyA valA tyA valA
        have hteq_t : gFinal.tasks.getD tidx default = tVal := by
          rw [hteq2 tidx (by simp [tidx]), array_getD_push_spec g1.tasks _ default tidx (by simp [tidx]),
              cfkS_if_neg (Nat.lt_irrefl _)]
        have hlim32 : g1.limit < 2 ^ 32 := by omega
        have hsubAt : EnvThmSub (envAt (UInt32.ofNat g1.limit)) envMod1 :=
          cfkEnvAtOfCtx_thmSub hshapeF hinv1 hbd1 hag1 hpref1 hok1 hlim32 hsub1
        have hsubAtCtx : EnvThmSub (envAt (UInt32.ofNat g1.limit)) envCtx1 :=
          cfkEnvAtOfCtx_thmSub hshapeF hinv1 hbd1 hag1 hpref1 hok1 hlim32 (EnvThmSub.refl envCtx1)
        have hN_ok : g1.limit < 2 ^ 32 → g1.ctx.hasNat = true → natLitSupported (envAt (UInt32.ofNat g1.limit)) = true :=
          fun _ h => by rw [← hsubAtCtx.natLitSupported_eq, ← hcaps1.1]; exact h
        have hS_ok : g1.limit < 2 ^ 32 → g1.ctx.hasStr = true → strLitSupported (envAt (UInt32.ofNat g1.limit)) = true :=
          fun _ h => by rw [← hsubAtCtx.strLitSupported_eq, ← hcaps1.2.1]; exact h
        have hP_ok : g1.limit < 2 ^ 32 → g1.ctx.hasPUnit = true → punitReady (envAt (UInt32.ofNat g1.limit)) = true :=
          fun _ h => by rw [← hsubAtCtx.punitReady_eq, ← hcaps1.2.2]; exact h
        have hcfk_next : ∀ cfk, CfkStateProv gFinal.ctx gFinal.natOpCount gFinal.tasks fuel (tidx + 1) cfk →
            CfkWorkerStateInv g1.ctx envAt cfk := by
          intro cfk hcfk
          cases hcfk with
          | init _ isSmall => exact CfkWorkerState.init_inv hctx1 isSmall
          | @stepVal _ j _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj ht hlt hprev hrun =>
            by_cases hjlt : j < tidx
            · exact hcfk1 cfk (.stepVal hj ht hjlt hprev hrun)
            · have hjeq : j = tidx := by omega
              subst hjeq; rw [hteq_t] at ht; dsimp only [tVal] at ht; cases ht
              rw [checkCfkValTaskFast_prefix_eq hpref1 (Nat.le_refl _)] at hrun
              have hst := cfkS_checkValTaskFast_eq_sound hctx1 (hcfk1 _ hprev) hN_ok hS_ok hP_ok hrun
              exact hst.1
        obtain ⟨hfaT, hidxT⟩ := finalHEnvAgree_of_prefix (envNatOpCount := gFinal.natOpCount) hag1 hbd1 hcaps1 hpref1
          tVal rfl rfl rfl
        have hcp_le : ∀ b c, b ≤ g1.limit →
            CfkCacheProv gFinal.ctx gFinal.natOpCount gFinal.tasks b c → c.Ok envCtx1 := by
          intro b c hb hcp
          induction hcp with
          | emptySmall _ => exact Ix.Kernel.CheckCache.Ok.empty _
          | emptyFull _ => exact Ix.Kernel.CheckCache.Ok.empty _
          | @stepVal _ j _ cPrev cNext _ _ _ _ _ _ tLim _ _ _ _ _ _ _ _ _ hj ht hjl hprev hrunJ ihc =>
            by_cases hjlt : j < tidx
            · have hlimj : tLim < g1.limit := by
                have h0 := htlim1 j hjlt; rw [← hteq1 j hjlt, ht] at h0; exact h0
              exact hcp1 _ cNext hlimj (.stepVal hj ht (Nat.le_refl _) hprev hrunJ)
            · have hjeq : j = tidx := by
                by_cases h : j = tidx
                · exact h
                · have hge : (g1.tasks.push tVal).size ≤ j := by rw [Array.size_push]; simp only [tidx] at hjlt; omega
                  have := htge2 j hge hj; rw [ht] at this; change g1.limit + 1 ≤ tLim at this; omega
              subst hjeq; rw [hteq_t] at ht; dsimp only [tVal] at ht; cases ht
              have hcPrev_ok : cPrev.Ok envCtx1 := ihc (Nat.le_refl _)
              rw [hteq_t] at hrunJ
              exact (checkHDeclPairCachedExpected_sound_prefix hfaT hag1 hcaps1 hidxT hwf1 hrc1 (fun _ => hnop1)
                htyAW hvalAW htyAW hvalAW (fun _ h => htyResPre h) (fun _ h => hvalResPre h) hcPrev_ok hrunJ).1
          | @stepInd _ j cPrev cNext tLim _ _ _ _ _ _ _ _ hj ht hjl hprev hrunJ _ =>
            by_cases hjlt : j < tidx
            · have hlimj : tLim < g1.limit := by
                have h0 := htlim1 j hjlt; rw [← hteq1 j hjlt, ht] at h0; exact h0
              exact hcp1 _ cNext hlimj (.stepInd hj ht (Nat.le_refl _) hprev hrunJ)
            · have hjeq : j = tidx := by
                by_cases h : j = tidx
                · exact h
                · have hge : (g1.tasks.push tVal).size ≤ j := by rw [Array.size_push]; simp only [tidx] at hjlt; omega
                  have := htge2 j hge hj; rw [ht] at this; change g1.limit + 1 ≤ tLim at this; omega
              subst hjeq; rw [hteq_t] at ht; dsimp only [tVal] at ht; cases ht
        have hnoneE : (envCtx1.find? cv.name).isNone = true := by
          have := hag1.1 cv.name; rw [Option.isNone_iff_eq_none.mp hfresh] at this; rw [← this]; rfl
        let ci : ConstantInfo .anon := .defnInfo ⟨cv.name, cv.levelParams, tyA.toExpr⟩ valA.toExpr hint
        let hci : HConstInfo .anon := .defnInfo ⟨cv.name, cv.levelParams, tyA⟩ valA hint
        have hm' : EnvModelTU V .verified ⟨ci :: envMod1.consts⟩ := by
          rcases htasks_acc tidx htidx_lt with hNat | hFast
          · dsimp only [CfkNativeTaskAccepted] at hNat; rw [hteq_t] at hNat
            obtain ⟨fuelV, cIn, cOut, hprovIn, hrunT⟩ := hNat
            have hcIn_ok : cIn.Ok envCtx1 := hcp_le g1.limit cIn (Nat.le_refl _) hprovIn
            obtain ⟨_, tyA', stype, u, _, htyEq, _, htyARes, hInfT, hSortT, _,
              valA', vtype, _, hvalEq, _, hvalARes, hInfV, hDefV⟩ :=
              checkHDeclPairCachedExpected_sound_prefix hfaT hag1 hcaps1 hidxT hwf1 hrc1 (fun _ => hnop1)
                htyAW hvalAW htyAW hvalAW (fun _ h => htyResPre h) (fun _ h => hvalResPre h) hcIn_ok hrunT
            have htyA'eq : tyA' = tyA := htyEq rfl
            have hvalA'eq : valA' = valA := hvalEq rfl
            subst tyA' valA'
            have hnoneM : (envMod1.find? cv.name).isNone = true := by
              rw [← hsub1.equiv.find?_isNone cv.name]; exact hnoneE
            have hcvJ : ConstantValRunJ rulesJ envMod1 cv tyA.toExpr :=
              ⟨hnoneM, by rw [keyListContainsFO_eq] at hres; exact hres,
               by rw [keyIsProjFnShapeFO_eq] at hproj; exact hproj,
               hnd, htyE ▸ htyB, htyE ▸ htyF, htyE ▸ hAnnT, htyAL,
               hsub1.equiv.constsResolve_eq _ |>.symm ▸ htyARes,
               stype, u, infer_of_thmSub hsub1 hInfT, red_of_thmSub hsub1 hSortT⟩
            have hvfJ : ValueFrontRunJ rulesJ envMod1 cv val tyA.toExpr valA.toExpr :=
              ⟨hvalE ▸ hvalB, hvalE ▸ hvalF, hvalE ▸ hAnnV, hvalAL,
               hsub1.equiv.constsResolve_eq _ |>.symm ▸ hvalARes,
               vtype, infer_of_thmSub hsub1 hInfV, defEq_of_thmSub hsub1 hDefV⟩
            have hrunM : DeclRunJ rulesJ (DeclUniformRunJ rulesJ Red envMod1)
                envMod1 (.defnDecl cv val hint) ⟨ci :: envMod1.consts⟩ :=
              ⟨tyA.toExpr, valA.toExpr, hcvJ, hvfJ, rfl,
               (fun hc0 => by have h1 := hnat.1; rw [keyListContainsFO_eq] at h1; rw [h1] at hc0; exact nomatch hc0),
               (fun hc0 => by have h2 := hnat.2; rw [keyListContainsFO_eq] at h2; rw [h2] at hc0; exact nomatch hc0)⟩
            exact declStep_preservesTU rulesJ_thmValue u1 hT1 (judgeSound_rulesJ_of u1.mp)
              (axiomBits_rulesJ envMod1) hE1 (fun hI => uniformStepOk V .anon u1 hT1 hE1 hI) hrunM
          · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, cfkIn, cfkOut, ht, hprev, hrun⟩ := hFast
            rw [hteq_t] at ht; dsimp only [tVal] at ht; cases ht
            rw [checkCfkValTaskFast_prefix_eq hpref1 (Nat.le_refl _)] at hrun
            have hst := cfkS_checkValTaskFast_eq_sound hctx1 (hcfk1 _ hprev) hN_ok hS_ok hP_ok hrun
            exact cfkFast_mode2Defn_step u1 hT1 hE1 hsub1 hsubAt hnoneE
              (by rw [keyListContainsFO_eq] at hres; exact hres)
              (by rw [keyIsProjFnShapeFO_eq] at hproj; exact hproj)
              ⟨by rw [← keyListContainsFO_eq]; exact hnat.1, by rw [← keyListContainsFO_eq]; exact hnat.2⟩
              hnd (htyE ▸ htyB) (htyE ▸ htyF) (htyE ▸ hAnnT) htyAL
              (hvalE ▸ hvalB) (hvalE ▸ hvalF) (hvalE ▸ hAnnV) hvalAL (hst.2 rfl)
        have hextCtx : EnvExt envCtx1 ⟨ci :: envCtx1.consts⟩ :=
          EnvExt.cons (Option.isNone_iff_eq_none.mp hnoneE)
            (fun _ => ne_projTableName_of_shape (by rw [← keyIsProjFnShapeFO_eq]; exact hproj) _)
        obtain ⟨hinv', _, hbd', hlen', hag', hcaps'⟩ :=
          FinalHCapsMatch.refresh_of_insertSlot hinv1 hag1 hbd1 (by omega) (by omega)
            (ci := ci) (hci := hci) hnoneE ⟨htyAW, hvalAW⟩ rfl hcaps1
        have hrc' : RecCtorsResolved ⟨ci :: envCtx1.consts⟩ := hrc1.cons_nonRec (by simp [ci])
        have hex' : ∀ c ∈ (⟨ci :: envCtx1.consts⟩ : Env .anon).consts, ConstExtraOk c := by
          intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
          · exact ⟨not_isConIxEmptyKey_of_not_isProjFnShape (by rw [← keyIsProjFnShapeFO_eq]; exact hproj),
              (fun _ _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ h => nomatch h), (fun _ _ _ _ h => nomatch h)⟩
          · exact hex1 c hc'
        refine ⟨⟨ci :: envCtx1.consts⟩, ⟨ci :: envMod1.consts⟩,
          hinv', hbd', Nat.le_trans hlen' (Nat.succ_le_succ hlen1), hag', ?_, hcaps', hrc', hex',
          hsub1.cons_same ci, hm', hc2_ok.weaken hextCtx, hlc1, huc2_ok,
          fun i hi => by
            by_cases hlt : i < g1.tasks.size
            · rw [array_getD_push_spec g1.tasks _ default i (by omega), cfkS_if_pos hlt]
              exact Nat.lt_trans (htlim1 i hlt) (Nat.lt_succ_self _)
            · have heqi : i = g1.tasks.size := by rw [Array.size_push] at hi; omega
              subst heqi; rw [array_getD_push_spec g1.tasks _ default _ (Nat.lt_succ_self _), cfkS_if_neg (Nat.lt_irrefl _)]
              exact Nat.lt_succ_self _,
          fun b c hb hcp => (hcp_le b c (Nat.le_of_lt_succ hb) hcp).weaken hextCtx,
          fun cfk hc => cfkWorkerStateInv_prefix_mono hp12 (hcfk_next cfk (by simpa [Array.size_push, tidx] using hc))⟩
        rw [htrie1]
        change (Ix.Kernel.mkTrieOfEnv envCtx1).overlay (.defnInfo ⟨cv.name, cv.levelParams, tyRawA⟩ valRawA hint) =
          Ix.Kernel.mkTrieOfEnv ⟨.defnInfo ⟨cv.name, cv.levelParams, tyA.toExpr⟩ valA.toExpr hint :: envCtx1.consts⟩
        rw [← htyRawE, ← hvalRawE]; rfl
      | mode2NonDefn _ isThm cv val tyH valH tyA tyRawA chkTyRes c1' uc1
          hlim hanc hct hfresh hres hproj hnd htyW hvalW htyE hvalE htyB htyF htyL hTyStep =>
        dsimp only at *
        obtain ⟨htyAW, htyRawE, hAnnT, htyAL, htyResPre, hc1_ok, huc1_ok⟩ :=
          hTyStep.sound hfa1 hag1 hcaps1 hwf1 hrc1 (fun _ => hnop1) htyW htyE htyB htyF htyL hc1 huc1
        let tidx := g1.tasks.size
        have htidx_lt : tidx < gFinal.tasks.size := Nat.lt_of_lt_of_le (by simp [tidx]) htle2
        let tVal : HDeclTask .anon :=
          .valTask isThm false true false chkTyRes false g1.limit
            g1.ctx.hasNat g1.ctx.hasStr g1.ctx.hasPUnit g1.natOpCount
            cv.levelParams tyA valH tyA valH
        have hteq_t : gFinal.tasks.getD tidx default = tVal := by
          rw [hteq2 tidx (by simp [tidx]), array_getD_push_spec g1.tasks _ default tidx (by simp [tidx]),
              cfkS_if_neg (Nat.lt_irrefl _)]
        have hlim32 : g1.limit < 2 ^ 32 := by omega
        have hsubAt : EnvThmSub (envAt (UInt32.ofNat g1.limit)) envMod1 :=
          cfkEnvAtOfCtx_thmSub hshapeF hinv1 hbd1 hag1 hpref1 hok1 hlim32 hsub1
        have hsubAtCtx : EnvThmSub (envAt (UInt32.ofNat g1.limit)) envCtx1 :=
          cfkEnvAtOfCtx_thmSub hshapeF hinv1 hbd1 hag1 hpref1 hok1 hlim32 (EnvThmSub.refl envCtx1)
        have hN_ok : g1.limit < 2 ^ 32 → g1.ctx.hasNat = true → natLitSupported (envAt (UInt32.ofNat g1.limit)) = true :=
          fun _ h => by rw [← hsubAtCtx.natLitSupported_eq, ← hcaps1.1]; exact h
        have hS_ok : g1.limit < 2 ^ 32 → g1.ctx.hasStr = true → strLitSupported (envAt (UInt32.ofNat g1.limit)) = true :=
          fun _ h => by rw [← hsubAtCtx.strLitSupported_eq, ← hcaps1.2.1]; exact h
        have hP_ok : g1.limit < 2 ^ 32 → g1.ctx.hasPUnit = true → punitReady (envAt (UInt32.ofNat g1.limit)) = true :=
          fun _ h => by rw [← hsubAtCtx.punitReady_eq, ← hcaps1.2.2]; exact h
        have hcfk_next : ∀ cfk, CfkStateProv gFinal.ctx gFinal.natOpCount gFinal.tasks fuel (tidx + 1) cfk →
            CfkWorkerStateInv g1.ctx envAt cfk := by
          intro cfk hcfk
          cases hcfk with
          | init _ isSmall => exact CfkWorkerState.init_inv hctx1 isSmall
          | @stepVal _ j _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj ht hlt hprev hrun =>
            by_cases hjlt : j < tidx
            · exact hcfk1 cfk (.stepVal hj ht hjlt hprev hrun)
            · have hjeq : j = tidx := by omega
              subst hjeq; rw [hteq_t] at ht; dsimp only [tVal] at ht; cases ht
              rw [checkCfkValTaskFast_prefix_eq hpref1 (Nat.le_refl _)] at hrun
              have hst := cfkS_checkValTaskFast_eq_sound hctx1 (hcfk1 _ hprev) hN_ok hS_ok hP_ok hrun
              exact hst.1
        obtain ⟨hfaT, hidxT⟩ := finalHEnvAgree_of_prefix (envNatOpCount := gFinal.natOpCount) hag1 hbd1 hcaps1 hpref1
          tVal rfl rfl rfl
        have hcp_le : ∀ b c, b ≤ g1.limit →
            CfkCacheProv gFinal.ctx gFinal.natOpCount gFinal.tasks b c → c.Ok envCtx1 := by
          intro b c hb hcp
          induction hcp with
          | emptySmall _ => exact Ix.Kernel.CheckCache.Ok.empty _
          | emptyFull _ => exact Ix.Kernel.CheckCache.Ok.empty _
          | @stepVal _ j _ cPrev cNext _ _ _ _ _ _ tLim _ _ _ _ _ _ _ _ _ hj ht hjl hprev hrunJ ihc =>
            by_cases hjlt : j < tidx
            · have hlimj : tLim < g1.limit := by
                have h0 := htlim1 j hjlt; rw [← hteq1 j hjlt, ht] at h0; exact h0
              exact hcp1 _ cNext hlimj (.stepVal hj ht (Nat.le_refl _) hprev hrunJ)
            · have hjeq : j = tidx := by
                by_cases h : j = tidx
                · exact h
                · have hge : (g1.tasks.push tVal).size ≤ j := by rw [Array.size_push]; simp only [tidx] at hjlt; omega
                  have := htge2 j hge hj; rw [ht] at this; change g1.limit + 1 ≤ tLim at this; omega
              subst hjeq; rw [hteq_t] at ht; dsimp only [tVal] at ht; cases ht
              have hcPrev_ok : cPrev.Ok envCtx1 := ihc (Nat.le_refl _)
              rw [hteq_t] at hrunJ
              exact (checkHDeclPairCachedExpected_sound_prefix hfaT hag1 hcaps1 hidxT hwf1 hrc1 (fun _ => hnop1)
                htyAW hvalW htyAW hvalW (fun _ h => htyResPre h)
                (fun hf _ => False.elim (Bool.noConfusion hf)) hcPrev_ok hrunJ).1
          | @stepInd _ j cPrev cNext tLim _ _ _ _ _ _ _ _ hj ht hjl hprev hrunJ _ =>
            by_cases hjlt : j < tidx
            · have hlimj : tLim < g1.limit := by
                have h0 := htlim1 j hjlt; rw [← hteq1 j hjlt, ht] at h0; exact h0
              exact hcp1 _ cNext hlimj (.stepInd hj ht (Nat.le_refl _) hprev hrunJ)
            · have hjeq : j = tidx := by
                by_cases h : j = tidx
                · exact h
                · have hge : (g1.tasks.push tVal).size ≤ j := by rw [Array.size_push]; simp only [tidx] at hjlt; omega
                  have := htge2 j hge hj; rw [ht] at this; change g1.limit + 1 ≤ tLim at this; omega
              subst hjeq; rw [hteq_t] at ht; dsimp only [tVal] at ht; cases ht
        have hnoneE : (envCtx1.find? cv.name).isNone = true := by
          have := hag1.1 cv.name; rw [Option.isNone_iff_eq_none.mp hfresh] at this; rw [← this]; rfl
        have hModStep : ∃ valStored : Expr .anon,
            let ciMod : ConstantInfo .anon :=
              if isThm then .thmInfo ⟨cv.name, cv.levelParams, tyA.toExpr⟩ valStored
              else .axiomInfo ⟨cv.name, cv.levelParams, tyA.toExpr⟩
            EnvModelTU V .verified ⟨ciMod :: envMod1.consts⟩ := by
          rcases htasks_acc tidx htidx_lt with hNat | hFast
          · dsimp only [CfkNativeTaskAccepted] at hNat; rw [hteq_t] at hNat
            obtain ⟨fuelV, cIn, cOut, hprovIn, hrunT⟩ := hNat
            have hcIn_ok : cIn.Ok envCtx1 := hcp_le g1.limit cIn (Nat.le_refl _) hprovIn
            obtain ⟨_, tyA', stype, u, _, htyEq, _, htyARes, hInfT, hSortT, hthmZ,
              valA, vtype, _, _, hvalPre, hvalARes, hInfV, hDefV⟩ :=
              checkHDeclPairCachedExpected_sound_prefix hfaT hag1 hcaps1 hidxT hwf1 hrc1 (fun _ => hnop1)
                htyAW hvalW htyAW hvalW (fun _ h => htyResPre h)
                (fun hf _ => False.elim (Bool.noConfusion hf)) hcIn_ok hrunT
            have htyA'eq : tyA' = tyA := htyEq rfl
            subst tyA'
            obtain ⟨hlbV, hfvV, _, _, hlpVA, hAnnV, _⟩ := hvalPre rfl
            have hnoneM : (envMod1.find? cv.name).isNone = true := by
              rw [← hsub1.equiv.find?_isNone cv.name]; exact hnoneE
            have hcvJ : ConstantValRunJ rulesJ envMod1 cv tyA.toExpr :=
              ⟨hnoneM, by rw [keyListContainsFO_eq] at hres; exact hres,
               by rw [keyIsProjFnShapeFO_eq] at hproj; exact hproj,
               hnd, htyE ▸ htyB, htyE ▸ htyF, htyE ▸ hAnnT, htyAL,
               hsub1.equiv.constsResolve_eq _ |>.symm ▸ htyARes,
               stype, u, infer_of_thmSub hsub1 hInfT, red_of_thmSub hsub1 hSortT⟩
            have hvfJ : ValueFrontRunJ rulesJ envMod1 cv val tyA.toExpr valA.toExpr :=
              ⟨hvalE ▸ hlbV, hvalE ▸ hfvV, hvalE ▸ hAnnV, hlpVA,
               hsub1.equiv.constsResolve_eq _ |>.symm ▸ hvalARes,
               vtype, infer_of_thmSub hsub1 hInfV, defEq_of_thmSub hsub1 hDefV⟩
            refine ⟨valA.toExpr, ?_⟩
            have hrunM : DeclRunJ rulesJ (DeclUniformRunJ rulesJ Red envMod1) envMod1
                (if isThm then .thmDecl cv val else .opaqueDecl cv val)
                ⟨(if isThm then .thmInfo ⟨cv.name, cv.levelParams, tyA.toExpr⟩ valA.toExpr
                  else .axiomInfo ⟨cv.name, cv.levelParams, tyA.toExpr⟩) :: envMod1.consts⟩ := by
              cases isThm with
              | true =>
                exact ⟨tyA.toExpr, valA.toExpr, hcvJ,
                  ⟨stype, u, infer_of_thmSub hsub1 hInfT, red_of_thmSub hsub1 hSortT, hthmZ rfl⟩,
                  hvfJ, by simp [rulesJ_thmValue]⟩
              | false => exact ⟨tyA.toExpr, valA.toExpr, hcvJ, hvfJ, rfl⟩
            exact declStep_preservesTU rulesJ_thmValue u1 hT1 (judgeSound_rulesJ_of u1.mp)
              (axiomBits_rulesJ envMod1) hE1 (fun hI => uniformStepOk V .anon u1 hT1 hE1 hI) hrunM
          · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, cfkIn, cfkOut, ht, hprev, hrun⟩ := hFast
            rw [hteq_t] at ht; dsimp only [tVal] at ht; cases ht
            rw [checkCfkValTaskFast_prefix_eq hpref1 (Nat.le_refl _)] at hrun
            have hst := cfkS_checkValTaskFast_eq_sound hctx1 (hcfk1 _ hprev) hN_ok hS_ok hP_ok hrun
            exact cfkFast_mode2NonDefn_step u1 hT1 hE1 hsub1 hsubAt hnoneE
              (by rw [keyListContainsFO_eq] at hres; exact hres)
              (by rw [keyIsProjFnShapeFO_eq] at hproj; exact hproj)
              hnd (htyE ▸ htyB) (htyE ▸ htyF) (htyE ▸ hAnnT) htyAL (hst.2 rfl)
        obtain ⟨valStored, hm'⟩ := hModStep
        let hci : HConstInfo .anon :=
          if isThm then .thmInfo ⟨cv.name, cv.levelParams, tyA⟩ (HExpr.mkBVar 0)
          else .axiomInfo ⟨cv.name, cv.levelParams, tyA⟩
        let ciCtx : ConstantInfo .anon :=
          if isThm then .thmInfo ⟨cv.name, cv.levelParams, tyA.toExpr⟩ (.bvar 0)
          else .axiomInfo ⟨cv.name, cv.levelParams, tyA.toExpr⟩
        let ciMod : ConstantInfo .anon :=
          if isThm then .thmInfo ⟨cv.name, cv.levelParams, tyA.toExpr⟩ valStored
          else .axiomInfo ⟨cv.name, cv.levelParams, tyA.toExpr⟩
        have hciW : hci.Wf := by cases isThm; exact htyAW; exact ⟨htyAW, .bvar 0⟩
        have hciTo : hci.toConstInfo = ciCtx := by cases isThm <;> rfl
        have hname : ciCtx.name = cv.name := by cases isThm <;> rfl
        have hextCtx : EnvExt envCtx1 ⟨ciCtx :: envCtx1.consts⟩ :=
          EnvExt.cons (by rw [hname]; exact Option.isNone_iff_eq_none.mp hnoneE)
            (fun _ => ne_projTableName_of_shape (by rw [hname, ← keyIsProjFnShapeFO_eq]; exact hproj) _)
        obtain ⟨hinv', _, hbd', hlen', hag', hcaps'⟩ :=
          FinalHCapsMatch.refresh_of_insertSlot hinv1 hag1 hbd1 (by omega) (by omega)
            (by rw [hname]; exact hnoneE) hciW hciTo hcaps1
        have hsub' : EnvThmSub ⟨ciCtx :: envCtx1.consts⟩ ⟨ciMod :: envMod1.consts⟩ := by
          cases isThm with
          | true => exact hsub1.cons_thm_bvar _ _
          | false => exact hsub1.cons_same _
        have hrc' : RecCtorsResolved ⟨ciCtx :: envCtx1.consts⟩ :=
          hrc1.cons_nonRec (by cases isThm <;> simp [ciCtx])
        have hex' : ∀ c ∈ (⟨ciCtx :: envCtx1.consts⟩ : Env .anon).consts, ConstExtraOk c := by
          intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
          · have hsh : cv.name.isProjFnShape = false := by rw [← keyIsProjFnShapeFO_eq]; exact hproj
            refine ⟨by rw [hname]; exact not_isConIxEmptyKey_of_not_isProjFnShape hsh,
              by cases isThm <;> (intro _ _ h; dsimp only [ciCtx] at h; cases h),
              by intro _ _ h; cases isThm <;> (dsimp only [ciCtx] at h; cases h); exact exprNoEmptyKeys_bvar0,
              by cases isThm <;> (intro _ h; dsimp only [ciCtx] at h; cases h),
              by cases isThm <;> (intro _ _ _ _ h; dsimp only [ciCtx] at h; cases h)⟩
          · exact hex1 c hc'
        refine ⟨⟨ciCtx :: envCtx1.consts⟩, ⟨ciMod :: envMod1.consts⟩,
          hinv', hbd', Nat.le_trans hlen' (Nat.succ_le_succ hlen1), hag', ?_, hcaps', hrc', hex',
          hsub', hm', hc1_ok.weaken hextCtx, hlc1, huc1_ok,
          fun i hi => by
            by_cases hlt : i < g1.tasks.size
            · rw [array_getD_push_spec g1.tasks _ default i (by omega), cfkS_if_pos hlt]
              exact Nat.lt_trans (htlim1 i hlt) (Nat.lt_succ_self _)
            · have heqi : i = g1.tasks.size := by rw [Array.size_push] at hi; omega
              subst heqi; rw [array_getD_push_spec g1.tasks _ default _ (Nat.lt_succ_self _), cfkS_if_neg (Nat.lt_irrefl _)]
              exact Nat.lt_succ_self _,
          fun b c hb hcp => (hcp_le b c (Nat.le_of_lt_succ hb) hcp).weaken hextCtx,
          fun cfk hc => cfkWorkerStateInv_prefix_mono hp12 (hcfk_next cfk (by simpa [Array.size_push, tidx] using hc))⟩
        rw [htrie1]
        cases isThm <;> simp only [ciCtx, ↓reduceIte, Bool.false_eq_true] <;> rw [← htyRawE] <;> rfl
      | indPar _ block nP plannedAdded ctx' limit' env' indTrie' lc'
          hlim hanc hpin hpOk hparts hne hnb hseq hrcOk =>
        dsimp only at *
        have hlimGt : g1.limit < limit' := by
          have hleLen := seqInstallList_limit_eq hseq
          have hpos : 0 < plannedAdded.reverse.length := by
            cases plannedAdded with | nil => exact nomatch hne | cons _ _ => simp
          omega
        let tidx := g1.tasks.size
        have htidx_lt : tidx < gFinal.tasks.size := Nat.lt_of_lt_of_le (by simp [tidx]) htle2
        let tInd : HDeclTask .anon :=
          .indTask g1.limit g1.ctx.hasNat g1.ctx.hasStr g1.ctx.hasPUnit g1.natOpCount
            nP g1.indTrie block plannedAdded
        have hteq_t : gFinal.tasks.getD tidx default = tInd := by
          rw [hteq2 tidx (by simp [tidx]), array_getD_push_spec g1.tasks _ default tidx (by simp [tidx]),
              cfkS_if_neg (Nat.lt_irrefl _)]
        have hNatAcc : CfkNativeTaskAccepted gFinal.ctx gFinal.natOpCount gFinal.tasks tidx := by
          rcases htasks_acc tidx htidx_lt with hNat | hFast
          · exact hNat
          · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ht, _, _⟩ := hFast
            rw [hteq_t] at ht; dsimp only [tInd] at ht; cases ht
        dsimp only [CfkNativeTaskAccepted] at hNatAcc
        rw [hteq_t] at hNatAcc
        obtain ⟨cIn, cOut, hprovIn, hrunT⟩ := hNatAcc
        obtain ⟨hfaT, hidxT⟩ := finalHEnvAgree_of_prefix (envNatOpCount := gFinal.natOpCount) hag1 hbd1 hcaps1 hpref1
          tInd rfl rfl rfl
        have hcp_le : ∀ b c, b ≤ g1.limit →
            CfkCacheProv gFinal.ctx gFinal.natOpCount gFinal.tasks b c → c.Ok envCtx1 := by
          intro b c hb hcp
          induction hcp with
          | emptySmall _ => exact Ix.Kernel.CheckCache.Ok.empty _
          | emptyFull _ => exact Ix.Kernel.CheckCache.Ok.empty _
          | @stepVal _ j _ cPrev cNext _ _ _ _ _ _ tLim _ _ _ _ _ _ _ _ _ hj ht hjl hprev hrunJ _ =>
            by_cases hjlt : j < tidx
            · have hlimj : tLim < g1.limit := by
                have h0 := htlim1 j hjlt; rw [← hteq1 j hjlt, ht] at h0; exact h0
              exact hcp1 _ cNext hlimj (.stepVal hj ht (Nat.le_refl _) hprev hrunJ)
            · have hjeq : j = tidx := by
                by_cases h : j = tidx
                · exact h
                · have hge : (g1.tasks.push tInd).size ≤ j := by rw [Array.size_push]; simp only [tidx] at hjlt; omega
                  have := htge2 j hge hj; rw [ht] at this; change limit' ≤ tLim at this; omega
              subst hjeq; rw [hteq_t] at ht; dsimp only [tInd] at ht; cases ht
          | @stepInd _ j cPrev cNext tLim _ _ _ _ _ _ _ _ hj ht hjl hprev hrunJ ihc =>
            by_cases hjlt : j < tidx
            · have hlimj : tLim < g1.limit := by
                have h0 := htlim1 j hjlt; rw [← hteq1 j hjlt, ht] at h0; exact h0
              exact hcp1 _ cNext hlimj (.stepInd hj ht (Nat.le_refl _) hprev hrunJ)
            · have hjeq : j = tidx := by
                by_cases h : j = tidx
                · exact h
                · have hge : (g1.tasks.push tInd).size ≤ j := by rw [Array.size_push]; simp only [tidx] at hjlt; omega
                  have := htge2 j hge hj; rw [ht] at this; change limit' ≤ tLim at this; omega
              subst hjeq; rw [hteq_t] at ht; dsimp only [tInd] at ht; cases ht
              have hcPrev_ok : cPrev.Ok envCtx1 := ihc (Nat.le_refl _)
              rw [hteq_t] at hrunJ
              exact (checkIndBlockTaskCached_sound_prefix hag1 hidxT htrie1 hwf1 hcPrev_ok hrunJ).1
        have hcIn_ok : cIn.Ok envCtx1 := hcp_le g1.limit cIn (Nat.le_refl _) hprovIn
        have hU_nd : DeclUniformRunJ Ix.Kernel.Semantics.rulesJND Ix.Kernel.Rules.RedND envCtx1 block nP
            ⟨plannedAdded ++ envCtx1.consts⟩ :=
          (checkIndBlockTaskCached_sound_prefix hag1 hidxT htrie1 hwf1 hcIn_ok hrunT).2
        obtain ⟨added', _, hseqCtx⟩ := seqInstallList_env_irrel plannedAdded.reverse
          g1.ctx g1.limit Env.empty envCtx1 g1.indTrie g1.lc ctx' limit' env' indTrie' lc' hseq
        obtain ⟨hinv', _, _, hbd', hlen', hag', htr', hcaps', hlc', hrev, hkeepV, _⟩ :=
          seqInstallList_spec hinv1 hbd1 hlen1 hag1 htrie1 hcaps1 hlc1 hseqCtx
        have henvEq : ({ consts := added' ++ envCtx1.consts } : Env .anon) =
            ⟨plannedAdded ++ envCtx1.consts⟩ :=
          congrArg Env.mk (by rw [List.reverse_reverse] at hrev; exact hrev)
        rw [henvEq] at hag' htr' hcaps' hkeepV
        have hkeep : ∀ k, (envCtx1.find? k).isSome = true →
            (({ consts := plannedAdded ++ envCtx1.consts } : Env .anon).find? k).isSome = true := by
          intro k hk
          cases hf : envCtx1.find? k with
          | none => rw [hf] at hk; exact nomatch hk
          | some ci => rw [hkeepV hf]; rfl
        have hrc' : RecCtorsResolved ⟨plannedAdded ++ envCtx1.consts⟩ :=
          RecCtorsResolved.of_hAdded hag' hrc1 rfl hkeep hrcOk
        have hex' : ∀ c ∈ (⟨plannedAdded ++ envCtx1.consts⟩ : Env .anon).consts, ConstExtraOk c :=
          constExtraOk_of_declUniformRunJ id hex1 hU_nd
        have hU_mod : DeclUniformRunJ rulesJ Red envMod1 block nP ⟨plannedAdded ++ envMod1.consts⟩ :=
          declUniformRunJ_rulesJND_of_thmEquiv hsub1.equiv hU_nd
        have hrunM : DeclRunJ rulesJ (DeclUniformRunJ rulesJ Red envMod1)
            envMod1 (.indDecl block nP) ⟨plannedAdded ++ envMod1.consts⟩ := by
          simp only [DeclRunJ]; rw [basisPinHitFO_eq] at hpin; rw [Option.isNone_iff_eq_none.mp hpin]; exact hU_mod
        have hm' : EnvModelTU V .verified ⟨plannedAdded ++ envMod1.consts⟩ :=
          declStep_preservesTU rulesJ_thmValue u1 hT1 (judgeSound_rulesJ_of u1.mp)
            (axiomBits_rulesJ envMod1) hE1 (fun hI => uniformStepOk V .anon u1 hT1 hE1 hI) hrunM
        have hextCtx : EnvExt envCtx1 ⟨plannedAdded ++ envCtx1.consts⟩ := DeclUniformRunJ.envExt hU_nd
        have hcp_lt : ∀ b c, b < limit' →
            CfkCacheProv gFinal.ctx gFinal.natOpCount gFinal.tasks b c → c.Ok envCtx1 := by
          intro b c hb hcp
          cases hcp with
          | emptySmall _ => exact Ix.Kernel.CheckCache.Ok.empty _
          | emptyFull _ => exact Ix.Kernel.CheckCache.Ok.empty _
          | @stepVal _ j _ cPrev _ _ _ _ _ _ _ tLim _ _ _ _ _ _ _ _ _ hj ht hjl hprev hrunJ =>
            have hjle : j ≤ tidx := by
              by_cases h : j ≤ tidx
              · exact h
              · have hge : (g1.tasks.push tInd).size ≤ j := by rw [Array.size_push]; simp only [tidx] at h; omega
                have := htge2 j hge hj; rw [ht] at this; change limit' ≤ tLim at this; omega
            have htLimLe : tLim ≤ g1.limit := by
              by_cases hjlt : j < tidx
              · have h0 := htlim1 j hjlt; rw [← hteq1 j hjlt, ht] at h0; exact Nat.le_of_lt h0
              · have hjeq : j = tidx := by omega
                subst hjeq; rw [hteq_t] at ht; dsimp only [tInd] at ht; cases ht
            exact hcp_le g1.limit _ (Nat.le_refl _) (.stepVal hj ht htLimLe hprev hrunJ)
          | @stepInd _ j cPrev _ tLim _ _ _ _ _ _ _ _ hj ht hjl hprev hrunJ =>
            have hjle : j ≤ tidx := by
              by_cases h : j ≤ tidx
              · exact h
              · have hge : (g1.tasks.push tInd).size ≤ j := by rw [Array.size_push]; simp only [tidx] at h; omega
                have := htge2 j hge hj; rw [ht] at this; change limit' ≤ tLim at this; omega
            have htLimLe : tLim ≤ g1.limit := by
              by_cases hjlt : j < tidx
              · have h0 := htlim1 j hjlt; rw [← hteq1 j hjlt, ht] at h0; exact Nat.le_of_lt h0
              · have hjeq : j = tidx := by omega
                subst hjeq; rw [hteq_t] at ht; dsimp only [tInd] at ht; cases ht; exact Nat.le_refl _
            exact hcp_le g1.limit _ (Nat.le_refl _) (.stepInd hj ht htLimLe hprev hrunJ)
        have hcfk_ind : ∀ cfk, CfkStateProv gFinal.ctx gFinal.natOpCount gFinal.tasks fuel (tidx + 1) cfk →
            CfkWorkerStateInv g1.ctx envAt cfk := by
          intro cfk hcfk
          cases hcfk with
          | init _ isSmall => exact CfkWorkerState.init_inv hctx1 isSmall
          | @stepVal _ j _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj ht hlt hprev hrun =>
            by_cases hjlt : j < tidx
            · exact hcfk1 cfk (.stepVal hj ht hjlt hprev hrun)
            · have hjeq : j = tidx := by omega
              subst hjeq; rw [hteq_t] at ht; dsimp only [tInd] at ht; cases ht
        exact ⟨⟨plannedAdded ++ envCtx1.consts⟩, ⟨plannedAdded ++ envMod1.consts⟩,
          hinv', hbd', hlen', hag', htr', hcaps', hrc', hex', hsub1.append_same plannedAdded, hm',
          hc1.weaken hextCtx, hlc', huc1,
          fun i hi => by
            by_cases hlt : i < g1.tasks.size
            · rw [array_getD_push_spec g1.tasks _ default i (by omega), cfkS_if_pos hlt]
              exact Nat.lt_trans (htlim1 i hlt) hlimGt
            · have heqi : i = g1.tasks.size := by rw [Array.size_push] at hi; omega
              subst heqi; rw [array_getD_push_spec g1.tasks _ default _ (Nat.lt_succ_self _), cfkS_if_neg (Nat.lt_irrefl _)]
              exact hlimGt,
          fun b c hb hcp => (hcp_lt b c hb hcp).weaken hextCtx,
          fun cfk hc => cfkWorkerStateInv_prefix_mono hp12 (hcfk_ind cfk (by simpa [Array.size_push, tidx] using hc))⟩
  obtain ⟨envCtx, envMod, _, hbd, _, hag, htrie, hcaps, _, _, hsub, hm, _, _, _, _, _, _⟩ :=
    hgo htr (FinalHEnvPrefix.refl (phaseATrace_prefix_props htr hinv₀.toShape hbd₀ hlen₀).2.2.2.1)
      (Nat.le_refl _) (fun _ _ => rfl) (fun _ h1 h2 => by omega)
  have hfind_eq : ∀ k, (gFinal.ctx.find? k).map HConstInfo.toConstInfo = envCtx.find? k := by
    intro k
    rw [FinalHEnv.find?_eq, ← hag.1 k]
    unfold FinalHEnv.indexedFind?
    cases hs : gFinal.ctx.findSlot? k with
    | none => rfl
    | some p => dsimp only; rw [cfkS_if_pos (Nat.ble_eq_true_of_le (hbd k p hs))]; rfl
  exact ⟨envCtx, envMod, hfind_eq, hag, hcaps, htrie, hsub, hm.toT⟩

/-! ## Section 8: Headline All-Task-Count Capstones & `#guard_kernel_axioms` -/

private theorem find?_same_cv_of_thmEquiv_cfk {envCtx envMod : Env .anon}
    (heq : EnvThmEquiv envCtx envMod) {k : Key .anon} {c : ConstantInfo .anon}
    (hf : envCtx.find? k = some c) :
    ∃ c', envMod.find? k = some c' ∧ c'.toConstantVal = c.toConstantVal := by
  have he := heq k; rw [hf] at he
  cases h2 : envMod.find? k with
  | none => rw [h2] at he; exact nomatch he
  | some c' =>
    rw [h2] at he; have he' := Option.some.inj he
    refine ⟨c', rfl, ?_⟩
    cases c <;> cases c' <;> simp_all [ConstantInfo.eraseThmVal, ConstantInfo.toConstantVal]

/-- **End-to-End `EnvModelT` for ANY `CFK1` chunk load whose tasks all pass
via EITHER `ConIx-KHM` fast-path OR verified `IxCK.Native`!** -/
theorem cfkFastABI_of_tasksAccepted (V : Type w) [SetTheory V]
    {capHint fuel : Nat} {chunks : List (Array UInt32 × Nat)} {env : PhaseAEnv}
    (hcap : capHint ≤ 1073741816)
    (hload : nativeLoadChunks (nativeEnvEmpty capHint) chunks = env)
    (hf : env.failed = false)
    (hacc : ∀ i, i < env.tasks.size →
      CfkTaskAccepted env.ctx env.natOpCount env.tasks fuel i) :
    env.failed = false ∧
    ∃ envCtx envMod : Env .anon,
      (∀ k, (env.ctx.find? k).map HConstInfo.toConstInfo = envCtx.find? k) ∧
      HEnvAgree env.ctx env.limit envCtx ∧
      FinalHCapsMatch env.ctx envCtx ∧
      EnvThmEquiv envCtx envMod ∧
      EnvModelT V .verified envMod := by
  obtain ⟨_, ds, htr⟩ := nativeLoadChunks_trace chunks _ env hload hf
  obtain ⟨m, hpow, _, hm⟩ := nextPow2Loop_le_31 (target := capHint * 2 + 16) (by omega)
  obtain ⟨hinv₀, hlen₀, hnone₀⟩ := FinalHEnv.empty_inv (md := .anon) hpow hm true
  obtain ⟨envCtx, envMod, hfind_eq, hag, hcaps, _, hsub, hmod⟩ :=
    phaseATrace_replay_cfk_envModelT (V := V) htr hinv₀
      (fun k p hp => nomatch (hnone₀ k ▸ hp))
      (Nat.le_of_eq hlen₀) rfl hnone₀ rfl ⟨rfl, rfl, rfl⟩ rfl
      (by unfold nativeEnvEmpty; dsimp only; split <;> exact Ix.Kernel.CheckCache.Ok.empty _)
      (Ix.Kernel.LiftCache.empty_sound _) (Ix.Kernel.UnliftCache.empty_sound _) hacc
  exact ⟨hf, envCtx, envMod, hfind_eq, hag, hcaps, hsub.equiv, hmod⟩

/-- **Direct ZFC Model Existence for `checkCfkBatchLoop` (ALL task counts `< cfCheckErrBit`)!** -/
theorem cfkFastABI_batchLoop_has_model (V : Type w) [SetTheory V]
    {capHint fuel small : Nat} {chunks : List (Array UInt32 × Nat)} {env : PhaseAEnv}
    {cfkOpt' : Option CfkWorkerState} {nc' : WorkerCache .anon}
    (hcap : capHint ≤ 1073741816)
    (hload : nativeLoadChunks (nativeEnvEmpty capHint) chunks = env)
    (hf : env.failed = false)
    (hchk : env.tasks.size < cfCheckErrBit)
    (hpass : checkCfkBatchLoop (!Nat.beq small 0) env env.tasks.size fuel env.tasks.size 0 0
      none (nativeWorkerCacheEmpty small) =
      (env.tasks.size, cfkOpt', nc')) :
    env.failed = false ∧
    ∃ envCtx envMod : Env .anon,
      (∀ k, (env.ctx.find? k).map HConstInfo.toConstInfo = envCtx.find? k) ∧
      HEnvAgree env.ctx env.limit envCtx ∧
      FinalHCapsMatch env.ctx envCtx ∧
      EnvThmEquiv envCtx envMod ∧
      EnvModelT V .verified envMod := by
  obtain ⟨_, _, hacc⟩ := checkCfkBatchLoop_sound (!Nat.beq small 0) env env.tasks.size fuel env.tasks.size 0 0
    none cfkOpt' (nativeWorkerCacheEmpty small) nc'
    trivial
    (cfkNativeWorkerCacheEmpty_prov env.ctx env.natOpCount env.tasks small)
    (by omega) (by omega) (by omega) (by rw [Nat.zero_add]; exact hpass)
  exact cfkFastABI_of_tasksAccepted V hcap hload hf (fun i hi => hacc i (Nat.zero_le _) (by omega))

/-- **Direct Consistency (`False`) for `checkCfkBatchLoop`!** -/
theorem cfkFastABI_batchLoop_no_proof_of_False (V : Type w) [SetTheory V]
    {capHint fuel small : Nat} {chunks : List (Array UInt32 × Nat)} {env : PhaseAEnv}
    {cfkOpt' : Option CfkWorkerState} {nc' : WorkerCache .anon}
    (hcap : capHint ≤ 1073741816)
    (hload : nativeLoadChunks (nativeEnvEmpty capHint) chunks = env)
    (hf : env.failed = false)
    (hchk : env.tasks.size < cfCheckErrBit)
    (hpass : checkCfkBatchLoop (!Nat.beq small 0) env env.tasks.size fuel env.tasks.size 0 0
      none (nativeWorkerCacheEmpty small) =
      (env.tasks.size, cfkOpt', nc')) :
    env.failed = false ∧
    ∀ (k : Key .anon) (hci : HConstInfo .anon),
      env.ctx.find? k = some hci →
      hci.toConstInfo.toConstantVal.type = .const falseName [] → False := by
  obtain ⟨hf', envCtx, _, hfind_eq, _, _, heq, ⟨⟨mp, _⟩, _⟩⟩ :=
    cfkFastABI_batchLoop_has_model V hcap hload hf hchk hpass
  refine ⟨hf', fun k hci hfk hty => ?_⟩
  have hfc : envCtx.find? k = some hci.toConstInfo := by rw [← hfind_eq k, hfk]; rfl
  obtain ⟨c', hc', hcv⟩ := find?_same_cv_of_thmEquiv_cfk heq hfc
  exact no_constant_of_False mp c' (List.mem_of_find?_eq_some hc') (by rw [hcv]; exact hty)

/-- **Direct Consistency (`Empty`) for `checkCfkBatchLoop`!** -/
theorem cfkFastABI_batchLoop_no_proof_of_Empty (V : Type w) [SetTheory V]
    {capHint fuel small : Nat} {chunks : List (Array UInt32 × Nat)} {env : PhaseAEnv}
    {cfkOpt' : Option CfkWorkerState} {nc' : WorkerCache .anon}
    (hcap : capHint ≤ 1073741816)
    (hload : nativeLoadChunks (nativeEnvEmpty capHint) chunks = env)
    (hf : env.failed = false)
    (hchk : env.tasks.size < cfCheckErrBit)
    (hpass : checkCfkBatchLoop (!Nat.beq small 0) env env.tasks.size fuel env.tasks.size 0 0
      none (nativeWorkerCacheEmpty small) =
      (env.tasks.size, cfkOpt', nc')) :
    env.failed = false ∧
    ∀ (k : Key .anon) (hci : HConstInfo .anon),
      env.ctx.find? k = some hci →
      hci.toConstInfo.toConstantVal.type = .const emptyName [] → False := by
  obtain ⟨hf', envCtx, _, hfind_eq, _, _, heq, ⟨⟨mp, _⟩, _⟩⟩ :=
    cfkFastABI_batchLoop_has_model V hcap hload hf hchk hpass
  refine ⟨hf', fun k hci hfk hty => ?_⟩
  have hfc : envCtx.find? k = some hci.toConstInfo := by rw [← hfind_eq k, hfk]; rfl
  obtain ⟨c', hc', hcv⟩ := find?_same_cv_of_thmEquiv_cfk heq hfc
  exact no_constant_of_Empty mp c' (List.mem_of_find?_eq_some hc') (by rw [hcv]; exact hty)

/-- Self-contained `CFK1` chunk loader matching `conix_env_add_batch` (collision-free with `IngressSound`). -/
def cfkConixLoadChunks (env : ConIxPhaseAEnv) : List (Array UInt32 × Nat) → ConIxPhaseAEnv
  | [] => env
  | (ws, bl) :: rest => cfkConixLoadChunks (conix_env_add_batch env ws bl) rest

/-- Predicate certifying every chunk in a list is a genuine `CFK1` chunk (`magic = cfk1Magic`). -/
def CfkAllCfk1Chunks (chunks : List (Array UInt32 × Nat)) : Prop :=
  ∀ p ∈ chunks, 4 ≤ p.2 ∧ p.2 ≤ p.1.size * 4 ∧ p.1.getD 0 0 = cfk1Magic

private theorem cfkConix_env_add_batch_cfk1_step {env : ConIxPhaseAEnv}
    {ws : Array UInt32} {bl : Nat}
    (hMode : env.failed = true ∨ env.mode = modeEmpty ∨ env.mode = modeCfk1)
    (hFailSync : env.failed = env.nativeEnv.failed)
    (hGe4 : 4 ≤ bl) (hLeWs : bl ≤ ws.size * 4) (hMag : ws.getD 0 0 = cfk1Magic) :
    let env' := conix_env_add_batch env ws bl
    (env'.failed = true ∨ env'.mode = modeEmpty ∨ env'.mode = modeCfk1) ∧
    env'.failed = (nativeEnvAddBatch env.nativeEnv ws bl).failed ∧
    (env'.failed = false →
      env'.nativeEnv = nativeEnvAddBatch env.nativeEnv ws bl ∧ env'.mode = modeCfk1) := by
  have hBlNe0 : Nat.beq bl 0 = false := by
    cases h0 : Nat.beq bl 0 with | false => rfl | true => have := Nat.eq_of_beq_eq_true h0; omega
  have hNotLtWs : Nat.blt (ws.size * 4) bl = false := by
    cases h0 : Nat.blt (ws.size * 4) bl with
    | false => rfl | true => have : ws.size * 4 < bl := Nat.le_of_ble_eq_true (by simpa [Nat.blt] using h0); omega
  have hNotLt4 : Nat.blt bl 4 = false := by
    cases h0 : Nat.blt bl 4 with
    | false => rfl | true => have : bl < 4 := Nat.le_of_ble_eq_true (by simpa [Nat.blt] using h0); omega
  rcases env with ⟨curMode, curFailed, curDeclined, curConix, curNative, curRaw,
                   curSMagic, curSNext, curSTotal, curIxe, curExp, curOl⟩
  dsimp only at hMode hFailSync ⊢
  cases curFailed with
  | true =>
    have hNF : curNative.failed = true := by rw [← hFailSync]
    have hAddF : (nativeEnvAddBatch curNative ws bl).failed = true := by unfold nativeEnvAddBatch; simp [hNF]; rfl
    unfold conix_env_add_batch; simp only [↓reduceIte, mkFailedConIxEnv]; rw [hAddF]
    exact ⟨Or.inl trivial, rfl, fun h => Bool.noConfusion h⟩
  | false =>
    rcases hMode with hFT | hME | hMC
    · exact Bool.noConfusion hFT
    · subst hME
      unfold conix_env_add_batch
      have hNotStr : (modeEmpty == modeStreaming) = false := by decide
      have hModeOk : (modeEmpty != modeEmpty && modeEmpty != modeCfk1) = false := by decide
      simp only [hBlNe0, hNotLtWs, hNotStr, hNotLt4, hMag, hModeOk, Bool.false_eq_true, ↓reduceIte]
      cases hNF' : (nativeEnvAddBatch curNative ws bl).failed with
      | true => simp only [↓reduceIte, mkFailedConIxEnv]; exact ⟨Or.inl rfl, rfl, fun h => Bool.noConfusion h⟩
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨Or.inr (Or.inr rfl), rfl, fun _ => ⟨rfl, rfl⟩⟩
    · subst hMC
      unfold conix_env_add_batch
      have hNotStr : (modeCfk1 == modeStreaming) = false := by decide
      have hModeOk : (modeCfk1 != modeEmpty && modeCfk1 != modeCfk1) = false := by decide
      simp only [hBlNe0, hNotLtWs, hNotStr, hNotLt4, hMag, hModeOk, Bool.false_eq_true, ↓reduceIte]
      cases hNF' : (nativeEnvAddBatch curNative ws bl).failed with
      | true => simp only [↓reduceIte, mkFailedConIxEnv]; exact ⟨Or.inl rfl, rfl, fun h => Bool.noConfusion h⟩
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨Or.inr (Or.inr rfl), rfl, fun _ => ⟨rfl, rfl⟩⟩

private theorem cfkNativeLoadChunks_failed_stay :
    ∀ (nEnv : PhaseAEnv) (cs : List (Array UInt32 × Nat)),
      nEnv.failed = true → (nativeLoadChunks nEnv cs).failed = true
  | _, [], h => h
  | _, (_, _) :: rest, h => cfkNativeLoadChunks_failed_stay _ rest (by unfold nativeEnvAddBatch; simp [h]; rfl)

private theorem cfkConixLoadChunks_failed_stay :
    ∀ (env : ConIxPhaseAEnv) (cs : List (Array UInt32 × Nat)),
      env.failed = true → (cfkConixLoadChunks env cs).failed = true
  | _, [], h => h
  | _, (_, _) :: rest, h => cfkConixLoadChunks_failed_stay _ rest (by unfold conix_env_add_batch; simp [h, mkFailedConIxEnv])

private theorem cfkConixLoadChunks_cfk1_eq :
    ∀ (env : ConIxPhaseAEnv) (chunks : List (Array UInt32 × Nat)),
      (env.failed = true ∨ env.mode = modeEmpty ∨ env.mode = modeCfk1) →
      env.failed = env.nativeEnv.failed →
      CfkAllCfk1Chunks chunks →
      let env' := cfkConixLoadChunks env chunks
      (env'.failed = true ∨ env'.mode = modeEmpty ∨ env'.mode = modeCfk1) ∧
      env'.failed = (nativeLoadChunks env.nativeEnv chunks).failed ∧
      (env'.failed = false →
        env'.nativeEnv = nativeLoadChunks env.nativeEnv chunks ∧
        (chunks ≠ [] → env'.mode = modeCfk1))
  | _, [], hMode, hFS, _ => ⟨hMode, hFS, fun _ => ⟨rfl, fun h => absurd rfl h⟩⟩
  | env, (ws, bl) :: rest, hMode, hFS, hAll => by
    have ⟨hGe4, hLeWs, hMag⟩ := hAll (ws, bl) (List.mem_cons_self ..)
    have hAllRest : CfkAllCfk1Chunks rest := fun p hp => hAll p (List.mem_cons_of_mem _ hp)
    have ⟨hM1, hFS1, hEq1⟩ := cfkConix_env_add_batch_cfk1_step hMode hFS hGe4 hLeWs hMag
    cases hF1 : (conix_env_add_batch env ws bl).failed with
    | true =>
      have hNF1 : (nativeEnvAddBatch env.nativeEnv ws bl).failed = true := by rw [← hFS1, hF1]
      have hFC := cfkConixLoadChunks_failed_stay (conix_env_add_batch env ws bl) rest hF1
      have hFN := cfkNativeLoadChunks_failed_stay (nativeEnvAddBatch env.nativeEnv ws bl) rest hNF1
      unfold cfkConixLoadChunks nativeLoadChunks
      exact ⟨Or.inl hFC, by rw [hFC, hFN], fun hf => absurd hf (by rw [hFC]; decide)⟩
    | false =>
      have ⟨hNEq1, hMC1⟩ := hEq1 hF1
      have hFS1' : (conix_env_add_batch env ws bl).failed =
          (conix_env_add_batch env ws bl).nativeEnv.failed := by rw [hNEq1]; exact hFS1
      have ⟨hM2, hFS2, hEq2⟩ := cfkConixLoadChunks_cfk1_eq (conix_env_add_batch env ws bl) rest hM1 hFS1' hAllRest
      unfold cfkConixLoadChunks nativeLoadChunks
      rw [hNEq1] at hFS2 hEq2
      refine ⟨hM2, hFS2, fun hF2 => ?_⟩
      obtain ⟨hNEq2, hRestMode⟩ := hEq2 hF2
      refine ⟨hNEq2, fun _ => ?_⟩
      cases rest with
      | nil => exact hMC1
      | cons _ _ => exact hRestMode (by intro h; cases h)

/-- **Direct Root-6 `conix_check_batch_cached` ZFC Model Existence (ALL task counts, composable with any `CFK1` loader)!** -/
theorem conIxABI_cfk1_cached_has_model_direct (V : Type w) [SetTheory V]
    {capHint fuel small : Nat} {chunks : List (Array UInt32 × Nat)} {env : ConIxPhaseAEnv}
    {wc' : ConIxWorkerCache}
    (hcap : capHint ≤ 1073741816)
    (hNatLoad : nativeLoadChunks (nativeEnvEmpty capHint) chunks = env.nativeEnv)
    (hMode : env.mode = modeCfk1)
    (hNotFail : env.failed = false)
    (hNatNotFail : env.nativeEnv.failed = false)
    (hchk : env.nativeEnv.tasks.size < cfCheckErrBit)
    (hpass : conix_check_batch_cached env (conix_worker_cache_empty small) 0 env.nativeEnv.tasks.size fuel =
      ⟨env.nativeEnv.tasks.size, wc'⟩) :
    env.nativeEnv.failed = false ∧
    ∃ envCtx envMod : Env .anon,
      (∀ k, (env.nativeEnv.ctx.find? k).map HConstInfo.toConstInfo = envCtx.find? k) ∧
      HEnvAgree env.nativeEnv.ctx env.nativeEnv.limit envCtx ∧
      FinalHCapsMatch env.nativeEnv.ctx envCtx ∧
      EnvThmEquiv envCtx envMod ∧
      EnvModelT V .verified envMod := by
  unfold conix_check_batch_cached conix_worker_cache_empty at hpass
  have hNotStr : (modeCfk1 == modeStreaming) = false := by decide
  have hEqCfk : (modeCfk1 == modeCfk1) = true := by decide
  simp only [hNotFail, hMode, hNotStr, hEqCfk, Bool.false_eq_true, ↓reduceIte] at hpass
  rcases hRun : nativeCheckBatchCached env.nativeEnv (nativeWorkerCacheEmpty small) 0
      env.nativeEnv.tasks.size fuel with ⟨r, nc1⟩
  rw [hRun] at hpass; dsimp only at hpass
  have hr : r = env.nativeEnv.tasks.size := (ConIxBatchRes.mk.inj hpass).1
  subst hr
  obtain ⟨_, _, hacc⟩ := nativeCheckBatchCached_sound
    (nativeWorkerCacheEmpty_prov env.nativeEnv.ctx env.nativeEnv.natOpCount env.nativeEnv.tasks fuel small)
    (Nat.zero_le _) (Nat.le_refl _) (by rw [Nat.sub_zero]; exact hchk)
    (by rw [Nat.sub_zero]; exact hRun)
  exact cfkFastABI_of_tasksAccepted V (fuel := fuel) hcap hNatLoad hNatNotFail
    (fun i hi => Or.inl (CfkNativeTaskAccepted.ofTaskAccepted (hacc i (Nat.zero_le _) hi)))

/-- **Direct Root-3 `conix_check_batch` ZFC Model Existence (ALL task counts, composable with any `CFK1` loader)!** -/
theorem conIxABI_cfk1_has_model_direct (V : Type w) [SetTheory V]
    {capHint fuel : Nat} {chunks : List (Array UInt32 × Nat)} {env : ConIxPhaseAEnv}
    (hcap : capHint ≤ 1073741816)
    (hNatLoad : nativeLoadChunks (nativeEnvEmpty capHint) chunks = env.nativeEnv)
    (hMode : env.mode = modeCfk1)
    (hNotFail : env.failed = false)
    (hNatNotFail : env.nativeEnv.failed = false)
    (hchk : env.nativeEnv.tasks.size < cfCheckErrBit)
    (hpass : conix_check_batch env 0 env.nativeEnv.tasks.size fuel = env.nativeEnv.tasks.size) :
    env.nativeEnv.failed = false ∧
    ∃ envCtx envMod : Env .anon,
      (∀ k, (env.nativeEnv.ctx.find? k).map HConstInfo.toConstInfo = envCtx.find? k) ∧
      HEnvAgree env.nativeEnv.ctx env.nativeEnv.limit envCtx ∧
      FinalHCapsMatch env.nativeEnv.ctx envCtx ∧
      EnvThmEquiv envCtx envMod ∧
      EnvModelT V .verified envMod := by
  unfold conix_check_batch at hpass
  have hNotStr : (modeCfk1 == modeStreaming) = false := by decide
  have hEqCfk : (modeCfk1 == modeCfk1) = true := by decide
  simp only [hNotFail, hMode, hNotStr, hEqCfk, Bool.false_eq_true, ↓reduceIte] at hpass
  obtain ⟨_, hacc⟩ := nativeCheckBatch_sound (Nat.zero_le _) (Nat.le_refl _)
    (by rw [Nat.sub_zero]; exact hchk) (by rw [Nat.sub_zero]; exact hpass)
  exact cfkFastABI_of_tasksAccepted V (fuel := fuel) hcap hNatLoad hNatNotFail
    (fun i hi => Or.inl (CfkNativeTaskAccepted.ofTaskAccepted (hacc i (Nat.zero_le _) hi)))

/-- **HEADLINE ALL-TASK-COUNT CAPSTONE (Root 6 `conix_check_batch_cached`):**
For ANY non-empty `CFK1` chunk stream and **ANY** task count (`tasks.size < cfCheckErrBit`,
both `≤ 8` AND `> 8`!) and ANY `small : Nat`, acceptance by `conix_check_batch_cached`
directly implies a full ZFC+ω `StrongModel V envMod` and `EnvModelT V .verified envMod`! -/
theorem conIxABI_cfk1_cached_has_model_all (V : Type w) [SetTheory V]
    {capHint fuel small : Nat} {chunks : List (Array UInt32 × Nat)} {env : ConIxPhaseAEnv}
    {wc' : ConIxWorkerCache}
    (hcap : capHint ≤ 1073741816)
    (hNonEmpty : chunks ≠ [])
    (hAll : CfkAllCfk1Chunks chunks)
    (hload : cfkConixLoadChunks (conix_env_empty capHint) chunks = env)
    (hNotFail : env.failed = false)
    (hchk : env.nativeEnv.tasks.size < cfCheckErrBit)
    (hpass : conix_check_batch_cached env (conix_worker_cache_empty small) 0 env.nativeEnv.tasks.size fuel =
      ⟨env.nativeEnv.tasks.size, wc'⟩) :
    env.nativeEnv.failed = false ∧
    ∃ envCtx envMod : Env .anon,
      (∀ k, (env.nativeEnv.ctx.find? k).map HConstInfo.toConstInfo = envCtx.find? k) ∧
      HEnvAgree env.nativeEnv.ctx env.nativeEnv.limit envCtx ∧
      FinalHCapsMatch env.nativeEnv.ctx envCtx ∧
      EnvThmEquiv envCtx envMod ∧
      EnvModelT V .verified envMod := by
  have hInitMode : (conix_env_empty capHint).failed = true ∨
      (conix_env_empty capHint).mode = modeEmpty ∨
      (conix_env_empty capHint).mode = modeCfk1 := Or.inr (Or.inl rfl)
  have hInitFS : (conix_env_empty capHint).failed = (conix_env_empty capHint).nativeEnv.failed := rfl
  have ⟨_, hFS, hEq⟩ := cfkConixLoadChunks_cfk1_eq (conix_env_empty capHint) chunks hInitMode hInitFS hAll
  rw [hload] at hFS hEq
  obtain ⟨hNatLoad, hModeCfk⟩ := hEq hNotFail
  have hMode : env.mode = modeCfk1 := hModeCfk hNonEmpty
  have hNatNotFail : env.nativeEnv.failed = false := by rw [← hNatLoad] at hFS; exact hFS.symm.trans hNotFail
  exact conIxABI_cfk1_cached_has_model_direct V hcap hNatLoad.symm hMode hNotFail hNatNotFail hchk hpass

/-- **HEADLINE ALL-TASK-COUNT CAPSTONE (Root 3 `conix_check_batch`):**
For ANY non-empty `CFK1` chunk stream and **ANY** task count (`tasks.size < cfCheckErrBit`,
both `≤ 8` AND `> 8`!), acceptance by `conix_check_batch` directly implies a full ZFC+ω
`StrongModel V envMod` and `EnvModelT V .verified envMod`! -/
theorem conIxABI_cfk1_has_model_all (V : Type w) [SetTheory V]
    {capHint fuel : Nat} {chunks : List (Array UInt32 × Nat)} {env : ConIxPhaseAEnv}
    (hcap : capHint ≤ 1073741816)
    (hNonEmpty : chunks ≠ [])
    (hAll : CfkAllCfk1Chunks chunks)
    (hload : cfkConixLoadChunks (conix_env_empty capHint) chunks = env)
    (hNotFail : env.failed = false)
    (hchk : env.nativeEnv.tasks.size < cfCheckErrBit)
    (hpass : conix_check_batch env 0 env.nativeEnv.tasks.size fuel = env.nativeEnv.tasks.size) :
    env.nativeEnv.failed = false ∧
    ∃ envCtx envMod : Env .anon,
      (∀ k, (env.nativeEnv.ctx.find? k).map HConstInfo.toConstInfo = envCtx.find? k) ∧
      HEnvAgree env.nativeEnv.ctx env.nativeEnv.limit envCtx ∧
      FinalHCapsMatch env.nativeEnv.ctx envCtx ∧
      EnvThmEquiv envCtx envMod ∧
      EnvModelT V .verified envMod := by
  have hInitMode : (conix_env_empty capHint).failed = true ∨
      (conix_env_empty capHint).mode = modeEmpty ∨
      (conix_env_empty capHint).mode = modeCfk1 := Or.inr (Or.inl rfl)
  have hInitFS : (conix_env_empty capHint).failed = (conix_env_empty capHint).nativeEnv.failed := rfl
  have ⟨_, hFS, hEq⟩ := cfkConixLoadChunks_cfk1_eq (conix_env_empty capHint) chunks hInitMode hInitFS hAll
  rw [hload] at hFS hEq
  obtain ⟨hNatLoad, hModeCfk⟩ := hEq hNotFail
  have hMode : env.mode = modeCfk1 := hModeCfk hNonEmpty
  have hNatNotFail : env.nativeEnv.failed = false := by rw [← hNatLoad] at hFS; exact hFS.symm.trans hNotFail
  exact conIxABI_cfk1_has_model_direct V hcap hNatLoad.symm hMode hNotFail hNatNotFail hchk hpass

/-- **HEADLINE ALL-TASK-COUNT CONSISTENCY (`False`) for Root 3 `conix_check_batch`:** -/
theorem conIxABI_cfk1_no_proof_of_False_all (V : Type w) [SetTheory V]
    {capHint fuel : Nat} {chunks : List (Array UInt32 × Nat)} {env : ConIxPhaseAEnv}
    (hcap : capHint ≤ 1073741816)
    (hNonEmpty : chunks ≠ [])
    (hAll : CfkAllCfk1Chunks chunks)
    (hload : cfkConixLoadChunks (conix_env_empty capHint) chunks = env)
    (hNotFail : env.failed = false)
    (hchk : env.nativeEnv.tasks.size < cfCheckErrBit)
    (hpass : conix_check_batch env 0 env.nativeEnv.tasks.size fuel = env.nativeEnv.tasks.size) :
    env.nativeEnv.failed = false ∧
    ∀ (k : Key .anon) (hci : HConstInfo .anon),
      env.nativeEnv.ctx.find? k = some hci →
      hci.toConstInfo.toConstantVal.type = .const falseName [] → False := by
  obtain ⟨hf, envCtx, _, hfind_eq, _, _, heq, ⟨⟨mp, _⟩, _⟩⟩ :=
    conIxABI_cfk1_has_model_all V hcap hNonEmpty hAll hload hNotFail hchk hpass
  refine ⟨hf, fun k hci hfk hty => ?_⟩
  have hfc : envCtx.find? k = some hci.toConstInfo := by rw [← hfind_eq k, hfk]; rfl
  obtain ⟨c', hc', hcv⟩ := find?_same_cv_of_thmEquiv_cfk heq hfc
  exact no_constant_of_False mp c' (List.mem_of_find?_eq_some hc') (by rw [hcv]; exact hty)

/-- **HEADLINE ALL-TASK-COUNT CONSISTENCY (`Empty`) for Root 3 `conix_check_batch`:** -/
theorem conIxABI_cfk1_no_proof_of_Empty_all (V : Type w) [SetTheory V]
    {capHint fuel : Nat} {chunks : List (Array UInt32 × Nat)} {env : ConIxPhaseAEnv}
    (hcap : capHint ≤ 1073741816)
    (hNonEmpty : chunks ≠ [])
    (hAll : CfkAllCfk1Chunks chunks)
    (hload : cfkConixLoadChunks (conix_env_empty capHint) chunks = env)
    (hNotFail : env.failed = false)
    (hchk : env.nativeEnv.tasks.size < cfCheckErrBit)
    (hpass : conix_check_batch env 0 env.nativeEnv.tasks.size fuel = env.nativeEnv.tasks.size) :
    env.nativeEnv.failed = false ∧
    ∀ (k : Key .anon) (hci : HConstInfo .anon),
      env.nativeEnv.ctx.find? k = some hci →
      hci.toConstInfo.toConstantVal.type = .const emptyName [] → False := by
  obtain ⟨hf, envCtx, _, hfind_eq, _, _, heq, ⟨⟨mp, _⟩, _⟩⟩ :=
    conIxABI_cfk1_has_model_all V hcap hNonEmpty hAll hload hNotFail hchk hpass
  refine ⟨hf, fun k hci hfk hty => ?_⟩
  have hfc : envCtx.find? k = some hci.toConstInfo := by rw [← hfind_eq k, hfk]; rfl
  obtain ⟨c', hc', hcv⟩ := find?_same_cv_of_thmEquiv_cfk heq hfc
  exact no_constant_of_Empty mp c' (List.mem_of_find?_eq_some hc') (by rw [hcv]; exact hty)

/-! ### Built-In Axiom Fences (Strictly `⊆ [propext, Classical.choice, Quot.sound]`) -/

/-- info: 'Ix.ConIx.Verify.workerInv_of_conIxEnvExt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms workerInv_of_conIxEnvExt

/-- info: 'Ix.ConIx.Verify.cfkMirrorConst_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cfkMirrorConst_spec

/-- info: 'Ix.ConIx.Verify.checkCfkValTaskFast_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkCfkValTaskFast_sound

/-- info: 'Ix.ConIx.Verify.checkCfkBatchLoop_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkCfkBatchLoop_sound

/-- info: 'Ix.ConIx.Verify.phaseATrace_replay_cfk_envModelT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms phaseATrace_replay_cfk_envModelT

/-- info: 'Ix.ConIx.Verify.cfkFastABI_of_tasksAccepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cfkFastABI_of_tasksAccepted

/-- info: 'Ix.ConIx.Verify.cfkFastABI_batchLoop_has_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cfkFastABI_batchLoop_has_model

/-- info: 'Ix.ConIx.Verify.cfkFastABI_batchLoop_no_proof_of_False' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cfkFastABI_batchLoop_no_proof_of_False

/-- info: 'Ix.ConIx.Verify.cfkFastABI_batchLoop_no_proof_of_Empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cfkFastABI_batchLoop_no_proof_of_Empty

/-- info: 'Ix.ConIx.Verify.conIxABI_cfk1_cached_has_model_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms conIxABI_cfk1_cached_has_model_direct

/-- info: 'Ix.ConIx.Verify.conIxABI_cfk1_has_model_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms conIxABI_cfk1_has_model_direct

/-- info: 'Ix.ConIx.Verify.conIxABI_cfk1_cached_has_model_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms conIxABI_cfk1_cached_has_model_all

/-- info: 'Ix.ConIx.Verify.conIxABI_cfk1_has_model_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms conIxABI_cfk1_has_model_all

/-- info: 'Ix.ConIx.Verify.conIxABI_cfk1_no_proof_of_False_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms conIxABI_cfk1_no_proof_of_False_all

/-- info: 'Ix.ConIx.Verify.conIxABI_cfk1_no_proof_of_Empty_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms conIxABI_cfk1_no_proof_of_Empty_all

end Ix.ConIx.Verify
