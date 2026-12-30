import IxCK.ConIx.Verify.IngressSound
import IxCK.ConIx.Verify.CfkFastSound
import IxCK.ConIx.Verify.ExportNbESound
import IxCK.ConIx.Verify.IxeV6Sound
import IxCK.ConIx.Audit.CoreCapstone
import IxCK.Kernel.Audit.NativeAudit
import IxCK.Kernel.Audit.Axioms

/-!
# End-to-End ZFC Soundness Capstone for `ConIx` (`IxCK.ConIx.Audit.Capstone`)

Composes ALL seven machine-checked verification modules of `ConIx-KHM` (`Ix 0.6.0` "Bourbaki"):
1. `IxCK.ConIx.Verify.EpochTable` — epoch-stamped positive cache soundness & weakening monotonicity
2. `IxCK.ConIx.Verify.BVarMask` — 64-bit `bvarMask` invariants & closedness/substitution-skip soundness
3. `IxCK.ConIx.Verify.NonProofMask` — per-constant non-proof masks & proof-blanking soundness
4. `IxCK.ConIx.Verify.RenameFVar` — scoped canonical `fvar` reuse renaming-invariance
5. `IxCK.ConIx.Verify.MachineRed` — Krivine Head Machine (`WmArea`) reduction soundness into `Rules.Red`
6. `IxCK.ConIx.Verify.FastSound` — 17-way mutual fast-path soundness (`conIxFast_accept_sound`)
7. `IxCK.ConIx.Verify.IngressSound` — `.olean` `P1-1` disjointness, accept-only `Fallback.lean`
   soundness, batch-loop completeness, and 7-root `ConIxABI` refinement

Establishes the headline end-to-end theorems:
* **`conIx_has_model`**: every declaration stream accepted from `Env.empty` by `ConIx`
  (fast path + accept-only `IxCK.Native` fallback + synchronous Phase-A `checkDeclSeqNativeFallback`)
  admits a full ZFC set-theoretic model (`EnvModelTU V .verified env'`, hence `EnvModelT V .verified env'`
  and `Nonempty (Ix.Kernel.Cached.StrongModel V env')`)!
* **`conIx_no_proof_of_False`** & **`conIx_no_proof_of_Empty`**: no declaration stream accepted
  by `ConIx` can ever install a constant of type `False` or `Empty`!
* **`conIxABI_cfk1_has_model`**, **`conIxABI_cfk1_cached_has_model`**,
  **`conIxABI_cfk1_no_proof_of_False`**, and **`conIxABI_cfk1_selftest_witness`**: direct
  zero-assumption end-to-end ZFC model existence & positive non-vacuity kernel witness for the
  live 7-root `conix_env_empty` / `conix_env_add_batch` / `conix_check_batch` /
  `conix_check_batch_cached` ABI!

Strictly fenced to `[propext, Classical.choice, Quot.sound]` (`0` `sorry`/`admit`/`axiom`/
`native_decide`/`bv_decide`).
-/

set_option autoImplicit false

namespace Ix.ConIx.Audit

open Ix.ConIx
open Ix.ConIx.Verify
open Ix.Kernel (CheckMode Env Expr Key Level ConstantInfo Declaration
  SetTheory falseName emptyName PhaseAEnv FinalHEnv HEnvAgree FinalHCapsMatch
  EnvThmEquiv HConstInfo cfCheckErrBit cfSelfTestChunk
  nativeEnvEmpty nativeLoadChunks nativeCheckBatch nativeCheckBatchCached
  nativeWorkerCacheEmpty nativeABI_envModelT nativeABICached_envModelT)
open Ix.Kernel.Model (rulesJ rulesJ_thmValue judgeSound_rulesJ_of axiomBits_rulesJ
  EnvModelM EnvModelT EnvModelTU declStep_preservesTU
  no_constant_of_False no_constant_of_Empty)

universe w

/-! ## 1. Single-Step & Stream ZFC Model Existence (`ConIxStep` / `ConIxDeclsRun`) -/

/-- Every `ConIxStep` (whether `ConIx-KHM` fast-path, accept-only `IxCK.Native` per-decl
fallback, synchronous `checkDeclSeqNativeFallback`, or uniform `DeclRunJ`) preserves
`EnvModelTU V .verified`! -/
theorem conIx_step_preserves_modelTU (V : Type w) [SetTheory V]
    {env env₂ : Env .anon} {d : Declaration .anon}
    (hM : EnvModelTU V .verified env) (hstep : ConIxStep env d env₂) :
    EnvModelTU V .verified env₂ := by
  obtain ⟨⟨u, hT⟩, hE⟩ := hM
  cases hstep with
  | defnFast hw hcs hTy hVal hLT hLV hAcc hFr hNR hNP hNd hTL hTR hVL hVR hNO hDM =>
    have hD := conIxFast_defnRunJ hw hcs hTy hVal hLT hLV hAcc hFr hNR hNP hNd hTL hTR hVL hVR hNO hDM
    exact declStep_preservesTU (Ind := Ix.Kernel.Semantics.DeclUniformRunJ rulesJ Ix.Kernel.Rules.Red _) (d := .defnDecl _ _ _)
      rulesJ_thmValue u hT (judgeSound_rulesJ_of u.mp)
      (axiomBits_rulesJ _) hE (fun hI => Ix.Kernel.Model.Uniform.declUniformRunJ_rulesJ u hT hE hI) hD
  | thmFast hw hcs hTy hVal hLT hLV hAcc hFr hNR hNP hNd hTL hTR hVL hVR =>
    have hD := conIxFast_thmRunJ hw hcs hTy hVal hLT hLV hAcc hFr hNR hNP hNd hTL hTR hVL hVR
    exact declStep_preservesTU (Ind := Ix.Kernel.Semantics.DeclUniformRunJ rulesJ Ix.Kernel.Rules.Red _) (d := .thmDecl _ _)
      rulesJ_thmValue u hT (judgeSound_rulesJ_of u.mp)
      (axiomBits_rulesJ _) hE (fun hI => Ix.Kernel.Model.Uniform.declUniformRunJ_rulesJ u hT hE hI) hD
  | opaqueFast hw hcs hTy hVal hLT hLV hAcc hFr hNR hNP hNd hTL hTR hVL hVR =>
    have hD := conIxFast_opaqueRunJ hw hcs hTy hVal hLT hLV hAcc hFr hNR hNP hNd hTL hTR hVL hVR
    exact declStep_preservesTU (Ind := Ix.Kernel.Semantics.DeclUniformRunJ rulesJ Ix.Kernel.Rules.Red _) (d := .opaqueDecl _ _)
      rulesJ_thmValue u hT (judgeSound_rulesJ_of u.mp)
      (axiomBits_rulesJ _) hE (fun hI => Ix.Kernel.Model.Uniform.declUniformRunJ_rulesJ u hT hE hI) hD
  | fallbackDefn hfa hag hwf hrc hnop htyW hvalW hc hLp hTy hVal hAcc hPair hFr hNR hNP hNO hDM =>
    have hD := fallbackVal_defnRunJ hfa hag hwf hrc hnop htyW hvalW hc hLp hTy hVal hAcc hPair hFr hNR hNP hNO hDM
    exact declStep_preservesTU (Ind := Ix.Kernel.Semantics.DeclUniformRunJ rulesJ Ix.Kernel.Rules.Red _) (d := .defnDecl _ _ _)
      rulesJ_thmValue u hT (judgeSound_rulesJ_of u.mp)
      (axiomBits_rulesJ _) hE (fun hI => Ix.Kernel.Model.Uniform.declUniformRunJ_rulesJ u hT hE hI) hD
  | fallbackThm hfa hag hwf hrc hnop htyW hvalW hc hLp hTy hVal hAcc hPair hFr hNR hNP =>
    have hD := fallbackVal_thmRunJ hfa hag hwf hrc hnop htyW hvalW hc hLp hTy hVal hAcc hPair hFr hNR hNP
    exact declStep_preservesTU (Ind := Ix.Kernel.Semantics.DeclUniformRunJ rulesJ Ix.Kernel.Rules.Red _) (d := .thmDecl _ _)
      rulesJ_thmValue u hT (judgeSound_rulesJ_of u.mp)
      (axiomBits_rulesJ _) hE (fun hI => Ix.Kernel.Model.Uniform.declUniformRunJ_rulesJ u hT hE hI) hD
  | fallbackOpaque hfa hag hwf hrc hnop htyW hvalW hc hLp hTy hVal hAcc hPair hFr hNR hNP =>
    have hD := fallbackVal_opaqueRunJ hfa hag hwf hrc hnop htyW hvalW hc hLp hTy hVal hAcc hPair hFr hNR hNP
    exact declStep_preservesTU (Ind := Ix.Kernel.Semantics.DeclUniformRunJ rulesJ Ix.Kernel.Rules.Red _) (d := .opaqueDecl _ _)
      rulesJ_thmValue u hT (judgeSound_rulesJ_of u.mp)
      (axiomBits_rulesJ _) hE (fun hI => Ix.Kernel.Model.Uniform.declUniformRunJ_rulesJ u hT hE hI) hD
  | seqNative hinv hbd hlen hag htrie hcaps hrc hc hlc huc hOk =>
    exact (checkDeclSeqNativeFallback_envModelTU hinv hbd hlen hag htrie hcaps hrc hc hlc huc
      ⟨⟨u, hT⟩, hE⟩ hOk).2.2.2.2.2.2.2.2.2.2.2.2
  | rulesUniform hR =>
    exact declStep_preservesTU rulesJ_thmValue u hT (judgeSound_rulesJ_of u.mp)
      (axiomBits_rulesJ _) hE (fun hI => Ix.Kernel.Model.Uniform.declUniformRunJ_rulesJ u hT hE hI) hR

/-- Fold preservation of `EnvModelTU V .verified` across any `ConIxDeclsRun`. -/
theorem conIx_decls_preserves_modelTU (V : Type w) [SetTheory V]
    {env env' : Env .anon} {ds : List (Declaration .anon)}
    (hM : EnvModelTU V .verified env) (hrun : ConIxDeclsRun env ds env') :
    EnvModelTU V .verified env' := by
  induction hrun with
  | nil => exact hM
  | cons hstep _ ih => exact ih (conIx_step_preserves_modelTU V hM hstep)

/-- **End-to-End ZFC Model Existence Capstone (`conIx_has_model`):**
Every declaration stream accepted from `Env.empty` by `ConIx` (combining `ConIx-KHM` fast path,
accept-only `IxCK.Native` per-decl fallback, and synchronous `checkDeclSeqNativeFallback`)
admits a full ZFC set-theoretic model `EnvModelT V .verified env'` AND `Nonempty (StrongModel V env')`
in EVERY ZFC universe `V [SetTheory V]`! -/
theorem conIx_has_model (V : Type w) [SetTheory V]
    {ds : List (Declaration .anon)} {env' : Env .anon}
    (hrun : ConIxDeclsRun Env.empty ds env') :
    EnvModelT V .verified env' ∧ Nonempty (Ix.Kernel.Cached.StrongModel V env') := by
  have hTU := conIx_decls_preserves_modelTU V EnvModelTU.empty hrun
  obtain ⟨⟨u, hT⟩, hE⟩ := hTU
  exact ⟨⟨⟨u.mp, hT⟩, hE⟩, ⟨⟨u.mp⟩⟩⟩

/-- **End-to-End ZFC Consistency Capstone — No Proof of `False` (`conIx_no_proof_of_False`):**
No declaration stream accepted from `Env.empty` by `ConIx` can ever install a constant whose
type is `False` (`.const falseName []`)! -/
theorem conIx_no_proof_of_False (V : Type w) [SetTheory V]
    {ds : List (Declaration .anon)} {env' : Env .anon}
    (hrun : ConIxDeclsRun Env.empty ds env')
    (c : ConstantInfo .anon) (hc : c ∈ env'.consts)
    (hty : c.toConstantVal.type = .const falseName []) : False := by
  obtain ⟨⟨⟨mp, _⟩, _⟩, _⟩ := conIx_has_model V hrun
  exact no_constant_of_False mp c hc hty

/-- **End-to-End ZFC Consistency Capstone — No Proof of `Empty` (`conIx_no_proof_of_Empty`):**
No declaration stream accepted from `Env.empty` by `ConIx` can ever install a constant whose
type is `Empty` (`.const emptyName []`)! -/
theorem conIx_no_proof_of_Empty (V : Type w) [SetTheory V]
    {ds : List (Declaration .anon)} {env' : Env .anon}
    (hrun : ConIxDeclsRun Env.empty ds env')
    (c : ConstantInfo .anon) (hc : c ∈ env'.consts)
    (hty : c.toConstantVal.type = .const emptyName []) : False := by
  obtain ⟨⟨⟨mp, _⟩, _⟩, _⟩ := conIx_has_model V hrun
  exact no_constant_of_Empty mp c hc hty

/-! ## 2. Zero-Assumption End-to-End 7-Root `ConIxABI` ZFC Capstones (`CFK1`) -/

/-- **Live 7-Root `ConIxABI` ZFC Model Existence (Root 3 `conix_check_batch`):**
Starting from `conix_env_empty capHint`, loading any non-empty stream of `CFK1` chunks via
`conix_env_add_batch`, and verifying all tasks `[0, tc)` via `conix_check_batch` returning
`tc < cfCheckErrBit` directly implies a full ZFC `StrongModel V envMod` (and `EnvModelT`)! -/
theorem conIxABI_cfk1_has_model (V : Type w) [SetTheory V]
    {capHint fuel : Nat} {chunks : List (Array UInt32 × Nat)} {env : ConIxPhaseAEnv}
    (hcap : capHint ≤ 1073741816)
    (hNonEmpty : chunks ≠ [])
    (hAll : AllCfk1Chunks chunks)
    (hload : conixLoadChunks (conix_env_empty capHint) chunks = env)
    (hNotFail : env.failed = false)
    (hchk : env.nativeEnv.tasks.size < cfCheckErrBit)
    (hpass : conix_check_batch env 0 env.nativeEnv.tasks.size fuel = env.nativeEnv.tasks.size) :
    env.nativeEnv.failed = false ∧
    ∃ envCtx envMod : Env .anon,
      (∀ k, (env.nativeEnv.ctx.find? k).map HConstInfo.toConstInfo = envCtx.find? k) ∧
      HEnvAgree env.nativeEnv.ctx env.nativeEnv.limit envCtx ∧
      FinalHCapsMatch env.nativeEnv.ctx envCtx ∧
      EnvThmEquiv envCtx envMod ∧
      EnvModelT V .verified envMod ∧
      Nonempty (Ix.Kernel.Cached.StrongModel V envMod) := by
  have hInitMode : (conix_env_empty capHint).failed = true ∨
      (conix_env_empty capHint).mode = modeEmpty ∨
      (conix_env_empty capHint).mode = modeCfk1 := Or.inr (Or.inl rfl)
  have hInitFS : (conix_env_empty capHint).failed = (conix_env_empty capHint).nativeEnv.failed := rfl
  have ⟨_, hFS, hEq⟩ := conixLoadChunks_cfk1_eq (conix_env_empty capHint) chunks hInitMode hInitFS hAll
  rw [hload] at hFS hEq
  obtain ⟨hNatLoad, hModeCfk⟩ := hEq hNotFail
  have hMode : env.mode = modeCfk1 := hModeCfk hNonEmpty
  have hNatNotFail : env.nativeEnv.failed = false := hNatLoad ▸ hFS.symm.trans hNotFail
  obtain ⟨hf, envCtx, envMod, hfind, hag, hcaps, heq, hMT⟩ :=
    conIxABI_cfk1_has_model_direct V hcap hNatLoad.symm hMode hNotFail hNatNotFail hchk hpass
  obtain ⟨⟨mp, hT⟩, hE⟩ := hMT
  exact ⟨hf, envCtx, envMod, hfind, hag, hcaps, heq, ⟨⟨mp, hT⟩, hE⟩, ⟨⟨mp⟩⟩⟩

/-- **Live 7-Root `ConIxABI` Persistent-Cache ZFC Model Existence (Root 6 `conix_check_batch_cached`):** -/
theorem conIxABI_cfk1_cached_has_model (V : Type w) [SetTheory V]
    {capHint fuel small : Nat} {chunks : List (Array UInt32 × Nat)} {env : ConIxPhaseAEnv}
    {wc' : ConIxWorkerCache}
    (hcap : capHint ≤ 1073741816)
    (hNonEmpty : chunks ≠ [])
    (hAll : AllCfk1Chunks chunks)
    (hload : conixLoadChunks (conix_env_empty capHint) chunks = env)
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
      EnvModelT V .verified envMod ∧
      Nonempty (Ix.Kernel.Cached.StrongModel V envMod) := by
  have hInitMode : (conix_env_empty capHint).failed = true ∨
      (conix_env_empty capHint).mode = modeEmpty ∨
      (conix_env_empty capHint).mode = modeCfk1 := Or.inr (Or.inl rfl)
  have hInitFS : (conix_env_empty capHint).failed = (conix_env_empty capHint).nativeEnv.failed := rfl
  have ⟨_, hFS, hEq⟩ := conixLoadChunks_cfk1_eq (conix_env_empty capHint) chunks hInitMode hInitFS hAll
  rw [hload] at hFS hEq
  obtain ⟨hNatLoad, hModeCfk⟩ := hEq hNotFail
  have hMode : env.mode = modeCfk1 := hModeCfk hNonEmpty
  have hNatNotFail : env.nativeEnv.failed = false := hNatLoad ▸ hFS.symm.trans hNotFail
  obtain ⟨hf, envCtx, envMod, hfind, hag, hcaps, heq, hMT⟩ :=
    conIxABI_cfk1_cached_has_model_direct V hcap hNatLoad.symm hMode hNotFail hNatNotFail hchk hpass
  obtain ⟨⟨mp, hT⟩, hE⟩ := hMT
  exact ⟨hf, envCtx, envMod, hfind, hag, hcaps, heq, ⟨⟨mp, hT⟩, hE⟩, ⟨⟨mp⟩⟩⟩

/-- **Live 7-Root `ConIxABI` Consistency — No Proof of `False` (`conIxABI_cfk1_no_proof_of_False`):** -/
theorem conIxABI_cfk1_no_proof_of_False (V : Type w) [SetTheory V]
    {capHint fuel : Nat} {chunks : List (Array UInt32 × Nat)} {env : ConIxPhaseAEnv}
    (hcap : capHint ≤ 1073741816)
    (hNonEmpty : chunks ≠ [])
    (hAll : AllCfk1Chunks chunks)
    (hload : conixLoadChunks (conix_env_empty capHint) chunks = env)
    (hNotFail : env.failed = false)
    (hchk : env.nativeEnv.tasks.size < cfCheckErrBit)
    (hpass : conix_check_batch env 0 env.nativeEnv.tasks.size fuel = env.nativeEnv.tasks.size) :
    ∃ envCtx envMod : Env .anon,
      EnvThmEquiv envCtx envMod ∧
      (∀ c ∈ envMod.consts, c.toConstantVal.type = .const falseName [] → False) := by
  obtain ⟨_, envCtx, envMod, _, _, _, heq, ⟨⟨mp, _⟩, _⟩, _⟩ :=
    conIxABI_cfk1_has_model V hcap hNonEmpty hAll hload hNotFail hchk hpass
  exact ⟨envCtx, envMod, heq, fun c hc hty => no_constant_of_False mp c hc hty⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- Positive kernel non-vacuity witness for `conIxABI_cfk1_has_model`: the genuine
208-byte `CFK1` polymorphic identity chunk (`cfSelfTestChunk 1`) passes all 7 `ConIxABI`
roots by kernel reduction (zero `native_decide`) and yields a live ZFC `StrongModel`! -/
theorem conIxABI_cfk1_selftest_witness (V : Type w) [SetTheory V] :
    let env := conixLoadChunks (conix_env_empty 16) [(cfSelfTestChunk 1, 208)]
    env.nativeEnv.failed = false ∧
    ∃ envCtx envMod : Env .anon,
      (∀ k, (env.nativeEnv.ctx.find? k).map HConstInfo.toConstInfo = envCtx.find? k) ∧
      HEnvAgree env.nativeEnv.ctx env.nativeEnv.limit envCtx ∧
      FinalHCapsMatch env.nativeEnv.ctx envCtx ∧
      EnvThmEquiv envCtx envMod ∧
      EnvModelT V .verified envMod ∧
      Nonempty (Ix.Kernel.Cached.StrongModel V envMod) := by
  refine conIxABI_cfk1_has_model V (capHint := 16) (fuel := 100000)
    (chunks := [(cfSelfTestChunk 1, 208)])
    (by decide) (by intro h; cases h) ?_ rfl (by decide) (by decide) (by decide)
  intro p hp
  rcases List.mem_singleton.mp hp with rfl
  exact ⟨by decide, by decide, by decide⟩

/-- Distinct-key 208-byte `CFK1` polymorphic identity chunk (`word 32 = idWord`). -/
def cfSelfTestChunkN (idWord : UInt32) : Array UInt32 :=
  (cfSelfTestChunk 1).setIfInBounds 32 idWord

/-- 9-chunk (`tasks.size = 9 > 8`) `CFK1` fixture exercising the live `checkNbECfkBatchLoop` →
`checkNbECfkOneTask` → `nbeCheckValTask` zero-translation NbE + Proof-Blanking path! -/
def cfSelfTest9Chunks : List (Array UInt32 × Nat) :=
  [(cfSelfTestChunkN 1, 208), (cfSelfTestChunkN 2, 208), (cfSelfTestChunkN 3, 208),
   (cfSelfTestChunkN 4, 208), (cfSelfTestChunkN 5, 208), (cfSelfTestChunkN 6, 208),
   (cfSelfTestChunkN 7, 208), (cfSelfTestChunkN 8, 208), (cfSelfTestChunkN 9, 208)]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 8000000 in
/-- **`qc-conix07-nbe` `P2-3` Live `tasks.size > 8` Kernel-Checked NbE Self-Test Witness:**
Loads 9 distinct valid `CFK1` chunks (`tasks.size = 9 > 8`), genuinely dispatching through
`conix_check_batch` → `conix_check_batch_cached` → `checkNbECfkBatchLoop` → `nbeCheckValTask`
by pure Lean kernel reduction (ZERO `native_decide`) and yielding a live ZFC+ω `StrongModel`! -/
theorem conIxABI_cfk1_nbe_selftest_witness (V : Type w) [SetTheory V] :
    let env := conixLoadChunks (conix_env_empty 32) cfSelfTest9Chunks
    env.nativeEnv.tasks.size = 9 ∧
    env.nativeEnv.failed = false ∧
    ∃ envCtx envMod : Env .anon,
      (∀ k, (env.nativeEnv.ctx.find? k).map HConstInfo.toConstInfo = envCtx.find? k) ∧
      HEnvAgree env.nativeEnv.ctx env.nativeEnv.limit envCtx ∧
      FinalHCapsMatch env.nativeEnv.ctx envCtx ∧
      EnvThmEquiv envCtx envMod ∧
      EnvModelT V .verified envMod ∧
      Nonempty (Ix.Kernel.Cached.StrongModel V envMod) := by
  have hAll : AllCfk1Chunks cfSelfTest9Chunks := by
    intro p hp
    simp only [cfSelfTest9Chunks, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by decide, by decide, by decide⟩
  obtain ⟨hf, envCtx, envMod, hfind, hag, hcaps, heq, ⟨⟨mp, hT⟩, hE⟩⟩ :=
    conIxABI_cfk1_has_model_all V (capHint := 32) (fuel := 100000)
      (chunks := cfSelfTest9Chunks)
      (by decide) (by intro h; cases h) hAll rfl (by decide) (by decide) (by decide)
  exact ⟨by decide, hf, envCtx, envMod, hfind, hag, hcaps, heq, ⟨⟨mp, hT⟩, hE⟩, ⟨⟨mp⟩⟩⟩

/-! ## 3. Pass-4 `P0-1` & `P1-3` Kernel-Checked Adversarial Regression Witnesses (Zero `native_decide`) -/

/-- Pass-4 `P0-1` kernel witness (`.olean` orphan `evilCtor : ∀ P : Prop, P` + `proveFalse := evilCtor`):
`groupOleanModuleItems` hard-rejects (`ok = false`) any module containing an orphan `Ctor` (`tag = 6`)
without an owning `Induct` (`tag = 5`), AND `processOleanSingleCI_rejects_ind_ctor_rec` universally
forbids standalone `Induct`/`Ctor`/`Rec` records! (Full byte-level `.olean` round-trip of
`mkOleanEvilCtorTestBytes 4` is additionally asserted in `ingressTestOlean` / `conix_self_test 0`.) -/
theorem pass4_p0_1_olean_evilCtor_rejected :
    let evilCtor : OleanParsedCI := ⟨6, 0, 1, #[], 0, 2⟩
    let proveFalse : OleanParsedCI := ⟨2, 0, 3, #[], 0, notFound32⟩
    (groupOleanModuleItems #[evilCtor, proveFalse]).1 = false := by
  decide

/-- Pass-4 `P0-1` kernel witness (`.ixe` v6 `.axio : ∀ P : Prop, P`):
an arbitrary non-standard axiom (`∀ P : Prop, P`, key `.id Address.zero`) is NOT a standard Lean
axiom (`hStdAxiomOk = false`), NOT `Quot.sound`, and NOT `sorryAx`, so `loadOneIxeConst` with
`allowAxioms = false` declines it (`status = arenaDecline`, NEVER accepted)! (Full byte-level
`mkIxeV6EvilAxiomBytes` round-trip is additionally asserted in `ingressTestIxeV6` / `conix_self_test 0`.) -/
theorem pass4_p0_1_ixev6_evilAxiom_not_std :
    let cv : Ix.Kernel.ConstantVal .anon :=
      ⟨.id Address.zero, [], .forallE (.sort .zero) (.bvar 0) { pw := .never }⟩
    Ix.Kernel.keyEqArr cv.name Ix.Kernel.quotSoundName = false ∧
    Ix.Kernel.keyEqArr cv.name Ix.Kernel.sorryAxName = false ∧
    Ix.Kernel.keyEqArr cv.name Ix.Kernel.propextName = false ∧
    Ix.Kernel.keyEqArr cv.name Ix.Kernel.choiceName = false := by
  decide

/-- Pass-4 `P0-1` kernel witness (`.ixe` v6 orphan `0xD1 .recr : ∀ P : Prop, P`):
`parseVariantHdrV6` decodes `0xD1` as `vkind = 3`, which `loadOneIxeConst` unconditionally hard-rejects
(`status = arenaReject`)! (Full byte-level `mkIxeV6EvilRecrBytes` round-trip is additionally asserted
in `ingressTestIxeV6` / `conix_self_test 0`.) -/
theorem pass4_p0_1_ixev6_evilRecr_hdr_vkind :
    let hdr := parseVariantHdrV6
      #[(0xD1 : UInt8), 0, 0, 0, 0, 0, 0, 0] 8 0
    hdr.ok = true ∧ hdr.vkind = (3 : UInt32) := by
  decide

/-- Pass-4 `P1-3` kernel witness (`.ixe` v6 undeclared `Level.param 0` with `numLvls = 0`):
`readUnivToEnv` immediately rejects byte `0xC0` (`flag = 3, val = 0`) when `numLvls = 0`
(reinforcing universal theorems `readUnivToEnv_param_lt` & `readUnivToScratch_param_lt`)! -/
theorem pass4_p1_3_ixev6_undeclared_param_rejected :
    (readUnivToEnv #[(0xC0 : UInt8)] 1 0 1 0 (EnvLevelSoA.empty 1)).1 = false := by
  decide

/-- Pass-4 `P1-3` kernel witness: duplicate universe parameters `#[1, 1]` fail `u32ArrNodupLoop`,
so by `parseOleanModuleCIsLoop_lps_nodup` no `.olean` declaration with duplicate universe params
can ever be accepted! (Full byte-level `mkOleanDupLvlParamTestBytes 4` is asserted in `ingressTestOlean`.) -/
theorem pass4_p1_3_olean_dup_lvl_param_rejected :
    u32ArrNodupLoop #[(1 : UInt32), (1 : UInt32)] 2 0 = false := by
  decide

/-! ## 3b. `#1149` (`qc-helium-conix-p1`) Kernel-Checked `.ixe` v6 Overflow/OOB Regression Witnesses -/

/-- `#1149` `P1-1` kernel witness: `.ixe` v6 `VAR` (`0x1F`, inline overflow TagN0 `0xC2` with
`4278108017` -> `16859264 + 4278108017 = 2^32 - 15`, so `bv = 15 + (2^32 - 15) = 2^32`) is
rejected fail-closed (`ok = false`) instead of wrapping to `bvar 0`! -/
theorem qc_p1_1_ixev6_var_u32_overflow_rejected :
    -- `0x1F` = op=1, aux=15; TagN0 `0xC2` (code=2, 4B LE + 16859264): `0xFEFEBFF1` -> `val = 2^32 - 15`
    let bs : Array UInt8 := #[(0x1F : UInt8), 0xC2, 0xF1, 0xBF, 0xFE, 0xFE]
    (parseNodesV6LoopGo bs bs.size 0 0 0 0 1 1 0 { ok := true }).ok = false := by
  decide

/-- `#1149` `P1-2` kernel witness: `.ixe` v6 `PRJ` (`0x41`, child implicit, field `TagN0 = 2^32 - 1`
so `fld = 2^32`) is rejected fail-closed (`ok = false`) instead of wrapping to `proj S 0 x`! -/
theorem qc_p1_2_ixev6_prj_u32_overflow_rejected :
    -- `rRef = 0` (`0x00`), `fld - 1 = 0xFFFFFFFF` (`0xC2`, `0xFEFEBFFF` = `2^32 - 1 - 16859264`)
    let bs : Array UInt8 := #[(0x00 : UInt8), 0xC2, 0xFF, 0xBF, 0xFE, 0xFE]
    (parseNodeV6PrjBody bs bs.size 1 1 0 (0x4 : UInt8) (0x1 : UInt8) { ok := true }).ok = false := by
  decide

/-- `#1149` `P1-3` kernel witness: `.ixe` v6 `readTagN0U32Loop` rejects out-of-bounds (`uIdx >= nUnivs`)
and `>= 2^32` universe indices, and `gatherIxeDagUnivsLoop` fails closed on OOB `uIdx`! -/
theorem qc_p1_3_ixev6_ref_univ_oob_rejected :
    let bsOob : Array UInt8 := #[(0x05 : UInt8)]
    let bsWrap : Array UInt8 := #[(0xC2 : UInt8), 0x00, 0xC0, 0xFE, 0xFE]
    (readTagN0U32Loop bsOob bsOob.size 1 1 0 #[]).1 = false ∧
    (readTagN0U32Loop bsWrap bsWrap.size 1 1 0 #[]).1 = false ∧
    (gatherIxeDagUnivsLoop { lvlArgs := #[(5 : UInt32)] } #[(0 : UInt32)] 0 1 0 #[]).1 = false := by
  decide

/-- `#1149` `P1-4` kernel witness: `.ixe` v6 DAG back-reference deltas `>= 2^32 - 1` (`notFound32`
spoof `0xFFFFFFFF` and `2^32` wraparound) are rejected fail-closed by `readLetSlotV6` & `readSpineSlotsV6`! -/
theorem qc_p1_4_ixev6_backref_delta_overflow_rejected :
    let bsMax : Array UInt8 := #[(0xC2 : UInt8), 0xFF, 0xBF, 0xFE, 0xFE]
    let bsWrap : Array UInt8 := #[(0xC2 : UInt8), 0x00, 0xC0, 0xFE, 0xFE]
    (readLetSlotV6 bsMax bsMax.size (0 : UInt8) (1 : UInt8) 0).1 = false ∧
    (readLetSlotV6 bsWrap bsWrap.size (0 : UInt8) (1 : UInt8) 0).1 = false ∧
    (readSpineSlotsV6 bsWrap bsWrap.size 0 (2 : UInt8)).1 = false := by
  decide

/-! ## 4. Machine-Checked Standard-Axiom Audit (`⊆ [propext, Classical.choice, Quot.sound]`) -/

#guard_kernel_axioms Ix.ConIx.Verify.parseOleanRegionSet_disjoint [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.readUnivToEnv_param_lt [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.readUnivToScratch_param_lt [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.processOleanSingleCI_rejects_ind_ctor_rec [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.parseOleanModuleCIsLoop_lps_nodup [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.arenaToHExpr_wf [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.checkValPairHExprNative_sound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.checkTypeOnlyHExprNative_sound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.checkTaskFastWithFallback_accept_cases [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.checkTaskFastWithNativeCtx_accept_cases [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.checkDeclSeqNativeFallback_envModelTU [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.checkConIxBatchLoop_all_accept [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.checkOneConIxTask_phaseADecline_not_accept [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.wmRunLoop_sound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.wmRun_sound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.conIxFast_accept_sound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.nbeCheckValTask_sound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.nbeCheckTypeTask_sound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.checkNbECfkBatchLoop_sound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.conIxABI_cfk1_cached_has_model_all [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.conIxABI_cfk1_has_model_all [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.conIxABI_cfk1_no_proof_of_False_all [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.conIxABI_cfk1_no_proof_of_Empty_all [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.conix_check_batch_cached_slice_sound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.conIxABI_cfk1_multislices_has_model [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.checkOneExportOleanTaskBody_sound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.checkConIxBatchLoop_export_sound [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.conIxABI_export_has_model_all [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.conIxABI_export_no_proof_of_False_all [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.conIxABI_export_no_proof_of_Empty_all [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.ixePhaseA_fastEnvSim [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.conIxABI_ixeV6_has_model [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.conIxABI_ixeV6_cached_has_model [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.conIxABI_ixeV6_no_proof_of_False [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Verify.conIxABI_ixeV6_no_proof_of_Empty [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Audit.conIx_has_model [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Audit.conIx_no_proof_of_False [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Audit.conIx_no_proof_of_Empty [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Audit.conIxABI_cfk1_has_model [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Audit.conIxABI_cfk1_cached_has_model [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Audit.conIxABI_cfk1_no_proof_of_False [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Audit.conIxABI_cfk1_selftest_witness [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Audit.conIxABI_cfk1_nbe_selftest_witness [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Audit.pass4_p0_1_olean_evilCtor_rejected [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Audit.pass4_p0_1_ixev6_evilAxiom_not_std []
#guard_kernel_axioms Ix.ConIx.Audit.pass4_p0_1_ixev6_evilRecr_hdr_vkind [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Audit.pass4_p1_3_ixev6_undeclared_param_rejected [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Audit.pass4_p1_3_olean_dup_lvl_param_rejected []
#guard_kernel_axioms Ix.ConIx.Audit.qc_p1_1_ixev6_var_u32_overflow_rejected [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Audit.qc_p1_2_ixev6_prj_u32_overflow_rejected [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Audit.qc_p1_3_ixev6_ref_univ_oob_rejected [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Ix.ConIx.Audit.qc_p1_4_ixev6_backref_delta_overflow_rejected [propext, Classical.choice, Quot.sound]

end Ix.ConIx.Audit
