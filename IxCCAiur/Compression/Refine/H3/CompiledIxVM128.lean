import IxCCAiur.IxVM.CompiledEndToEnd
import CertiFriProofs.P3.BitsDischarge

/-!
# Concrete 123–124-Bit Security Corollaries for Certified Compiled IxVM (`--params-entry`)

Specializes `IxCCAiur.IxVM.CompiledEndToEnd` with `CertiFri.P3.TightBound.tightBound_bits_124`
and `add_div_two_pow_124_le_123` on the unified `--params-entry` 8-scalar-field ABI
(`CompiledChain.rootChecksFields8B`, `ixvmClaimLength = 10`) with ZERO universal `hDepth` (C-2),
ZERO manual `hbud`, ZERO `hEntryTransfer` (H-1), ZERO `ModelAdviceRemapsAddr` (A-2), and purely
static compile-time ROM bounds (`staticRomValDepthBound`):

- **Track 1 (`CertifiedIxVMLinked`):**
  - `compiled_ixvm_certified_single_run_bits_124`: bad acceptance probability `≤ T / 2^124`
    (`≤ 1 / 2^64` at `T ≤ 2^60`, `≤ 1 / 2^44` at `T ≤ 2^80`).
  - `compiled_ixvm_certified_two_run_bits_123`: two-run binding+typing bad acceptance probability
    `≤ T₂ / 2^123` (`≤ 1 / 2^63` at `T₂ ≤ 2^60`, `≤ 1 / 2^43` at `T₂ ≤ 2^80`).
- **Track 2 (Direct `Driver.frontCertified` + `Driver.linkTypedWithEnv` + `CertifiedCutoverReport.strictOk`):**
  - `compiled_ixvm_driver_certified_single_run_bits_124`: 124-bit single-run `IxVMCompiledConclusion`
    (covering `Check`, `CheckEnv`, `Eval`, `Binding`, `Contains`, validator 10/11 `eval_root`
    assumption trees, and sharded `ShardedLeafContract`).
  - `compiled_ixvm_driver_certified_two_run_bits_123`: 123-bit two-run `IxVMTwoRunConclusion`.
  - `compiled_ixvm_driver_certified_check_no_False_VSet_bits_124`: concrete `VSet.{u}` 124-bit
    `no-False` bound (pure 3-way run-hashed BLAKE3 collision for arbitrary `p.advice`, zero
    `ModelAdviceRemapsAddr`).
-/

set_option autoImplicit false

namespace Refine.H3.CompiledIxVM128

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open CertiFri CertiFri.P3 CertiFri.Oracle CertiFri.Oracle.OracleComp
open CertiFri.Exec CertiFri.Exec.Stark CertiFri.Stark
open CertiFri.P3.ByteOracle CertiFri.P3.ByteLink CertiFri.P3.ByteLinkPinned
open CertiFri.P3.ByteLinkPinnedFixed CertiFri.P3.TranscriptSim CertiFri.P3.TightBound
open CertiFri.P3.Wire (Key decodeKey)
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.Pinned (aiurProfile)
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge
open IxCCAiur.IxVM.CompiledVerifyBridge
  (CertifiedIxVMLinked Fields8 staticRomValDepthBound)
open IxCCAiur.IxVM.CompiledChain
open IxCCAiur.IxVM.CompiledEndToEnd

universe w

/-- Every `Pinned.aiurProfile k` has shard bound `MAX_BATCH_SHARDS = 2^16`. -/
theorem aiurProfile_shards_le (k : Key) : (aiurProfile k).bounds.shards ≤ 2 ^ 16 := by
  unfold aiurProfile Pinned.aiurBounds
  cases Pinned.pinnedBuild k <;>
    simp [Pinned.aiurBoundsOf, Pinned.aiurSizeBounds, MAX_BATCH_SHARDS]

/-- Extracting `k.wireOk = true` from `Pinned.keyOk k = true`. -/
theorem wireOk_of_pinnedKeyOk {k : Key} (hk : Pinned.keyOk k = true) : k.wireOk = true := by
  unfold Pinned.keyOk at hk
  simp only [Bool.and_eq_true] at hk
  exact hk.2

/-- Fixed-budget specialization at `T ≤ 2^60` for a 124-bit bound (`1 / 2^64`). -/
theorem budget_60_of_bits_124 {p T : ℝ} (hp : p ≤ T / 2 ^ 124) (hT : T ≤ 2 ^ 60) :
    p ≤ 1 / (2 : ℝ) ^ 64 :=
  hp.trans (by simpa using div_two_pow_le_of_le (k := 60) (lam := 124) (by omega) hT)

/-- Fixed-budget specialization at `T ≤ 2^80` for a 124-bit bound (`1 / 2^44`). -/
theorem budget_80_of_bits_124 {p T : ℝ} (hp : p ≤ T / 2 ^ 124) (hT : T ≤ 2 ^ 80) :
    p ≤ 1 / (2 : ℝ) ^ 44 :=
  hp.trans (by simpa using div_two_pow_le_of_le (k := 80) (lam := 124) (by omega) hT)

/-- Fixed-budget specialization at `T ≤ 2^60` for a 123-bit bound (`1 / 2^63`). -/
theorem budget_60_of_bits_123 {p T : ℝ} (hp : p ≤ T / 2 ^ 123) (hT : T ≤ 2 ^ 60) :
    p ≤ 1 / (2 : ℝ) ^ 63 :=
  hp.trans (by simpa using div_two_pow_le_of_le (k := 60) (lam := 123) (by omega) hT)

/-- Fixed-budget specialization at `T ≤ 2^80` for a 123-bit bound (`1 / 2^43`). -/
theorem budget_80_of_bits_123 {p T : ℝ} (hp : p ≤ T / 2 ^ 123) (hT : T ≤ 2 ^ 80) :
    p ≤ 1 / (2 : ℝ) ^ 43 :=
  hp.trans (by simpa using div_two_pow_le_of_le (k := 80) (lam := 123) (by omega) hT)

private theorem two_run_tight_le_bits_123 {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (hsys : key.toPinnedSystem = some sys)
    (hkey : Pinned.keyOk key = true) (hT : fixedTraceOk sys T = true) (Q W : ℕ) :
    let prof := aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    let work2 : ℝ := (((NT + (Q + (NT + N))) + (NT + N) +
      (W + (NT + N) * (prof.bounds.shards + 1)) : ℕ) : ℝ)
    min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
      min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
        (W + (NT + N) * (prof.bounds.shards + 1))) ≤
      work2 / 2 ^ 123 := by
  have hS : (aiurProfile key).bounds.shards ≤ 2 ^ 16 := aiurProfile_shards_le key
  have hw : key.wireOk = true := wireOk_of_pinnedKeyOk hkey
  have hN : fixedRootQueries GoldilocksExt3.starkModel sys T +
      (fixedRootQueries GoldilocksExt3.starkModel sys T +
        ByteQueries.pinnedBatchQueries sys.fri.numQueries (aiurProfile key).bounds.shards) ≤ 2 ^ 48 :=
    two_nt_add_pinnedBatchQueries_le_pow48 (fixedRootQueries_le_of_fixedTraceOk hT) hS
      (numQueries_lt_of_toPinnedSystem hw hsys)
  have hSQ := pinnedSQ_le_two_mul_16 sys (aiurProfile key).bounds
    (fixedRootQueries GoldilocksExt3.starkModel sys T) hS
  have h1 := tightBound_bits_124 _ _ _ _ Q W hS hN hSQ
  have h2 := tightBound_bits_124 _ _ _ _
    (Q + (fixedRootQueries GoldilocksExt3.starkModel sys T +
      ByteQueries.pinnedBatchQueries sys.fri.numQueries (aiurProfile key).bounds.shards))
    (W + (fixedRootQueries GoldilocksExt3.starkModel sys T +
      ByteQueries.pinnedBatchQueries sys.fri.numQueries (aiurProfile key).bounds.shards) *
      ((aiurProfile key).bounds.shards + 1)) hS hN hSQ
  have h1le :
      (((fixedRootQueries GoldilocksExt3.starkModel sys T + Q) +
        (fixedRootQueries GoldilocksExt3.starkModel sys T +
          ByteQueries.pinnedBatchQueries sys.fri.numQueries (aiurProfile key).bounds.shards) + W : ℕ) : ℝ) /
        2 ^ 124 ≤
      (((fixedRootQueries GoldilocksExt3.starkModel sys T +
          (Q + (fixedRootQueries GoldilocksExt3.starkModel sys T +
            ByteQueries.pinnedBatchQueries sys.fri.numQueries (aiurProfile key).bounds.shards))) +
        (fixedRootQueries GoldilocksExt3.starkModel sys T +
          ByteQueries.pinnedBatchQueries sys.fri.numQueries (aiurProfile key).bounds.shards) +
        (W + (fixedRootQueries GoldilocksExt3.starkModel sys T +
          ByteQueries.pinnedBatchQueries sys.fri.numQueries (aiurProfile key).bounds.shards) *
          ((aiurProfile key).bounds.shards + 1)) : ℕ) : ℝ) / 2 ^ 124 :=
    div_le_div_of_nonneg_right (by exact_mod_cast (by omega)) (by positivity)
  exact add_div_two_pow_124_le_123 (h1.trans h1le) h2

/-! ## Track 1: `CertifiedIxVMLinked` 124-Bit & 123-Bit Corollaries (Zero `hDepth`, Zero `hbud`) -/

/-- **Compiled IxVM Single-Run 124-Bit Soundness (`CertifiedIxVMLinked`, `--params-entry` ABI):**
ZERO universal `hDepth`, ZERO manual `hbud`, ZERO `hEntryTransfer`, purely static compile-time
ROM depth bound. For every adversary with query bound `Q` and transcript load `W`, bad acceptance
probability is at most `T / 2^124` (`≤ 1 / 2^64` at `2^60`, `≤ 1 / 2^44` at `2^80`). -/
theorem compiled_ixvm_certified_single_run_bits_124 (V : Type w) [Ix.Kernel.SetTheory V]
    {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinked front idx)
    (hentries : c.linked.prepared.entries = [c.publicEntry])
    {external : String}
    {sel : Aiur.Modules.Selection c.linked.program c.linked.prepared.environment.assembly.instances}
    (selected : c.linked.prepared.find? external = some sel)
    (hsel : sel.resolved.name = c.publicEntry)
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf c.linked.prepared.environment.source c.publicEntry id}
    (hStaticFuel :
      (c.bindSlope + 1) * depthCallBound cert (2 ^ 39) +
        Nat.max c.bindSlack
          (c.ptrSlope * staticRomValDepthBound cert.specialized.program.enums cert.compiled.system (2 ^ 39) +
            c.ptrSlack) ≤
        c.minFuel)
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf c.linked.prepared.environment.source c.publicEntry groups = .ok ⟨id, cert⟩)
    (hex : c.linked.prepared.environment.source.exportExecution [c.publicEntry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields8B cert (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          let work : ℝ := (((NT + Q) + (NT + N) + W : ℕ) : ℝ)
          let p := prob (fun r l =>
              AcceptedBatchIn key l r.1.1 (out r.1.2) ∧
              ∃ d : Digest8, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ IxVMCompiledConclusion V d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) []
          p ≤ work / 2 ^ 124 ∧
          (work ≤ 2 ^ 60 → p ≤ 1 / (2 : ℝ) ^ 64) ∧
          (work ≤ 2 ^ 80 → p ≤ 1 / (2 : ℝ) ^ 44) := by
  obtain ⟨hpinF, hcl, himp, verifyM, hv, hbound⟩ :=
    compiled_ixvm_certified_single_run_soundness V c hentries selected hsel hStaticFuel
      hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀
  have hS : (aiurProfile key).bounds.shards ≤ 2 ^ 16 := aiurProfile_shards_le key
  have hw : key.wireOk = true := wireOk_of_pinnedKeyOk hkey
  have hN : fixedRootQueries GoldilocksExt3.starkModel sys
        (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) +
      (fixedRootQueries GoldilocksExt3.starkModel sys
        (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) +
        ByteQueries.pinnedBatchQueries sys.fri.numQueries (aiurProfile key).bounds.shards) ≤ 2 ^ 48 :=
    two_nt_add_pinnedBatchQueries_le_pow48 (fixedRootQueries_le_of_fixedTraceOk hT) hS
      (numQueries_lt_of_toPinnedSystem hw hsys)
  have hSQ := pinnedSQ_le_two_mul_16 sys (aiurProfile key).bounds
    (fixedRootQueries GoldilocksExt3.starkModel sys
      (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables)) hS
  refine ⟨hpinF, hcl, himp, verifyM, hv, fun A adv Q W hQ hW out => ?_⟩
  have h124 := (hbound A adv Q W hQ hW out).trans (tightBound_bits_124 _ _ _ _ Q W hS hN hSQ)
  exact ⟨h124, budget_60_of_bits_124 h124, budget_80_of_bits_124 h124⟩

/-- **Compiled IxVM Two-Run 123-Bit Soundness (`CertifiedIxVMLinked`, `--params-entry` ABI):**
ZERO universal `hDepth`, ZERO manual `hbud`, ZERO `hEntryTransfer`. Bad acceptance probability
for two-run binding+typing is at most `T₂ / 2^123` (`≤ 1 / 2^63` at `2^60`, `≤ 1 / 2^43` at `2^80`). -/
theorem compiled_ixvm_certified_two_run_bits_123 (V : Type w) [Ix.Kernel.SetTheory V]
    {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinked front idx)
    (hentries : c.linked.prepared.entries = [c.publicEntry])
    {external : String}
    {sel : Aiur.Modules.Selection c.linked.program c.linked.prepared.environment.assembly.instances}
    (selected : c.linked.prepared.find? external = some sel)
    (hsel : sel.resolved.name = c.publicEntry)
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf c.linked.prepared.environment.source c.publicEntry id}
    (hStaticFuel :
      (c.bindSlope + 1) * depthCallBound cert (2 ^ 39) +
        Nat.max c.bindSlack
          (c.ptrSlope * staticRomValDepthBound cert.specialized.program.enums cert.compiled.system (2 ^ 39) +
            c.ptrSlack) ≤
        c.minFuel)
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf c.linked.prepared.environment.source c.publicEntry groups = .ok ⟨id, cert⟩)
    (hex : c.linked.prepared.environment.source.exportExecution [c.publicEntry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields8B cert (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact c.linked.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          let work2 : ℝ := (((NT + (Q + (NT + N))) + (NT + N) +
            (W + (NT + N) * (prof.bounds.shards + 1)) : ℕ) : ℝ)
          let p := prob (fun out l =>
              AcceptedBatchIn key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchIn key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest8,
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                ¬ IxVMTwoRunConclusion V dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) []
          p ≤ work2 / 2 ^ 123 ∧
          (work2 ≤ 2 ^ 60 → p ≤ 1 / (2 : ℝ) ^ 63) ∧
          (work2 ≤ 2 ^ 80 → p ≤ 1 / (2 : ℝ) ^ 43) := by
  obtain ⟨hMod, hpinF, hcl, himp, verifyM, hv, hbound⟩ :=
    compiled_ixvm_certified_two_run_soundness V c hentries selected hsel hStaticFuel
      hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀
  refine ⟨hMod, hpinF, hcl, himp, verifyM, hv, fun A adv Q W hQ hW outB outA => ?_⟩
  have h123 := (hbound A adv Q W hQ hW outB outA).trans (two_run_tight_le_bits_123 hsys hkey hT Q W)
  exact ⟨h123, budget_60_of_bits_123 h123, budget_80_of_bits_123 h123⟩

/-! ## Track 2: Direct Driver-Certified Cutover 124-Bit & 123-Bit Corollaries -/

/-- **Driver-Certified `--params-entry` Single-Run 124-Bit Soundness:**
direct end-to-end composition from `Driver.frontCertified` + `Driver.linkTypedWithEnv` +
`(CertifiedBuild.evaluateCertifiedCutoverChecks ...).strictOk = true` + `checkTranslatorBinding` +
`rootChecksFields8B` + `checkCompiledIxVMKeyPin` + CertiFRI `tightBound_bits_124` into
`IxVMCompiledConclusion V d` (covering `Check`, `CheckEnv`, `Eval`, `Binding`, `Contains`,
validator 10/11 `eval_root` assumption trees, and sharded `ShardedLeafContract`). -/
theorem compiled_ixvm_driver_certified_single_run_bits_124 (V : Type w) [Ix.Kernel.SetTheory V]
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : IxCC.AiurBackend.Driver.FrontOptions} {fr : IxCC.AiurBackend.Driver.Front}
    (hFrontDrv : IxCC.AiurBackend.Driver.frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : IxCC.AiurBackend.Schedule.CircuitSchedule}
    {compression : IxCC.AiurBackend.Driver.CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : IxCC.AiurBackend.Driver.TypedLinked}
    (hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hGate : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks
      l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : IxCC.AiurBackend.Translate.PureVerifyCIds}
    (hBind : IxCC.AiurBackend.Translate.checkTranslatorBinding fr.levels fr.input.env rootIdx
      manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [IxCC.AiurBackend.Translate.encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3,
         .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    (hentries : l.prepared.entries = [l.entry])
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf l.prepared.environment.source l.entry id}
    {bindings : List (IxCC.Fir.FunId × String)}
    (hBindFids : bindings.map Prod.fst = l.boundFunIds)
    {bindSlope bindSlack : Nat}
    (hBound : l.bigNatPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      IxCC.AiurBackend.BigNatChainBridge.BigBoundSoundRelative
        { l.firWork with exports := [] } l.lowered.cert l.bigNatPlan
        l.prepared.environment.source.world g chip bindSlope bindSlack)
    (hStaticFuel :
      let firLow : IxCC.Fir.Program := { l.firWork with exports := [] }
      let ptrSlope := IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope firLow l.lowered.cert l.resolvedSched l.bigNatPlan
      let ptrSlack := IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack firLow l.lowered.cert l.resolvedSched l.bigNatPlan
      (bindSlope + 1) * depthCallBound cert (2 ^ 39) +
        Nat.max bindSlack
          (ptrSlope * staticRomValDepthBound cert.specialized.program.enums cert.compiled.system (2 ^ 39) +
            ptrSlack) ≤
        fuelEraseMin)
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf l.prepared.environment.source l.entry groups = .ok ⟨id, cert⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields8B cert (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          let work : ℝ := (((NT + Q) + (NT + N) + W : ℕ) : ℝ)
          let p := prob (fun r l =>
              AcceptedBatchIn key l r.1.1 (out r.1.2) ∧
              ∃ d : Digest8, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ IxVMCompiledConclusion V d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) []
          p ≤ work / 2 ^ 124 ∧
          (work ≤ 2 ^ 60 → p ≤ 1 / (2 : ℝ) ^ 64) ∧
          (work ≤ 2 ^ 80 → p ≤ 1 / (2 : ℝ) ^ 44) := by
  obtain ⟨hpinF, hcl, himp, verifyM, hv, hbound⟩ :=
    compiled_ixvm_driver_certified_single_run_soundness V hFrontDrv hLinkDrv hGate hBind hRunTrans
      hentries hBindFids hBound hStaticFuel hb hex hk hsys hdec hkey hbase hplain hfixed hroot
      hpin hT hbl hqn hqpow s₀
  have hS : (aiurProfile key).bounds.shards ≤ 2 ^ 16 := aiurProfile_shards_le key
  have hw : key.wireOk = true := wireOk_of_pinnedKeyOk hkey
  have hN : fixedRootQueries GoldilocksExt3.starkModel sys
        (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) +
      (fixedRootQueries GoldilocksExt3.starkModel sys
        (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) +
        ByteQueries.pinnedBatchQueries sys.fri.numQueries (aiurProfile key).bounds.shards) ≤ 2 ^ 48 :=
    two_nt_add_pinnedBatchQueries_le_pow48 (fixedRootQueries_le_of_fixedTraceOk hT) hS
      (numQueries_lt_of_toPinnedSystem hw hsys)
  have hSQ := pinnedSQ_le_two_mul_16 sys (aiurProfile key).bounds
    (fixedRootQueries GoldilocksExt3.starkModel sys
      (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables)) hS
  refine ⟨hpinF, hcl, himp, verifyM, hv, fun A adv Q W hQ hW out => ?_⟩
  have h124 := (hbound A adv Q W hQ hW out).trans (tightBound_bits_124 _ _ _ _ Q W hS hN hSQ)
  exact ⟨h124, budget_60_of_bits_124 h124, budget_80_of_bits_124 h124⟩

/-- **Driver-Certified `--params-entry` Two-Run 123-Bit Soundness (Binding + Typing + `ModulesArtifact`):**
direct end-to-end composition from `Driver.frontCertified` + `Driver.linkTypedWithEnv` +
`(CertifiedBuild.evaluateCertifiedCutoverChecks ...).strictOk = true` + `checkTranslatorBinding` +
`rootChecksFields8B` + `checkCompiledIxVMKeyPin` + CertiFRI two-run 123-bit bound into
`IxVMTwoRunConclusion V dA dB`. -/
theorem compiled_ixvm_driver_certified_two_run_bits_123 (V : Type w) [Ix.Kernel.SetTheory V]
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : IxCC.AiurBackend.Driver.FrontOptions} {fr : IxCC.AiurBackend.Driver.Front}
    (hFrontDrv : IxCC.AiurBackend.Driver.frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : IxCC.AiurBackend.Schedule.CircuitSchedule}
    {compression : IxCC.AiurBackend.Driver.CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : IxCC.AiurBackend.Driver.TypedLinked}
    (hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hGate : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks
      l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : IxCC.AiurBackend.Translate.PureVerifyCIds}
    (hBind : IxCC.AiurBackend.Translate.checkTranslatorBinding fr.levels fr.input.env rootIdx
      manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [IxCC.AiurBackend.Translate.encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3,
         .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    (hentries : l.prepared.entries = [l.entry])
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf l.prepared.environment.source l.entry id}
    {bindings : List (IxCC.Fir.FunId × String)}
    (hBindFids : bindings.map Prod.fst = l.boundFunIds)
    {bindSlope bindSlack : Nat}
    (hBound : l.bigNatPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      IxCC.AiurBackend.BigNatChainBridge.BigBoundSoundRelative
        { l.firWork with exports := [] } l.lowered.cert l.bigNatPlan
        l.prepared.environment.source.world g chip bindSlope bindSlack)
    (hStaticFuel :
      let firLow : IxCC.Fir.Program := { l.firWork with exports := [] }
      let ptrSlope := IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope firLow l.lowered.cert l.resolvedSched l.bigNatPlan
      let ptrSlack := IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack firLow l.lowered.cert l.resolvedSched l.bigNatPlan
      (bindSlope + 1) * depthCallBound cert (2 ^ 39) +
        Nat.max bindSlack
          (ptrSlope * staticRomValDepthBound cert.specialized.program.enums cert.compiled.system (2 ^ 39) +
            ptrSlack) ≤
        fuelEraseMin)
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf l.prepared.environment.source l.entry groups = .ok ⟨id, cert⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields8B cert (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          let work2 : ℝ := (((NT + (Q + (NT + N))) + (NT + N) +
            (W + (NT + N) * (prof.bounds.shards + 1)) : ℕ) : ℝ)
          let p := prob (fun out l =>
              AcceptedBatchIn key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchIn key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest8,
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                ¬ IxVMTwoRunConclusion V dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) []
          p ≤ work2 / 2 ^ 123 ∧
          (work2 ≤ 2 ^ 60 → p ≤ 1 / (2 : ℝ) ^ 63) ∧
          (work2 ≤ 2 ^ 80 → p ≤ 1 / (2 : ℝ) ^ 43) := by
  obtain ⟨hMod, hpinF, hcl, himp, verifyM, hv, hbound⟩ :=
    compiled_ixvm_driver_certified_two_run_soundness V hFrontDrv hLinkDrv hGate hBind hRunTrans
      hentries hBindFids hBound hStaticFuel hb hex hk hsys hdec hkey hbase hplain hfixed hroot
      hpin hT hbl hqn hqpow s₀
  refine ⟨hMod, hpinF, hcl, himp, verifyM, hv, fun A adv Q W hQ hW outB outA => ?_⟩
  have h123 := (hbound A adv Q W hQ hW outB outA).trans (two_run_tight_le_bits_123 hsys hkey hT Q W)
  exact ⟨h123, budget_60_of_bits_123 h123, budget_80_of_bits_123 h123⟩

/-- **Concrete `VSet.{u}` 124-Bit `no-False` Byte-ROM Theorem (Driver-Certified `--params-entry`):**
for any concrete reference self-contained `Check` claim asserting `False` (`IsRefFalseConst`),
the probability that an adversary produces an accepted proof for `refClaim`'s digest `d` WITHOUT
witnessing a genuine pure 3-way run-hashed BLAKE3 collision (`ClaimBytesCollision ∨
RoleTableBytesCollision ∨ ConstBytesCollision`, zero `ModelAdviceRemapsAddr`, zero `hDepth`,
zero `hbud`, zero trace-dependent `rom`) is at most `work / 2^124` (`≤ 1 / 2^64` at `2^60`,
`≤ 1 / 2^44` at `2^80`). -/
theorem compiled_ixvm_driver_certified_check_no_False_VSet_bits_124.{u}
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : IxCC.AiurBackend.Driver.FrontOptions} {fr : IxCC.AiurBackend.Driver.Front}
    (hFrontDrv : IxCC.AiurBackend.Driver.frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : IxCC.AiurBackend.Schedule.CircuitSchedule}
    {compression : IxCC.AiurBackend.Driver.CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : IxCC.AiurBackend.Driver.TypedLinked}
    (hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hGate : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks
      l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : IxCC.AiurBackend.Translate.PureVerifyCIds}
    (hBind : IxCC.AiurBackend.Translate.checkTranslatorBinding fr.levels fr.input.env rootIdx
      manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [IxCC.AiurBackend.Translate.encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3,
         .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    (hentries : l.prepared.entries = [l.entry])
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf l.prepared.environment.source l.entry id}
    {bindings : List (IxCC.Fir.FunId × String)}
    (hBindFids : bindings.map Prod.fst = l.boundFunIds)
    {bindSlope bindSlack : Nat}
    (hBound : l.bigNatPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      IxCC.AiurBackend.BigNatChainBridge.BigBoundSoundRelative
        { l.firWork with exports := [] } l.lowered.cert l.bigNatPlan
        l.prepared.environment.source.world g chip bindSlope bindSlack)
    (hStaticFuel :
      let firLow : IxCC.Fir.Program := { l.firWork with exports := [] }
      let ptrSlope := IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope firLow l.lowered.cert l.resolvedSched l.bigNatPlan
      let ptrSlack := IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack firLow l.lowered.cert l.resolvedSched l.bigNatPlan
      (bindSlope + 1) * depthCallBound cert (2 ^ 39) +
        Nat.max bindSlack
          (ptrSlope * staticRomValDepthBound cert.specialized.program.enums cert.compiled.system (2 ^ 39) +
            ptrSlack) ≤
        fuelEraseMin)
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf l.prepared.environment.source l.entry groups = .ok ⟨id, cert⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields8B cert (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest)
    {dRef : Digest8} {refClaim refRoleBytes refConstBytes : ByteArray}
    {rt : IxCCAiur.IxVM.IxonWire.WRoleTable} {falseAddr : IxCCAiur.IxVM.Wire.DigestWords}
    (hRef : IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refClaim) =
      digestWordsOfDigest8 dRef)
    (hKind : (IxCCAiur.IxVM.Wire.parseClaimHeader
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).kind = .check)
    (hSC : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim))
    (hRoleHash : IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
        (IxCCAiur.IxVM.Wire.parseClaimHeader
          (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : IxCCAiur.IxVM.IxonWire.parseWRoleTableExact
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refRoleBytes) = some rt)
    (hConstHash : IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refConstBytes) =
      (IxCCAiur.IxVM.Wire.parseAddrWords
        (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
          (IxCCAiur.IxVM.Wire.parseClaimHeader
            (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).rest).addr)
    (hFalseConst : IxCCAiur.IxVM.AxiomsTreeSemantics.IsRefFalseConst rt refConstBytes falseAddr) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          let work : ℝ := (((NT + Q) + (NT + N) + W : ℕ) : ℝ)
          let p := prob (fun r l =>
              AcceptedBatchIn key l r.1.1 (out r.1.2) ∧
              ClaimsFor entryIdx dRef (out r.1.2).1 ∧
              ¬ ∃ pv : IxCCAiur.IxVM.VerifyParams,
                  IxCCAiur.IxVM.PartitionGlue.ParamsByteListOk pv ∧
                  IxCCAiur.IxVM.verify pv
                    (digestWordsOfDigest8 dRef).w0 (digestWordsOfDigest8 dRef).w1
                    (digestWordsOfDigest8 dRef).w2 (digestWordsOfDigest8 dRef).w3
                    (digestWordsOfDigest8 dRef).w4 (digestWordsOfDigest8 dRef).w5
                    (digestWordsOfDigest8 dRef).w6 (digestWordsOfDigest8 dRef).w7 = 1 ∧
                  (IxCCAiur.IxVM.AxiomsTreeSemantics.ClaimBytesCollision pv refClaim ∨
                   IxCCAiur.IxVM.AxiomsTreeSemantics.RoleTableBytesCollision pv
                     (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
                       (IxCCAiur.IxVM.Wire.parseClaimHeader
                         (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr
                     refRoleBytes ∨
                   IxCCAiur.IxVM.AxiomsTreeSemantics.ConstBytesCollision pv refConstBytes))
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) []
          p ≤ work / 2 ^ 124 ∧
          (work ≤ 2 ^ 60 → p ≤ 1 / (2 : ℝ) ^ 64) ∧
          (work ≤ 2 ^ 80 → p ≤ 1 / (2 : ℝ) ^ 44) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hpinF, hcl, himp, verifyM, hv, hbound⟩ :=
    compiled_ixvm_driver_certified_single_run_bits_124.{u + 1} Ix.Kernel.VSet.{u}
      hFrontDrv hLinkDrv hGate hBind hRunTrans hentries hBindFids hBound hStaticFuel
      hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀
  refine ⟨hpinF, hcl, himp, verifyM, hv, fun A adv Q W hQ hW out => ?_⟩
  let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
  let comp := byteExperiment verifyM (keyedAdversary key sys T adv)
    fun p => (p.1, pinnedBatchOf (out p.2).2.2)
  have hMono :
      prob (fun r l =>
          AcceptedBatchIn key l r.1.1 (out r.1.2) ∧
          ClaimsFor entryIdx dRef (out r.1.2).1 ∧
          ¬ ∃ pv : IxCCAiur.IxVM.VerifyParams,
              IxCCAiur.IxVM.PartitionGlue.ParamsByteListOk pv ∧
              IxCCAiur.IxVM.verify pv
                (digestWordsOfDigest8 dRef).w0 (digestWordsOfDigest8 dRef).w1
                (digestWordsOfDigest8 dRef).w2 (digestWordsOfDigest8 dRef).w3
                (digestWordsOfDigest8 dRef).w4 (digestWordsOfDigest8 dRef).w5
                (digestWordsOfDigest8 dRef).w6 (digestWordsOfDigest8 dRef).w7 = 1 ∧
              (IxCCAiur.IxVM.AxiomsTreeSemantics.ClaimBytesCollision pv refClaim ∨
               IxCCAiur.IxVM.AxiomsTreeSemantics.RoleTableBytesCollision pv
                 (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
                   (IxCCAiur.IxVM.Wire.parseClaimHeader
                     (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr
                 refRoleBytes ∨
               IxCCAiur.IxVM.AxiomsTreeSemantics.ConstBytesCollision pv refConstBytes))
        comp [] ≤
      prob (fun r l =>
          AcceptedBatchIn key l r.1.1 (out r.1.2) ∧
          ∃ d : Digest8, ClaimsFor entryIdx d (out r.1.2).1 ∧
            ¬ @IxVMCompiledConclusion.{u + 1} Ix.Kernel.VSet.{u}
                (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) d)
        comp [] :=
    prob_mono (fun r l hE => by
      obtain ⟨hAcc, hCl, hNotCol⟩ := hE
      exact ⟨hAcc, dRef, hCl, fun hConc =>
        hNotCol (ixvmCompiledConclusion_check_no_False_VSet hΩ hRef hConc hKind hSC hRoleHash
          hRoleParse hConstHash hFalseConst)⟩) comp []
  have h124 := hMono.trans (hbound A adv Q W hQ hW out).1
  exact ⟨h124, budget_60_of_bits_124 h124, budget_80_of_bits_124 h124⟩

section AxiomFences

/-- info: 'Refine.H3.CompiledIxVM128.compiled_ixvm_certified_single_run_bits_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_certified_single_run_bits_124

/-- info: 'Refine.H3.CompiledIxVM128.compiled_ixvm_certified_two_run_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_certified_two_run_bits_123

/-- info: 'Refine.H3.CompiledIxVM128.compiled_ixvm_driver_certified_single_run_bits_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_certified_single_run_bits_124

/-- info: 'Refine.H3.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_certified_two_run_bits_123

/-- info: 'Refine.H3.CompiledIxVM128.compiled_ixvm_driver_certified_check_no_False_VSet_bits_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_certified_check_no_False_VSet_bits_124

end AxiomFences

end Refine.H3.CompiledIxVM128
