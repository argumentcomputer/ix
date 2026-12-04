import IxCCAiur.IxVM.CompiledEndToEnd
import CertiFriProofs.P3.BitsDischarge

/-!
# Concrete 123–124-Bit Security Corollaries for Certified Compiled IxVM

Specializes `IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_single_run_soundness`
and `compiled_ixvm_certified_two_run_soundness` with `CertiFri.P3.TightBound.tightBound_bits_124`,
discharging all shard-count, query-count, and sponge-ratio hypotheses automatically from the
verified key checks:

- `compiled_ixvm_certified_single_run_bits_124`: bad acceptance probability `≤ T / 2^124`,
  plus fixed-budget corollaries `≤ 1 / 2^64` at `T ≤ 2^60` and `≤ 1 / 2^44` at `T ≤ 2^80`.
- `compiled_ixvm_certified_two_run_bits_123`: two-run binding+typing bad acceptance probability
  `≤ T₂ / 2^123` (with `ModulesArtifact` and `.ixa`/VK pinning), plus fixed-budget corollaries
  `≤ 1 / 2^63` at `T₂ ≤ 2^60` and `≤ 1 / 2^43` at `T₂ ≤ 2^80`.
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
open IxCC.AiurBackend.StructuredEntry (functionsOnly)
open IxCC.AiurBackend.Backward (EvalFnN)
open IxCC.AiurBackend.BigNatWholeProof
open IxCC.AiurBackend.BigNatBoundChain
open IxCCAiur.IxVM.CompiledVerifyBridge (CertifiedIxVMLinked Fields8)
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

/-- **Compiled IxVM Single-Run 124-Bit Soundness:**
Composes `compiled_ixvm_certified_single_run_soundness` with `tightBound_bits_124`.
For every adversary with query bound `Q` and transcript load `W`, bad acceptance
probability is at most `T / 2^124`, where `T = (NT + Q) + (NT + N) + W`. -/
theorem compiled_ixvm_certified_single_run_bits_124 (V : Type w) [Ix.Kernel.SetTheory V]
    {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinked front idx)
    {ptrSlope ptrSlack valCap : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
    (hDepth : ∀ (d : Fields8) (hBig' : Heap Fp),
      EvalFn c.wBig c.paramsEntry ((List.ofFn d).map .field) [] (.tuple []) hBig' →
      ∃ (depth : Nat) (H : Heap Fp),
        Heap.Extends hBig' H ∧
        (∀ (dId : Nat) (v : IxCC.Fir.Val) (w : SourceValue Fp),
          (bigFast (functionsOnly c.P4) c.shape).isPtrData dId = true →
          BTVR (functionsOnly c.P4) c.shape c.linked.bigNatPlan
            (bigFast (functionsOnly c.P4) c.shape) H
            (.base (.data dId)) v w →
          firValCtorDepth v ≤ valCap) ∧
        (c.bindSlope + 1) * depth + Nat.max c.bindSlack (ptrSlope * valCap + ptrSlack) ≤ c.minFuel ∧
        EvalFnN c.wBig depth c.paramsEntry ((List.ofFn d).map .field) [] (.tuple []) hBig')
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf c.linked.prepared.environment.source c.publicEntry id}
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
    (hroot : rootChecksOfB cert [8]
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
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
    compiled_ixvm_certified_single_run_soundness V c hbud hDepth hb hex hk hsys hdec hkey hbase
      hplain hfixed hroot hpin hT hbl hqn hqpow s₀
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

/-- **Compiled IxVM Two-Run 123-Bit Soundness (Binding + Typing with `ModulesArtifact`):**
Composes `compiled_ixvm_certified_two_run_soundness` with `tightBound_bits_124` and
`add_div_two_pow_124_le_123`. For every adversary with query bound `Q` and transcript load `W`,
bad acceptance probability is at most `T₂ / 2^123` (with `T₂ ≤ 2^60 → 1 / 2^63` and
`T₂ ≤ 2^80 → 1 / 2^43`). -/
theorem compiled_ixvm_certified_two_run_bits_123 (V : Type w) [Ix.Kernel.SetTheory V]
    {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinked front idx)
    (hentries : c.linked.prepared.entries = [c.publicEntry])
    {ptrSlope ptrSlack valCap : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
    (hDepth : ∀ (d : Fields8) (hBig' : Heap Fp),
      EvalFn c.wBig c.paramsEntry ((List.ofFn d).map .field) [] (.tuple []) hBig' →
      ∃ (depth : Nat) (H : Heap Fp),
        Heap.Extends hBig' H ∧
        (∀ (dId : Nat) (v : IxCC.Fir.Val) (w : SourceValue Fp),
          (bigFast (functionsOnly c.P4) c.shape).isPtrData dId = true →
          BTVR (functionsOnly c.P4) c.shape c.linked.bigNatPlan
            (bigFast (functionsOnly c.P4) c.shape) H
            (.base (.data dId)) v w →
          firValCtorDepth v ≤ valCap) ∧
        (c.bindSlope + 1) * depth + Nat.max c.bindSlack (ptrSlope * valCap + ptrSlack) ≤ c.minFuel ∧
        EvalFnN c.wBig depth c.paramsEntry ((List.ofFn d).map .field) [] (.tuple []) hBig')
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf c.linked.prepared.environment.source c.publicEntry id}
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
    (hroot : rootChecksOfB cert [8]
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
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
    compiled_ixvm_certified_two_run_soundness V c hentries hbud hDepth hb hex hk hsys hdec hkey
      hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀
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
  refine ⟨hMod, hpinF, hcl, himp, verifyM, hv, fun A adv Q W hQ hW outB outA => ?_⟩
  have h1 := tightBound_bits_124 _ _ _ _ Q W hS hN hSQ
  have h2 := tightBound_bits_124 _ _ _ _ (Q + (fixedRootQueries GoldilocksExt3.starkModel sys
      (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) +
      ByteQueries.pinnedBatchQueries sys.fri.numQueries (aiurProfile key).bounds.shards))
    (W + (fixedRootQueries GoldilocksExt3.starkModel sys
      (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) +
      ByteQueries.pinnedBatchQueries sys.fri.numQueries (aiurProfile key).bounds.shards) *
      ((aiurProfile key).bounds.shards + 1)) hS hN hSQ
  have h1le :
      (((fixedRootQueries GoldilocksExt3.starkModel sys
          (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) + Q) +
        (fixedRootQueries GoldilocksExt3.starkModel sys
          (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) +
          ByteQueries.pinnedBatchQueries sys.fri.numQueries (aiurProfile key).bounds.shards) + W : ℕ) : ℝ) /
        2 ^ 124 ≤
      (((fixedRootQueries GoldilocksExt3.starkModel sys
          (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) +
          (Q + (fixedRootQueries GoldilocksExt3.starkModel sys
            (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) +
            ByteQueries.pinnedBatchQueries sys.fri.numQueries (aiurProfile key).bounds.shards))) +
        (fixedRootQueries GoldilocksExt3.starkModel sys
          (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) +
          ByteQueries.pinnedBatchQueries sys.fri.numQueries (aiurProfile key).bounds.shards) +
        (W + (fixedRootQueries GoldilocksExt3.starkModel sys
          (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) +
          ByteQueries.pinnedBatchQueries sys.fri.numQueries (aiurProfile key).bounds.shards) *
          ((aiurProfile key).bounds.shards + 1)) : ℕ) : ℝ) / 2 ^ 124 :=
    div_le_div_of_nonneg_right (by exact_mod_cast (by omega)) (by positivity)
  have h123 : _ ≤ _ :=
    (hbound A adv Q W hQ hW outB outA).trans (add_div_two_pow_124_le_123 (h1.trans h1le) h2)
  exact ⟨h123, budget_60_of_bits_123 h123, budget_80_of_bits_123 h123⟩

section AxiomFences

/-- info: 'Refine.H3.CompiledIxVM128.compiled_ixvm_certified_single_run_bits_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_certified_single_run_bits_124

/-- info: 'Refine.H3.CompiledIxVM128.compiled_ixvm_certified_two_run_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_certified_two_run_bits_123

end AxiomFences

end Refine.H3.CompiledIxVM128
