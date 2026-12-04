import IxCCAiur.IxVM.CompiledVerifyBridge
import IxCCAiur.IxVM.CompiledChain

/-! # End-to-End Composition for Certified Compiled IxVM (`IxCCAiur.IxVM.CompiledEndToEnd`)

Composes the compiler-to-pure-verifier bridge (`CompiledVerifyBridge.CertifiedIxVMLinked`) with
the semantic, `.ixa`/VK-pinning, `ModulesArtifact`, and probabilistic random-oracle two-run
stack (`CompiledChain`):

- `verifiedIxVMProgram_of_certified` discharges `CompiledChain.VerifiedIxVMProgram`
  directly from `CertifiedIxVMLinked.verify_eq_one_bounded` (zero unbridged interface).
- `compiled_ixvm_certified_single_run_soundness` and
  `compiled_ixvm_certified_two_run_soundness` close the full certified pipeline from
  `CertifiedIxVMLinked` + `buildExportedOf` + `.ixa`/VK pinning (`ixvmClaimLength = 10`) +
  CertiFRI random-oracle extraction directly to `IxVMCompiledConclusion` /
  `IxVMTwoRunConclusion`, with zero deterministic extraction assumptions and standard axioms
  `[propext, Classical.choice, Quot.sound]`. -/

set_option autoImplicit false

namespace IxCCAiur.IxVM.CompiledEndToEnd

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open CertiFri CertiFri.P3
open CertiFri.Oracle CertiFri.Oracle.OracleComp CertiFri.Exec CertiFri.Exec.Stark
open CertiFri.P3.ByteOracle CertiFri.P3.ByteLink CertiFri.P3.ByteLinkPinned
open CertiFri.P3.ByteLinkPinnedFixed CertiFri.P3.TranscriptSim CertiFri.P3.TightBound
open CertiFri.Stark (System)
open CertiFri.P3.Wire (Key decodeKey)
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge
open IxCC.AiurBackend.StructuredEntry (functionsOnly)
open IxCC.AiurBackend.Backward (EvalFnN)
open IxCC.AiurBackend.BigNatWholeProof
open IxCC.AiurBackend.BigNatBoundChain
open IxCCAiur.IxVM.CompiledVerifyBridge (CertifiedIxVMLinked Fields8 toPureVerifyParams)
open IxCCAiur.IxVM.CompiledChain

universe w

/-- Any whole-entry `CertifiedIxVMLinked` satisfying the depth-bounded `ptrEq` clock budget
discharges `CompiledChain.VerifiedIxVMProgram` at `(c.linked.prepared.environment.source,
c.publicEntry)`. -/
theorem verifiedIxVMProgram_of_certified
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
        EvalFnN c.wBig depth c.paramsEntry ((List.ofFn d).map .field) [] (.tuple []) hBig') :
    VerifiedIxVMProgram c.linked.prepared.environment.source c.publicEntry := by
  intro d8 h' ev
  obtain ⟨p, _, _, _, hOk, hv⟩ := c.verify_eq_one_bounded hbud hDepth ev
  exact ⟨toPureVerifyParams p, hOk, hv⟩

/-- **Single-Run End-to-End Certified Compiled IxVM Soundness:**
composes `CertifiedIxVMLinked`, `.ixa`/VK pinning (`ixvmClaimLength = 10`), and CertiFRI
random-oracle extraction directly into `IxVMCompiledConclusion V d`. -/
theorem compiled_ixvm_certified_single_run_soundness (V : Type w) [Ix.Kernel.SetTheory V]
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
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          prob (fun r l =>
              AcceptedBatchIn key l r.1.1 (out r.1.2) ∧
              ∃ d : Digest8, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ IxVMCompiledConclusion V d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) :=
  compiled_ixvm_package_single_run_soundness V (verifiedIxVMProgram_of_certified c hbud hDepth)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

/-- **Two-Run End-to-End Certified Compiled IxVM Soundness (with `ModulesArtifact` + `.ixa` + VK Pinning):**
composes `CertifiedIxVMLinked`, `ModulesBridge` (`Nonempty (ModulesArtifact c.linked.prepared)`),
`.ixa`/VK pinning (`ixvmClaimLength = 10`), and CertiFRI random-oracle two-run composition directly
into `IxVMTwoRunConclusion V dA dB`. -/
theorem compiled_ixvm_certified_two_run_soundness (V : Type w) [Ix.Kernel.SetTheory V]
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
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchIn key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchIn key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest8,
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                ¬ IxVMTwoRunConclusion V dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) :=
  compiled_ixvm_modules_two_run_soundness V c.linked.prepared hentries
    (verifiedIxVMProgram_of_certified c hbud hDepth)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

/-! ## Axiom Audit Fences -/

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.verifiedIxVMProgram_of_certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifiedIxVMProgram_of_certified

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_single_run_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_certified_single_run_soundness

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_two_run_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_certified_two_run_soundness

end IxCCAiur.IxVM.CompiledEndToEnd
