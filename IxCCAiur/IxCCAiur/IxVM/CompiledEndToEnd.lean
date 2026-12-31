import IxCCAiur.IxVM.CompiledVerifyBridge
import IxCCAiur.IxVM.CompiledChain

/-! # End-to-End Composition for Certified Compiled IxVM (`IxCCAiur.IxVM.CompiledEndToEnd`)

Composes the compiler-to-pure-verifier bridges (`CompiledVerifyBridge.CertifiedIxVMLinked` and
`CertifiedIxVMLinkedBelow`) with the bounded semantic, `.ixa`/VK-pinning, `ModulesArtifact`,
probabilistic random-oracle two-run, and `VSet.{u}` `no-False` stack (`CompiledChain`):

1. **Backward-Compatible Legacy Wrappers:**
   - `verifiedIxVMProgram_of_certified`, `compiled_ixvm_certified_single_run_soundness`, and
     `compiled_ixvm_certified_two_run_soundness` preserve exact signatures for downstream
     consumers (`Compression/Refine/EndToEnd/CompiledIxVM128.lean`).
2. **Zero-`hDepth` Bounded Certified Bridges (`CertifiedIxVMLinkedBelow`):**
   - `verifiedIxVMProgramBoundedArgs_of_certifiedBelow` (parametric `checkStaticHfuelParametric`),
   - `verifiedIxVMProgramBoundedArgs_of_certifiedBelow_hfuel55` (static `checkStaticHfuel55`), and
   - `verifiedIxVMProgramBoundedArgs_of_certifiedBelow_checkActivePtrEq` (also discharges `hbud`
     from `CertifiedBuild.checkActivePtrEqCtorBounded`)
   discharge `CompiledChain.VerifiedIxVMProgramBoundedArgs` with **ZERO open `hDepth` hypothesis**.
3. **Zero-`hDepth` End-to-End Single-Run, Two-Run & `VSet.{u}` `no-False` Headlines:**
   - Tuple-digest `[16]` ABI:
     `compiled_ixvm_certified_single_run_soundness_bounded`,
     `compiled_ixvm_certified_two_run_soundness_bounded`,
     `compiled_ixvm_certified_single_run_no_False_prob`, and
     `compiled_ixvm_certified_two_run_no_False_prob`.
   - 16-scalar-field `--params-entry` ABI (`IxVM::verify_claim(d0..d15 : G) -> ()`):
     `compiled_ixvm_certified_fields16_single_run_soundness_bounded`,
     `compiled_ixvm_certified_fields16_two_run_soundness_bounded`,
     `compiled_ixvm_certified_fields16_single_run_soundness_hfuel55`,
     `compiled_ixvm_certified_fields16_two_run_soundness_hfuel55`,
     `compiled_ixvm_certified_fields16_single_run_no_False_prob`, and
     `compiled_ixvm_certified_fields16_two_run_no_False_prob`.

All headline theorems use strictly standard axioms `[propext, Classical.choice, Quot.sound]`. -/

set_option autoImplicit false

namespace IxCCAiur.IxVM.CompiledEndToEnd

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Cryptix.CertiFRI Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.TranscriptSim Cryptix.CertiFRI.P3.TightBound
open Cryptix.CertiFRI.Stark (System)
open Cryptix.CertiFRI.P3.Wire (Key decodeKey)
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge
open IxCC.AiurBackend.StructuredEntry (functionsOnly)
open IxCC.AiurBackend.Backward (EvalFnN)
open IxCC.AiurBackend.BigNatWholeProof
open IxCC.AiurBackend.BigNatBoundChain
open IxCC.AiurBackend.CertifiedBuild
  (checkStaticHfuelParametric checkStaticHfuel55 checkActivePtrEqCtorBounded
   activePtrEqSlope activePtrEqSlack bigPtrEqClockBudgetRelative_of_checkActivePtrEqCtorBounded)
open IxCC.AiurBackend.BoundHookBelow (groupedCallDepth)
open IxCCAiur.IxVM.Wire (DigestWords Addr64)
open IxCCAiur.IxVM.IxonWire (WRoleTable)
open IxCCAiur.IxVM.CompiledVerifyBridge
  (CertifiedIxVMLinked CertifiedIxVMLinkedBelow Fields16 toPureVerifyParams effectiveRomDepthBound)
open IxCCAiur.IxVM.CompiledChain

universe w u

/-! ## Section 1: Backward-Compatible Legacy Wrappers -/

/-- Any whole-entry `CertifiedIxVMLinked` satisfying the depth-bounded `ptrEq` clock budget
discharges `CompiledChain.VerifiedIxVMProgram` at `(c.linked.prepared.environment.source,
c.publicEntry)`. -/
theorem verifiedIxVMProgram_of_certified
    {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinked front idx)
    {ptrSlope ptrSlack valCap : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
    (hDepth : ∀ (d : Fields16) (hBig' : Heap Fp),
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
composes `CertifiedIxVMLinked`, `.ixa`/VK pinning (`ixvmClaimLengthV7 = 18`), and CertiFRI
random-oracle extraction directly into `IxVMCompiledConclusion V d`. -/
theorem compiled_ixvm_certified_single_run_soundness (V : Type w) [Ix.Kernel.SetTheory V]
    {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinked front idx)
    {ptrSlope ptrSlack valCap : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
    (hDepth : ∀ (d : Fields16) (hBig' : Heap Fp),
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
    (hroot : rootChecksOfB cert [16]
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
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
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
              ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ IxVMCompiledConclusion V d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) :=
  compiled_ixvm_package_single_run_soundness V (verifiedIxVMProgram_of_certified c hbud hDepth)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

/-- **Two-Run End-to-End Certified Compiled IxVM Soundness (with `ModulesArtifact` + `.ixa` + VK Pinning):**
composes `CertifiedIxVMLinked`, `ModulesBridge` (`Nonempty (ModulesArtifact c.linked.prepared)`),
`.ixa`/VK pinning (`ixvmClaimLengthV7 = 18`), and CertiFRI random-oracle two-run composition directly
into `IxVMTwoRunConclusion V dA dB`. -/
theorem compiled_ixvm_certified_two_run_soundness (V : Type w) [Ix.Kernel.SetTheory V]
    {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinked front idx)
    (hentries : c.linked.prepared.entries = [c.publicEntry])
    {ptrSlope ptrSlack valCap : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
    (hDepth : ∀ (d : Fields16) (hBig' : Heap Fp),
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
    (hroot : rootChecksOfB cert [16]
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
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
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
              ∃ dB dA : Digest16,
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

/-! ## Section 2: Zero-`hDepth` Bounded Program Discharges (`CertifiedIxVMLinkedBelow`) -/

/-- **Zero-`hDepth` Parametric `rowCap` Bounded Program Discharge:**
Discharges `CompiledChain.VerifiedIxVMProgramBoundedArgsWithCap rowCap` directly from
`CertifiedIxVMLinkedBelow` and two purely static checks at arbitrary verifier-enforced `rowCap`
(`groupedCallDepth rowCap ... ≤ c.maxDepth` and
`checkStaticHfuelParametric false rowCap ... (effectiveRomDepthBound ... rowCap) 0 = true`),
instantiating directly on the shipped `2^55`-fuel / `rowCap = 2^30` IxVM artifact. -/
theorem verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow
    {rowCap : Nat} {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    {argsOf : Fields16 → List (SourceValue Fp)}
    (c : CertifiedIxVMLinkedBelow front idx argsOf)
    {id : String → Except String Nat}
    (cert : CompiledCertOf c.linked.prepared.environment.source c.publicEntry id)
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
    (hDepthCap :
      groupedCallDepth rowCap
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap c.minFuel
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope rowCap)
        0 = true) :
    VerifiedIxVMProgramBoundedArgsWithCap rowCap
      c.linked.prepared.environment.source c.publicEntry argsOf cert := by
  intro d8 rom rows heap _ hromLen hrowsLen hcells hromValid evB
  obtain ⟨p, _, _, _, hOk, hv⟩ :=
    c.verify_eq_one_of_evalFnBounded cert hbud hcells hromValid evB
      ((CompiledVerifyBridge.depthCallBound_le_groupedCallDepth cert hrowsLen).trans hDepthCap)
      (CompiledVerifyBridge.groupedClockBoundVal_le_of_checkStaticHfuelParametric_traceROM cert hHfuel hromLen hrowsLen)
  exact ⟨toPureVerifyParams p, hOk, hv⟩

/-- **Zero-`hDepth` Parametric `rowCap` Bounded Program Discharge (Certified `DeadJpErase` + `--const-fold`):**
Directly checks `checkStaticHfuelParametric false rowCap c.firMinFuel ... 0 c.constFoldFlag = true`
(accounting for the `+1024` `constFoldFuelSlack` when `c.constFoldFlag = true`). -/
theorem verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow_constFold
    {rowCap : Nat} {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    {argsOf : Fields16 → List (SourceValue Fp)}
    (c : CertifiedIxVMLinkedBelow front idx argsOf)
    {id : String → Except String Nat}
    (cert : CompiledCertOf c.linked.prepared.environment.source c.publicEntry id)
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
    (hDepthCap :
      groupedCallDepth rowCap
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap c.firMinFuel
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope rowCap)
        0 c.constFoldFlag = true) :
    VerifiedIxVMProgramBoundedArgsWithCap rowCap
      c.linked.prepared.environment.source c.publicEntry argsOf cert := by
  intro d8 rom rows heap _ hromLen hrowsLen hcells hromValid evB
  obtain ⟨p, _, _, _, hOk, hv⟩ :=
    c.verify_eq_one_of_evalFnBounded_opt cert hbud hcells hromValid evB
      (by
        simpa only [Nat.one_mul, Nat.add_zero] using
          (CompiledVerifyBridge.depthCallBound_le_groupedCallDepth cert hrowsLen).trans hDepthCap)
      (by
        simpa only [Nat.one_mul, Nat.add_zero] using
          CompiledVerifyBridge.groupedClockBoundVal_le_of_checkStaticHfuelParametric_constFold_traceROM
            cert hHfuel hromLen hrowsLen)
  exact ⟨toPureVerifyParams p, hOk, hv⟩

/-- **Zero-`hDepth` Parametric `rowCap` Bounded Program Discharge (Certified `InlineFuse` + `DeadJpErase` + `--const-fold`):**
Discharges `CompiledChain.VerifiedIxVMProgramBoundedArgsWithCap rowCap` directly from
`CertifiedIxVMLinkedBelow front idx argsOf 8 (15 * u32D + 22)` and two purely static checks
at verifier-enforced `rowCap` (e.g., `rowCap = 2^37`, `u32D = 16`, `firMinFuel = 2^61`):
- `inlineFuseDepthBound u32D (groupedCallDepth rowCap ...) ≤ c.maxDepth`, and
- `checkStaticHfuelParametric true rowCap c.firMinFuel ... u32D c.constFoldFlag = true`. -/
theorem verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow_fused
    {rowCap u32D : Nat} {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    {argsOf : Fields16 → List (SourceValue Fp)}
    (c : CertifiedIxVMLinkedBelow front idx argsOf 8 (15 * u32D + 22))
    {id : String → Except String Nat}
    (cert : CompiledCertOf c.linked.prepared.environment.source c.publicEntry id)
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound u32D
        (groupedCallDepth rowCap
          cert.compiled.inlined.program.functions.length
          cert.compiled.inlined.maxExpandDepth) ≤ c.maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap c.firMinFuel
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope rowCap)
        u32D c.constFoldFlag = true) :
    VerifiedIxVMProgramBoundedArgsWithCap rowCap
      c.linked.prepared.environment.source c.publicEntry argsOf cert := by
  intro d8 rom rows heap _ hromLen hrowsLen hcells hromValid evB
  obtain ⟨p, _, _, _, hOk, hv⟩ :=
    c.verify_eq_one_of_checkStaticHfuelParametric_fused cert hbud hDepthCap hHfuel
      hromLen hrowsLen hcells hromValid evB
  exact ⟨toPureVerifyParams p, hOk, hv⟩

/-- Concrete non-vacuity witness for certified `--preset ixvm` (`inlineFuse = true`,
`constFold = true`, `rowCap = 2^37`, `fuelEraseMin = 2^61`, `u32D = 16`, `fnCount = 3394`,
`maxExpand = 5`, `bindSlope = 63`, `bindSlack = 256`): BOTH the `8×` `2^56` depth cap and
`checkStaticHfuelParametric` pass at `rowCap = 2^37`, while `rowCap = 2^39` is rejected by
the `8×` `2^56` depth cap. -/
theorem shipped_ixvm_fused_rowCap_2p37_fuel_2p61_ok :
    IxCC.AiurBackend.CertifiedBuild.checkGroupedCallDepthCap (2 ^ 37) 3394 5 true 16 = true ∧
    checkStaticHfuelParametric true (2 ^ 37) (2 ^ 61) 3394 5 63 256 0 0 0 16 true = true ∧
    IxCC.AiurBackend.CertifiedBuild.checkGroupedCallDepthCap (2 ^ 39) 3394 5 true 16 = false := by
  decide

/-- **Zero-`hDepth` & Zero-`hbud` Parametric `rowCap` Bounded Program Discharge:**
Also discharges `BigPtrEqClockBudgetRelative` automatically from `checkActivePtrEqCtorBounded`. -/
theorem verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow_checkActivePtrEq
    {rowCap : Nat} {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    {argsOf : Fields16 → List (SourceValue Fp)}
    (c : CertifiedIxVMLinkedBelow front idx argsOf)
    {id : String → Except String Nat}
    (cert : CompiledCertOf c.linked.prepared.environment.source c.publicEntry id)
    (hPtrEq :
      checkActivePtrEqCtorBounded (functionsOnly c.P4) c.shape c.sched c.linked.bigNatPlan = true)
    (hDepthCap :
      groupedCallDepth rowCap
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap c.minFuel
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack
        (activePtrEqSlope (functionsOnly c.P4) c.shape c.sched c.linked.bigNatPlan)
        (activePtrEqSlack (functionsOnly c.P4) c.shape c.sched c.linked.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly c.P4) c.shape c.sched c.linked.bigNatPlan) rowCap)
        0 = true) :
    VerifiedIxVMProgramBoundedArgsWithCap rowCap
      c.linked.prepared.environment.source c.publicEntry argsOf cert :=
  verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow c cert
    (bigPtrEqClockBudgetRelative_of_checkActivePtrEqCtorBounded
      (bigCoreProgram_checked c.hBigCore) hPtrEq)
    hDepthCap hHfuel

/-- **Zero-`hDepth` Parametric Bounded Program Discharge:**
Discharges `CompiledChain.VerifiedIxVMProgramBoundedArgs` directly from `CertifiedIxVMLinkedBelow`
and two purely static checks (`groupedCallDepth (2^39) ... ≤ c.maxDepth` and
`checkStaticHfuelParametric false (2^39) ... = true`), with **ZERO open `hDepth` hypothesis**. -/
theorem verifiedIxVMProgramBoundedArgs_of_certifiedBelow
    {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    {argsOf : Fields16 → List (SourceValue Fp)}
    (c : CertifiedIxVMLinkedBelow front idx argsOf)
    {id : String → Except String Nat}
    (cert : CompiledCertOf c.linked.prepared.environment.source c.publicEntry id)
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) c.minFuel
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope (2 ^ 39))
        0 = true) :
    VerifiedIxVMProgramBoundedArgs c.linked.prepared.environment.source c.publicEntry argsOf cert := by
  intro d8 rom rows heap _ hromLen hrowsLen hcells hromValid evB
  obtain ⟨p, _, _, _, hOk, hv⟩ :=
    c.verify_eq_one_of_checkStaticHfuelParametric cert hbud hDepthCap hHfuel
      hromLen hrowsLen hcells hromValid evB
  exact ⟨toPureVerifyParams p, hOk, hv⟩

/-- **Zero-`hDepth` Parametric Bounded Program Discharge (Certified `DeadJpErase` + `--const-fold`):**
Directly checks `checkStaticHfuelParametric false (2^39) c.firMinFuel ... 0 c.constFoldFlag = true`
(accounting for `constFoldFuelSlack c.constFoldFlag`, supporting both `false` and `true`). -/
theorem verifiedIxVMProgramBoundedArgs_of_certifiedBelow_constFold
    {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    {argsOf : Fields16 → List (SourceValue Fp)}
    (c : CertifiedIxVMLinkedBelow front idx argsOf)
    {id : String → Except String Nat}
    (cert : CompiledCertOf c.linked.prepared.environment.source c.publicEntry id)
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) c.firMinFuel
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope (2 ^ 39))
        0 c.constFoldFlag = true) :
    VerifiedIxVMProgramBoundedArgs c.linked.prepared.environment.source c.publicEntry argsOf cert := by
  intro d8 rom rows heap _ hromLen hrowsLen hcells hromValid evB
  obtain ⟨p, _, _, _, hOk, hv⟩ :=
    c.verify_eq_one_of_checkStaticHfuelParametric_constFold cert hbud hDepthCap hHfuel
      hromLen hrowsLen hcells hromValid evB
  exact ⟨toPureVerifyParams p, hOk, hv⟩

/-- **Zero-`hDepth` `2^55` Bounded Program Discharge:**
Specialized corollary discharging BOTH `hDepthCap` and `hHfuel` from
`checkStaticHfuel55 false ... = true` and `2^55 + 1 ≤ c.maxDepth`. -/
theorem verifiedIxVMProgramBoundedArgs_of_certifiedBelow_hfuel55
    {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    {argsOf : Fields16 → List (SourceValue Fp)}
    (c : CertifiedIxVMLinkedBelow front idx argsOf)
    {id : String → Except String Nat}
    (cert : CompiledCertOf c.linked.prepared.environment.source c.publicEntry id)
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
    (hMaxDepth : 2 ^ 55 + 1 ≤ c.maxDepth)
    (hHfuel55 :
      checkStaticHfuel55 false c.minFuel
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth 0
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope (2 ^ 39))
        = true) :
    VerifiedIxVMProgramBoundedArgs c.linked.prepared.environment.source c.publicEntry argsOf cert := by
  intro d8 rom rows heap _ hromLen hrowsLen hcells hromValid evB
  obtain ⟨p, _, _, _, hOk, hv⟩ :=
    c.verify_eq_one_of_checkStaticHfuel55 cert hbud hMaxDepth hHfuel55
      hromLen hrowsLen hcells hromValid evB
  exact ⟨toPureVerifyParams p, hOk, hv⟩

/-- **Zero-`hDepth` & Zero-`hbud` Bounded Program Discharge:**
Also discharges `BigPtrEqClockBudgetRelative` automatically from the decidable gate
`CertifiedBuild.checkActivePtrEqCtorBounded`. -/
theorem verifiedIxVMProgramBoundedArgs_of_certifiedBelow_checkActivePtrEq
    {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    {argsOf : Fields16 → List (SourceValue Fp)}
    (c : CertifiedIxVMLinkedBelow front idx argsOf)
    {id : String → Except String Nat}
    (cert : CompiledCertOf c.linked.prepared.environment.source c.publicEntry id)
    (hPtrEq :
      checkActivePtrEqCtorBounded (functionsOnly c.P4) c.shape c.sched c.linked.bigNatPlan = true)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) c.minFuel
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack
        (activePtrEqSlope (functionsOnly c.P4) c.shape c.sched c.linked.bigNatPlan)
        (activePtrEqSlack (functionsOnly c.P4) c.shape c.sched c.linked.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly c.P4) c.shape c.sched c.linked.bigNatPlan) (2 ^ 39))
        0 = true) :
    VerifiedIxVMProgramBoundedArgs c.linked.prepared.environment.source c.publicEntry argsOf cert :=
  verifiedIxVMProgramBoundedArgs_of_certifiedBelow c cert
    (bigPtrEqClockBudgetRelative_of_checkActivePtrEqCtorBounded
      (bigCoreProgram_checked c.hBigCore) hPtrEq)
    hDepthCap hHfuel

/-! ## Section 3: Zero-`hDepth` End-to-End Headlines (Tuple-Digest `[16]` ABI) -/

/-- **Zero-`hDepth` Single-Run Certified Compiled IxVM Soundness (Tuple-Digest `[16]` ABI):**
Eliminates the open `hDepth` hypothesis completely via `CertifiedIxVMLinkedBelow` +
`checkStaticHfuelParametric` + `romValDepthBound_traceROM_le`. -/
theorem compiled_ixvm_certified_single_run_soundness_bounded (V : Type w) [Ix.Kernel.SetTheory V]
    {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinkedBelow front idx (fun d => [digest16Value d]))
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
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
    (hroot : rootChecksOfB cert [16]
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) c.firMinFuel
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope (2 ^ 39))
        0 c.constFoldFlag = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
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
              ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ IxVMCompiledConclusion V d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) :=
  compiled_ixvm_package_single_run_soundness_bounded V
    (verifiedIxVMProgramBoundedArgs_of_certifiedBelow_constFold c cert hbud hDepthCap hHfuel)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

/-- **Zero-`hDepth` Two-Run Certified Compiled IxVM Soundness (Tuple-Digest `[16]` ABI + `ModulesArtifact`).** -/
theorem compiled_ixvm_certified_two_run_soundness_bounded (V : Type w) [Ix.Kernel.SetTheory V]
    {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinkedBelow front idx (fun d => [digest16Value d]))
    (hentries : c.linked.prepared.entries = [c.publicEntry])
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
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
    (hroot : rootChecksOfB cert [16]
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) c.firMinFuel
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope (2 ^ 39))
        0 c.constFoldFlag = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact c.linked.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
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
              ∃ dB dA : Digest16,
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                ¬ IxVMTwoRunConclusion V dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) :=
  compiled_ixvm_modules_two_run_soundness_bounded V c.linked.prepared hentries
    (verifiedIxVMProgramBoundedArgs_of_certifiedBelow_constFold c cert hbud hDepthCap hHfuel)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

/-- **Zero-`hDepth` Probabilistic Single-Run `no-False` Corollary (`VSet.{u}`, Tuple-Digest `[16]` ABI).** -/
theorem compiled_ixvm_certified_single_run_no_False_prob
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinkedBelow front idx (fun d => [digest16Value d]))
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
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
    (hroot : rootChecksOfB cert [16]
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) c.firMinFuel
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope (2 ^ 39))
        0 c.constFoldFlag = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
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
              ∃ (d : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx d (out r.1.2).1 ∧
                IsFalseCheckClaimFor d refClaim refRoleBytes refConstBytes rt falseAddr ∧
                ¬ IxVMNoFalseRunCollision d refClaim refRoleBytes refConstBytes)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) :=
  compiled_ixvm_single_run_no_False_prob hΩ
    (verifiedIxVMProgramBoundedArgs_of_certifiedBelow_constFold c cert hbud hDepthCap hHfuel)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

/-- **Zero-`hDepth` Probabilistic Two-Run `no-False` Corollary (`VSet.{u}`, Tuple-Digest `[16]` ABI + `ModulesArtifact`).** -/
theorem compiled_ixvm_certified_two_run_no_False_prob
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinkedBelow front idx (fun d => [digest16Value d]))
    (hentries : c.linked.prepared.entries = [c.publicEntry])
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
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
    (hroot : rootChecksOfB cert [16]
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) c.firMinFuel
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope (2 ^ 39))
        0 c.constFoldFlag = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact c.linked.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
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
              ∃ (dB dA : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                IsFalseCheckClaimFor dA refClaim refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   IxVMNoFalseRunCollision dA refClaim refRoleBytes refConstBytes))
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) :=
  ⟨⟨cert.toModulesArtifact c.linked.prepared hentries⟩,
    compiled_ixvm_two_run_no_False_prob hΩ
      (verifiedIxVMProgramBoundedArgs_of_certifiedBelow_constFold c cert hbud hDepthCap hHfuel)
      hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀⟩

/-! ## Section 4: Zero-`hDepth` End-to-End Headlines (16-Scalar-Field `--params-entry` ABI) -/

/-- **Zero-`hDepth` Single-Run Certified Compiled IxVM Soundness (16-Scalar-Field `--params-entry` ABI):**
Matches the exact `IxVM::verify_claim(d0..d15 : G) -> ()` ABI generated by `Driver.linkTypedWithEnv`,
with **ZERO open `hDepth` hypothesis**. -/
theorem compiled_ixvm_certified_fields16_single_run_soundness_bounded (V : Type w)
    [Ix.Kernel.SetTheory V]
    {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinkedBelow front idx (fun d => (List.ofFn d).map .field))
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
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
    (hroot : rootChecksFields16B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) c.firMinFuel
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope (2 ^ 39))
        0 c.constFoldFlag = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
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
              ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ IxVMCompiledConclusion V d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) :=
  compiled_ixvm_package_fields16_single_run_soundness_bounded V
    (verifiedIxVMProgramBoundedArgs_of_certifiedBelow_constFold c cert hbud hDepthCap hHfuel)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

/-- **Zero-`hDepth` Two-Run Certified Compiled IxVM Soundness (16-Scalar-Field `--params-entry` ABI + `ModulesArtifact`).** -/
theorem compiled_ixvm_certified_fields16_two_run_soundness_bounded (V : Type w)
    [Ix.Kernel.SetTheory V]
    {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinkedBelow front idx (fun d => (List.ofFn d).map .field))
    (hentries : c.linked.prepared.entries = [c.publicEntry])
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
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
    (hroot : rootChecksFields16B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) c.firMinFuel
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope (2 ^ 39))
        0 c.constFoldFlag = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact c.linked.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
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
              ∃ dB dA : Digest16,
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                ¬ IxVMTwoRunConclusion V dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) :=
  compiled_ixvm_modules_fields16_two_run_soundness_bounded V c.linked.prepared hentries
    (verifiedIxVMProgramBoundedArgs_of_certifiedBelow_constFold c cert hbud hDepthCap hHfuel)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

/-- **Zero-`hDepth` `checkStaticHfuel55` Single-Run Soundness (16-Scalar-Field ABI).** -/
theorem compiled_ixvm_certified_fields16_single_run_soundness_hfuel55 (V : Type w)
    [Ix.Kernel.SetTheory V]
    {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinkedBelow front idx (fun d => (List.ofFn d).map .field))
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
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
    (hroot : rootChecksFields16B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hMaxDepth : 2 ^ 55 + 1 ≤ c.maxDepth)
    (hHfuel55 :
      checkStaticHfuel55 false c.minFuel
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth 0
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope (2 ^ 39))
        = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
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
              ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ IxVMCompiledConclusion V d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) :=
  compiled_ixvm_package_fields16_single_run_soundness_bounded V
    (verifiedIxVMProgramBoundedArgs_of_certifiedBelow_hfuel55 c cert hbud hMaxDepth hHfuel55)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

/-- **Zero-`hDepth` `checkStaticHfuel55` Two-Run Soundness (16-Scalar-Field ABI + `ModulesArtifact`).** -/
theorem compiled_ixvm_certified_fields16_two_run_soundness_hfuel55 (V : Type w)
    [Ix.Kernel.SetTheory V]
    {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinkedBelow front idx (fun d => (List.ofFn d).map .field))
    (hentries : c.linked.prepared.entries = [c.publicEntry])
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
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
    (hroot : rootChecksFields16B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hMaxDepth : 2 ^ 55 + 1 ≤ c.maxDepth)
    (hHfuel55 :
      checkStaticHfuel55 false c.minFuel
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth 0
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope (2 ^ 39))
        = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact c.linked.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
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
              ∃ dB dA : Digest16,
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                ¬ IxVMTwoRunConclusion V dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) :=
  compiled_ixvm_modules_fields16_two_run_soundness_bounded V c.linked.prepared hentries
    (verifiedIxVMProgramBoundedArgs_of_certifiedBelow_hfuel55 c cert hbud hMaxDepth hHfuel55)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

/-- **Zero-`hDepth` Probabilistic Single-Run `no-False` Corollary (`VSet.{u}`, 16-Scalar-Field ABI).** -/
theorem compiled_ixvm_certified_fields16_single_run_no_False_prob
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinkedBelow front idx (fun d => (List.ofFn d).map .field))
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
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
    (hroot : rootChecksFields16B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) c.firMinFuel
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope (2 ^ 39))
        0 c.constFoldFlag = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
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
              ∃ (d : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx d (out r.1.2).1 ∧
                IsFalseCheckClaimFor d refClaim refRoleBytes refConstBytes rt falseAddr ∧
                ¬ IxVMNoFalseRunCollision d refClaim refRoleBytes refConstBytes)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) :=
  compiled_ixvm_fields16_single_run_no_False_prob hΩ
    (verifiedIxVMProgramBoundedArgs_of_certifiedBelow_constFold c cert hbud hDepthCap hHfuel)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

/-- **Zero-`hDepth` Probabilistic Two-Run `no-False` Corollary (`VSet.{u}`, 16-Scalar-Field ABI + `ModulesArtifact`).** -/
theorem compiled_ixvm_certified_fields16_two_run_no_False_prob
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinkedBelow front idx (fun d => (List.ofFn d).map .field))
    (hentries : c.linked.prepared.entries = [c.publicEntry])
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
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
    (hroot : rootChecksFields16B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) c.firMinFuel
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope (2 ^ 39))
        0 c.constFoldFlag = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact c.linked.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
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
              ∃ (dB dA : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                IsFalseCheckClaimFor dA refClaim refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   IxVMNoFalseRunCollision dA refClaim refRoleBytes refConstBytes))
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) :=
  ⟨⟨cert.toModulesArtifact c.linked.prepared hentries⟩,
    compiled_ixvm_fields16_two_run_no_False_prob hΩ
      (verifiedIxVMProgramBoundedArgs_of_certifiedBelow_constFold c cert hbud hDepthCap hHfuel)
      hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀⟩

/-! ## Section 4b: Parametric `rowCap ≤ 2^39` Zero-`hDepth` Headlines (`--params-entry` ABI) -/

/-- **Parametric `rowCap` Zero-`hDepth` Single-Run Certified Compiled IxVM Soundness (16-Field ABI):**
Parameterizes `compiled_ixvm_certified_fields16_single_run_soundness_bounded` by any verifier-enforced
`rowCap ≤ 2^39` (`AcceptedBatchInWithCap rowCap`), instantiating directly on the shipped
`2^55`-fuel / `rowCap = 2^30` IxVM artifact. -/
theorem compiled_ixvm_certified_fields16_single_run_soundness_bounded_withCap (V : Type w)
    [Ix.Kernel.SetTheory V]
    {rowCap : Nat} {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinkedBelow front idx (fun d => (List.ofFn d).map .field))
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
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
    (hroot : rootChecksFields16B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hDepthCap :
      groupedCallDepth rowCap
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap c.firMinFuel
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope rowCap)
        0 c.constFoldFlag = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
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
              AcceptedBatchInWithCap rowCap key l r.1.1 (out r.1.2) ∧
              ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ IxVMCompiledConclusion V d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) :=
  compiled_ixvm_package_fields16_single_run_soundness_bounded_withCap V
    (verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow_constFold c cert hbud hDepthCap hHfuel)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

/-- **Parametric `rowCap` Zero-`hDepth` Two-Run Certified Compiled IxVM Soundness (16-Field ABI).** -/
theorem compiled_ixvm_certified_fields16_two_run_soundness_bounded_withCap (V : Type w)
    [Ix.Kernel.SetTheory V]
    {rowCap : Nat} {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinkedBelow front idx (fun d => (List.ofFn d).map .field))
    (hentries : c.linked.prepared.entries = [c.publicEntry])
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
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
    (hroot : rootChecksFields16B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hDepthCap :
      groupedCallDepth rowCap
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap c.firMinFuel
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope rowCap)
        0 c.constFoldFlag = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact c.linked.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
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
              AcceptedBatchInWithCap rowCap key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap rowCap key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest16,
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                ¬ IxVMTwoRunConclusion V dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) :=
  compiled_ixvm_modules_fields16_two_run_soundness_bounded_withCap V c.linked.prepared hentries
    (verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow_constFold c cert hbud hDepthCap hHfuel)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

/-- **Parametric `rowCap` Zero-`hDepth` Single-Run `no-False` Soundness (16-Field ABI).** -/
theorem compiled_ixvm_certified_fields16_single_run_no_False_prob_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap : Nat} {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinkedBelow front idx (fun d => (List.ofFn d).map .field))
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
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
    (hroot : rootChecksFields16B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hDepthCap :
      groupedCallDepth rowCap
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap c.firMinFuel
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope rowCap)
        0 c.constFoldFlag = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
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
              AcceptedBatchInWithCap rowCap key l r.1.1 (out r.1.2) ∧
              ∃ (d : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx d (out r.1.2).1 ∧
                IsFalseCheckClaimFor d refClaim refRoleBytes refConstBytes rt falseAddr ∧
                ¬ IxVMNoFalseRunCollision d refClaim refRoleBytes refConstBytes)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) :=
  compiled_ixvm_fields16_single_run_no_False_prob_withCap hΩ
    (verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow_constFold c cert hbud hDepthCap hHfuel)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

/-- **Parametric `rowCap` Zero-`hDepth` Two-Run `no-False` Soundness (16-Field ABI).** -/
theorem compiled_ixvm_certified_fields16_two_run_no_False_prob_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap : Nat} {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinkedBelow front idx (fun d => (List.ofFn d).map .field))
    (hentries : c.linked.prepared.entries = [c.publicEntry])
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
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
    (hroot : rootChecksFields16B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hDepthCap :
      groupedCallDepth rowCap
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap c.firMinFuel
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope rowCap)
        0 c.constFoldFlag = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact c.linked.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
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
              AcceptedBatchInWithCap rowCap key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap rowCap key l out.1.1 (outA out.1.2.1) ∧
              ∃ (dB dA : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                IsFalseCheckClaimFor dA refClaim refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   IxVMNoFalseRunCollision dA refClaim refRoleBytes refConstBytes))
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) :=
  ⟨⟨cert.toModulesArtifact c.linked.prepared hentries⟩,
    compiled_ixvm_fields16_two_run_no_False_prob_withCap hΩ
      (verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow_constFold c cert hbud hDepthCap hHfuel)
      hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀⟩

/-! ## Section 4c: Zero-`hDepth` `CheckEnv` & True Two-Run `Binding + Check` / `Binding + CheckEnv` `no-False` Headlines -/

/-- **Zero-`hDepth` Probabilistic Single-Run `CheckEnv` `no-False` Corollary (`VSet.{u}`,
16-Scalar-Field ABI, `rowCap = 2^39`).** -/
theorem compiled_ixvm_certified_fields16_single_run_checkEnv_no_False_prob
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinkedBelow front idx (fun d => (List.ofFn d).map .field))
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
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
    (hroot : rootChecksFields16B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) c.firMinFuel
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope (2 ^ 39))
        0 c.constFoldFlag = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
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
              ∃ (d : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx d (out r.1.2).1 ∧
                IsFalseCheckEnvClaimFor d refClaim refRoleBytes refConstBytes rt falseAddr ∧
                ¬ IxVMNoFalseCheckEnvRunCollision d refClaim refRoleBytes refConstBytes)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) :=
  compiled_ixvm_fields16_single_run_checkEnv_no_False_prob hΩ
    (verifiedIxVMProgramBoundedArgs_of_certifiedBelow_constFold c cert hbud hDepthCap hHfuel)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

/-- **Parametric `rowCap` Zero-`hDepth` Probabilistic Single-Run `CheckEnv` `no-False` Corollary
(`VSet.{u}`, 16-Scalar-Field ABI).** -/
theorem compiled_ixvm_certified_fields16_single_run_checkEnv_no_False_prob_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap : Nat} {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinkedBelow front idx (fun d => (List.ofFn d).map .field))
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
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
    (hroot : rootChecksFields16B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hDepthCap :
      groupedCallDepth rowCap
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap c.firMinFuel
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope rowCap)
        0 c.constFoldFlag = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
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
              AcceptedBatchInWithCap rowCap key l r.1.1 (out r.1.2) ∧
              ∃ (d : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx d (out r.1.2).1 ∧
                IsFalseCheckEnvClaimFor d refClaim refRoleBytes refConstBytes rt falseAddr ∧
                ¬ IxVMNoFalseCheckEnvRunCollision d refClaim refRoleBytes refConstBytes)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) :=
  compiled_ixvm_fields16_single_run_checkEnv_no_False_prob_withCap hΩ
    (verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow_constFold c cert hbud hDepthCap hHfuel)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

/-- **Zero-`hDepth` Probabilistic True Two-Run `Binding + Check` `no-False` Corollary (`VSet.{u}`,
16-Scalar-Field ABI + `ModulesArtifact`, `rowCap = 2^39`).** -/
theorem compiled_ixvm_certified_fields16_two_run_binding_check_no_False_prob
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinkedBelow front idx (fun d => (List.ofFn d).map .field))
    (hentries : c.linked.prepared.entries = [c.publicEntry])
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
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
    (hroot : rootChecksFields16B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) c.firMinFuel
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope (2 ^ 39))
        0 c.constFoldFlag = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact c.linked.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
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
              ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                IsFalseBindingAndCheckClaimFor dB dA
                  refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                    dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) :=
  ⟨⟨cert.toModulesArtifact c.linked.prepared hentries⟩,
    compiled_ixvm_fields16_two_run_binding_check_no_False_prob hΩ
      (verifiedIxVMProgramBoundedArgs_of_certifiedBelow_constFold c cert hbud hDepthCap hHfuel)
      hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀⟩

/-- **Parametric `rowCap` Zero-`hDepth` Probabilistic True Two-Run `Binding + Check` `no-False`
Corollary (`VSet.{u}`, 16-Scalar-Field ABI + `ModulesArtifact`).** -/
theorem compiled_ixvm_certified_fields16_two_run_binding_check_no_False_prob_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap : Nat} {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinkedBelow front idx (fun d => (List.ofFn d).map .field))
    (hentries : c.linked.prepared.entries = [c.publicEntry])
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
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
    (hroot : rootChecksFields16B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hDepthCap :
      groupedCallDepth rowCap
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap c.firMinFuel
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope rowCap)
        0 c.constFoldFlag = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact c.linked.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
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
              AcceptedBatchInWithCap rowCap key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap rowCap key l out.1.1 (outA out.1.2.1) ∧
              ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                IsFalseBindingAndCheckClaimFor dB dA
                  refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                    dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) :=
  ⟨⟨cert.toModulesArtifact c.linked.prepared hentries⟩,
    compiled_ixvm_fields16_two_run_binding_check_no_False_prob_withCap hΩ
      (verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow_constFold c cert hbud hDepthCap hHfuel)
      hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀⟩

/-- **Zero-`hDepth` Probabilistic True Two-Run `Binding + CheckEnv` `no-False` Corollary
(`VSet.{u}`, 16-Scalar-Field ABI + `ModulesArtifact`, `rowCap = 2^39`).** -/
theorem compiled_ixvm_certified_fields16_two_run_binding_checkEnv_no_False_prob
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinkedBelow front idx (fun d => (List.ofFn d).map .field))
    (hentries : c.linked.prepared.entries = [c.publicEntry])
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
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
    (hroot : rootChecksFields16B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) c.firMinFuel
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope (2 ^ 39))
        0 c.constFoldFlag = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact c.linked.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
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
              ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                IsFalseBindingAndCheckEnvClaimFor dB dA
                  refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (@IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                    dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) :=
  ⟨⟨cert.toModulesArtifact c.linked.prepared hentries⟩,
    compiled_ixvm_fields16_two_run_binding_checkEnv_no_False_prob hΩ
      (verifiedIxVMProgramBoundedArgs_of_certifiedBelow_constFold c cert hbud hDepthCap hHfuel)
      hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀⟩

/-- **Parametric `rowCap` Zero-`hDepth` Probabilistic True Two-Run `Binding + CheckEnv` `no-False`
Corollary (`VSet.{u}`, 16-Scalar-Field ABI + `ModulesArtifact`).** -/
theorem compiled_ixvm_certified_fields16_two_run_binding_checkEnv_no_False_prob_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap : Nat} {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinkedBelow front idx (fun d => (List.ofFn d).map .field))
    (hentries : c.linked.prepared.entries = [c.publicEntry])
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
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
    (hroot : rootChecksFields16B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hDepthCap :
      groupedCallDepth rowCap
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap c.firMinFuel
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope rowCap)
        0 c.constFoldFlag = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact c.linked.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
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
              AcceptedBatchInWithCap rowCap key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap rowCap key l out.1.1 (outA out.1.2.1) ∧
              ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                IsFalseBindingAndCheckEnvClaimFor dB dA
                  refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (@IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                    dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) :=
  ⟨⟨cert.toModulesArtifact c.linked.prepared hentries⟩,
    compiled_ixvm_fields16_two_run_binding_checkEnv_no_False_prob_withCap hΩ
      (verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow_constFold c cert hbud hDepthCap hHfuel)
      hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀⟩

/-- **Concrete Shipped-Artifact Instantiation Witness (`#17 P1 #1`):**
Proves that the shipped `2^55`-fuel / `rowCap = 2^30` compiled IxVM artifact parameters
(`inlinedFnCount = 3394`, `maxExpandDepth = 5`, `bindSlope = 63`, `bindSlack = 256`,
`fuelEraseMin = 2^55`, `maxDepth = 2^56`) simultaneously satisfy the Goldilocks row cap
`rowCap ≤ MAX_BATCH_ROWS`, `hDepthCap`, and `hHfuel` (including non-trivial `ptrSlope`/`romDepth`). -/
theorem shipped_ixvm_rowCap_2p30_fuel_2p55_ok :
    2 ^ 30 ≤ Ix.Cert.MultiStark.MAX_BATCH_ROWS ∧
    groupedCallDepth (2 ^ 30) 3394 5 ≤ 2 ^ 56 ∧
    checkStaticHfuelParametric false (2 ^ 30) (2 ^ 55) 3394 5 63 256 0 0 0 0 = true ∧
    checkStaticHfuelParametric false (2 ^ 30) (2 ^ 55) 3394 5 63 256 64 256 (2 ^ 30) 0 = true := by
  decide

#guard checkStaticHfuelParametric false (2 ^ 30) (2 ^ 55) 3394 5 63 256 0 0 0 0 == true

/-- **Live Rotated v0.6 (`B2M16`) Shipped `ixvm-c` Artifact Parameter Witness (`tools/ixvm-c.pin.json`):**
Verifies with `by decide` at the exact live rotated constants (`inlineFuse = true`, `u32D = 16`,
`constFold = true`, `inlinedFnCount = 1706`, `maxExpandDepth = 5`, `bindSlope = 63`,
`bindSlack = 256`, `ptrSlope = 1`, `ptrSlack = 54`, `romDepth = 29279994647674880`,
`romDepthPerRow = 53260`, `rowCap = 2^39`, `fuelEraseMin = 2^62 - 1`). -/
theorem shipped_ixvm_c_rowCap_2p39_fuel_2p61_opt_ok :
    2 ^ 39 ≤ Ix.Cert.MultiStark.MAX_BATCH_ROWS ∧
    groupedCallDepth (2 ^ 39) 1706 5 ≤ 2 ^ 56 ∧
    IxCC.AiurBackend.CertifiedBuild.checkGroupedCallDepthCap (2 ^ 39) 1706 5 true 16 = true ∧
    IxCC.AiurBackend.CertifiedBuild.checkRomDepthPerRow (2 ^ 39) 1 29279994647674880 (some 53260) = true ∧
    checkStaticHfuelParametric true (2 ^ 39) (2 ^ 62 - 1) 1706 5 63 256 1 54 29279994647674880 16 true = true := by
  decide

/-- **Live Rotated v0.6 (`B2M16`) Shipped Fused `ixvm-c` Parameter Witness (`tools/ixvm-c.pin.json`):**
Explicitly verifies the live fused `inlineFuse = true, u32D = 16, fuelEraseMin = 2^62 - 1,
inlinedFnCount = 1706, maxExpandDepth = 5, romDepth = 29279994647674880, romDepthPerRow = 53260`
`8×` depth bound (`inlineFuseDepthBound 16 (groupedCallDepth ...) ≤ 2^56`), fused and unfused
`checkStaticHfuelParametric`, and `checkRomDepthPerRow` by kernel `decide`. -/
theorem shipped_ixvm_c_rowCap_2p39_fuel_2p62m1_fused_ok :
    2 ^ 39 ≤ Ix.Cert.MultiStark.MAX_BATCH_ROWS ∧
    IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth (2 ^ 39) 1706 5) ≤ 2 ^ 56 ∧
    IxCC.AiurBackend.CertifiedBuild.checkGroupedCallDepthCap (2 ^ 39) 1706 5 true 16 = true ∧
    IxCC.AiurBackend.CertifiedBuild.checkRomDepthPerRow (2 ^ 39) 1 29279994647674880 (some 53260) = true ∧
    checkStaticHfuelParametric true (2 ^ 39) (2 ^ 62 - 1) 1706 5 63 256 1 54 29279994647674880 16 true = true ∧
    checkStaticHfuelParametric false (2 ^ 39) (2 ^ 62 - 1) 1706 5 63 256 1 54 29279994647674880 0 true = true := by
  decide

/-! ## Section 4d: Certified Fused (`InlineFuse` + `DeadJpErase` + `--const-fold`) Parametric `rowCap` Headlines -/

/-- **Certified Fused Parametric `rowCap` Single-Run End-to-End Soundness (16-Field ABI):**
Wires `verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow_fused` (`8×` `InlineFuse` depth
amplification + optional `--const-fold` `+1024` fuel slack + `DeadJpErase`) into single-run
byte-ROM cryptographic soundness with verifier-enforced `AcceptedBatchInWithCap rowCap`. -/
theorem compiled_ixvm_certified_fields16_withCap_fused (V : Type w)
    [Ix.Kernel.SetTheory V]
    {rowCap u32D : Nat} {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinkedBelow front idx (fun d => (List.ofFn d).map .field) 8 (15 * u32D + 22))
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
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
    (hroot : rootChecksFields16B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound u32D
        (groupedCallDepth rowCap
          cert.compiled.inlined.program.functions.length
          cert.compiled.inlined.maxExpandDepth) ≤ c.maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap c.firMinFuel
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope rowCap)
        u32D c.constFoldFlag = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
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
              AcceptedBatchInWithCap rowCap key l r.1.1 (out r.1.2) ∧
              ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ IxVMCompiledConclusion V d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) :=
  compiled_ixvm_package_fields16_single_run_soundness_bounded_withCap V
    (verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow_fused c cert hbud hDepthCap hHfuel)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

/-- **Certified Fused Parametric `rowCap` Two-Run End-to-End Soundness (16-Field ABI + `ModulesArtifact`):**
Two-run byte-ROM cryptographic soundness for certified `--inline-fuse` + `DeadJpErase` + optional
`--const-fold` builds under verifier-enforced `AcceptedBatchInWithCap rowCap`. -/
theorem compiled_ixvm_certified_two_run_soundness_withCap_fused (V : Type w)
    [Ix.Kernel.SetTheory V]
    {rowCap u32D : Nat} {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinkedBelow front idx (fun d => (List.ofFn d).map .field) 8 (15 * u32D + 22))
    (hentries : c.linked.prepared.entries = [c.publicEntry])
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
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
    (hroot : rootChecksFields16B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound u32D
        (groupedCallDepth rowCap
          cert.compiled.inlined.program.functions.length
          cert.compiled.inlined.maxExpandDepth) ≤ c.maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap c.firMinFuel
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope rowCap)
        u32D c.constFoldFlag = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact c.linked.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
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
              AcceptedBatchInWithCap rowCap key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap rowCap key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest16,
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                ¬ IxVMTwoRunConclusion V dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) :=
  compiled_ixvm_modules_fields16_two_run_soundness_bounded_withCap V c.linked.prepared hentries
    (verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow_fused c cert hbud hDepthCap hHfuel)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

/-- **Certified Fused Parametric `rowCap` Single-Run `no-False` Soundness (`VSet.{u}`, 16-Field ABI).** -/
theorem compiled_ixvm_certified_fields16_single_run_no_False_prob_withCap_fused
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap u32D : Nat} {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinkedBelow front idx (fun d => (List.ofFn d).map .field) 8 (15 * u32D + 22))
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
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
    (hroot : rootChecksFields16B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound u32D
        (groupedCallDepth rowCap
          cert.compiled.inlined.program.functions.length
          cert.compiled.inlined.maxExpandDepth) ≤ c.maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap c.firMinFuel
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope rowCap)
        u32D c.constFoldFlag = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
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
              AcceptedBatchInWithCap rowCap key l r.1.1 (out r.1.2) ∧
              ∃ (d : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx d (out r.1.2).1 ∧
                IsFalseCheckClaimFor d refClaim refRoleBytes refConstBytes rt falseAddr ∧
                ¬ IxVMNoFalseRunCollision d refClaim refRoleBytes refConstBytes)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) :=
  compiled_ixvm_fields16_single_run_no_False_prob_withCap hΩ
    (verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow_fused c cert hbud hDepthCap hHfuel)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

/-- **Certified Fused Parametric `rowCap` Two-Run `no-False` Soundness (`VSet.{u}`, 16-Field ABI + `ModulesArtifact`).** -/
theorem compiled_ixvm_certified_fields16_two_run_no_False_prob_withCap_fused
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap u32D : Nat} {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinkedBelow front idx (fun d => (List.ofFn d).map .field) 8 (15 * u32D + 22))
    (hentries : c.linked.prepared.entries = [c.publicEntry])
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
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
    (hroot : rootChecksFields16B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound u32D
        (groupedCallDepth rowCap
          cert.compiled.inlined.program.functions.length
          cert.compiled.inlined.maxExpandDepth) ≤ c.maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap c.firMinFuel
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope rowCap)
        u32D c.constFoldFlag = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact c.linked.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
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
              AcceptedBatchInWithCap rowCap key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap rowCap key l out.1.1 (outA out.1.2.1) ∧
              ∃ (dB dA : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                IsFalseCheckClaimFor dA refClaim refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   IxVMNoFalseRunCollision dA refClaim refRoleBytes refConstBytes))
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) :=
  ⟨⟨cert.toModulesArtifact c.linked.prepared hentries⟩,
    compiled_ixvm_fields16_two_run_no_False_prob_withCap hΩ
      (verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow_fused c cert hbud hDepthCap hHfuel)
      hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀⟩

/-- **Certified Fused Parametric `rowCap` Two-Run `Binding + Check` `no-False` Soundness
(`VSet.{u}`, 16-Field ABI + `ModulesArtifact`).** -/
theorem compiled_ixvm_certified_fields16_two_run_binding_check_no_False_prob_withCap_fused
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap u32D : Nat} {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinkedBelow front idx (fun d => (List.ofFn d).map .field) 8 (15 * u32D + 22))
    (hentries : c.linked.prepared.entries = [c.publicEntry])
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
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
    (hroot : rootChecksFields16B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound u32D
        (groupedCallDepth rowCap
          cert.compiled.inlined.program.functions.length
          cert.compiled.inlined.maxExpandDepth) ≤ c.maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap c.firMinFuel
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope rowCap)
        u32D c.constFoldFlag = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact c.linked.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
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
              AcceptedBatchInWithCap rowCap key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap rowCap key l out.1.1 (outA out.1.2.1) ∧
              ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                IsFalseBindingAndCheckClaimFor dB dA
                  refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                    dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) :=
  ⟨⟨cert.toModulesArtifact c.linked.prepared hentries⟩,
    compiled_ixvm_fields16_two_run_binding_check_no_False_prob_withCap hΩ
      (verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow_fused c cert hbud hDepthCap hHfuel)
      hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀⟩

/-- **Certified Fused Parametric `rowCap` Two-Run `Binding + CheckEnv` `no-False` Soundness
(`VSet.{u}`, 16-Field ABI + `ModulesArtifact`).** -/
theorem compiled_ixvm_certified_fields16_two_run_binding_checkEnv_no_False_prob_withCap_fused
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap u32D : Nat} {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinkedBelow front idx (fun d => (List.ofFn d).map .field) 8 (15 * u32D + 22))
    (hentries : c.linked.prepared.entries = [c.publicEntry])
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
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
    (hroot : rootChecksFields16B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound u32D
        (groupedCallDepth rowCap
          cert.compiled.inlined.program.functions.length
          cert.compiled.inlined.maxExpandDepth) ≤ c.maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap c.firMinFuel
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope rowCap)
        u32D c.constFoldFlag = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact c.linked.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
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
              AcceptedBatchInWithCap rowCap key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap rowCap key l out.1.1 (outA out.1.2.1) ∧
              ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                IsFalseBindingAndCheckEnvClaimFor dB dA
                  refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (@IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                    dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) :=
  ⟨⟨cert.toModulesArtifact c.linked.prepared hentries⟩,
    compiled_ixvm_fields16_two_run_binding_checkEnv_no_False_prob_withCap hΩ
      (verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow_fused c cert hbud hDepthCap hHfuel)
      hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀⟩

/-! ## Section 4e: Per-Chip Degree-Budget Certified Fused Parametric `rowCap` Headlines -/

/-- **Per-Chip Certified Fused Parametric `rowCap` Single-Run End-to-End Soundness
(16-Field ABI, `buildFromExportPerChip`):**
Shipped per-chip degree-budget companion to `compiled_ixvm_certified_fields16_withCap_fused`. -/
theorem compiled_ixvm_certified_fields16_withCap_fused_fromExport_perChip (V : Type w)
    [Ix.Kernel.SetTheory V]
    {rowCap u32D : Nat} {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinkedBelow front idx (fun d => (List.ofFn d).map .field) 8 (15 * u32D + 22))
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
    {groups : List (String × List String)} {ex : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip c.linked.prepared.environment.source c.publicEntry id}
    {entryIdx : Nat} {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildFromExportPerChip c.linked.prepared.environment.source c.publicEntry groups ex pCfg =
      .ok ⟨id, pc⟩)
    (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields16B pc.cert
      (callableIndexFast (certBytecodeOf pc.cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound u32D
        (groupedCallDepth rowCap
          pc.cert.compiled.inlined.program.functions.length
          pc.cert.compiled.inlined.maxExpandDepth) ≤ c.maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap c.firMinFuel
        pc.cert.compiled.inlined.program.functions.length
        pc.cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums ptrSlope rowCap)
        u32D c.constFoldFlag = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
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
              AcceptedBatchInWithCap rowCap key l r.1.1 (out r.1.2) ∧
              ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ IxVMCompiledConclusion V d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) :=
  compiled_ixvm_package_fields16_single_run_soundness_bounded_withCap_fromExport_perChip V
    (verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow_fused c pc.cert hbud hDepthCap hHfuel)
    hb hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

/-- **Per-Chip Certified Fused Parametric `rowCap` Single-Run End-to-End Soundness
(16-Field ABI, `buildExportedOfPerChip`).** -/
theorem compiled_ixvm_certified_fields16_withCap_fused_perChip (V : Type w)
    [Ix.Kernel.SetTheory V]
    {rowCap u32D : Nat} {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinkedBelow front idx (fun d => (List.ofFn d).map .field) 8 (15 * u32D + 22))
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
    {groups : List (String × List String)} {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip c.linked.prepared.environment.source c.publicEntry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOfPerChip c.linked.prepared.environment.source c.publicEntry groups pCfg =
      .ok ⟨id, pc⟩)
    (hex : c.linked.prepared.environment.source.exportExecution [c.publicEntry] = .ok ex)
    (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields16B pc.cert
      (callableIndexFast (certBytecodeOf pc.cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound u32D
        (groupedCallDepth rowCap
          pc.cert.compiled.inlined.program.functions.length
          pc.cert.compiled.inlined.maxExpandDepth) ≤ c.maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap c.firMinFuel
        pc.cert.compiled.inlined.program.functions.length
        pc.cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums ptrSlope rowCap)
        u32D c.constFoldFlag = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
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
              AcceptedBatchInWithCap rowCap key l r.1.1 (out r.1.2) ∧
              ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ IxVMCompiledConclusion V d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) :=
  compiled_ixvm_certified_fields16_withCap_fused_fromExport_perChip V c hbud
    (buildFromExportPerChip_of_buildExportedOfPerChip hb hex) hk hsys hdec hkey hbase hplain
    hfixed hroot hpin hT hDepthCap hHfuel hbl hqn hqpow s₀

/-- **Per-Chip Certified Fused Parametric `rowCap` Two-Run End-to-End Soundness
(16-Field ABI + `ModulesArtifact`, `buildFromExportPerChip`).** -/
theorem compiled_ixvm_certified_two_run_soundness_withCap_fused_fromExport_perChip (V : Type w)
    [Ix.Kernel.SetTheory V]
    {rowCap u32D : Nat} {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinkedBelow front idx (fun d => (List.ofFn d).map .field) 8 (15 * u32D + 22))
    (hentries : c.linked.prepared.entries = [c.publicEntry])
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
    {groups : List (String × List String)} {ex : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip c.linked.prepared.environment.source c.publicEntry id}
    {entryIdx : Nat} {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildFromExportPerChip c.linked.prepared.environment.source c.publicEntry groups ex pCfg =
      .ok ⟨id, pc⟩)
    (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields16B pc.cert
      (callableIndexFast (certBytecodeOf pc.cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound u32D
        (groupedCallDepth rowCap
          pc.cert.compiled.inlined.program.functions.length
          pc.cert.compiled.inlined.maxExpandDepth) ≤ c.maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap c.firMinFuel
        pc.cert.compiled.inlined.program.functions.length
        pc.cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums ptrSlope rowCap)
        u32D c.constFoldFlag = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact c.linked.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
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
              AcceptedBatchInWithCap rowCap key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap rowCap key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest16,
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                ¬ IxVMTwoRunConclusion V dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) :=
  compiled_ixvm_modules_fields16_two_run_soundness_bounded_withCap_fromExport_perChip V
    c.linked.prepared hentries
    (verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow_fused c pc.cert hbud hDepthCap hHfuel)
    hb hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

/-- **Per-Chip Certified Fused Parametric `rowCap` Two-Run End-to-End Soundness
(16-Field ABI + `ModulesArtifact`, `buildExportedOfPerChip`).** -/
theorem compiled_ixvm_certified_two_run_soundness_withCap_fused_perChip (V : Type w)
    [Ix.Kernel.SetTheory V]
    {rowCap u32D : Nat} {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinkedBelow front idx (fun d => (List.ofFn d).map .field) 8 (15 * u32D + 22))
    (hentries : c.linked.prepared.entries = [c.publicEntry])
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
    {groups : List (String × List String)} {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip c.linked.prepared.environment.source c.publicEntry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOfPerChip c.linked.prepared.environment.source c.publicEntry groups pCfg =
      .ok ⟨id, pc⟩)
    (hex : c.linked.prepared.environment.source.exportExecution [c.publicEntry] = .ok ex)
    (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields16B pc.cert
      (callableIndexFast (certBytecodeOf pc.cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound u32D
        (groupedCallDepth rowCap
          pc.cert.compiled.inlined.program.functions.length
          pc.cert.compiled.inlined.maxExpandDepth) ≤ c.maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap c.firMinFuel
        pc.cert.compiled.inlined.program.functions.length
        pc.cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums ptrSlope rowCap)
        u32D c.constFoldFlag = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact c.linked.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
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
              AcceptedBatchInWithCap rowCap key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap rowCap key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest16,
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                ¬ IxVMTwoRunConclusion V dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) :=
  compiled_ixvm_certified_two_run_soundness_withCap_fused_fromExport_perChip V c hentries hbud
    (buildFromExportPerChip_of_buildExportedOfPerChip hb hex) hk hsys hdec hkey hbase hplain
    hfixed hroot hpin hT hDepthCap hHfuel hbl hqn hqpow s₀

/-- **Per-Chip Certified Fused Parametric `rowCap` Single-Run `no-False` Soundness
(`VSet.{u}`, 16-Field ABI, `buildFromExportPerChip`).** -/
theorem compiled_ixvm_certified_fields16_single_run_no_False_prob_withCap_fused_fromExport_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap u32D : Nat} {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinkedBelow front idx (fun d => (List.ofFn d).map .field) 8 (15 * u32D + 22))
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
    {groups : List (String × List String)} {ex : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip c.linked.prepared.environment.source c.publicEntry id}
    {entryIdx : Nat} {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildFromExportPerChip c.linked.prepared.environment.source c.publicEntry groups ex pCfg =
      .ok ⟨id, pc⟩)
    (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields16B pc.cert
      (callableIndexFast (certBytecodeOf pc.cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound u32D
        (groupedCallDepth rowCap
          pc.cert.compiled.inlined.program.functions.length
          pc.cert.compiled.inlined.maxExpandDepth) ≤ c.maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap c.firMinFuel
        pc.cert.compiled.inlined.program.functions.length
        pc.cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums ptrSlope rowCap)
        u32D c.constFoldFlag = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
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
              AcceptedBatchInWithCap rowCap key l r.1.1 (out r.1.2) ∧
              ∃ (d : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx d (out r.1.2).1 ∧
                IsFalseCheckClaimFor d refClaim refRoleBytes refConstBytes rt falseAddr ∧
                ¬ IxVMNoFalseRunCollision d refClaim refRoleBytes refConstBytes)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) :=
  compiled_ixvm_fields16_single_run_no_False_prob_withCap_fromExport_perChip hΩ
    (verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow_fused c pc.cert hbud hDepthCap hHfuel)
    hb hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

/-- **Per-Chip Certified Fused Parametric `rowCap` Two-Run `Binding + Check` `no-False` Soundness
(`VSet.{u}`, 16-Field ABI + `ModulesArtifact`, `buildFromExportPerChip`).** -/
theorem compiled_ixvm_certified_fields16_two_run_binding_check_no_False_prob_withCap_fused_fromExport_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap u32D : Nat} {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinkedBelow front idx (fun d => (List.ofFn d).map .field) 8 (15 * u32D + 22))
    (hentries : c.linked.prepared.entries = [c.publicEntry])
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
    {groups : List (String × List String)} {ex : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip c.linked.prepared.environment.source c.publicEntry id}
    {entryIdx : Nat} {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildFromExportPerChip c.linked.prepared.environment.source c.publicEntry groups ex pCfg =
      .ok ⟨id, pc⟩)
    (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields16B pc.cert
      (callableIndexFast (certBytecodeOf pc.cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound u32D
        (groupedCallDepth rowCap
          pc.cert.compiled.inlined.program.functions.length
          pc.cert.compiled.inlined.maxExpandDepth) ≤ c.maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap c.firMinFuel
        pc.cert.compiled.inlined.program.functions.length
        pc.cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums ptrSlope rowCap)
        u32D c.constFoldFlag = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact c.linked.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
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
              AcceptedBatchInWithCap rowCap key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap rowCap key l out.1.1 (outA out.1.2.1) ∧
              ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                IsFalseBindingAndCheckClaimFor dB dA
                  refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                    dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) :=
  ⟨⟨pc.cert.toModulesArtifact c.linked.prepared hentries⟩,
    compiled_ixvm_fields16_two_run_binding_check_no_False_prob_withCap_fromExport_perChip hΩ
      (verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow_fused c pc.cert hbud hDepthCap hHfuel)
      hb hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀⟩

/-- **Per-Chip Certified Fused Parametric `rowCap` Two-Run `Binding + CheckEnv` `no-False` Soundness
(`VSet.{u}`, 16-Field ABI + `ModulesArtifact`, `buildFromExportPerChip`).** -/
theorem compiled_ixvm_certified_fields16_two_run_binding_checkEnv_no_False_prob_withCap_fused_fromExport_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap u32D : Nat} {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinkedBelow front idx (fun d => (List.ofFn d).map .field) 8 (15 * u32D + 22))
    (hentries : c.linked.prepared.entries = [c.publicEntry])
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
    {groups : List (String × List String)} {ex : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip c.linked.prepared.environment.source c.publicEntry id}
    {entryIdx : Nat} {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildFromExportPerChip c.linked.prepared.environment.source c.publicEntry groups ex pCfg =
      .ok ⟨id, pc⟩)
    (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields16B pc.cert
      (callableIndexFast (certBytecodeOf pc.cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound u32D
        (groupedCallDepth rowCap
          pc.cert.compiled.inlined.program.functions.length
          pc.cert.compiled.inlined.maxExpandDepth) ≤ c.maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap c.firMinFuel
        pc.cert.compiled.inlined.program.functions.length
        pc.cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums ptrSlope rowCap)
        u32D c.constFoldFlag = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact c.linked.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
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
              AcceptedBatchInWithCap rowCap key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap rowCap key l out.1.1 (outA out.1.2.1) ∧
              ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                IsFalseBindingAndCheckEnvClaimFor dB dA
                  refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (@IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                    dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) :=
  ⟨⟨pc.cert.toModulesArtifact c.linked.prepared hentries⟩,
    compiled_ixvm_fields16_two_run_binding_checkEnv_no_False_prob_withCap_fromExport_perChip hΩ
      (verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow_fused c pc.cert hbud hDepthCap hHfuel)
      hb hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀⟩

/-! ## Section 5: Axiom Audit Fences -/

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.verifiedIxVMProgram_of_certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifiedIxVMProgram_of_certified

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_single_run_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_certified_single_run_soundness

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_two_run_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_certified_two_run_soundness

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.verifiedIxVMProgramBoundedArgs_of_certifiedBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifiedIxVMProgramBoundedArgs_of_certifiedBelow

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.verifiedIxVMProgramBoundedArgs_of_certifiedBelow_constFold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifiedIxVMProgramBoundedArgs_of_certifiedBelow_constFold

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.shipped_ixvm_c_rowCap_2p39_fuel_2p61_opt_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms shipped_ixvm_c_rowCap_2p39_fuel_2p61_opt_ok

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.shipped_ixvm_c_rowCap_2p39_fuel_2p62m1_fused_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms shipped_ixvm_c_rowCap_2p39_fuel_2p62m1_fused_ok

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.verifiedIxVMProgramBoundedArgs_of_certifiedBelow_hfuel55' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifiedIxVMProgramBoundedArgs_of_certifiedBelow_hfuel55

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.verifiedIxVMProgramBoundedArgs_of_certifiedBelow_checkActivePtrEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifiedIxVMProgramBoundedArgs_of_certifiedBelow_checkActivePtrEq

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_single_run_soundness_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_certified_single_run_soundness_bounded

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_two_run_soundness_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_certified_two_run_soundness_bounded

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_single_run_no_False_prob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_certified_single_run_no_False_prob

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_two_run_no_False_prob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_certified_two_run_no_False_prob

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_fields16_single_run_soundness_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_certified_fields16_single_run_soundness_bounded

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_fields16_two_run_soundness_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_certified_fields16_two_run_soundness_bounded

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_fields16_single_run_soundness_hfuel55' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_certified_fields16_single_run_soundness_hfuel55

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_fields16_two_run_soundness_hfuel55' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_certified_fields16_two_run_soundness_hfuel55

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_fields16_single_run_no_False_prob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_certified_fields16_single_run_no_False_prob

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_fields16_two_run_no_False_prob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_certified_fields16_two_run_no_False_prob

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow_constFold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow_constFold

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow_fused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow_fused

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_fields16_single_run_soundness_bounded_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_certified_fields16_single_run_soundness_bounded_withCap

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_fields16_two_run_soundness_bounded_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_certified_fields16_two_run_soundness_bounded_withCap

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_fields16_single_run_no_False_prob_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_certified_fields16_single_run_no_False_prob_withCap

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_fields16_two_run_no_False_prob_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_certified_fields16_two_run_no_False_prob_withCap

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_fields16_single_run_checkEnv_no_False_prob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_certified_fields16_single_run_checkEnv_no_False_prob

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_fields16_single_run_checkEnv_no_False_prob_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_certified_fields16_single_run_checkEnv_no_False_prob_withCap

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_fields16_two_run_binding_check_no_False_prob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_certified_fields16_two_run_binding_check_no_False_prob

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_fields16_two_run_binding_check_no_False_prob_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_certified_fields16_two_run_binding_check_no_False_prob_withCap

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_fields16_two_run_binding_checkEnv_no_False_prob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_certified_fields16_two_run_binding_checkEnv_no_False_prob

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_fields16_two_run_binding_checkEnv_no_False_prob_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_certified_fields16_two_run_binding_checkEnv_no_False_prob_withCap

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_fields16_withCap_fused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_certified_fields16_withCap_fused

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_two_run_soundness_withCap_fused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_certified_two_run_soundness_withCap_fused

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_fields16_single_run_no_False_prob_withCap_fused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_certified_fields16_single_run_no_False_prob_withCap_fused

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_fields16_two_run_no_False_prob_withCap_fused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_certified_fields16_two_run_no_False_prob_withCap_fused

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_fields16_two_run_binding_check_no_False_prob_withCap_fused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_certified_fields16_two_run_binding_check_no_False_prob_withCap_fused

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_fields16_two_run_binding_checkEnv_no_False_prob_withCap_fused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_certified_fields16_two_run_binding_checkEnv_no_False_prob_withCap_fused

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_fields16_withCap_fused_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_certified_fields16_withCap_fused_fromExport_perChip

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_fields16_withCap_fused_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_certified_fields16_withCap_fused_perChip

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_two_run_soundness_withCap_fused_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_certified_two_run_soundness_withCap_fused_fromExport_perChip

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_two_run_soundness_withCap_fused_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_certified_two_run_soundness_withCap_fused_perChip

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_fields16_single_run_no_False_prob_withCap_fused_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_certified_fields16_single_run_no_False_prob_withCap_fused_fromExport_perChip

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_fields16_two_run_binding_check_no_False_prob_withCap_fused_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_certified_fields16_two_run_binding_check_no_False_prob_withCap_fused_fromExport_perChip

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_fields16_two_run_binding_checkEnv_no_False_prob_withCap_fused_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_certified_fields16_two_run_binding_checkEnv_no_False_prob_withCap_fused_fromExport_perChip

end IxCCAiur.IxVM.CompiledEndToEnd
