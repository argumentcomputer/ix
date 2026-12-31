import IxCCAiur.CertifiedPassChain
import IxCCAiur.CompiledSourceLink
import IxCCAiur.CompiledPackageBinding

/-! # End-to-end compiler soundness for compiled recursive verifier and aggregation envelope

Composes the certified pass chain (`CertifiedPassChain`), source-to-Lean root agreement
(`CompiledSourceLink`), and serialized package / pinned-key binding (`CompiledPackageBinding`)
into single-theorem statements matching the two-digest STARK consumer interface:

- Recursive verifier (`MultiStark::verify_multi_stark_proof`):
  `EvalFn` / `NativeBound` ⇒ `∃ kb cb pb, VerifierEntries.verifyRecursive (digest32OfDigest8 a) (digest32OfDigest8 b) (WireBridge.ofBytes kb) (WireBridge.ofBytes cb) (WireBridge.ofBytes pb) = 1`.
- Aggregation envelope (`MultiStark::ix_aggr`):
  `EvalFn` / `NativeBound` ⇒ `∃ bs, AggrEnvelope.verify (digest32OfDigest8 a) (digest32OfDigest8 b) (WireBridge.ofBytes bs) = 1`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.CompiledEndToEnd

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge (Digest8 callableIndexFast)
open IxVM.Refinement (digest8Value)
open IxCC.AiurBackend.CertifiedPassChain
open IxCC.AiurBackend.CompiledSourceLink
open IxCC.AiurBackend.CompiledPackageBinding
open IxCC.AiurBackend.CompiledVerifierIngress

/-- **Compiled Recursive Verifier Evaluation-to-Lean Soundness:**
Any accepted call of `MultiStark::verify_multi_stark_proof` on two public digests `(a, b)`
yields private byte streams `(kb, cb, pb)` accepted by `VerifierEntries.verifyRecursive`. -/
theorem compiled_recursive_eval_sound_len {front : Driver.Front} {i : Nat}
    (c : CertifiedRecursiveLinked front i)
    (hNoFuel : c.P1 = c.levels.fir)
    (covered : c.levels.CoveredFO front.cfg front.cert i 5)
    (hsat : RecursiveRootSat c.levels.src c.sourceId c.ctors)
    {a b : Digest8} {h h' : Heap Fp}
    (ev : EvalFn c.linked.prepared.environment.source.world
      "MultiStark::verify_multi_stark_proof" [digest8Value a, digest8Value b] h (.tuple []) h') :
    ∃ (kb cb pb : List UInt8),
      kb.length < 2 ^ 32 ∧ cb.length < 2 ^ 32 ∧ pb.length < 2 ^ 32 ∧
      VerifierEntries.verifyRecursive (digest32OfDigest8 a) (digest32OfDigest8 b)
        (WireBridge.ofBytes kb) (WireBridge.ofBytes cb) (WireBridge.ofBytes pb) = 1 := by
  obtain ⟨ns, nc, kb, cb, pb, hk32, hc32, hp32, pubA, pubB, hsrc⟩ :=
    c.source_sound_of_noFuelErase hNoFuel covered ev
  exact ⟨kb, cb, pb, hk32, hc32, hp32, verifyRecursive_eq_one_of_src_run hsat pubA pubB hsrc⟩

theorem compiled_recursive_eval_sound {front : Driver.Front} {i : Nat}
    (c : CertifiedRecursiveLinked front i)
    (hNoFuel : c.P1 = c.levels.fir)
    (covered : c.levels.CoveredFO front.cfg front.cert i 5)
    (hsat : RecursiveRootSat c.levels.src c.sourceId c.ctors)
    {a b : Digest8} {h h' : Heap Fp}
    (ev : EvalFn c.linked.prepared.environment.source.world
      "MultiStark::verify_multi_stark_proof" [digest8Value a, digest8Value b] h (.tuple []) h') :
    ∃ (kb cb pb : List UInt8),
      VerifierEntries.verifyRecursive (digest32OfDigest8 a) (digest32OfDigest8 b)
        (WireBridge.ofBytes kb) (WireBridge.ofBytes cb) (WireBridge.ofBytes pb) = 1 := by
  obtain ⟨kb, cb, pb, _, _, _, hrec⟩ :=
    compiled_recursive_eval_sound_len c hNoFuel covered hsat ev
  exact ⟨kb, cb, pb, hrec⟩

/-- **Compiled Recursive Verifier Evaluation-to-Lean Soundness (General Fuel-Erased Path):**
Discharges non-trivial `FuelErase` (`k ≤ minFuel`) using `BigPtrEqClockBudgetRelative` and the
depth-bounded `wBig` derivation. -/
theorem compiled_recursive_eval_sound_bounded {front : Driver.Front} {i : Nat}
    (c : CertifiedRecursiveLinked front i)
    {ptrSlope ptrSlack valCap : Nat}
    (hbud : BigNatWholeProof.BigPtrEqClockBudgetRelative (StructuredEntry.functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
    (hDepth : ∀ (args : List (SourceValue Fp)) (mid hBig' : Heap Fp),
      EvalFn c.wBig (Lower.qualified (Lower.funName c.root)) args mid (.field 1) hBig' →
      ∃ (d : Nat) (H : Heap Fp),
        Heap.Extends hBig' H ∧
        (∀ (dId : Nat) (v : Fir.Val) (w : SourceValue Fp),
          (BigNatWholeProof.bigFast (StructuredEntry.functionsOnly c.P4) c.shape).isPtrData dId = true →
          BigNatWholeProof.BTVR (StructuredEntry.functionsOnly c.P4) c.shape c.linked.bigNatPlan
            (BigNatWholeProof.bigFast (StructuredEntry.functionsOnly c.P4) c.shape) H
            (.base (.data dId)) v w →
          BigNatWholeProof.firValCtorDepth v ≤ valCap) ∧
        (c.bindSlope + 1) * (d + 1) + Nat.max c.bindSlack (ptrSlope * valCap + ptrSlack) ≤ c.minFuel ∧
        Backward.EvalFnN c.wBig d (Lower.qualified (Lower.funName c.root)) args mid (.field 1) hBig')
    (covered : c.levels.CoveredFO front.cfg front.cert i 5)
    (hsat : RecursiveRootSat c.levels.src c.sourceId c.ctors)
    {a b : Digest8} {h h' : Heap Fp}
    (ev : EvalFn c.linked.prepared.environment.source.world
      "MultiStark::verify_multi_stark_proof" [digest8Value a, digest8Value b] h (.tuple []) h') :
    ∃ (kb cb pb : List UInt8),
      VerifierEntries.verifyRecursive (digest32OfDigest8 a) (digest32OfDigest8 b)
        (WireBridge.ofBytes kb) (WireBridge.ofBytes cb) (WireBridge.ofBytes pb) = 1 := by
  obtain ⟨ns, nc, kb, cb, pb, _, _, _, pubA, pubB, hsrc⟩ :=
    c.source_sound_bounded hbud hDepth covered ev
  exact ⟨kb, cb, pb, verifyRecursive_eq_one_of_src_run hsat pubA pubB hsrc⟩

/-- **Compiled Recursive Verifier Full Package-to-Lean `NativeBound`:**
Composes serialized `.ixa` package pinning, consumer key checks, `ProgramLink`, the
certified-build gate, `PostBigNatChain`, `BigNat`, `FirChain`, `Recheck.runFir`, and
`RecursiveRootSat` into one native STARK soundness bound targeting `VerifierEntries.verifyRecursive`. -/
theorem compiled_recursive_package_native_bound {front : Driver.Front} {i : Nat}
    (c : CertifiedRecursiveLinked front i)
    (hNoFuel : c.P1 = c.levels.fir)
    (covered : c.levels.CoveredFO front.cfg front.cert i 5)
    (hsat : RecursiveRootSat c.levels.src c.sourceId c.ctors)
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf c.linked.prepared.environment.source
      "MultiStark::verify_multi_stark_proof" id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : Cryptix.CertiFRI.Stark.System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes : ByteArray}
    {pinnedPkgDigest pinnedVkDigest : Ixon.Address}
    (hb : buildExportedOf c.linked.prepared.environment.source
      "MultiStark::verify_multi_stark_proof" groups = .ok ⟨id, cert⟩)
    (hex : c.linked.prepared.environment.source.exportExecution
      ["MultiStark::verify_multi_stark_proof"] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksOfB cert [8, 8] (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledPackagePin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    NativeBound key sys T entryIdx (fun a b =>
      ∃ (kb cb pb : List UInt8),
        VerifierEntries.verifyRecursive (digest32OfDigest8 a) (digest32OfDigest8 b)
          (WireBridge.ofBytes kb) (WireBridge.ofBytes cb) (WireBridge.ofBytes pb) = 1) :=
  compiled_package_consumer_bound hb hex hk hsys hdec hfixed hroot hpin _ fun ev =>
    compiled_recursive_eval_sound c hNoFuel covered hsat ev

/-- **Compiled Aggregation Envelope Evaluation-to-Lean Soundness:**
Any accepted call of `MultiStark::ix_aggr` on two public digests `(a, b)` yields an envelope
byte stream `bs` accepted by `AggrEnvelope.verify`. -/
theorem compiled_aggregation_eval_sound {front : Driver.Front} {i : Nat}
    (c : CertifiedAggregationLinked front i)
    (hNoFuel : c.P1 = c.levels.fir)
    (covered : c.levels.CoveredFO front.cfg front.cert i 3)
    (hsat : AggrEnvelopeRootSat c.levels.src c.sourceId c.ctors)
    {a b : Digest8} {h h' : Heap Fp}
    (ev : EvalFn c.linked.prepared.environment.source.world
      AggrStreamABI.Entry.envelope.publicName [digest8Value a, digest8Value b] h (.tuple []) h') :
    ∃ (bs : List UInt8),
      AggrEnvelope.verify (digest32OfDigest8 a) (digest32OfDigest8 b) (WireBridge.ofBytes bs) = 1 := by
  obtain ⟨ns, nc, bs, _, _, _, _, _, pubA, pubB, hsrc⟩ :=
    c.source_sound_of_noFuelErase hNoFuel covered ev
  exact ⟨bs, aggrEnvelope_verify_eq_one_of_src_run hsat pubA pubB hsrc⟩

/-- **Compiled Aggregation Envelope Full Package-to-Lean `NativeBound`:**
Composes serialized `.ixa` package pinning, consumer key checks, `ProgramLink`, the
certified-build gate, `PostBigNatChain`, `BigNat`, `FirChain`, `Recheck.runFir`, and
`AggrEnvelopeRootSat` into one native STARK soundness bound targeting `AggrEnvelope.verify`. -/
theorem compiled_aggregation_package_native_bound {front : Driver.Front} {i : Nat}
    (c : CertifiedAggregationLinked front i)
    (hNoFuel : c.P1 = c.levels.fir)
    (covered : c.levels.CoveredFO front.cfg front.cert i 3)
    (hsat : AggrEnvelopeRootSat c.levels.src c.sourceId c.ctors)
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf c.linked.prepared.environment.source
      AggrStreamABI.Entry.envelope.publicName id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : Cryptix.CertiFRI.Stark.System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes : ByteArray}
    {pinnedPkgDigest pinnedVkDigest : Ixon.Address}
    (hb : buildExportedOf c.linked.prepared.environment.source
      AggrStreamABI.Entry.envelope.publicName groups = .ok ⟨id, cert⟩)
    (hex : c.linked.prepared.environment.source.exportExecution
      [AggrStreamABI.Entry.envelope.publicName] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksOfB cert [8, 8] (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledPackagePin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    NativeBound key sys T entryIdx (fun a b =>
      ∃ (bs : List UInt8),
        AggrEnvelope.verify (digest32OfDigest8 a) (digest32OfDigest8 b)
          (WireBridge.ofBytes bs) = 1) :=
  compiled_package_consumer_bound hb hex hk hsys hdec hfixed hroot hpin _ fun ev =>
    compiled_aggregation_eval_sound c hNoFuel covered hsat ev

end IxCC.AiurBackend.CompiledEndToEnd
