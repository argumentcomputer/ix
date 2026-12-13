import IxCCAiur.AggrEnvelopePlain
import IxCCAiur.CertifiedBlake3MmcsBinding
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
open CertiFri CertiFri.P3 CertiFri.P3.Wire
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge (Digest8 callableIndexFast)
open IxVM.Refinement (digestValue)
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
      "MultiStark::verify_multi_stark_proof" [digestValue a, digestValue b] h (.tuple []) h') :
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
      "MultiStark::verify_multi_stark_proof" [digestValue a, digestValue b] h (.tuple []) h') :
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
      "MultiStark::verify_multi_stark_proof" [digestValue a, digestValue b] h (.tuple []) h') :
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
    {key : Key} {sys : CertiFri.Stark.System Goldilocks Digest}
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
      AggrStreamABI.Entry.envelope.publicName [digestValue a, digestValue b] h (.tuple []) h') :
    ∃ (bs : List UInt8),
      AggrEnvelope.verify (digest32OfDigest8 a) (digest32OfDigest8 b) (WireBridge.ofBytes bs) = 1 := by
  obtain ⟨ns, nc, bs, _, _, _, _, _, pubA, pubB, hsrc⟩ :=
    c.source_sound_of_noFuelErase hNoFuel covered ev
  exact ⟨bs, aggrEnvelope_verify_eq_one_of_src_run hsat pubA pubB hsrc⟩

open private aggrStructuredArgs_of_sourceLayoutOk publicWords_length from IxCCAiur.CertifiedPassChain

/-- The gate for both envelope layouts recovers the exact source arguments for
`AggrEnvelope.verify` from the two public digests and the private witness. -/
theorem compiled_envelope_eval_sound {front : Driver.Front} {i : Nat}
    (c : CertifiedEntryLinked AggrStreamABI.envelopeAbi front i)
    (hNoFuel : c.P1 = c.levels.fir)
    (covered : c.levels.CoveredFO front.cfg front.cert i 3)
    (hsat : AggrEnvelopeRootSat c.levels.src c.sourceId c.srcWit)
    {a b : Digest8} {h h' : Heap Fp}
    (ev : EvalFn c.linked.prepared.environment.source.world
      AggrStreamABI.Entry.envelope.publicName [digestValue a, digestValue b] h (.tuple []) h') :
    ∃ bs : List UInt8, AggrEnvelope.verify (digest32OfDigest8 a) (digest32OfDigest8 b)
      (WireBridge.ofBytes bs) = 1 := by
  obtain ⟨vals, mid, steps, obs, valid, run⟩ := c.fir_sound ev
  obtain ⟨d, slot, bytes, ns, nc, bs, _, _, layout, layouts, _, _, _, _, pubA, pubB, hvals⟩ := obs
  have ok := c.sourceOk
  change aggrEnvelopeSrcCheck _ _ _ _ _ _ = true at ok
  simp only [aggrEnvelopeSrcCheck, layout, layouts] at ok
  have aligned : Recheck.StructuredArgs c.levels
      [RecursiveFirInput.srcDigest c.srcWit ns, RecursiveFirInput.srcDigest c.srcWit nc,
       RecursiveFirInput.srcBytes c.srcWit bs] vals := by
    rw [hvals]
    exact aggrStructuredArgs_of_sourceLayoutOk ok (publicWords_length pubA) (publicWords_length pubB) bs
  refine ⟨bs, aggrEnvelope_verify_eq_one_of_src_run hsat pubA pubB ?_⟩
  have hrunJp := c.constFoldStep.run_backward valid run
  rw [StructuredEntry.functionsOnly, StructuredEntry.run_withExports] at hrunJp
  have hchain : FirPassCompose.FirChain c.levels.fir c.P1 c.P2 c.P3 c.PBase c.fplan
      (steps + ConstFoldProof.constFoldFuelSlack c.opts.constFold) c.isDead c.origOf :=
    ⟨Or.inl hNoFuel, c.firChain.dead, c.firChain.poly, c.firChain.split⟩
  have firRun := FirPassCompose.evalCall_firChain_lit hchain (Nat.le_refl _) c.retained
    (List.mem_of_getElem? c.exported) (c.deadJpStep.run_backward hrunJp)
  have cov : c.levels.CoveredFO front.cfg front.cert i vals.length := by
    rw [hvals]
    exact covered
  exact Recheck.front_fir_structured_backward c.rechecked c.sourceRoot c.exported aligned cov firRun

/-- An accepting call of the emitted fused envelope is accepted by the Lean
root when the front recheck, the two driver source checks, and the exact
Blake3 binding replay succeed for that root. -/
theorem compiled_envelope_eval_sound_of_fused_checks
    {front : Driver.Front} {l : Driver.TypedLinked} {i : Nat} {opts : CertifiedBuildOptions}
    {ctors : RecursiveFirInput.SourceCtors} {fuel : Nat} {c : CertifiedEntryFused.FusedChainExcept}
    {wits : List CertifiedBlake3MmcsBinding.B3WitM}
    (rechecked : Recheck.runFir front.cfg front.input.program front.cert = .ok front.levels)
    (gate : CertifiedBlake3MmcsBinding.evaluateEntryFusedB3MAllChecks AggrStreamABI.envelopeAbi
      l front i opts ctors fuel c wits = .ok ())
    (unchanged : Driver.firProgramEq front.levels.fir l.fuelErase.program = true)
    (arity : (front.levels.src.roots[i]?.bind fun (_, id) =>
      Recheck.declaredParams front.levels.src id) = some 3)
    {rootAddress : IxCC.Ixon.Address} {rootId : Src.CId}
    (root : front.levels.src.roots[i]? = some (rootAddress, rootId))
    (hsat : AggrEnvelopeRootSat front.levels.src rootId ctors)
    {a b : Digest8} {h h' : Heap Fp}
    (ev : EvalFn l.prepared.environment.source.world AggrStreamABI.Entry.envelope.publicName
      [digestValue a, digestValue b] h (.tuple []) h') :
    ∃ bs : List UInt8, AggrEnvelope.verify (digest32OfDigest8 a) (digest32OfDigest8 b)
      (WireBridge.ofBytes bs) = 1 := by
  obtain ⟨w, hp, hwit, hl, _, _, hw, _⟩ :=
    CertifiedBlake3MmcsBinding.fusedB3MAllChecks_implies_linked_source rechecked gate
  obtain ⟨hfuel, hcov⟩ :=
    CertifiedEntryGate.sourceConditions_of_checked w hl hp unchanged arity
  have hid := w.sourceRoot
  rw [hl, root] at hid
  have equalId : rootId = w.sourceId := congrArg Prod.snd (Option.some.inj hid)
  exact compiled_envelope_eval_sound w hfuel hcov
    (by rw [hl, hwit, ← equalId]; exact hsat)
    (by simpa only [hw] using ev)

/-- info: 'IxCC.AiurBackend.CompiledEndToEnd.compiled_envelope_eval_sound_of_fused_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_envelope_eval_sound_of_fused_checks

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
    {key : Key} {sys : CertiFri.Stark.System Goldilocks Digest}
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

/-- Package binding for a checked envelope that returns a field result and reads
its private input through the boxed or unboxed witness reader. -/
theorem compiled_envelope_package_native_bound {front : Driver.Front} {i : Nat}
    (c : CertifiedEntryLinked AggrStreamABI.envelopeAbi front i)
    (hNoFuel : c.P1 = c.levels.fir)
    (covered : c.levels.CoveredFO front.cfg front.cert i 3)
    (hsat : AggrEnvelopeRootSat c.levels.src c.sourceId c.srcWit)
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf c.linked.prepared.environment.source
      AggrStreamABI.Entry.envelope.publicName id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : CertiFri.Stark.System Goldilocks Digest}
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
    compiled_envelope_eval_sound c hNoFuel covered hsat ev

/-- info: 'IxCC.AiurBackend.CompiledEndToEnd.compiled_envelope_package_native_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_envelope_package_native_bound

end IxCC.AiurBackend.CompiledEndToEnd
