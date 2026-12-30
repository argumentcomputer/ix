import IxNN.Capstones
import IxNN.ElfEmit
import IxCC.Recheck.BinaryCert

set_option autoImplicit false

/-! # `IxNN.Cert`: `E9 09` (`fpContract = 0x01`) Certified Bridge (`IxCC/IxNN/Cert.lean`)

Zero-Mathlib, zero-Rust `IxCC`-level bridge connecting:
1. `IxCC.Recheck.BinaryCert.verifyUnifiedCertAgainstElfV1` (`E9 09 [0x00, 0x06]`,
   `B2M16(zeroShdr(elf_core))`, `0xCC` RX page-tail sled, `@[ct]` RX segment binding),
2. `IxNN.Capstones` (`BatchThreadChunkInvariant`, `WholeNetFiniteNoNaN`, `MachineRefinesSpec`), and
3. `IxNN.ElfEmit` (`ixnnElf_valid`, `ixnnElf_no_denied_fp_control`, `ixnnElf_fpContract_01`,
   `ixnnElf_trailer_integrity`, `elfMiniWeights_committed`, `elfMiniWeights_budget`).

Extended directly over `IxCC.Argument.V10.verifyV10ExeArgumentBundle` in
`IxCCArgument.IxNNE909Cert` to supply the 3 strict `.release` capstones:
- `IxNN.Cert.batchThreadChunkInvariant_e909_capstone`
- `IxNN.Cert.wholeNetFiniteNoNaN_e909_capstone`
- `IxNN.Cert.machineRefinesSpec_e909_capstone`

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`. -/

namespace IxNN.Cert

open IxCC.Recheck.BinaryCert
open IxCC.X86
open IEEEFloat
open IxFP.Word
open IxNN
open IxNN.Attention
open IxNN.ElfEmit

/-- Strict `IxNN` `E9 09` deterministic FP contract predicate (`fpContract = 0x01`,
`FpContract.ieeeRne1f80Det`, and 64-byte `B2M16` `coreB2m16Root`). -/
def IxnnE909ContractOk (cert : UnifiedBinaryCertV1) : Prop :=
  cert.payload.fpContract = .ieeeRne1f80Det ∧
  cert.payload.fpContract.toUInt8 = 0x01 ∧
  cert.payload.coreB2m16Root.hash.size = 64

/-- Core `E9 09` ELF64 + `0xCC` RX sled + `B2M16` commitment + `IxnnE909ContractOk` facts
extracted from `verifyUnifiedCertAgainstElfV1`. -/
def UnifiedElfE909Spec (image : ByteArray) (coreSz : Nat) (certBytes : ByteArray)
    (cert : UnifiedBinaryCertV1) : Prop :=
  let pageEnd := (coreSz + IxCC.X86.Exe.Cert.certPageSize - 1) /
    IxCC.X86.Exe.Cert.certPageSize * IxCC.X86.Exe.Cert.certPageSize
  let coreExe := image.extract 0 coreSz
  decodeUnifiedV1 certBytes = .ok cert ∧
  64 ≤ coreSz ∧ coreSz ≤ image.size ∧ pageEnd ≤ image.size ∧
  IxCC.Crypto.B2M16.AddressV1.b2m16Pure (IxCC.X86.Exe.Cert.zeroShdr coreExe) =
    cert.payload.coreB2m16Root ∧
  IxCC.X86.Exe.Cert.allByteInRange image coreSz pageEnd IxCC.X86.Exe.Cert.trapByte = true ∧
  (cert.payload.fpContract = .ieeeRne1f80Det → IxnnE909ContractOk cert)

/-- Extract `UnifiedElfE909Spec` from any accepted `verifyUnifiedCertAgainstElfV1`. -/
theorem verifyUnifiedCertAgainstElfV1_e909_spec
    {image : ByteArray} {coreSz : Nat} {certBytes : ByteArray}
    {arts : List CtArtifact} {expectedFunIds? : Option (List Nat)}
    {cert : UnifiedBinaryCertV1}
    (hok : verifyUnifiedCertAgainstElfV1 image coreSz certBytes arts expectedFunIds? = .ok cert) :
    UnifiedElfE909Spec image coreSz certBytes cert := by
  have ⟨hdec, hcore, _⟩ := verifyUnifiedCertAgainstElfV1_ok_implies_bound hok
  have ⟨h64, hcle, hple, hroot, hsled⟩ := checkCoreAndSledV1_ok_implies_core_and_sled hcore
  refine ⟨hdec, h64, hcle, hple, hroot, hsled, ?_⟩
  intro hfp
  refine ⟨hfp, by rw [hfp]; rfl, ?_⟩
  rw [← hroot]
  exact IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size _

/-- **IxCC-level Bridge 1 (`verifyUnifiedCert_ixnn_batchThreadChunkInvariant`):**
Connects `verifyUnifiedCertAgainstElfV1` directly to `IxNN.BatchThreadChunkInvariant`
(`forkJoin_eq_seq` + `tso_readOnly_leftSplit_lift_soundness` + prefix-cache + quantized
`splitK` invariance) and the certified `E9 09` Mini-Transformer ELF emitter (`ixnnElf_fpContract_01`,
`ixnnElf_valid`, `ixnnElf_trailer_integrity`). -/
theorem verifyUnifiedCert_ixnn_batchThreadChunkInvariant
    {image : ByteArray} {coreSz : Nat} {certBytes : ByteArray}
    {arts : List CtArtifact} {expectedFunIds? : Option (List Nat)}
    {cert : UnifiedBinaryCertV1}
    (hok : verifyUnifiedCertAgainstElfV1 image coreSz certBytes arts expectedFunIds? = .ok cert) :
    UnifiedElfE909Spec image coreSz certBytes cert ∧
    (∀ (w : TransformerWeights), WeightsShapeOk w →
      ∀ (cfg₁ cfg₂ : ExecConfig) (prompts : Array (Array Nat)) (totalLen b : Nat)
        (hb : b < prompts.size),
        (∃ (h₁ : b < (forwardConfigured w cfg₁ prompts totalLen).size)
           (h₂ : b < (forwardConfigured w cfg₂ prompts totalLen).size),
          let o₁ := (forwardConfigured w cfg₁ prompts totalLen)[b]'h₁
          let o₂ := (forwardConfigured w cfg₂ prompts totalLen)[b]'h₂
          let ref := forwardSeq w (promptSlice (prompts[b]'hb) 0 totalLen)
          o₁ = ref ∧ o₂ = ref ∧ o₁ = o₂ ∧
          o₁.logits.map (Array.map IxFP.Word.fromBits32) =
            o₂.logits.map (Array.map IxFP.Word.fromBits32) ∧
          o₁.probs.map (Array.map IxFP.Word.fromBits32) =
            o₂.probs.map (Array.map IxFP.Word.fromBits32) ∧
          o₁.nextTokens = o₂.nextTokens) ∧
        (∀ {n : Nat} {ro : Nat → Prop} {σ : Type}
          (sys : IxCC.X86.Spec.TsoReadOnly.TsoSystem n ro σ)
          {initMem : IxCC.Sys.Thread.Mem} {steps : Fin n → Nat}
          (_ : sys.toParSystem.TerminatesIn initMem steps)
          {trace : List (IxCC.X86.Spec.TsoReadOnly.TsoEvent n)}
          (_ : IxCC.Sys.Thread.ParSystem.Completes steps
            (IxCC.X86.Spec.TsoReadOnly.extractSchedule trace))
          (_ : IxCC.X86.Spec.TsoReadOnly.AllDrained
            (IxCC.X86.Spec.TsoReadOnly.runTso sys (sys.initState initMem) trace))
          (extractF32 : Fin n → σ → IxCC.Sys.Thread.Mem → UInt32)
          (_ : ∀ i s m₁ m₂,
            IxCC.Sys.Thread.MemAgreeOn (fun a => (sys.regions i).contains a ∨ ro a) m₁ m₂ →
            extractF32 i s m₁ = extractF32 i s m₂)
          (subF32 : Fin n → UInt32)
          (_ : ∀ i : Fin n,
            let p := sys.toParSystem.isolatedRun initMem i (steps i)
            extractF32 i p.1 p.2 = subF32 i),
          let final := IxCC.X86.Spec.TsoReadOnly.runTso sys (sys.initState initMem) trace
          IxCC.Sys.Thread.bottomUpLeftSplit add32v f32NegZero
            (List.ofFn fun i => extractF32 i (final.locals i) final.mem) =
            IxNN.leftSplitFold add32v f32NegZero (List.ofFn subF32))) ∧
    (let coreExe := image.extract 0 coreSz
     let emittedCert := mkIxnnUnifiedCert coreExe
     decodeUnifiedV1 (encodeUnifiedV1 emittedCert) = .ok emittedCert ∧
     emittedCert.payload.fpContract = .ieeeRne1f80Det ∧
     emittedCert.payload.publicPropertyClaim = ixnnModelClaimRoot ∧
     ELF.Valid ixnnWorkerObjInput ixnnWorkerObjBytes ∧
     (∀ e : EmittedIxnnElf, e.unifiedCert.payload.fpContract = .ieeeRne1f80Det)) := by
  have hspec := verifyUnifiedCertAgainstElfV1_e909_spec hok
  have hfp := ixnnElf_fpContract_01 (image.extract 0 coreSz)
  have hval := ixnnElf_valid
  refine ⟨hspec, ?_, ⟨hfp.1, hfp.2.1, hfp.2.2.2.2.1, hval.2.2.1, fun e => (ixnnElf_trailer_integrity e).2.2.2.2⟩⟩
  intro w hw cfg₁ cfg₂ prompts totalLen b hb
  have hcap := BatchThreadChunkInvariant w hw cfg₁ cfg₂ prompts totalLen b hb
  refine ⟨hcap.1, ?_⟩
  intro n ro σ sys initMem steps hterm trace hcomp hdrained extractF32 hExtF subF32 hSeqF
  exact (hcap.2.2.2.1 sys hterm hcomp hdrained extractF32 hExtF subF32 hSeqF
    (fun _ _ _ => emptyAttnBlockStats w.cfg.headDim) (fun _ _ _ _ _ => rfl)
    (fun _ => emptyAttnBlockStats w.cfg.headDim) (fun _ => rfl)).1

/-- **IxCC-level Bridge 2 (`verifyUnifiedCert_ixnn_wholeNetFiniteNoNaN`):**
Connects `verifyUnifiedCertAgainstElfV1` directly to `IxNN.WholeNetFiniteNoNaN` over
committed `0xE9 14` `TensorBlobV1` (`flags = 0x03`) weights and the certified `E9 09`
Mini-Transformer ELF emitter (`elfMiniWeights_committed`, `elfMiniWeights_budget`). -/
theorem verifyUnifiedCert_ixnn_wholeNetFiniteNoNaN
    {image : ByteArray} {coreSz : Nat} {certBytes : ByteArray}
    {arts : List CtArtifact} {expectedFunIds? : Option (List Nat)}
    {cert : UnifiedBinaryCertV1}
    (hok : verifyUnifiedCertAgainstElfV1 image coreSz certBytes arts expectedFunIds? = .ok cert) :
    UnifiedElfE909Spec image coreSz certBytes cert ∧
    (∀ (w : TransformerWeights), WeightsShapeOk w →
      ∀ (hdrs : TransformerWeightHeaders) (maxWBits : UInt64),
        CommittedWeightsValid w hdrs maxWBits →
        FiniteBudget w maxWBits →
        ∀ (tokens : Array Nat), tokens.size ≤ w.cfg.maxSeqLen →
          let out := forwardSeq w tokens
          (∀ t (ht : t < out.hidden.size) i (hi : i < (out.hidden[t]'ht).size),
            F32WholeNetSafe ((out.hidden[t]'ht)[i]'hi)) ∧
          (∀ t (ht : t < out.logits.size) i (hi : i < (out.logits[t]'ht).size),
            F32WholeNetSafe ((out.logits[t]'ht)[i]'hi)) ∧
          (∀ t (ht : t < out.probs.size) i (hi : i < (out.probs[t]'ht).size),
            let p := (out.probs[t]'ht)[i]'hi
            F32WholeNetSafe p ∧ (IxFP.Word.toInt64Exact32 p).2.invalid = false ∧
            i8ToInt (quantizeI8Exact p) =
              IEEEFloat.Spec.truncate .binary32
                (IxFP.Spec.decode (IxFP.Word.fromBits32 p))) ∧
          (∀ t (ht : t < out.nextTokens.size), out.nextTokens[t]'ht < w.cfg.vocabSize)) ∧
    (CommittedWeightsValid elfMiniWeights elfMiniHeaders 0x3F80_0000 ∧
     (∀ (tokens : Array Nat), tokens.size ≤ elfMiniCfg.maxSeqLen →
       let out := forwardSeq elfMiniWeights tokens
       (∀ t (ht : t < out.logits.size) i (hi : i < (out.logits[t]'ht).size),
         F32WholeNetSafe ((out.logits[t]'ht)[i]'hi)) ∧
       (∀ t (ht : t < out.nextTokens.size), out.nextTokens[t]'ht < elfMiniCfg.vocabSize))) := by
  have hspec := verifyUnifiedCertAgainstElfV1_e909_spec hok
  have hfp := ixnnElf_fpContract_01 (image.extract 0 coreSz)
  refine ⟨hspec, ?_, ⟨elfMiniWeights_committed, hfp.2.2.2.2.2.2.1⟩⟩
  intro w hw hdrs maxWBits hComm B tokens hLen
  have hW := WholeNetFiniteNoNaN w hw hdrs maxWBits hComm B tokens hLen
  exact ⟨hW.1, hW.2.2.1, hW.2.2.2.1, hW.2.2.2.2⟩

/-- **IxCC-level Bridge 3 (`verifyUnifiedCert_ixnn_machineRefinesSpec`):**
Connects `verifyUnifiedCertAgainstElfV1` directly to `IxNN.MachineRefinesSpec`
(`FpContract.ieeeRne1f80Det` = `0x01`, `92/92` blocks `MXCSR = 0x1F80`,
`ELF.checkTextNoDeniedControl_sound`, `@[ct]` `checkCtHwFpInstr_rejects_secret`,
Zen 5 Erratum 1625 `zen5Erratum1625_no_faulting_fp_load`, `Avx512.LeafKernel` FMA/crypto
isolation) and `ixnnElf_no_denied_fp_control` on the emitted `.text`. -/
theorem verifyUnifiedCert_ixnn_machineRefinesSpec
    {image : ByteArray} {coreSz : Nat} {certBytes : ByteArray}
    {arts : List CtArtifact} {expectedFunIds? : Option (List Nat)}
    {cert : UnifiedBinaryCertV1}
    (hok : verifyUnifiedCertAgainstElfV1 image coreSz certBytes arts expectedFunIds? = .ok cert) :
    UnifiedElfE909Spec image coreSz certBytes cert ∧
    (FpContract.ieeeRne1f80Det.toUInt8 = 0x01 ∧
     FpContract.ofUInt8? 0x01 = some .ieeeRne1f80Det ∧
     (∀ b : UInt8, b.toNat ≥ 2 → FpContract.ofUInt8? b = none)) ∧
    (UInt32.ofNat Exe.ThreadShell.defaultMxcsr = ByteEval.defaultMxcsr ∧
     ∀ {input : Exe.ThreadShell.ThreadInput} (tc : Exe.ThreadShell.Certified input),
       Exe.fileBase + tc.checked.bytes.size < 2 ^ 64 →
       let pl := tc.checked.plan.placement
       let spec : Exe.ThreadShell.ThreadSpec :=
         { arity := input.arity, root := input.root, reduce := input.reduce,
           reduceMode := input.reduceMode, layout := input.layout,
           data := Exe.fileBase + pl.dataOffset, sharedInputSize := input.sharedInputSize }
       ELFRead.slice tc.checked.bytes (Exe.ThreadShell.mxcsrStubOffset pl)
         Exe.ThreadShell.ldmxcsrStubBytes.size = some Exe.ThreadShell.ldmxcsrStubBytes ∧
       (∀ b : Fin 92, Exe.Thread.FpBridge.BlockFpByteEvalCovered spec b.val)) ∧
    (ELF.checkTextNoDeniedControl [] ixnnWorkerText = .ok () ∧
     (∀ off < ixnnWorkerText.size,
       Fp.isDeniedControlAt (ixnnWorkerText.toList.drop off) = none) ∧
     ELF.checkTextNoDeniedControl [] Avx2.Avx512.LeafKernel.f32_fma_tree16_zmm.emitBytes = .ok () ∧
     (∀ {off : Nat} {rip : Word} {abs : Ct.AbsState} {instr : Fp.FpInstr},
       Ct.absHasSecret abs = true →
       Ct.checkCtHwFpInstr off rip abs instr =
         .error { offset := off, rip, operation := none, kind := .secretHwFpOp }) ∧
     (∀ {st : Spec.SpecState} {addr : Word} {width : Nat},
       Spec.zen5Erratum1625Safe st addr width →
       ∃ bs, Spec.readFp? st addr width = .ok bs ∧ bs.size = width)) := by
  have hspec := verifyUnifiedCertAgainstElfV1_e909_spec hok
  have hM := MachineRefinesSpec
  have hNoDen := ixnnElf_no_denied_fp_control
  exact ⟨hspec, hM.1, hM.2.1,
    ⟨hNoDen.1, hNoDen.2.2, hM.2.2.2.2.2.1, hM.2.2.2.1, hM.2.2.2.2.1.1⟩⟩

/-! ## Strict Axiom Fences -/

/-- info: 'IxNN.Cert.verifyUnifiedCertAgainstElfV1_e909_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxNN.Cert.verifyUnifiedCertAgainstElfV1_e909_spec

/-- info: 'IxNN.Cert.verifyUnifiedCert_ixnn_batchThreadChunkInvariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxNN.Cert.verifyUnifiedCert_ixnn_batchThreadChunkInvariant

/-- info: 'IxNN.Cert.verifyUnifiedCert_ixnn_wholeNetFiniteNoNaN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxNN.Cert.verifyUnifiedCert_ixnn_wholeNetFiniteNoNaN

/-- info: 'IxNN.Cert.verifyUnifiedCert_ixnn_machineRefinesSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxNN.Cert.verifyUnifiedCert_ixnn_machineRefinesSpec

end IxNN.Cert
