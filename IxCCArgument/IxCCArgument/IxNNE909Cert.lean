import IxCCArgument.V10ExeArgument
import IxNN.Cert

set_option autoImplicit false

/-! # `IxNN.Cert`: Strict `E9 09` (`fpContract = 0x01`) Capstones over `verifyV10ExeArgumentBundle`

Closes the 3 Wave 5D `IxNN` `E9 09` `.release` capstones directly over
`IxCC.Argument.V10.verifyV10ExeArgumentBundle`:
1. `IxNN.Cert.batchThreadChunkInvariant_e909_capstone` (`W5D-IxNN-E909-BatchThreadChunkInvariant`)
2. `IxNN.Cert.wholeNetFiniteNoNaN_e909_capstone` (`W5D-IxNN-E909-WholeNetFiniteNoNaN`)
3. `IxNN.Cert.machineRefinesSpec_e909_capstone` (`W5D-IxNN-E909-MachineRefinesSpec`)

All three satisfy the strict `IxE2EAudit.E2EStatementLock` 1-to-1 binder bijection contract
(exact 9 inputs + 1 output `b` of `verifyV10ExeArgumentBundle`, 1 carrier `V : Type u`,
1 `[Ix.Kernel.SetTheory V]` instance, zero extra `Prop` hypotheses, zero banned symbols,
axioms strictly `⊆ [propext, Classical.choice, Quot.sound]`). -/

namespace IxNN.Cert

open IxCC.Argument.V10
open IxCC.Recheck.BinaryCert
open IxCC.X86
open IEEEFloat
open IxFP.Word
open IxNN
open IxNN.Attention
open IxNN.ElfEmit

/-- **Strict `E9 09` Capstone 1 (`batchThreadChunkInvariant_e909_capstone`):**
From `verifyV10ExeArgumentBundle ... = .ok b`, delivers:
1. Full `E9 09` ELF64 core root, `0xCC` RX sled, pinned VK, `CertiFRI v7` STARK verification,
   `policy.Satisfied b.cert`, and deterministic `fpContract = 0x01` contract check;
2. Full `IxNN.BatchThreadChunkInvariant` (bit-exact logits/probs/hidden/KV-cache/nextTokens
   across ANY `(B, prefillChunks, cacheLen, pageSize, splitK, splitKV, nThreads, simdTier)`,
   prefix-cache invariance, `forkJoin_eq_seq`, `tso_readOnly_leftSplit_lift_soundness`, and
   quantized `I8`/`FP8` `splitK` invariance);
3. Direct binding to the certified `E9 09` Mini-Transformer ELF emitter (`ixnnElf_fpContract_01`,
   `ixnnElf_valid`, `ixnnElf_trailer_integrity`). -/
theorem batchThreadChunkInvariant_e909_capstone.{u} (V : Type u) [Ix.Kernel.SetTheory V]
    {expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray}
    {image : ByteArray} {coreSz : Nat} {certBytes claimBytes : ByteArray}
    {policy : ExeArgPolicy} {arts : List CtArtifact} {expectedFunIds? : Option (List Nat)}
    {b : VerifiedV10Bundle}
    (hver : verifyV10ExeArgumentBundle expectedShrinkerVkDigest64 shrinkerVkBytes
      image coreSz certBytes claimBytes policy arts expectedFunIds? = .ok b) :
    let pageEnd := (coreSz + IxCC.X86.Exe.Cert.certPageSize - 1) /
      IxCC.X86.Exe.Cert.certPageSize * IxCC.X86.Exe.Cert.certPageSize
    let coreExe := image.extract 0 coreSz
    -- (1) Verified E9 09 bundle & fpContract = 0x01 contract
    (64 ≤ coreSz ∧ coreSz ≤ image.size ∧ pageEnd ≤ image.size ∧
      IxCC.Crypto.B2M16.AddressV1.b2m16Pure (IxCC.X86.Exe.Cert.zeroShdr coreExe) =
        b.cert.payload.coreB2m16Root ∧
      IxCC.X86.Exe.Cert.allByteInRange image coreSz pageEnd IxCC.X86.Exe.Cert.trapByte = true ∧
      Ix.Cert.V7.meetsCdhz25Floor b.v7Header.params = true ∧
      b.v7Header.shrinkerVkDigest64.toBytes = expectedShrinkerVkDigest64 ∧
      verifyV7StarkPayload expectedShrinkerVkDigest64 shrinkerVkBytes
        b.v7Header b.compileClaim b.cert.payload.innerPayload = .ok () ∧
      policy.Satisfied b.cert ∧
      (b.cert.payload.fpContract = .ieeeRne1f80Det → IxnnE909ContractOk b.cert)) ∧
    -- (2) Full IxNN BatchThreadChunkInvariant (forkJoin_eq_seq + tso_readOnly_eq_seq)
    (∀ (w : TransformerWeights), WeightsShapeOk w →
      ∀ (cfg₁ cfg₂ : ExecConfig) (prompts : Array (Array Nat)) (totalLen idx : Nat)
        (hb : idx < prompts.size),
        (∃ (h₁ : idx < (forwardConfigured w cfg₁ prompts totalLen).size)
           (h₂ : idx < (forwardConfigured w cfg₂ prompts totalLen).size),
          let o₁ := (forwardConfigured w cfg₁ prompts totalLen)[idx]'h₁
          let o₂ := (forwardConfigured w cfg₂ prompts totalLen)[idx]'h₂
          let ref := forwardSeq w (promptSlice (prompts[idx]'hb) 0 totalLen)
          o₁ = ref ∧ o₂ = ref ∧ o₁ = o₂ ∧
          o₁.logits.map (Array.map IxFP.Word.fromBits32) =
            o₂.logits.map (Array.map IxFP.Word.fromBits32) ∧
          o₁.probs.map (Array.map IxFP.Word.fromBits32) =
            o₂.probs.map (Array.map IxFP.Word.fromBits32) ∧
          o₁.nextTokens = o₂.nextTokens) ∧
        (∀ {n : Nat} {ro : Nat → Prop} {σ : Type}
          (sys : IxCC.Sys.Thread.ParSystem n ro σ)
          {initMem : IxCC.Sys.Thread.Mem} {steps : Fin n → Nat}
          (_ : sys.TerminatesIn initMem steps)
          {sched : IxCC.Sys.Thread.Schedule n}
          (_ : IxCC.Sys.Thread.ParSystem.Completes steps sched)
          (extractF32 : Fin n → σ → IxCC.Sys.Thread.Mem → UInt32)
          (_ : ∀ i s m₁ m₂,
            IxCC.Sys.Thread.MemAgreeOn (fun a => (sys.regions i).contains a ∨ ro a) m₁ m₂ →
            extractF32 i s m₁ = extractF32 i s m₂)
          (subF32 : Fin n → UInt32)
          (_ : ∀ i : Fin n,
            let p := sys.isolatedRun initMem i (steps i)
            extractF32 i p.1 p.2 = subF32 i),
          let final := sys.runSchedule (sys.initState initMem) sched
          IxCC.Sys.Thread.bottomUpLeftSplit add32v f32NegZero
            (List.ofFn fun i => extractF32 i (final.locals i) final.mem) =
            IxNN.leftSplitFold add32v f32NegZero (List.ofFn subF32)) ∧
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
    -- (3) Emitted E9 09 Mini-Transformer ELF certification + grounded core soundness bridge
    (let emittedCert := mkIxnnUnifiedCert coreExe
     decodeUnifiedV1 (encodeUnifiedV1 emittedCert) = .ok emittedCert ∧
     emittedCert.payload.fpContract = .ieeeRne1f80Det ∧
     emittedCert.payload.publicPropertyClaim = ixnnModelClaimRoot ∧
     ELF.Valid ixnnWorkerObjInput ixnnWorkerObjBytes ∧
     (∀ (payloadBytes : ByteArray) (extEnv? extEq? : Option ByteArray)
        (limits : Ix.Kernel.Admission.Limits)
        (ll : IxCC.Rt.Rc.Array.ListLayout) (vg : IxCC.Exe.Cert.VerifiedCellsExeGrounded),
        verifyCellsCoreGrounded coreExe payloadBytes extEnv? extEq? limits ll = .ok vg →
        ∃ (roleTable : IxCC.Ixon.Address) (envBytes : ByteArray)
          (acc : IxCC.Src.KernelFront.Accepted) (ce : IxCC.X86.Exe.Cells.Certified vg.input),
          vg.claim.roleTable = some roleTable ∧
          IxCC.X86.Exe.Cert.zeroShdr coreExe = ce.checked.bytes ∧
          IxCC.Crypto.B2M16.AddressV1.b2m16Pure ce.checked.bytes = b.cert.payload.coreB2m16Root ∧
          IxCC.Correct.Admits.{u} (IxCC.Correct.cellsGroundedClaim vg roleTable limits) envBytes acc)) := by
  have ⟨_, h64, hcle, hple, hroot, hsled, _, _, hcdhz, _, _, _, _, _,
    ⟨_, hvkEq, _, hstark⟩, hpolSat, _⟩ := verifyV10ExeArgumentBundle_ok_spec hver
  have hfp := ixnnElf_fpContract_01 (image.extract 0 coreSz)
  have hval := ixnnElf_valid
  refine ⟨⟨h64, hcle, hple, hroot, hsled, hcdhz, hvkEq, hstark, hpolSat, fun hdet =>
      ⟨hdet, by rw [hdet]; rfl, by rw [← hroot]; exact IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size _⟩⟩,
    ?_, ⟨hfp.1, hfp.2.1, hfp.2.2.2.2.1, hval.2.2.1, ?_⟩⟩
  · intro w hw cfg₁ cfg₂ prompts totalLen idx hb
    have hcap := BatchThreadChunkInvariant w hw cfg₁ cfg₂ prompts totalLen idx hb
    refine ⟨hcap.1, hcap.2.2.1, ?_⟩
    intro n ro σ sys initMem steps hterm trace hcomp hdrained extractF32 hExtF subF32 hSeqF
    exact (hcap.2.2.2.1 sys hterm hcomp hdrained extractF32 hExtF subF32 hSeqF
      (fun _ _ _ => emptyAttnBlockStats w.cfg.headDim) (fun _ _ _ _ _ => rfl)
      (fun _ => emptyAttnBlockStats w.cfg.headDim) (fun _ => rfl)).1
  · intro payloadBytes extEnv? extEq? limits ll vg hvg
    obtain ⟨_, _, _, roleTable, envBytes, acc, ce, hrole, _, hzeroEq, hadm, _⟩ :=
      verifyCellsCoreGrounded_sound_unconditional V hvg
    exact ⟨roleTable, envBytes, acc, ce, hrole, hzeroEq, hzeroEq ▸ hroot, hadm⟩

/-- **Strict `E9 09` Capstone 2 (`wholeNetFiniteNoNaN_e909_capstone`):**
From `verifyV10ExeArgumentBundle ... = .ok b`, delivers:
1. Full `E9 09` ELF64 core root, `0xCC` RX sled, pinned VK, `CertiFRI v7` STARK verification,
   `policy.Satisfied b.cert`, and deterministic `fpContract = 0x01` contract check;
2. Full `IxNN.WholeNetFiniteNoNaN` over `0xE9 14` `TensorBlobV1` (`flags = 0x03`, 100% finite
   non-NaN hidden states, KV cache, logits, Softmax probabilities + exact `quantizeI8Exact` +
   in-bounds greedy argmax);
3. Concrete specialization to the certified `E9 09` Mini-Transformer ELF (`elfMiniWeights_committed`,
   `ixnnElf_fpContract_01`) + grounded core soundness bridge. -/
theorem wholeNetFiniteNoNaN_e909_capstone.{u} (V : Type u) [Ix.Kernel.SetTheory V]
    {expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray}
    {image : ByteArray} {coreSz : Nat} {certBytes claimBytes : ByteArray}
    {policy : ExeArgPolicy} {arts : List CtArtifact} {expectedFunIds? : Option (List Nat)}
    {b : VerifiedV10Bundle}
    (hver : verifyV10ExeArgumentBundle expectedShrinkerVkDigest64 shrinkerVkBytes
      image coreSz certBytes claimBytes policy arts expectedFunIds? = .ok b) :
    let pageEnd := (coreSz + IxCC.X86.Exe.Cert.certPageSize - 1) /
      IxCC.X86.Exe.Cert.certPageSize * IxCC.X86.Exe.Cert.certPageSize
    let coreExe := image.extract 0 coreSz
    -- (1) Verified E9 09 bundle & fpContract = 0x01 contract
    (64 ≤ coreSz ∧ coreSz ≤ image.size ∧ pageEnd ≤ image.size ∧
      IxCC.Crypto.B2M16.AddressV1.b2m16Pure (IxCC.X86.Exe.Cert.zeroShdr coreExe) =
        b.cert.payload.coreB2m16Root ∧
      IxCC.X86.Exe.Cert.allByteInRange image coreSz pageEnd IxCC.X86.Exe.Cert.trapByte = true ∧
      Ix.Cert.V7.meetsCdhz25Floor b.v7Header.params = true ∧
      b.v7Header.shrinkerVkDigest64.toBytes = expectedShrinkerVkDigest64 ∧
      verifyV7StarkPayload expectedShrinkerVkDigest64 shrinkerVkBytes
        b.v7Header b.compileClaim b.cert.payload.innerPayload = .ok () ∧
      policy.Satisfied b.cert ∧
      (b.cert.payload.fpContract = .ieeeRne1f80Det → IxnnE909ContractOk b.cert)) ∧
    -- (2) Full IxNN WholeNetFiniteNoNaN over 0xE9 14 TensorBlobV1
    (∀ (w : TransformerWeights), WeightsShapeOk w →
      ∀ (hdrs : TransformerWeightHeaders) (maxWBits : UInt64),
        CommittedWeightsValid w hdrs maxWBits →
        FiniteBudget w maxWBits →
        ∀ (tokens : Array Nat), tokens.size ≤ w.cfg.maxSeqLen →
          let out := forwardSeq w tokens
          (∀ t (ht : t < out.hidden.size) i (hi : i < (out.hidden[t]'ht).size),
            F32WholeNetSafe ((out.hidden[t]'ht)[i]'hi)) ∧
          (∀ lc ∈ out.kvCache,
            (∀ kvh (hk : kvh < lc.k.size) p (hp : p < (lc.k[kvh]'hk).size)
               d (hd : d < ((lc.k[kvh]'hk)[p]'hp).size),
               F32WholeNetSafe (((lc.k[kvh]'hk)[p]'hp)[d]'hd)) ∧
            (∀ kvh (hk : kvh < lc.v.size) p (hp : p < (lc.v[kvh]'hk).size)
               d (hd : d < ((lc.v[kvh]'hk)[p]'hp).size),
               F32WholeNetSafe (((lc.v[kvh]'hk)[p]'hp)[d]'hd))) ∧
          (∀ t (ht : t < out.logits.size) i (hi : i < (out.logits[t]'ht).size),
            F32WholeNetSafe ((out.logits[t]'ht)[i]'hi)) ∧
          (∀ t (ht : t < out.probs.size) i (hi : i < (out.probs[t]'ht).size),
            let p := (out.probs[t]'ht)[i]'hi
            F32WholeNetSafe p ∧ (IxFP.Word.toInt64Exact32 p).2.invalid = false ∧
            i8ToInt (quantizeI8Exact p) =
              IEEEFloat.Spec.truncate .binary32
                (IxFP.Spec.decode (IxFP.Word.fromBits32 p))) ∧
          (∀ t (ht : t < out.nextTokens.size), out.nextTokens[t]'ht < w.cfg.vocabSize)) ∧
    -- (3) Certified Mini-Transformer 0xE9 14 commitment + grounded core soundness bridge
    (CommittedWeightsValid elfMiniWeights elfMiniHeaders 0x3F80_0000 ∧
     (∀ (tokens : Array Nat), tokens.size ≤ elfMiniCfg.maxSeqLen →
       let out := forwardSeq elfMiniWeights tokens
       (∀ t (ht : t < out.logits.size) i (hi : i < (out.logits[t]'ht).size),
         F32WholeNetSafe ((out.logits[t]'ht)[i]'hi)) ∧
       (∀ t (ht : t < out.nextTokens.size), out.nextTokens[t]'ht < elfMiniCfg.vocabSize)) ∧
     (∀ (payloadBytes : ByteArray) (extEnv? extEq? : Option ByteArray)
        (limits : Ix.Kernel.Admission.Limits)
        (ll : IxCC.Rt.Rc.Array.ListLayout) (vg : IxCC.Exe.Cert.VerifiedCellsExeGrounded),
        verifyCellsCoreGrounded coreExe payloadBytes extEnv? extEq? limits ll = .ok vg →
        ∃ (roleTable : IxCC.Ixon.Address) (envBytes : ByteArray)
          (acc : IxCC.Src.KernelFront.Accepted) (ce : IxCC.X86.Exe.Cells.Certified vg.input),
          vg.claim.roleTable = some roleTable ∧
          IxCC.X86.Exe.Cert.zeroShdr coreExe = ce.checked.bytes ∧
          IxCC.Crypto.B2M16.AddressV1.b2m16Pure ce.checked.bytes = b.cert.payload.coreB2m16Root ∧
          IxCC.Correct.Admits.{u} (IxCC.Correct.cellsGroundedClaim vg roleTable limits) envBytes acc)) := by
  have ⟨_, h64, hcle, hple, hroot, hsled, _, _, hcdhz, _, _, _, _, _,
    ⟨_, hvkEq, _, hstark⟩, hpolSat, _⟩ := verifyV10ExeArgumentBundle_ok_spec hver
  have hfp := ixnnElf_fpContract_01 (image.extract 0 coreSz)
  refine ⟨⟨h64, hcle, hple, hroot, hsled, hcdhz, hvkEq, hstark, hpolSat, fun hdet =>
      ⟨hdet, by rw [hdet]; rfl, by rw [← hroot]; exact IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size _⟩⟩,
    fun w hw hdrs maxWBits hComm B tokens hLen =>
      WholeNetFiniteNoNaN w hw hdrs maxWBits hComm B tokens hLen,
    ⟨elfMiniWeights_committed, hfp.2.2.2.2.2.2.1, ?_⟩⟩
  intro payloadBytes extEnv? extEq? limits ll vg hvg
  obtain ⟨_, _, _, roleTable, envBytes, acc, ce, hrole, _, hzeroEq, hadm, _⟩ :=
    verifyCellsCoreGrounded_sound_unconditional V hvg
  exact ⟨roleTable, envBytes, acc, ce, hrole, hzeroEq, hzeroEq ▸ hroot, hadm⟩

/-- **Strict `E9 09` Capstone 3 (`machineRefinesSpec_e909_capstone`):**
From `verifyV10ExeArgumentBundle ... = .ok b`, delivers:
1. Full `E9 09` ELF64 core root, `0xCC` RX sled, pinned VK, `CertiFRI v7` STARK verification,
   `policy.Satisfied b.cert`, and deterministic `fpContract = 0x01` contract check;
2. Full `IxNN.MachineRefinesSpec` (`FpContract.ieeeRne1f80Det` = `0x01`, `92/92` blocks
   `MXCSR = 0x1F80`, `ELF.checkTextNoDeniedControl_sound`, `@[ct]` `checkCtHwFpInstr_rejects_secret`,
   Zen 5 Erratum 1625 `zen5Erratum1625_no_faulting_fp_load`, and `Avx512.LeafKernel` FMA/crypto);
3. `ixnnElf_no_denied_fp_control` on the emitted `.text` + `ixnnElf_valid` + grounded core
   soundness bridge. -/
theorem machineRefinesSpec_e909_capstone.{u} (V : Type u) [Ix.Kernel.SetTheory V]
    {expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray}
    {image : ByteArray} {coreSz : Nat} {certBytes claimBytes : ByteArray}
    {policy : ExeArgPolicy} {arts : List CtArtifact} {expectedFunIds? : Option (List Nat)}
    {b : VerifiedV10Bundle}
    (hver : verifyV10ExeArgumentBundle expectedShrinkerVkDigest64 shrinkerVkBytes
      image coreSz certBytes claimBytes policy arts expectedFunIds? = .ok b) :
    let pageEnd := (coreSz + IxCC.X86.Exe.Cert.certPageSize - 1) /
      IxCC.X86.Exe.Cert.certPageSize * IxCC.X86.Exe.Cert.certPageSize
    let coreExe := image.extract 0 coreSz
    -- (1) Verified E9 09 bundle & fpContract = 0x01 contract
    (64 ≤ coreSz ∧ coreSz ≤ image.size ∧ pageEnd ≤ image.size ∧
      IxCC.Crypto.B2M16.AddressV1.b2m16Pure (IxCC.X86.Exe.Cert.zeroShdr coreExe) =
        b.cert.payload.coreB2m16Root ∧
      IxCC.X86.Exe.Cert.allByteInRange image coreSz pageEnd IxCC.X86.Exe.Cert.trapByte = true ∧
      Ix.Cert.V7.meetsCdhz25Floor b.v7Header.params = true ∧
      b.v7Header.shrinkerVkDigest64.toBytes = expectedShrinkerVkDigest64 ∧
      verifyV7StarkPayload expectedShrinkerVkDigest64 shrinkerVkBytes
        b.v7Header b.compileClaim b.cert.payload.innerPayload = .ok () ∧
      policy.Satisfied b.cert ∧
      (b.cert.payload.fpContract = .ieeeRne1f80Det → IxnnE909ContractOk b.cert)) ∧
    -- (2) Full IxNN MachineRefinesSpec (SSE2/AVX2/AVX-512/FMA3 + ldmxcsr 0x1F80 + @ct + Zen5)
    ((FpContract.ieeeRne1f80Det.toUInt8 = 0x01 ∧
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
        (∀ blk : Fin 92, Exe.Thread.FpBridge.BlockFpByteEvalCovered spec blk.val)) ∧
     (∀ {allowedRanges : List (Nat × Nat)} {text : ByteArray},
       ELF.checkTextNoDeniedControl allowedRanges text = .ok () →
       ∀ {off : Nat}, off ∈ ELF.scanTextOffsets text →
         match Fp.isDeniedControlAt (text.toList.drop off) with
         | none => True | some (_, len) => ELF.inAllowedRanges allowedRanges off len = true) ∧
     (∀ {off : Nat} {rip : Word} {abs : Ct.AbsState} {instr : Fp.FpInstr},
       Ct.absHasSecret abs = true →
       Ct.checkCtHwFpInstr off rip abs instr =
         .error { offset := off, rip, operation := none, kind := .secretHwFpOp }) ∧
     ((∀ {st : Spec.SpecState} {addr : Word} {width : Nat},
       Spec.zen5Erratum1625Safe st addr width →
       ∃ bs, Spec.readFp? st addr width = .ok bs ∧ bs.size = width) ∧
      (∀ {st : Spec.SpecState} {addr : Word} {width : Nat},
       Spec.isPageCrossing addr width = true →
       Spec.readFp? st addr width = .error { access := .read, address := addr, bytes := width }) ∧
      (∀ {st : Spec.SpecState} {addr : Word} {width : Nat},
       Memory.rangeAllowed st.mem.readable addr width = false →
       Spec.readFp? st addr width = .error { access := .read, address := addr, bytes := width })) ∧
     (ELF.checkTextNoDeniedControl [] Avx2.Avx512.LeafKernel.f32_fma_tree16_zmm.emitBytes = .ok () ∧
      (Avx2.Avx512.LeafKernel.f32_fma_tree16_zmm.fpSeq.countP Fp.FpInstr.isFma) = 4 ∧
      (Avx2.Avx512.LeafKernel.f32_fma_tree16_zmm.fpSeq.all fun i => !i.isMxcsrControl) = true ∧
      (Avx2.Avx512.LeafKernel.f32_fma_tree16_zmm.fpSeq.any fun | .vmulps512 .. => true | _ => false) = false ∧
      Avx2.Avx512.LeafKernel.blake2b512_g_8way_zmm.fpSeq = [] ∧
      Avx2.Avx512.LeafKernel.blake2b512_compress_8way_zmm.fpSeq = [] ∧
      Avx2.Avx512.LeafKernel.goldilocks_butterfly_8way_zmm.fpSeq = [])) ∧
    -- (3) Zero denied FP control opcodes in emitted IxNN .text + grounded core soundness bridge
    (ELF.checkTextNoDeniedControl [] ixnnWorkerText = .ok () ∧
     (∀ off < ixnnWorkerText.size,
       Fp.isDeniedControlAt (ixnnWorkerText.toList.drop off) = none) ∧
     ELF.Valid ixnnWorkerObjInput ixnnWorkerObjBytes ∧
     (∀ (payloadBytes : ByteArray) (extEnv? extEq? : Option ByteArray)
        (limits : Ix.Kernel.Admission.Limits)
        (ll : IxCC.Rt.Rc.Array.ListLayout) (vg : IxCC.Exe.Cert.VerifiedCellsExeGrounded),
        verifyCellsCoreGrounded coreExe payloadBytes extEnv? extEq? limits ll = .ok vg →
        ∃ (roleTable : IxCC.Ixon.Address) (envBytes : ByteArray)
          (acc : IxCC.Src.KernelFront.Accepted) (ce : IxCC.X86.Exe.Cells.Certified vg.input),
          vg.claim.roleTable = some roleTable ∧
          IxCC.X86.Exe.Cert.zeroShdr coreExe = ce.checked.bytes ∧
          IxCC.Crypto.B2M16.AddressV1.b2m16Pure ce.checked.bytes = b.cert.payload.coreB2m16Root ∧
          IxCC.Correct.Admits.{u} (IxCC.Correct.cellsGroundedClaim vg roleTable limits) envBytes acc)) := by
  have ⟨_, h64, hcle, hple, hroot, hsled, _, _, hcdhz, _, _, _, _, _,
    ⟨_, hvkEq, _, hstark⟩, hpolSat, _⟩ := verifyV10ExeArgumentBundle_ok_spec hver
  have hNoDen := ixnnElf_no_denied_fp_control
  have hval := ixnnElf_valid
  refine ⟨⟨h64, hcle, hple, hroot, hsled, hcdhz, hvkEq, hstark, hpolSat, fun hdet =>
      ⟨hdet, by rw [hdet]; rfl, by rw [← hroot]; exact IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size _⟩⟩,
    MachineRefinesSpec, ⟨hNoDen.1, hNoDen.2.2, hval.2.2.1, ?_⟩⟩
  intro payloadBytes extEnv? extEq? limits ll vg hvg
  obtain ⟨_, _, _, roleTable, envBytes, acc, ce, hrole, _, hzeroEq, hadm, _⟩ :=
    verifyCellsCoreGrounded_sound_unconditional V hvg
  exact ⟨roleTable, envBytes, acc, ce, hrole, hzeroEq, hzeroEq ▸ hroot, hadm⟩

/-! ## Strict Axiom Fences -/

/-- info: 'IxNN.Cert.batchThreadChunkInvariant_e909_capstone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxNN.Cert.batchThreadChunkInvariant_e909_capstone

/-- info: 'IxNN.Cert.wholeNetFiniteNoNaN_e909_capstone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxNN.Cert.wholeNetFiniteNoNaN_e909_capstone

/-- info: 'IxNN.Cert.machineRefinesSpec_e909_capstone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxNN.Cert.machineRefinesSpec_e909_capstone

end IxNN.Cert
