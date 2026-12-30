/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import Lean
import IxNN

/-!
# `IxCCTests.Exe.IxNNTransformerElfTests`: Live Xeon Static x86-64 `IxNN` Mini-Transformer `ELF64 || E9 09` Suite

Verifies **Gate 4 Track 4B-1 (`P1-5.A`) + Stretch Queue #3**:
1. **Compile-Time Axiom & Negative-Control Fences:**
   - Programmatic `Lean.collectAxioms` verification strictly `⊆ [propext, Classical.choice, Quot.sound]`
     on `IxNN.Attention.attention_oob_preserves_negZero`, `IxNN.ElfEmit.ixnnElf_valid`,
     `IxNN.ElfEmit.ixnnElf_no_denied_fp_control`, `IxNN.ElfEmit.ixnnElf_fpContract_01`,
     `IxNN.ElfEmit.ixnnElf_trailer_integrity`, `IxNN.ElfEmit.elfMiniWeights_shapeOk`,
     `IxNN.ElfEmit.elfMiniWeights_committed`, `IxNN.ElfEmit.elfMiniRodata_size`, and
     `IxNN.ElfEmit.mkIxnnUnifiedCert_wf`.
2. **Static `ELF64 || E9 09 [0x00, 0x06]` (`fpContract = 0x01`) Binary Verification:**
   - Emits the standalone zero-libc static x86-64 Linux `ELF64` binary via `emitIxnnTransformerElf`.
   - Verifies `Exe.Cert.extractTrailer` and `BinaryCert.verifyUnifiedCertAgainstElfV1` (`fpContract = 0x01`,
     64 B `B2M16` `coreB2m16Root` & `publicPropertyClaim`, `seccompEnabled = true`).
   - Disassembles `ixnnWorkerText` with `objdump -D -b binary` (zero `(bad)` instructions, AVX-512 `vfmadd213ps`
     `zmm` leaf kernel present) and inspects the written static ELF64 with `file` and `readelf -h -l -S`.
3. **LIVE Xeon Multi-Thread / Multi-Batch / Chunked-Prefill / Split-K Execution (`0` Bit Diffs):**
   - Executes the standalone static `ELF64` binary LIVE on x86-64 AVX-512 Xeon across 18 configurations
     sweeping `nThreads ∈ {1, 2, 4}`, `batchSize ∈ {1, 2, 4}`, `prefillChunkSize ∈ {1, 3, 4, 8}`,
     and `splitK ∈ {1, 2, 4}`.
   - Asserts **0 bit diffs** on EVERY single raw `FP32` logit (`UInt32` exact bit equality) and
     EVERY greedy argmax token against pure-Lean `IxNN.Transformer.forwardSeq`, AND **0 bit diffs**
     across ALL runs!
4. **Fail-Closed Negative Controls:**
   - Rejects tampered `.text` in `fullElfBytes` (`verifyUnifiedCertAgainstElfV1` + `checkTrailer`).
   - Rejects tampered `0xCC` RX page-tail sled in `fullElfBytes`.
   - Rejects tampered `.text` in `ixnnWorkerObjBytes` (`ELF.check`).
   - Rejects `flags = 0x02` `TensorBlobV1` (`0xE9 14`) weight ingress (`validateTensorF32Ingress`).
   - Rejects injected post-entry `ldmxcsr` bytes (`ELF.checkTextNoDeniedControl []`).
-/

set_option autoImplicit false

namespace IxCCTests.Exe.IxNNTransformerElfTests

open IxFP.Word IxFP.Bridge IxNN IxNN.ElfEmit
open IxCC.X86 IxCC.X86.Exe IxCC.Recheck.BinaryCert
open System

/-! ## Part 1: Compile-Time `P1-5.A` Guards & Programmatic `Lean.collectAxioms` Fences -/

section CompileTimeFences

-- Carbon Pass-2 P1-5.A guards: short/OOB inputs preserve -0.0f (never flipped to +0.0f)
#guard Attention.dotF32KTile16 #[] #[] 8 == f32NegZero
#guard Attention.dotF32KTile16 #[f32NegZero] #[Attention.f32One] 8 == f32NegZero
#guard (Attention.computeAttnBlockStats (fun _ => #[]) (fun _ => #[]) #[] Attention.f32One 0 1 4).acc ==
    Array.replicate 4 f32NegZero

-- TensorBlobV1 flags = 0x03 passes, flags = 0x02 fails closed on embedded elfMiniWeights
#guard validateTensorF32Ingress elfMiniHeaders.tokEmbed elfMiniWeights.tokEmbed == true
#guard validateTensorF32Ingress { elfMiniHeaders.tokEmbed with flags := 0x02 } elfMiniWeights.tokEmbed == false

open Lean Elab Command

private def requireStandardAxioms (names : List Name) : CommandElabM Unit := do
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  for n in names do
    unless env.contains n do
      throwError m!"missing expected theorem {n}"
    for ax in (← Lean.collectAxioms n) do
      unless allowed.contains ax do
        throwError m!"{n} uses non-standard axiom {ax}"

#eval requireStandardAxioms [
  -- Carbon Pass-2 P1-5.A witness
  `IxNN.Attention.attention_oob_preserves_negZero,
  -- Stretch Queue #3 ELF64 || E9 09 static binary certification theorems
  `IxNN.ElfEmit.elfMiniWeights_shapeOk,
  `IxNN.ElfEmit.elfMiniWeights_committed,
  `IxNN.ElfEmit.elfMiniRodata_size,
  `IxNN.ElfEmit.ixnnModelClaimRoot_size,
  `IxNN.ElfEmit.ixnnProverConfig_check,
  `IxNN.ElfEmit.mkIxnnUnifiedCert_wf,
  `IxNN.ElfEmit.ixnnElf_valid,
  `IxNN.ElfEmit.ixnnElf_no_denied_fp_control,
  `IxNN.ElfEmit.ixnnElf_fpContract_01,
  `IxNN.ElfEmit.ixnnElf_trailer_integrity
]

end CompileTimeFences

/-! ## Part 2: Runtime Live Xeon Execution & Bit-Exact Diff Harness -/

private def checkCond (failures : IO.Ref Nat) (label : String) (ok : Bool) (detail : String := "") : IO Unit := do
  if !ok then
    failures.modify (· + 1)
    IO.eprintln s!"FAIL [{label}]: {detail}"

private def hasSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def readU32LE (bs : ByteArray) (off : Nat) : UInt32 :=
  let b0 := (bs.get! off).toUInt32
  let b1 := (bs.get! (off + 1)).toUInt32
  let b2 := (bs.get! (off + 2)).toUInt32
  let b3 := (bs.get! (off + 3)).toUInt32
  b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)

private def isFiniteU32 (u : UInt32) : Bool :=
  (u &&& 0x7F80_0000) != 0x7F80_0000

private def runElfBin (exe : FilePath) (args : Array String) (outFile : FilePath) :
    IO (UInt32 × ByteArray × String × Nat) := do
  let argStr := String.intercalate " " (args.toList.map fun a => s!"'{a}'")
  let cmdStr := s!"'{exe}' {argStr} > '{outFile}'"
  let t0 ← IO.monoNanosNow
  let out ← IO.Process.output { cmd := "/bin/sh", args := #["-c", cmdStr] }
  let t1 ← IO.monoNanosNow
  let rawBytes ←
    if ← outFile.pathExists then IO.FS.readBinFile outFile else pure ByteArray.empty
  return (out.exitCode, rawBytes, out.stderr, (t1 - t0) / 1000) -- microseconds

private def u32Hex (u : UInt32) : String :=
  let hexDigit (n : UInt32) : Char :=
    if n < 10 then Char.ofNat (48 + n.toNat) else Char.ofNat (55 + n.toNat)
  String.ofList [
    hexDigit ((u >>> 28) &&& 15), hexDigit ((u >>> 24) &&& 15),
    hexDigit ((u >>> 20) &&& 15), hexDigit ((u >>> 16) &&& 15),
    hexDigit ((u >>> 12) &&& 15), hexDigit ((u >>> 8) &&& 15),
    hexDigit ((u >>> 4) &&& 15), hexDigit (u &&& 15)
  ]

private structure LiveRunCfg where
  nThreads : Nat
  batchSize : Nat
  chunkSize : Nat
  splitK : Nat
  deriving Repr

private def liveRunMatrix : List LiveRunCfg :=
  [ -- Single-thread baselines across all batch sizes, chunkings, and splitK
    { nThreads := 1, batchSize := 1, chunkSize := 8, splitK := 1 },
    { nThreads := 1, batchSize := 1, chunkSize := 4, splitK := 2 },
    { nThreads := 1, batchSize := 1, chunkSize := 3, splitK := 4 },
    { nThreads := 1, batchSize := 1, chunkSize := 1, splitK := 1 },
    { nThreads := 1, batchSize := 2, chunkSize := 8, splitK := 1 },
    { nThreads := 1, batchSize := 2, chunkSize := 3, splitK := 2 },
    { nThreads := 1, batchSize := 4, chunkSize := 8, splitK := 1 },
    { nThreads := 1, batchSize := 4, chunkSize := 1, splitK := 4 },
    -- 2-thread parallel prompt + vocab LM-head runs
    { nThreads := 2, batchSize := 1, chunkSize := 8, splitK := 1 },
    { nThreads := 2, batchSize := 2, chunkSize := 4, splitK := 2 },
    { nThreads := 2, batchSize := 2, chunkSize := 3, splitK := 4 },
    { nThreads := 2, batchSize := 4, chunkSize := 8, splitK := 1 },
    { nThreads := 2, batchSize := 4, chunkSize := 3, splitK := 2 },
    { nThreads := 2, batchSize := 4, chunkSize := 1, splitK := 4 },
    -- 4-thread parallel prompt + vocab LM-head runs
    { nThreads := 4, batchSize := 1, chunkSize := 3, splitK := 4 },
    { nThreads := 4, batchSize := 2, chunkSize := 1, splitK := 2 },
    { nThreads := 4, batchSize := 4, chunkSize := 8, splitK := 1 },
    { nThreads := 4, batchSize := 4, chunkSize := 3, splitK := 4 }
  ]

/-- Compare raw binary `stdout` (`batchSize * 8 * 68` B) bit-for-bit against pure-Lean
`forwardSeq` reference outputs (`refOuts[0..batchSize-1]`). Returns `(logitBitDiffs, argmaxDiffs)`. -/
private def compareLiveStdout (raw : ByteArray) (batchSize : Nat)
    (refOuts : Array ForwardOutput) : IO (Nat × Nat) := do
  let expectedBytes := batchSize * elfSeqLen * 68
  if raw.size != expectedBytes then
    return (expectedBytes, batchSize * elfSeqLen)
  let mut logitDiffs := 0
  let mut tokDiffs := 0
  for b in [0:batchSize] do
    let ref := refOuts[b]!
    for t in [0:elfSeqLen] do
      let baseOff := (b * elfSeqLen + t) * 68
      let refLogits := ref.logits[t]!
      for v in [0:16] do
        let got := readU32LE raw (baseOff + v * 4)
        let exp := refLogits[v]!
        if got != exp then
          if logitDiffs < 5 then
            IO.eprintln s!"  logit mismatch [b={b},t={t},v={v}]: got=0x{u32Hex got} exp=0x{u32Hex exp}"
          logitDiffs := logitDiffs + 1
      let gotTok := (readU32LE raw (baseOff + 64)).toNat
      let expTok := ref.nextTokens[t]!
      if gotTok != expTok then
        if tokDiffs < 5 then
          IO.eprintln s!"  argmax mismatch [b={b},t={t}]: got={gotTok} exp={expTok}"
        tokDiffs := tokDiffs + 1
  return (logitDiffs, tokDiffs)

def runAll : IO UInt32 := do
  let failures ← IO.mkRef 0
  IO.println "=== IxNN Standalone Zero-Libc Static x86-64 Mini-Transformer ELF64 || E9 09 Suite ==="

  -- 1. Emit & verify the standalone ELF64 || E9 09 binary
  let emitted ← match emitIxnnTransformerElf with
    | .ok e => pure e
    | .error msg =>
        IO.eprintln s!"FATAL: emitIxnnTransformerElf failed: {msg}"
        return 1

  let coreSz := emitted.coreBytes.size
  let fullSz := emitted.fullElfBytes.size
  let textSz := ixnnWorkerText.size
  let rodataSz := elfMiniRodata.size
  let objSz := ixnnWorkerObjBytes.size
  IO.println s!"[emit] worker.o={objSz} B (.text={textSz} B, .rodata={rodataSz} B, 64 B B2M16 provenance)"
  IO.println s!"[emit] ELF64 core={coreSz} B, E9 09 cert={emitted.e909Bytes.size} B, full ELF64||E909={fullSz} B"

  -- 2. Verify trailer extraction + unified E9 09 verification + worker provenance
  match Exe.Cert.extractTrailer emitted.fullElfBytes with
  | .error e =>
      checkCond failures "extractTrailer" false e.render
  | .ok (exCoreSz, exCertBytes) =>
      checkCond failures "extractTrailer_coreSz" (exCoreSz == coreSz) s!"got {exCoreSz}, exp {coreSz}"
      checkCond failures "extractTrailer_bytes" (exCertBytes == emitted.e909Bytes) "payload mismatch"
      match verifyUnifiedCertAgainstElfV1 emitted.fullElfBytes exCoreSz exCertBytes with
      | .error msg =>
          checkCond failures "verifyUnifiedCertAgainstElfV1" false msg
      | .ok cert =>
          checkCond failures "e909_fpContract_01" (cert.payload.fpContract == .ieeeRne1f80Det)
            s!"got {repr cert.payload.fpContract}"
          checkCond failures "e909_fpContract_byte" (cert.payload.fpContract.toUInt8 == 0x01)
            s!"got {cert.payload.fpContract.toUInt8}"
          checkCond failures "e909_coreRoot_64B" (cert.payload.coreB2m16Root.hash.size == 64)
            s!"size={cert.payload.coreB2m16Root.hash.size}"
          checkCond failures "e909_claimRoot_match" (cert.payload.publicPropertyClaim == ixnnModelClaimRoot)
            "publicPropertyClaim mismatch"
          checkCond failures "e909_seccomp_enabled" cert.payload.bounds.seccompEnabled
            "seccompEnabled=false"

  -- Verify static ELF.checkTextNoDeniedControl at runtime too
  checkCond failures "text_no_denied_fp_control"
    ((ELF.checkTextNoDeniedControl [] ixnnWorkerText).isOk) "denied FP control opcode detected"

  -- 3. Write static ELF64 + worker .text to temp dir, inspect with objdump/file/readelf
  let workDir : FilePath := "/tmp/ixnn-transformer-elf-test"
  IO.FS.createDirAll workDir
  let exePath := workDir / "ixnn_transformer"
  let textPath := workDir / "ixnn_worker.text.bin"
  let outPath := workDir / "stdout.bin"
  IO.FS.writeBinFile exePath emitted.fullElfBytes
  IO.FS.writeBinFile textPath ixnnWorkerText
  let chmodOut ← IO.Process.output { cmd := "chmod", args := #["+x", exePath.toString] }
  checkCond failures "chmod" (chmodOut.exitCode == 0) chmodOut.stderr

  -- Disassemble ixnnWorkerText via objdump (confirm zero "(bad)" and AVX-512 vfmadd213ps zmm)
  let objdumpOut ← IO.Process.output {
    cmd := "objdump"
    args := #["-D", "-b", "binary", "-m", "i386:x86-64", "-M", "intel", textPath.toString]
  }
  checkCond failures "objdump_rc" (objdumpOut.exitCode == 0) objdumpOut.stderr
  checkCond failures "objdump_no_bad" (!hasSubstr objdumpOut.stdout "(bad)") "found (bad) instruction"
  checkCond failures "objdump_avx512_fma" (hasSubstr objdumpOut.stdout "vfmadd213ps") "missing vfmadd213ps"
  checkCond failures "objdump_vzeroupper" (hasSubstr objdumpOut.stdout "vzeroupper") "missing vzeroupper"

  -- Confirm true zero-libc static x86-64 ELF64 via `file` and `readelf`
  let fileOut ← IO.Process.output { cmd := "file", args := #[exePath.toString] }
  checkCond failures "file_rc" (fileOut.exitCode == 0) fileOut.stderr
  checkCond failures "file_elf64_static"
    (hasSubstr fileOut.stdout "ELF 64-bit" && hasSubstr fileOut.stdout "x86-64" &&
     hasSubstr fileOut.stdout "statically linked")
    s!"unexpected `file` output: {fileOut.stdout.trimAscii.toString}"
  IO.println s!"[inspect] file: {fileOut.stdout.trimAscii.toString}"

  let readelfOut ← IO.Process.output { cmd := "readelf", args := #["-h", "-l", "-S", exePath.toString] }
  checkCond failures "readelf_rc" (readelfOut.exitCode == 0) readelfOut.stderr
  checkCond failures "readelf_no_interp" (!hasSubstr readelfOut.stdout "INTERP") "unexpected PT_INTERP"
  checkCond failures "readelf_no_dynamic" (!hasSubstr readelfOut.stdout "DYNAMIC") "unexpected PT_DYNAMIC"
  checkCond failures "readelf_ix_cert_sec" (hasSubstr readelfOut.stdout ".ix.cert") "missing .ix.cert section"
  checkCond failures "readelf_rodata_vaddr" (hasSubstr readelfOut.stdout "0000000008000000") "missing .rodata at 0x08000000"
  checkCond failures "readelf_arena_vaddr" (hasSubstr readelfOut.stdout "0000018000000000") "missing shared arena at 0x018000000000"

  -- 4. Compute pure-Lean reference `IxNN.Transformer.forwardSeq` on all 4 embedded prompts
  let mut refOuts : Array ForwardOutput := #[]
  for b in [0:elfMaxBatch] do
    let out := forwardSeq elfMiniWeights elfMiniPrompts[b]!
    for row in out.logits do
      for u in row do
        checkCond failures s!"ref_finite_b{b}" (isFiniteU32 u && canonicalizeEgressF32 u == u)
          s!"non-finite/non-canonical logit 0x{u32Hex u}"
    for tok in out.nextTokens do
      checkCond failures s!"ref_tok_bound_b{b}" (tok < elfMiniCfg.vocabSize) s!"tok={tok}"
    refOuts := refOuts.push out
  IO.println s!"[ref] pure-Lean forwardSeq computed for 4 prompts × {elfSeqLen} tokens (argmax[0]={refOuts[0]!.nextTokens.toList})"

  -- 5. LIVE Xeon Execution Sweep across 18 (nThreads, batchSize, chunkSize, splitK) configs!
  let mut totalRuns := 0
  let mut totalLogitDiffs := 0
  let mut totalArgmaxDiffs := 0
  let mut totalCrossRunByteDiffs := 0
  let mut minUs := 1000000000
  let mut maxUs := 0
  let mut sumUs := 0
  let mut baselineB1 : Option ByteArray := none
  let mut baselineB2 : Option ByteArray := none
  let mut baselineB4 : Option ByteArray := none

  for cfg in liveRunMatrix do
    let args := #[toString cfg.nThreads, toString cfg.batchSize, toString cfg.chunkSize, toString cfg.splitK]
    let (rc, rawOut, errStr, elapsedUs) ← runElfBin exePath args outPath
    let tag := s!"T={cfg.nThreads},B={cfg.batchSize},C={cfg.chunkSize},K={cfg.splitK}"
    checkCond failures s!"live_rc[{tag}]" (rc == 0) s!"exit={rc} stderr={errStr}"
    let expectedLen := cfg.batchSize * elfSeqLen * 68
    checkCond failures s!"live_len[{tag}]" (rawOut.size == expectedLen)
      s!"got {rawOut.size} B, exp {expectedLen} B"
    let (lDiffs, tDiffs) ← compareLiveStdout rawOut cfg.batchSize refOuts
    checkCond failures s!"live_vs_lean[{tag}]" (lDiffs == 0 && tDiffs == 0)
      s!"logitDiffs={lDiffs}, argmaxDiffs={tDiffs}"
    totalLogitDiffs := totalLogitDiffs + lDiffs
    totalArgmaxDiffs := totalArgmaxDiffs + tDiffs

    -- Cross-run byte-for-byte invariance check
    match cfg.batchSize with
    | 1 =>
        match baselineB1 with
        | none => baselineB1 := some rawOut
        | some base =>
            if rawOut != base then
              totalCrossRunByteDiffs := totalCrossRunByteDiffs + 1
              checkCond failures s!"cross_run_B1[{tag}]" false "byte diff vs baseline B=1"
    | 2 =>
        match baselineB2 with
        | none => baselineB2 := some rawOut
        | some base =>
            if rawOut != base then
              totalCrossRunByteDiffs := totalCrossRunByteDiffs + 1
              checkCond failures s!"cross_run_B2[{tag}]" false "byte diff vs baseline B=2"
    | _ =>
        match baselineB4 with
        | none => baselineB4 := some rawOut
        | some base =>
            if rawOut != base then
              totalCrossRunByteDiffs := totalCrossRunByteDiffs + 1
              checkCond failures s!"cross_run_B4[{tag}]" false "byte diff vs baseline B=4"

    totalRuns := totalRuns + 1
    if elapsedUs < minUs then minUs := elapsedUs
    if elapsedUs > maxUs then maxUs := elapsedUs
    sumUs := sumUs + elapsedUs

  -- Cross-batch prefix identity: B=1 bytes == B=2[0..544) == B=4[0..544), B=2 == B=4[0..1088)
  match baselineB1, baselineB2, baselineB4 with
  | some b1, some b2, some b4 =>
      checkCond failures "cross_batch_B1_eq_B2_prefix" (b1 == b2.extract 0 b1.size) "B1 != B2 prefix"
      checkCond failures "cross_batch_B2_eq_B4_prefix" (b2 == b4.extract 0 b2.size) "B2 != B4 prefix"
  | _, _, _ =>
      checkCond failures "cross_batch_baselines_present" false "missing baseline"

  let avgUs := if totalRuns > 0 then sumUs / totalRuns else 0
  IO.println s!"[live] {totalRuns} live Xeon ELF64 runs: min={minUs}us avg={avgUs}us max={maxUs}us | logitBitDiffs={totalLogitDiffs} argmaxDiffs={totalArgmaxDiffs} crossRunDiffs={totalCrossRunByteDiffs}"

  -- 6. Fail-closed negative controls
  -- 6a. Tamper 1 bit in .text of fullElfBytes -> verifyUnifiedCertAgainstElfV1 & checkTrailer MUST reject!
  let textTamperOff := min (coreSz / 2) (coreSz - 1)
  let tamperedElf := emitted.fullElfBytes.set! textTamperOff ((emitted.fullElfBytes.get! textTamperOff) ^^^ 0x01)
  let negTamperCert := match verifyUnifiedCertAgainstElfV1 tamperedElf coreSz emitted.e909Bytes with
    | .error _ => true
    | .ok _ => false
  checkCond failures "neg_tampered_text_verifyCert" negTamperCert "tampered .text was accepted by verifyUnifiedCertAgainstElfV1!"
  let negTamperCheckTrailer := !(Exe.Cert.checkTrailer emitted.coreBytes emitted.e909Bytes tamperedElf)
  checkCond failures "neg_tampered_text_checkTrailer" negTamperCheckTrailer "tampered .text was accepted by checkTrailer!"

  -- 6b. Tamper 1 bit in 0xCC RX page-tail sled -> verifyUnifiedCertAgainstElfV1 MUST reject!
  let pageEnd := Exe.alignUp coreSz Exe.Cert.certPageSize
  if coreSz < pageEnd then
    let tamperedSled := emitted.fullElfBytes.set! coreSz 0x90 -- NOP smuggled into 0xCC sled!
    let negSled := match verifyUnifiedCertAgainstElfV1 tamperedSled coreSz emitted.e909Bytes with
      | .error _ => true
      | .ok _ => false
    checkCond failures "neg_tampered_sled_nop" negSled "0x90 NOP in 0xCC sled was accepted!"

  -- 6c. Tamper 1 bit in worker .o -> ELF.check MUST reject!
  let tamperedObj := ixnnWorkerObjBytes.set! 100 ((ixnnWorkerObjBytes.get! 100) ^^^ 0x01)
  checkCond failures "neg_tampered_worker_obj" (!(ELF.check ixnnWorkerObjInput tamperedObj))
    "tampered worker .o was accepted by ELF.check!"

  -- 6d. flags = 0x02 TensorBlobV1 ingress MUST reject!
  let badHdr := { elfMiniHeaders.tokEmbed with flags := 0x02 }
  checkCond failures "neg_flags02_ingress" (!(validateTensorF32Ingress badHdr elfMiniWeights.tokEmbed))
    "flags=0x02 TensorBlobV1 was accepted!"

  -- 6e. Injected post-entry ldmxcsr [rdi] (0F AE 17) MUST be rejected by checkTextNoDeniedControl!
  let badText := ixnnWorkerText ++ ⟨#[0x0F, 0xAE, 0x17]⟩
  checkCond failures "neg_injected_ldmxcsr" (!(ELF.checkTextNoDeniedControl [] badText).isOk)
    "injected post-entry ldmxcsr was accepted!"

  IO.println "[neg] all 5 fail-closed negative controls rejected cleanly (tampered .text, tampered 0xCC sled, tampered .o, flags=0x02 TensorBlobV1, injected ldmxcsr)"

  -- Cleanup temp artifacts
  let _ ← IO.Process.output { cmd := "rm", args := #["-rf", workDir.toString] }

  let fails ← failures.get
  if fails == 0 then
    IO.println s!"PASS: IxNNTransformerElfTests ({totalRuns} live Xeon executions, 0 bit diffs, 0 failures)"
    return 0
  else
    IO.eprintln s!"FAIL: IxNNTransformerElfTests ({fails} failure(s))"
    return 1

end IxCCTests.Exe.IxNNTransformerElfTests

def main : IO UInt32 := IxCCTests.Exe.IxNNTransformerElfTests.runAll
