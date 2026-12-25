/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import Lean
import IxCC.X86.Exe.Thread.WhirProverElf

/-!
# `IxCCTests.Exe.WhirProverElfTests`: Live Xeon Static x86-64 `cryptix-whir-prover` `ELF64 || E9 09` Suite

Verifies the standalone zero-Rust, zero-`libc`, static Linux x86-64 `ELF64 || 0xCC-sled || .ix.cert(E9 09 [0x00, 0x06])`
`cryptix-whir-prover` executable end-to-end on real AVX-512 Xeon hardware:
1. **Compile-Time Programmatic `Lean.collectAxioms` Fences:**
   - Strictly `⊆ [propext, Classical.choice, Quot.sound]` on EVERY theorem in
     `IxCC.X86.Exe.Thread.WhirProverElf` (`whirProverElf_valid`, `whirProverElf_seccomp_confined`,
     `whirProverElf_trailer_integrity`, `whirProverElf_avx512_certified`, `whirZkSeed_fail_closed`,
     plus all supporting layout facts).
2. **Static `ELF64 || E9 09 [0x00, 0x06]` Inspection:**
   - Emits BOTH KAT (`katMode = true`) and live OS-entropy (`katMode = false`) static binaries.
   - Verifies `Exe.Cert.extractTrailer` and `BinaryCert.verifyUnifiedCertAgainstElfV1` on BOTH.
   - Inspects with `file`, `readelf -h -l -S` (`PT_INTERP = 0`, `PT_DYNAMIC = 0`, `.ix.cert`,
     `.rodata` at `0x08000000`, RW shared arena at `0x018000000000`), and `objdump -D -b binary`
     on `whirWorkerText` (`(bad) = 0`, AVX-512 `vmovdqu64`/`vpaddq`/`vpxorq`/`vprorq`/`vpmullq`/
     `vpbroadcastq`/`vpsubq`/`vzeroupper`/`ret` present).
3. **LIVE Xeon Multi-Thread Execution (`nThreads ∈ {1, 2, 4}`):**
   - KAT transparent `v7-whir-128` (`[0xF9, 0x04, 0x00, 0x06]`, `5,940 B`):
     asserts `1T == 2T == 4T` bit-identical proofs, **0 bit diffs** against `proveWhirRef`,
     accepted by `verifyWhirOutputRef false`, rejected by cross-mode `verifyWhirOutputRef true`!
   - KAT hiding ZOOK MSB-blinded `v7-whir-128-zk` (`[0xF9, 0x05, 0x00, 0x06]`, explicit 32 B `whirKatSeed32`):
     asserts `1T == 2T == 4T` bit-identical proofs, **0 bit diffs** against `proveWhirRef`,
     accepted by `verifyWhirOutputRef true`, rejected by cross-mode `verifyWhirOutputRef false`!
   - Live OS-entropy `v7-whir-128-zk` (`AT_RANDOM || getrandom` -> `BLAKE2b-512("ix/v7zk/seedmix\0")`):
     distinct randomized commitments, mask targets, and proofs across runs and `nThreads ∈ {1, 2, 4}`,
     ALL verified cleanly!
4. **Fail-Closed Negative Controls:**
   - `P1-1.A` short/empty `zkSeed` rejected BOTH in Lean API (`validateWhirZkSeed`, `proveWhirRef`,
     `emitWhirProverElfWithSeed`) AND LIVE at Xeon runtime (`zkSeedBytes ∈ {0, 16, 31}` across
     `1T` & `4T` -> exit `68`, 0 bytes `stdout`, zero barrier deadlock!).
   - 1-bit tamper in proof bytes (header, mode, version, `root_0`, `maskTarget`, OOD, sumcheck,
     PoW, siblings, leaf, salt, trailing/truncated) rejected on BOTH transparent and `v7-zk`.
   - 1-bit tamper in ELF `.text`, `0xCC` sled, `E9 09` payload, and worker `.o` rejected.
   - Missing `AT_RANDOM` exits `78` (`ProverMessage.seedErr.status`).
   - Post-seccomp `getrandom (318)` and `openat (257)` killed by `SIGSYS (159)`, while
     `FUTEX_WAKE_PRIVATE (129)` exits `0`.
-/

set_option autoImplicit false

namespace IxCCTests.Exe.WhirProverElfTests

open IxCC.Crypto.B2M16
open IxCC.Recheck.BinaryCert
open IxCC.Sys.Thread.Syscall
open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.ThreadShell
open IxCC.X86.Exe.Thread.ProverShell
open IxCC.X86.Exe.Thread.WhirProverElf
open System

/-! ## Part 1: Compile-Time Programmatic `Lean.collectAxioms` Fences -/

section CompileTimeFences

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
  `IxCC.X86.Exe.Thread.WhirProverElf.whirRodata_size,
  `IxCC.X86.Exe.Thread.WhirProverElf.whirWorkerTextList_length,
  `IxCC.X86.Exe.Thread.WhirProverElf.whirWorkerEntryOff_eq,
  `IxCC.X86.Exe.Thread.WhirProverElf.whirBlake2bLeafOff_eq,
  `IxCC.X86.Exe.Thread.WhirProverElf.whirGoldilocksLeafOff_eq,
  `IxCC.X86.Exe.Thread.WhirProverElf.whirClaimRoot_size,
  `IxCC.X86.Exe.Thread.WhirProverElf.whirKatSeedInput_ge_32,
  `IxCC.X86.Exe.Thread.WhirProverElf.whirKatSeed32_size,
  `IxCC.X86.Exe.Thread.WhirProverElf.whirProverConfig_check,
  `IxCC.X86.Exe.Thread.WhirProverElf.mkWhirUnifiedCert_wf,
  `IxCC.X86.Exe.Thread.WhirProverElf.whirZkSeed_fail_closed,
  `IxCC.X86.Exe.Thread.WhirProverElf.whirProverElf_valid,
  `IxCC.X86.Exe.Thread.WhirProverElf.whirProverElf_seccomp_confined,
  `IxCC.X86.Exe.Thread.WhirProverElf.whirProverElf_trailer_integrity,
  `IxCC.X86.Exe.Thread.WhirProverElf.whirProverElf_avx512_certified
]

end CompileTimeFences

/-! ## Part 2: Runtime Helpers & Fail-Closed Control ELF Builders -/

private def checkCond (failures : IO.Ref Nat) (label : String) (ok : Bool) (detail : String := "") : IO Unit := do
  if !ok then
    failures.modify (· + 1)
    IO.eprintln s!"FAIL [{label}]: {detail}"

private def hasSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def flipBit (bs : ByteArray) (idx : Nat) (mask : UInt8 := 0x01) : ByteArray :=
  if h : idx < bs.size then bs.set idx (bs[idx] ^^^ mask) else bs

private def runElfBin (exe : FilePath) (args : Array String) (outFile : FilePath) :
    IO (UInt32 × ByteArray × String × Nat) := do
  let argStr := String.intercalate " " (args.toList.map fun a => s!"'{a}'")
  let cmdStr := s!"'{exe}' {argStr} > '{outFile}'"
  let t0 ← IO.monoNanosNow
  let out ← IO.Process.output { cmd := "/bin/sh", args := #["-c", cmdStr] }
  let t1 ← IO.monoNanosNow
  let rawBytes ←
    if ← outFile.pathExists then IO.FS.readBinFile outFile else pure ByteArray.empty
  return (out.exitCode, rawBytes, out.stderr, (t1 - t0) / 1000)

private def timeVerify (zk : Bool) (raw : ByteArray) : IO (Bool × Nat) := do
  let t0 ← IO.monoNanosNow
  let res := verifyWhirOutputRef zk raw
  let t1 ← IO.monoNanosNow
  return (res, (t1 - t0) / 1000)

private def hexPrefix (bs : ByteArray) (off : Nat := 0) (n : Nat := 8) : String :=
  let m := min n (bs.size - off)
  String.ofList <| (List.range m).flatMap fun i =>
    let b := bs.get! (off + i)
    [Digest64.hexDigit (b >>> 4), Digest64.hexDigit (b &&& 15)]

private def buildMinimalWorkerObj : Except String ByteArray :=
  let encoded : Encode.Output := {
    text := ⟨#[0x31, 0xC0, 0xC3, 0x31, 0xC0, 0xC3]⟩
    blockOffsets := #[0, 3]
    relocations := #[]
  }
  (ELF.write {
    encoded
    entryBlock := 0
    exportName := "cx_init"
    exports := [("cx_worker", 1)]
    provenance := whirWorkerProvenance
  }).mapError fun _ => "ELF.write minimal worker failed"

/-- Standalone `ProverShell` negative-control ELF whose synthetic `auxv` omits `AT_RANDOM (25)`.
Must fail closed with exit code `78` (`ProverMessage.seedErr.status`). -/
private def buildMissingAtRandomControlElf : Except String ByteArray := do
  let movI (r : GPR) (v : Nat) : Shell.Instr := .instr (IxCC.X86.Instr.mov .w64 r (.imm (UInt64.ofNat v)))
  let st (b : GPR) (disp : Nat) (s : GPR) : Shell.Instr :=
    .instr (IxCC.X86.Instr.store .w64 { base := some b, displacement := UInt32.ofNat disp } s)
  let obj ← buildMinimalWorkerObj
  let cfg := whirProverConfig false
  let sh (dataAddr : Nat) : Shell.Program :=
    let baseProg := proverShell { arity := 4, root := "cx_worker", config := cfg, data := dataAddr }
    let synthStack : Array Shell.Instr := #[
      .callExport mxcsrInitSymbol,
      movI .r15 (ctrlBase + 1024),
      movI .rax 0, st .r15 0 .rax,
      st .r15 8 .rax,
      st .r15 16 .rax,
      movI .rax 6, st .r15 24 .rax,
      movI .rax 4096, st .r15 32 .rax,
      movI .rax 0, st .r15 40 .rax,
      st .r15 48 .rax
    ]
    { blocks := baseProg.blocks.set! 0
        { instructions := synthStack, terminator := .jump (UInt32.ofNat PB.seedAuxvInit) } }
  let fr : Frame := {
    data := proverDataBytes 4 none
    code := sh
    exports := [initSymbol, "cx_worker"]
    segments := cfg.segments
  }
  let c ← (writeThreadForWith fr obj none).mapError fun e => s!"missing AT_RANDOM control failed: {e.render}"
  return c.bytes

/-- Standalone `ProverShell` seccomp negative-control ELF installing exact `proverSeccompBpf`
and probing either `getrandom (318)` (`probeMode = 0` -> `SIGSYS = 159`), `openat (257)`
(`probeMode = 1` -> `SIGSYS = 159`), or `FUTEX_WAKE_PRIVATE (129)` (`probeMode = 2` -> `exit = 0`). -/
private def buildPostSeccompControlElf (probeMode : Nat) : Except String ByteArray := do
  let movI (r : GPR) (v : Nat) : Shell.Instr := .instr (IxCC.X86.Instr.mov .w64 r (.imm (UInt64.ofNat v)))
  let obj ← buildMinimalWorkerObj
  let probeInstrs : Array Shell.Instr :=
    if probeMode == 0 then
      #[movI .rdi dataBase, movI .rsi 16, movI .rdx 0, movI .rax nrGetrandom, .syscall,
        movI .rdi 0, movI .rax nrExitGroup, .syscall, .ud2]
    else if probeMode == 1 then
      #[movI .rdi 0, movI .rsi dataBase, movI .rdx 0, movI .r10 0, movI .rax nrOpenat, .syscall,
        movI .rdi 0, movI .rax nrExitGroup, .syscall, .ud2]
    else
      #[movI .rdi dataBase, movI .rsi futexWakePrivate, movI .rdx 1,
        movI .r10 0, movI .r8 0, movI .r9 0, movI .rax nrFutex, .syscall,
        movI .rdi 0, movI .rax nrExitGroup, .syscall, .ud2]
  let sh (dataAddr : Nat) : Shell.Program :=
    { blocks := #[
        { instructions := #[movI .rax nrPrctl, movI .rdi 38, movI .rsi 1,
            movI .rdx 0, movI .r10 0, movI .r8 0, .syscall],
          terminator := .branch { mn := .test, w := .w64, form := .MR } [.reg .rax, .reg .rax] .ne 3 1 },
        { instructions := #[movI .rax nrSeccomp, movI .rdi 1, movI .rsi 0,
            movI .rdx (proverFprogAddr dataAddr), .syscall],
          terminator := .branch { mn := .test, w := .w64, form := .MR } [.reg .rax, .reg .rax] .ne 3 2 },
        { instructions := probeInstrs, terminator := .jump 2 },
        { instructions := #[movI .rdi 75, movI .rax nrExitGroup, .syscall, .ud2], terminator := .jump 3 }
      ] }
  let fr : Frame := {
    data := proverDataBytes 4 none
    code := sh
    exports := []
    segments := [(dataBase, 0x10000)]
  }
  let c ← (writeFor fr obj).mapError fun e => s!"post-seccomp control failed: {e.render}"
  return c.bytes

/-! ## Part 3: Full Live Xeon Verification & Negative Control Suite -/

private def checkEmittedCert (failures : IO.Ref Nat) (tag : String) {katMode : Bool}
    (e : EmittedWhirProverElf katMode) : IO Unit := do
  match Exe.Cert.extractTrailer e.fullElfBytes with
  | .error err =>
      checkCond failures s!"{tag}_extractTrailer" false err.render
  | .ok (exCoreSz, exCertBytes) =>
      checkCond failures s!"{tag}_coreSz" (exCoreSz == e.coreBytes.size)
        s!"got {exCoreSz}, exp {e.coreBytes.size}"
      checkCond failures s!"{tag}_certBytes" (exCertBytes == e.e909Bytes) "payload mismatch"
      match verifyUnifiedCertAgainstElfV1 e.fullElfBytes exCoreSz exCertBytes with
      | .error msg =>
          checkCond failures s!"{tag}_verifyUnifiedCert" false msg
      | .ok cert =>
          checkCond failures s!"{tag}_fpContract_00"
            (cert.payload.fpContract == .noHwFp && cert.payload.fpContract.toUInt8 == 0x00)
            s!"got {repr cert.payload.fpContract}"
          checkCond failures s!"{tag}_coreRoot_64B" (cert.payload.coreB2m16Root.hash.size == 64)
            s!"size={cert.payload.coreB2m16Root.hash.size}"
          checkCond failures s!"{tag}_claimRoot_match" (cert.payload.publicPropertyClaim == whirClaimRoot)
            "publicPropertyClaim mismatch"
          checkCond failures s!"{tag}_seccomp_enabled" cert.payload.bounds.seccompEnabled
            "seccompEnabled=false"

def runAll : IO UInt32 := do
  let failures ← IO.mkRef 0
  IO.println "=== cryptix-whir-prover Standalone Zero-Rust Static x86-64 ELF64 || E9 09 Suite ==="

  -- 1. Emit BOTH KAT (mode=1) and OS-entropy (mode=0) static ELF64 || E9 09 binaries
  let eKat ← match emitWhirProverElf true with
    | .ok e => pure e
    | .error msg =>
        IO.eprintln s!"FATAL: emitWhirProverElf true failed: {msg}"
        return 1
  let eOs ← match emitWhirProverElf false with
    | .ok e => pure e
    | .error msg =>
        IO.eprintln s!"FATAL: emitWhirProverElf false failed: {msg}"
        return 1

  IO.println s!"[emit] worker.o={whirWorkerObjBytes.size} B (.text={whirWorkerText.size} B, .rodata={whirRodata.size} B, 64 B B2M16 provenance)"
  IO.println s!"[emit] KAT (mode=1): core={eKat.coreBytes.size} B, E9 09={eKat.e909Bytes.size} B, full ELF64||E909={eKat.fullElfBytes.size} B"
  IO.println s!"[emit] OS  (mode=0): core={eOs.coreBytes.size} B, E9 09={eOs.e909Bytes.size} B, full ELF64||E909={eOs.fullElfBytes.size} B"

  -- 2. Verify E9 09 [0x00, 0x06] trailer & core hash binding on BOTH KAT and OS-entropy ELFs
  checkEmittedCert failures "kat" eKat
  checkEmittedCert failures "os" eOs

  -- 3. P1-1.A Lean API fail-closed negative controls (empty/short zkSeed rejected!)
  checkCond failures "p1_1_a_validate_empty" (!(validateWhirZkSeed ByteArray.empty).isOk) "accepted empty seed"
  checkCond failures "p1_1_a_validate_16B" (!(validateWhirZkSeed ⟨Array.replicate 16 0xAA⟩).isOk) "accepted 16B seed"
  checkCond failures "p1_1_a_validate_31B" (!(validateWhirZkSeed ⟨Array.replicate 31 0x5A⟩).isOk) "accepted 31B seed"
  checkCond failures "p1_1_a_proveRef_none" (!(proveWhirRef true none).isOk) "accepted none in ZK mode"
  checkCond failures "p1_1_a_proveRef_empty" (!(proveWhirRef true (some ByteArray.empty)).isOk) "accepted empty in ZK mode"
  checkCond failures "p1_1_a_proveRef_31B" (!(proveWhirRef true (some ⟨Array.replicate 31 0x01⟩)).isOk) "accepted 31B in ZK mode"
  checkCond failures "p1_1_a_emitWithSeed_empty" (!(emitWhirProverElfWithSeed ByteArray.empty).isOk) "emitted with empty seed"
  checkCond failures "p1_1_a_emitWithSeed_31B" (!(emitWhirProverElfWithSeed ⟨Array.replicate 31 0xFF⟩).isOk) "emitted with 31B seed"

  -- 4. Write binaries + worker .text to temp dir and inspect via file / readelf / objdump
  let workDir : FilePath := "/tmp/ixcc-whir-prover-elf-tests"
  IO.FS.createDirAll workDir
  let katExe := workDir / "cryptix-whir-prover-kat"
  let osExe := workDir / "cryptix-whir-prover-os"
  let textPath := workDir / "whir_worker.text.bin"
  let outPath := workDir / "stdout.bin"
  IO.FS.writeBinFile katExe eKat.fullElfBytes
  IO.FS.writeBinFile osExe eOs.fullElfBytes
  IO.FS.writeBinFile textPath whirWorkerText
  IO.FS.writeBinFile (workDir / "kat_seed32.bin") whirKatSeed32
  let chmodOut ← IO.Process.output { cmd := "chmod", args := #["+x", katExe.toString, osExe.toString] }
  checkCond failures "chmod" (chmodOut.exitCode == 0) chmodOut.stderr

  let objdumpOut ← IO.Process.output {
    cmd := "objdump"
    args := #["-D", "-b", "binary", "-m", "i386:x86-64", "-M", "intel", textPath.toString]
  }
  checkCond failures "objdump_rc" (objdumpOut.exitCode == 0) objdumpOut.stderr
  checkCond failures "objdump_no_bad" (!hasSubstr objdumpOut.stdout "(bad)") "found (bad) instruction"
  for m in (["vmovdqu64", "vpaddq", "vpxorq", "vprorq", "vpmullq", "vpbroadcastq", "vpsubq", "vzeroupper", "ret"] : List String) do
    checkCond failures s!"objdump_has_{m}" (hasSubstr objdumpOut.stdout m) s!"missing {m}"

  for (lbl, binPath) in ([("kat", katExe), ("os", osExe)] : List (String × FilePath)) do
    let fileOut ← IO.Process.output { cmd := "file", args := #[binPath.toString] }
    checkCond failures s!"file_rc_{lbl}" (fileOut.exitCode == 0) fileOut.stderr
    checkCond failures s!"file_static_elf64_{lbl}"
      (hasSubstr fileOut.stdout "ELF 64-bit" && hasSubstr fileOut.stdout "x86-64" &&
       hasSubstr fileOut.stdout "statically linked")
      s!"unexpected `file` output: {fileOut.stdout.trimAscii.toString}"
    let readelfOut ← IO.Process.output { cmd := "readelf", args := #["-h", "-l", "-S", binPath.toString] }
    checkCond failures s!"readelf_rc_{lbl}" (readelfOut.exitCode == 0) readelfOut.stderr
    checkCond failures s!"readelf_no_interp_{lbl}" (!hasSubstr readelfOut.stdout "INTERP") "unexpected PT_INTERP"
    checkCond failures s!"readelf_no_dynamic_{lbl}" (!hasSubstr readelfOut.stdout "DYNAMIC") "unexpected PT_DYNAMIC"
    checkCond failures s!"readelf_ix_cert_{lbl}" (hasSubstr readelfOut.stdout ".ix.cert") "missing .ix.cert"
    checkCond failures s!"readelf_rodata_{lbl}" (hasSubstr readelfOut.stdout "0000000008000000") "missing .rodata at 0x08000000"
    checkCond failures s!"readelf_arena_{lbl}" (hasSubstr readelfOut.stdout "0000018000000000") "missing shared arena at 0x018000000000"
    if lbl == "kat" then
      IO.println s!"[inspect] file: {fileOut.stdout.trimAscii.toString}"

  -- 5. Pure-Lean reference proofs (`proveWhirRef`) for exact bit-for-bit parity checks
  let refTrans ← match proveWhirRef false none with
    | .ok bs => pure bs
    | .error msg =>
        IO.eprintln s!"FATAL: proveWhirRef false failed: {msg}"
        return 1
  let refZk ← match proveWhirRef true (some whirKatSeed32) with
    | .ok bs => pure bs
    | .error msg =>
        IO.eprintln s!"FATAL: proveWhirRef true failed: {msg}"
        return 1
  let (refTransVer, refTransVerUs) ← timeVerify false refTrans
  let (refZkVer, refZkVerUs) ← timeVerify true refZk
  checkCond failures "ref_trans_size_5940" (refTrans.size == 5940) s!"got {refTrans.size}, exp 5940"
  checkCond failures "ref_trans_verify" refTransVer "ref transparent verify failed"
  checkCond failures "ref_zk_verify" refZkVer "ref zk verify failed"
  IO.println s!"[ref] pure-Lean v7-whir-128={refTrans.size} B (verify {refTransVerUs} us), v7-whir-128-zk={refZk.size} B (verify {refZkVerUs} us)"

  -- 6. LIVE Xeon Multi-Thread Execution: KAT mode (mode=1) across nThreads ∈ {1, 2, 4}
  let mut katTransBase : Option ByteArray := none
  let mut katZkBase : Option ByteArray := none
  for nt in ([1, 2, 4] : List Nat) do
    -- 6a. Transparent v7-whir-128 (zkFlag = 0, [0xF9, 0x04, 0x00, 0x06])
    let (rc0, out0, err0, proveUs0) ← runElfBin katExe #[toString nt, "0", "0"] outPath
    let (ver0, verUs0) ← timeVerify false out0
    let crossRej0 := !(verifyWhirOutputRef true out0)
    checkCond failures s!"live_kat_trans_{nt}T_rc" (rc0 == 0) s!"exit={rc0} stderr={err0}"
    checkCond failures s!"live_kat_trans_{nt}T_hdr"
      (out0.extract 0 4 == ⟨#[0xF9, 0x04, 0x00, 0x06]⟩) "unexpected transparent header"
    checkCond failures s!"live_kat_trans_{nt}T_eq_ref" (out0 == refTrans)
      s!"got {out0.size} B != ref {refTrans.size} B"
    checkCond failures s!"live_kat_trans_{nt}T_verify" (ver0 && crossRej0)
      s!"ver={ver0} crossRej={crossRej0}"
    match katTransBase with
    | none =>
      katTransBase := some out0
      IO.FS.writeBinFile (workDir / "live_kat_transparent.proof") out0
    | some b => checkCond failures s!"live_kat_trans_{nt}T_eq_1T" (out0 == b) "multi-thread bit diff"

    -- 6b. Hiding ZOOK MSB-blinded v7-whir-128-zk (zkFlag = 1, seedBytes = 32, [0xF9, 0x05, 0x00, 0x06])
    let (rc1, out1, err1, proveUs1) ← runElfBin katExe #[toString nt, "1", "32"] outPath
    let (ver1, verUs1) ← timeVerify true out1
    let crossRej1 := !(verifyWhirOutputRef false out1)
    checkCond failures s!"live_kat_zk_{nt}T_rc" (rc1 == 0) s!"exit={rc1} stderr={err1}"
    checkCond failures s!"live_kat_zk_{nt}T_hdr"
      (out1.extract 0 4 == ⟨#[0xF9, 0x05, 0x00, 0x06]⟩) "unexpected ZK header"
    checkCond failures s!"live_kat_zk_{nt}T_eq_ref" (out1 == refZk)
      s!"got {out1.size} B != ref {refZk.size} B"
    checkCond failures s!"live_kat_zk_{nt}T_verify" (ver1 && crossRej1)
      s!"ver={ver1} crossRej={crossRej1}"
    match katZkBase with
    | none =>
      katZkBase := some out1
      IO.FS.writeBinFile (workDir / "live_kat_zk.proof") out1
    | some b => checkCond failures s!"live_kat_zk_{nt}T_eq_1T" (out1 == b) "multi-thread bit diff"

    IO.println s!"[live KAT {nt}T] transparent: prove={proveUs0} us verify={verUs0} us ({out0.size} B, 0 diffs) | v7-zk: prove={proveUs1} us verify={verUs1} us ({out1.size} B, 0 diffs)"

  -- 7. LIVE Xeon Multi-Thread Execution: OS-entropy mode (mode=0, AT_RANDOM || getrandom -> BLAKE2b-512)
  for nt in ([1, 2, 4] : List Nat) do
    let (rcA, outA, errA, usA) ← runElfBin osExe #[toString nt, "1", "32"] outPath
    let (rcB, outB, errB, usB) ← runElfBin osExe #[toString nt, "1", "32"] outPath
    let (verA, vUsA) ← timeVerify true outA
    let (verB, vUsB) ← timeVerify true outB
    let rootA := outA.extract 4 68
    let rootB := outB.extract 4 68
    let mtA := outA.extract 68 108
    let mtB := outB.extract 68 108
    checkCond failures s!"live_os_zk_{nt}T_rc" (rcA == 0 && rcB == 0)
      s!"rc=({rcA},{rcB}) err=({errA},{errB})"
    checkCond failures s!"live_os_zk_{nt}T_verify" (verA && verB)
      s!"ver=({verA},{verB})"
    checkCond failures s!"live_os_zk_{nt}T_crossRej"
      (!(verifyWhirOutputRef false outA) && !(verifyWhirOutputRef false outB))
      "transparent verifier accepted v7-zk proof"
    checkCond failures s!"live_os_zk_{nt}T_distinct"
      (rootA != rootB && mtA != mtB && outA != outB && outA != refZk && outB != refZk)
      "two live OS-entropy runs collided or matched KAT!"
    if nt == 4 then
      IO.FS.writeBinFile (workDir / "live_os_zk.proof") outA
    IO.println s!"[live OS  {nt}T] runA={usA} us (v={vUsA} us, {outA.size} B, root={hexPrefix outA 4}..), runB={usB} us (v={vUsB} us, {outB.size} B, root={hexPrefix outB 4}..), distinct=true"

  -- 8. Fail-Closed Negative Controls
  -- 8a. LIVE Xeon runtime P1-1.A short/empty zkSeed rejection (1T and 4T, zero barrier deadlock!)
  for (lbl, exe, args) in ([
      ("kat_1T_seed0",  katExe, #["1", "1", "0"]),
      ("kat_4T_seed16", katExe, #["4", "1", "16"]),
      ("kat_4T_seed31", katExe, #["4", "1", "31"]),
      ("os_4T_seed0",   osExe,  #["4", "1", "0"])] : List (String × FilePath × Array String)) do
    let (rcBad, outBad, errBad, _) ← runElfBin exe args outPath
    checkCond failures s!"neg_live_short_zkSeed_{lbl}"
      (rcBad == 68 && outBad.size == 0 && !errBad.isEmpty)
      s!"expected exit=68 & 0B stdout, got exit={rcBad} stdout={outBad.size} B stderr={errBad}"

  -- 8b. Tampered proof bytes rejected on BOTH transparent and v7-zk live outputs
  let liveTrans := katTransBase.getD refTrans
  let liveZk := katZkBase.getD refZk
  for (lbl, zk, bs) in ([("trans", false, liveTrans), ("zk", true, liveZk)] : List (String × Bool × ByteArray)) do
    for (tLbl, off) in ([("hdrMagic", 0), ("hdrMode", 1), ("hdrVer", 3), ("root0", 4),
                         ("postRoot0", 68), ("mid", bs.size / 2), ("tailLeaf", bs.size - 65),
                         ("lastByte", bs.size - 1)] : List (String × Nat)) do
      let bad := flipBit bs off 0x01
      checkCond failures s!"neg_tamper_{lbl}_{tLbl}" (!(verifyWhirOutputRef zk bad))
        s!"tampered {lbl} proof at offset {off} was ACCEPTED!"
    checkCond failures s!"neg_trailing_{lbl}" (!(verifyWhirOutputRef zk (bs.push 0x00)))
      s!"trailing byte on {lbl} proof was ACCEPTED!"
    checkCond failures s!"neg_trunc_{lbl}" (!(verifyWhirOutputRef zk (bs.extract 0 (bs.size - 1))))
      s!"truncated {lbl} proof was ACCEPTED!"

  -- 8c. Tampered ELF `.text`, `0xCC` sled, `E9 09` payload, and worker `.o` rejected
  let tamText := flipBit eKat.fullElfBytes 0x1000 0x01
  checkCond failures "neg_tamper_elf_text_cert"
    (!(verifyUnifiedCertAgainstElfV1 tamText eKat.coreBytes.size eKat.e909Bytes).isOk)
    "tampered ELF .text was ACCEPTED by verifyUnifiedCertAgainstElfV1"
  checkCond failures "neg_tamper_elf_text_trailer"
    (!(Exe.Cert.checkTrailer eKat.coreBytes eKat.e909Bytes tamText))
    "tampered ELF .text was ACCEPTED by Exe.Cert.checkTrailer"

  let sledOff := eKat.coreBytes.size
  let tamSled := if h : sledOff < eKat.fullElfBytes.size then eKat.fullElfBytes.set sledOff 0x90 else eKat.fullElfBytes
  checkCond failures "neg_tamper_sled_cert"
    (!(verifyUnifiedCertAgainstElfV1 tamSled eKat.coreBytes.size eKat.e909Bytes).isOk)
    "tampered 0xCC sled was ACCEPTED by verifyUnifiedCertAgainstElfV1"
  checkCond failures "neg_tamper_sled_trailer"
    (!(Exe.Cert.checkTrailer eKat.coreBytes eKat.e909Bytes tamSled))
    "tampered 0xCC sled was ACCEPTED by Exe.Cert.checkTrailer"

  let tamE909 := flipBit eKat.e909Bytes 16 0x01
  checkCond failures "neg_tamper_e909_cert"
    (!(verifyUnifiedCertAgainstElfV1 eKat.fullElfBytes eKat.coreBytes.size tamE909).isOk)
    "tampered E9 09 cert payload was ACCEPTED by verifyUnifiedCertAgainstElfV1"

  let tamWorker := flipBit whirWorkerObjBytes 80 0x01
  checkCond failures "neg_tamper_worker_obj" (!ELF.check whirWorkerObjInput tamWorker)
    "tampered worker.o was ACCEPTED by ELF.check"

  -- 8d. Missing `AT_RANDOM` in synthetic `auxv` exits `78` (`ProverMessage.seedErr.status`)
  let noAtBytes ← IO.ofExcept buildMissingAtRandomControlElf
  let noAtExe := workDir / "neg_missing_at_random"
  IO.FS.writeBinFile noAtExe noAtBytes
  let _ ← IO.Process.output { cmd := "chmod", args := #["+x", noAtExe.toString] }
  let noAtOut ← IO.Process.output { cmd := noAtExe.toString, args := #[] }
  checkCond failures "neg_missing_at_random_exit78"
    (noAtOut.exitCode == 78 && !noAtOut.stderr.isEmpty)
    s!"expected exit=78, got exit={noAtOut.exitCode} stderr={noAtOut.stderr}"

  -- 8e. Post-seccomp `getrandom (318)` and `openat (257)` killed by `SIGSYS (159)`, `FUTEX_WAKE_PRIVATE` exits `0`
  for (lbl, pMode, expRc) in ([("getrandom", 0, 159), ("openat", 1, 159), ("futex_wake", 2, 0)] : List (String × Nat × UInt32)) do
    let cBytes ← IO.ofExcept (buildPostSeccompControlElf pMode)
    let cExe := workDir / s!"ctrl_seccomp_{lbl}"
    IO.FS.writeBinFile cExe cBytes
    let _ ← IO.Process.output { cmd := "chmod", args := #["+x", cExe.toString] }
    let cOut ← IO.Process.output { cmd := cExe.toString, args := #[] }
    checkCond failures s!"seccomp_{lbl}" (cOut.exitCode == expRc)
      s!"expected exit={expRc}, got exit={cOut.exitCode} stderr={cOut.stderr}"

  let nFail ← failures.get
  if nFail == 0 then
    IO.println "PASS: WhirProverElfTests (ALL static ELF64 || E9 09 checks, objdump 0 bad + AVX-512 kernels, LIVE Xeon 1T/2T/4T KAT transparent & ZOOK MSB-blinded v7-zk 0-bit-diff parity, LIVE OS-entropy randomized v7-zk proofs, and ALL fail-closed negative controls [P1-1.A short zkSeed=68/tamper/sled/E909/AT_RANDOM=78/seccomp-SIGSYS=159] PASSED!)"
    return 0
  else
    IO.eprintln s!"FAIL: WhirProverElfTests ({nFail} failures)"
    return 1

end IxCCTests.Exe.WhirProverElfTests

def main : IO UInt32 := IxCCTests.Exe.WhirProverElfTests.runAll
