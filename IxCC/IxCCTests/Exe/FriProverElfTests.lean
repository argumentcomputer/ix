/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import Lean
import IxCC.X86.Exe.Thread.FriProverElf

/-!
# `IxCCTests.Exe.FriProverElfTests`: Live Xeon Static x86-64 `cryptix-fri-prover` `ELF64 || E9 09` Suite

Verifies **Gate 4 Track 4B-2** end-to-end on real Linux x86-64 AVX-512 hardware:
1. **Compile-Time Programmatic `Lean.collectAxioms` Fences:**
   - Strictly `⊆ [propext, Classical.choice, Quot.sound]` on every theorem in
     `IxCC.X86.Exe.Thread.FriProverElf` (`friProverElf_valid`, `friProverElf_seccomp_and_zeroize`,
     `friProverElf_leafKernels_certified`, `friProverElf_trailer_integrity`, plus supporting facts).
2. **Static `ELF64 || E9 09 [0x00, 0x06]` (`fpContract = 0x00`, `seccompEnabled = true`) Inspection:**
   - Emits BOTH KAT (`mode = 1`) and OS-entropy (`mode = 0`) standalone zero-libc static x86-64
     `cryptix-fri-prover` binaries via `emitFriProverElf`.
   - Verifies `Exe.Cert.extractTrailer` and `BinaryCert.verifyUnifiedCertAgainstElfV1` on BOTH.
   - Inspects with `file`, `readelf -h -l -S` (`PT_INTERP = 0`, `PT_DYNAMIC = 0`, `.ix.cert`,
     `.rodata` at `0x08000000`, RW shared arena at `0x018000000000`), and `objdump -D -b binary`
     on `friWorkerText` (zero `(bad)`, AVX-512 `vmovdqu64`/`vpaddq`/`vpxorq`/`vprorq`/`vpmullq`/
     `vpbroadcastq`/`vpsubq`/`vzeroupper`/`ret` present).
3. **LIVE Xeon Multi-Thread Execution (`nThreads ∈ {1, 2, 4}`):**
   - KAT mode (`mode = 1`) transparent `v7` (`F9 00 00 06`) and hiding `v7-zk` (`F9 02 00 06`):
     asserts `1T == 2T == 4T` **bit-identical** proof bytes, **0 bit diffs** against pure-Lean
     `proveFriRef`, AND accepted by `verifyFriOutputRef` (while cross-mode verifier rejects!).
   - OS-entropy mode (`mode = 0`, live `AT_RANDOM || getrandom` mixed via
     `BLAKE2b-512("ix/v7zk/seedmix\0")`) hiding `v7-zk` (`F9 02 00 06`):
     executes multiple independent live runs across `nThreads ∈ {1, 2, 4}`, confirming every
     run produces distinct randomized commitment roots, OOD claims, and proof bytes that ALL
     verify cleanly!
4. **Fail-Closed Negative Controls:**
   - Tampered proof bytes (root, claimed OOD value, WireV7 header, proof body, trailing byte,
     truncated proof) rejected on BOTH `v7` and `v7-zk`.
   - Tampered ELF `.text` byte rejected by `verifyUnifiedCertAgainstElfV1` and `Exe.Cert.checkTrailer`.
   - Tampered `0xCC` RX page-tail sled rejected by `verifyUnifiedCertAgainstElfV1` and `checkTrailer`.
   - Tampered worker `.o` `.text` rejected by `ELF.check`.
   - Missing `AT_RANDOM` in synthetic `auxv` exits `78` (`ProverMessage.seedErr.status`).
   - Post-seccomp `getrandom (318)` killed with `SIGSYS (159)`, while `FUTEX_WAKE_PRIVATE (129)` exits `0`.
-/

set_option autoImplicit false

namespace IxCCTests.Exe.FriProverElfTests

open IxCC.Crypto.B2M16
open IxCC.Recheck.BinaryCert
open IxCC.Sys.Thread.Syscall
open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.ThreadShell
open IxCC.X86.Exe.Thread.ProverShell
open IxCC.X86.Exe.Thread.FriProverElf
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
  `IxCC.X86.Exe.Thread.FriProverElf.friRodata_size,
  `IxCC.X86.Exe.Thread.FriProverElf.friWorkerTextList_length,
  `IxCC.X86.Exe.Thread.FriProverElf.friWorkerEntryOff_eq,
  `IxCC.X86.Exe.Thread.FriProverElf.friBlake2bLeafOff_eq,
  `IxCC.X86.Exe.Thread.FriProverElf.friGoldilocksLeafOff_eq,
  `IxCC.X86.Exe.Thread.FriProverElf.friClaimRoot_size,
  `IxCC.X86.Exe.Thread.FriProverElf.friProverConfig_check,
  `IxCC.X86.Exe.Thread.FriProverElf.mkFriUnifiedCert_wf,
  `IxCC.X86.Exe.Thread.FriProverElf.friProverElf_valid,
  `IxCC.X86.Exe.Thread.FriProverElf.friProverElf_seccomp_and_zeroize,
  `IxCC.X86.Exe.Thread.FriProverElf.friProverElf_leafKernels_certified,
  `IxCC.X86.Exe.Thread.FriProverElf.friProverElf_trailer_integrity,
  `IxCC.X86.Exe.Thread.FriProverElf.friZkSeed_fail_closed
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
  if h : idx < bs.size then
    bs.set idx (bs[idx] ^^^ mask)
  else bs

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

private def timeVerify (zk : Bool) (raw : ByteArray) : IO (Except String FriVerifyReport × Nat) := do
  let t0 ← IO.monoNanosNow
  let res := verifyFriOutputRef zk raw
  let t1 ← IO.monoNanosNow
  return (res, (t1 - t0) / 1000)

private def hexPrefix (bs : ByteArray) (n : Nat := 8) : String :=
  let m := min n bs.size
  String.ofList <| (List.range m).flatMap fun i =>
    let b := bs.get! i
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
    provenance := friWorkerProvenance
  }).mapError fun _ => "ELF.write minimal worker failed"

/-- Standalone `ProverShell` negative-control ELF linking the REAL `friWorkerObjBytes`
whose startup zeroes `[ctrlBase + proverSeedOff .. +112)` before entering `cx_worker`.
Under `P1-2`, invoking `zkFlag = 1` across `1T` and `4T` MUST fail closed with exit code `68`
(`ProverMessage.trap.status`), `0` bytes `stdout`, and zero barrier deadlock! -/
private def buildZeroSeedFriControlElf : Except String ByteArray := do
  let cfg := friProverConfig true
  let sh (dataAddr : Nat) : Shell.Program :=
    let baseProg := proverShell { arity := 3, root := "cx_worker", config := cfg, data := dataAddr }
    { blocks := baseProg.blocks.set! PB.seedKatCopy
        { instructions := zeroizeSeedInstrs, terminator := .jump (UInt32.ofNat PB.prctl) } }
  let fr : Frame := {
    data := proverDataBytes 3 cfg.deterministicSeed?
    code := sh
    exports := [initSymbol, "cx_worker"]
    segments := cfg.segments
  }
  let c ← (writeThreadForWith fr friWorkerObjBytes none).mapError fun e =>
    s!"zero-seed FRI control failed: {e.render}"
  return c.bytes

/-- Standalone `ProverShell` negative-control ELF whose synthetic `auxv` omits `AT_RANDOM (25)`.
Must fail closed with exit code `78` (`ProverMessage.seedErr.status`). -/
private def buildMissingAtRandomControlElf : Except String ByteArray := do
  let movI (r : GPR) (v : Nat) : Shell.Instr := .instr (IxCC.X86.Instr.mov .w64 r (.imm (UInt64.ofNat v)))
  let st (b : GPR) (disp : Nat) (s : GPR) : Shell.Instr :=
    .instr (IxCC.X86.Instr.store .w64 { base := some b, displacement := UInt32.ofNat disp } s)
  let obj ← buildMinimalWorkerObj
  let cfg := friProverConfig false
  let sh (dataAddr : Nat) : Shell.Program :=
    let baseProg := proverShell { arity := 3, root := "cx_worker", config := cfg, data := dataAddr }
    let synthStack : Array Shell.Instr := #[
      .callExport mxcsrInitSymbol,
      movI .r15 (ctrlBase + 1024),
      movI .rax 0, st .r15 0 .rax,     -- argc = 0
      st .r15 8 .rax,                  -- argv[0] = NULL
      st .r15 16 .rax,                 -- envp[0] = NULL
      movI .rax 6, st .r15 24 .rax,    -- auxv[0].a_type = AT_PAGESZ (6)
      movI .rax 4096, st .r15 32 .rax, -- auxv[0].a_val  = 4096
      movI .rax 0, st .r15 40 .rax,    -- auxv[1].a_type = AT_NULL (0)
      st .r15 48 .rax                  -- auxv[1].a_val  = 0
    ]
    { blocks := baseProg.blocks.set! 0
        { instructions := synthStack, terminator := .jump (UInt32.ofNat PB.seedAuxvInit) } }
  let fr : Frame := {
    data := proverDataBytes 3 none
    code := sh
    exports := [initSymbol, "cx_worker"]
    segments := cfg.segments
  }
  let c ← (writeThreadForWith fr obj none).mapError fun e => s!"missing AT_RANDOM control failed: {e.render}"
  return c.bytes

/-- Standalone `ProverShell` seccomp negative-control ELF installing exact `proverSeccompBpf`
and then invoking either `getrandom (318)` (`probeGetrandom = true` -> killed with `SIGSYS = 159`)
or `FUTEX_WAKE_PRIVATE (129)` (`probeGetrandom = false` -> allowed, `exit = 0`). -/
private def buildPostSeccompControlElf (probeGetrandom : Bool) : Except String ByteArray := do
  let movI (r : GPR) (v : Nat) : Shell.Instr := .instr (IxCC.X86.Instr.mov .w64 r (.imm (UInt64.ofNat v)))
  let obj ← buildMinimalWorkerObj
  let probeInstrs : Array Shell.Instr :=
    if probeGetrandom then
      #[movI .rdi dataBase, movI .rsi 16, movI .rdx 0, movI .rax nrGetrandom, .syscall,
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
    data := proverDataBytes 3 none
    code := sh
    exports := []
    segments := [(dataBase, 0x10000)]
  }
  let c ← (writeFor fr obj).mapError fun e => s!"post-seccomp control failed: {e.render}"
  return c.bytes

/-! ## Part 3: Full Live Xeon Verification & Negative Control Suite -/

private def checkEmittedCert (failures : IO.Ref Nat) (tag : String) {katMode : Bool}
    (e : EmittedFriProverElf katMode) : IO Unit := do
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
          checkCond failures s!"{tag}_claimRoot_match" (cert.payload.publicPropertyClaim == friClaimRoot)
            "publicPropertyClaim mismatch"
          checkCond failures s!"{tag}_seccomp_enabled" cert.payload.bounds.seccompEnabled
            "seccompEnabled=false"

def runAll : IO UInt32 := do
  let failures ← IO.mkRef 0
  IO.println "=== cryptix-fri-prover Standalone Zero-Rust Static x86-64 ELF64 || E9 09 Suite ==="

  -- 1. Emit BOTH KAT (mode=1) and OS-entropy (mode=0) static ELF64 || E9 09 binaries
  let eKat ← match emitFriProverElf true with
    | .ok e => pure e
    | .error msg =>
        IO.eprintln s!"FATAL: emitFriProverElf true failed: {msg}"
        return 1
  let eOs ← match emitFriProverElf false with
    | .ok e => pure e
    | .error msg =>
        IO.eprintln s!"FATAL: emitFriProverElf false failed: {msg}"
        return 1

  IO.println s!"[emit] worker.o={friWorkerObjBytes.size} B (.text={friWorkerText.size} B, .rodata={friRodata.size} B, 64 B B2M16 provenance)"
  IO.println s!"[emit] KAT (mode=1): core={eKat.coreBytes.size} B, E9 09={eKat.e909Bytes.size} B, full ELF64||E909={eKat.fullElfBytes.size} B"
  IO.println s!"[emit] OS  (mode=0): core={eOs.coreBytes.size} B, E9 09={eOs.e909Bytes.size} B, full ELF64||E909={eOs.fullElfBytes.size} B"

  -- 2. Verify E9 09 [0x00, 0x06] trailer & core hash binding on BOTH KAT and OS-entropy ELFs
  checkEmittedCert failures "kat" eKat
  checkEmittedCert failures "os" eOs

  -- 2b. P1-2 Lean API fail-closed negative controls (empty, < 32B, and all-zero 32B prefix rejected!)
  for (lbl, badSeed) in ([
      ("empty", ByteArray.empty),
      ("4B", ⟨#[1, 2, 3, 4]⟩),
      ("16B", ⟨Array.replicate 16 0xAA⟩),
      ("31B", ⟨Array.replicate 31 0x5A⟩),
      ("zero32B", ⟨Array.replicate 32 0x00⟩),
      ("zero32B_prefix_64B", ⟨Array.replicate 32 0x00 ++ Array.replicate 32 0xFF⟩)
    ] : List (String × ByteArray)) do
    checkCond failures s!"p1_2_validate_{lbl}" (!(validateFriZkSeed badSeed).isOk)
      s!"validateFriZkSeed accepted invalid seed ({lbl})"
    checkCond failures s!"p1_2_csprng_init_{lbl}" ((RefCsprng.init badSeed).isNone)
      s!"RefCsprng.init accepted invalid seed ({lbl})"
    checkCond failures s!"p1_2_proveFriRef_zk_{lbl}" ((proveFriRef true badSeed).isNone)
      s!"proveFriRef true accepted invalid seed ({lbl})"
    checkCond failures s!"p1_2_emitWithSeed_{lbl}" (!(emitFriProverElfWithSeed badSeed).isOk)
      s!"emitFriProverElfWithSeed accepted invalid seed ({lbl})"

  -- 3. Write binaries + worker .text to temp dir and inspect via file / readelf / objdump
  let workDir : FilePath := "/tmp/ixcc-fri-prover-elf-tests"
  IO.FS.createDirAll workDir
  let katExe := workDir / "cryptix-fri-prover-kat"
  let osExe := workDir / "cryptix-fri-prover-os"
  let textPath := workDir / "fri_worker.text.bin"
  let outPath := workDir / "stdout.bin"
  IO.FS.writeBinFile katExe eKat.fullElfBytes
  IO.FS.writeBinFile osExe eOs.fullElfBytes
  IO.FS.writeBinFile textPath friWorkerText
  let chmodOut ← IO.Process.output { cmd := "chmod", args := #["+x", katExe.toString, osExe.toString] }
  checkCond failures "chmod" (chmodOut.exitCode == 0) chmodOut.stderr

  -- Disassemble friWorkerText: zero (bad), both AVX-512 leaf kernels present
  let objdumpOut ← IO.Process.output {
    cmd := "objdump"
    args := #["-D", "-b", "binary", "-m", "i386:x86-64", "-M", "intel", textPath.toString]
  }
  checkCond failures "objdump_rc" (objdumpOut.exitCode == 0) objdumpOut.stderr
  checkCond failures "objdump_no_bad" (!hasSubstr objdumpOut.stdout "(bad)") "found (bad) instruction"
  for m in (["vmovdqu64", "vpaddq", "vpxorq", "vprorq", "vpmullq", "vpbroadcastq", "vpsubq", "vzeroupper", "ret"] : List String) do
    checkCond failures s!"objdump_has_{m}" (hasSubstr objdumpOut.stdout m) s!"missing {m}"

  -- Inspect both static ELF64 binaries via `file` and `readelf`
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

  -- 4. Pure-Lean reference proofs (`proveFriRef`) for exact bit-for-bit parity checks
  let refV7 ← match proveFriRef false friKatMixedSeed64 with
    | some bs => pure bs
    | none =>
        IO.eprintln "FATAL: proveFriRef false failed"
        return 1
  let refZk ← match proveFriRef true friKatMixedSeed64 with
    | some bs => pure bs
    | none =>
        IO.eprintln "FATAL: proveFriRef true failed"
        return 1
  let (refV7Ver, refV7VerUs) ← timeVerify false refV7
  let (refZkVer, refZkVerUs) ← timeVerify true refZk
  checkCond failures "ref_v7_verify" refV7Ver.isOk s!"{refV7Ver.isOk}"
  checkCond failures "ref_zk_verify" refZkVer.isOk s!"{refZkVer.isOk}"
  IO.println s!"[ref] pure-Lean v7={refV7.size} B (verify {refV7VerUs} us), v7-zk={refZk.size} B (verify {refZkVerUs} us)"

  -- 5. LIVE Xeon Multi-Thread Execution: KAT mode (mode=1) across nThreads ∈ {1, 2, 4}
  let mut katV7Base : Option ByteArray := none
  let mut katZkBase : Option ByteArray := none
  for nt in ([1, 2, 4] : List Nat) do
    -- 5a. Transparent v7 (zkFlag = 0, F9 00 00 06)
    let (rc0, out0, err0, proveUs0) ← runElfBin katExe #[toString nt, "0"] outPath
    let (ver0, verUs0) ← timeVerify false out0
    let crossRej0 := !(verifyFriOutputRef true out0).isOk
    checkCond failures s!"live_kat_v7_{nt}T_rc" (rc0 == 0) s!"exit={rc0} stderr={err0}"
    checkCond failures s!"live_kat_v7_{nt}T_wireHdr"
      (out0.extract friClaimsHeaderBytes (friClaimsHeaderBytes + 4) == ⟨#[0xF9, 0x00, 0x00, 0x06]⟩)
      "unexpected WireV7 header"
    checkCond failures s!"live_kat_v7_{nt}T_eq_ref" (out0 == refV7)
      s!"got {out0.size} B != ref {refV7.size} B"
    checkCond failures s!"live_kat_v7_{nt}T_verify" (ver0.isOk && crossRej0)
      s!"ver={ver0.isOk} crossRej={crossRej0}"
    match katV7Base with
    | none => katV7Base := some out0
    | some b => checkCond failures s!"live_kat_v7_{nt}T_eq_1T" (out0 == b) "multi-thread bit diff"

    -- 5b. Hiding v7-zk (zkFlag = 1, F9 02 00 06)
    let (rc1, out1, err1, proveUs1) ← runElfBin katExe #[toString nt, "1"] outPath
    let (ver1, verUs1) ← timeVerify true out1
    let crossRej1 := !(verifyFriOutputRef false out1).isOk
    checkCond failures s!"live_kat_zk_{nt}T_rc" (rc1 == 0) s!"exit={rc1} stderr={err1}"
    checkCond failures s!"live_kat_zk_{nt}T_wireHdr"
      (out1.extract friClaimsHeaderBytes (friClaimsHeaderBytes + 4) == ⟨#[0xF9, 0x02, 0x00, 0x06]⟩)
      "unexpected WireV7Zk header"
    checkCond failures s!"live_kat_zk_{nt}T_eq_ref" (out1 == refZk)
      s!"got {out1.size} B != ref {refZk.size} B"
    checkCond failures s!"live_kat_zk_{nt}T_verify" (ver1.isOk && crossRej1)
      s!"ver={ver1.isOk} crossRej={crossRej1}"
    match katZkBase with
    | none => katZkBase := some out1
    | some b => checkCond failures s!"live_kat_zk_{nt}T_eq_1T" (out1 == b) "multi-thread bit diff"

    IO.println s!"[live KAT {nt}T] v7: prove={proveUs0} us verify={verUs0} us ({out0.size} B, 0 diffs) | v7-zk: prove={proveUs1} us verify={verUs1} us ({out1.size} B, 0 diffs)"

  -- 6. LIVE Xeon Multi-Thread Execution: OS-entropy mode (mode=0, AT_RANDOM || getrandom -> BLAKE2b-512)
  for nt in ([1, 2, 4] : List Nat) do
    let (rcA, outA, errA, usA) ← runElfBin osExe #[toString nt, "1"] outPath
    let (rcB, outB, errB, usB) ← runElfBin osExe #[toString nt, "1"] outPath
    let (verA, vUsA) ← timeVerify true outA
    let (verB, vUsB) ← timeVerify true outB
    let rootA := outA.extract 0 64
    let rootB := outB.extract 0 64
    let valsA := outA.extract 64 friClaimsHeaderBytes
    let valsB := outB.extract 64 friClaimsHeaderBytes
    let wireA := outA.extract friClaimsHeaderBytes outA.size
    let wireB := outB.extract friClaimsHeaderBytes outB.size
    checkCond failures s!"live_os_zk_{nt}T_rc" (rcA == 0 && rcB == 0)
      s!"rc=({rcA},{rcB}) err=({errA},{errB})"
    checkCond failures s!"live_os_zk_{nt}T_verify" (verA.isOk && verB.isOk)
      s!"ver=({verA.isOk},{verB.isOk})"
    checkCond failures s!"live_os_zk_{nt}T_crossRej"
      (!(verifyFriOutputRef false outA).isOk && !(verifyFriOutputRef false outB).isOk)
      "v7 verifier accepted v7-zk proof"
    checkCond failures s!"live_os_zk_{nt}T_distinct"
      (rootA != rootB && valsA != valsB && wireA != wireB && outA != refZk && outB != refZk)
      "two live OS-entropy runs collided or matched KAT!"
    IO.println s!"[live OS  {nt}T] runA={usA} us (v={vUsA} us, root={hexPrefix rootA}..), runB={usB} us (v={vUsB} us, root={hexPrefix rootB}..), distinct=true"

  -- 7. Fail-Closed Negative Controls
  -- 7a. Tampered proof bytes rejected on BOTH v7 and v7-zk live outputs
  let liveV7 := katV7Base.getD refV7
  let liveZk := katZkBase.getD refZk
  for (lbl, zk, bs) in ([("v7", false, liveV7), ("zk", true, liveZk)] : List (String × Bool × ByteArray)) do
    for (tLbl, off) in ([("root", 0), ("oodVal", 64), ("wireHdr", friClaimsHeaderBytes + 1),
                         ("bodyEarly", friClaimsHeaderBytes + 96), ("bodyMid", bs.size / 2),
                         ("bodyTail", bs.size - 16)] : List (String × Nat)) do
      let bad := flipBit bs off 0x01
      checkCond failures s!"neg_tamper_{lbl}_{tLbl}" (!(verifyFriOutputRef zk bad).isOk)
        s!"tampered {lbl} proof at offset {off} was ACCEPTED!"
    checkCond failures s!"neg_trailing_{lbl}" (!(verifyFriOutputRef zk (bs.push 0x00)).isOk)
      s!"trailing byte on {lbl} proof was ACCEPTED!"
    checkCond failures s!"neg_trunc_{lbl}" (!(verifyFriOutputRef zk (bs.extract 0 (bs.size - 1))).isOk)
      s!"truncated {lbl} proof was ACCEPTED!"

  -- 7b. Tampered ELF `.text` byte rejected by BOTH verifyUnifiedCertAgainstElfV1 and checkTrailer
  let tamText := flipBit eKat.fullElfBytes 0x1000 0x01
  checkCond failures "neg_tamper_elf_text_cert"
    (!(verifyUnifiedCertAgainstElfV1 tamText eKat.coreBytes.size eKat.e909Bytes).isOk)
    "tampered ELF .text was ACCEPTED by verifyUnifiedCertAgainstElfV1"
  checkCond failures "neg_tamper_elf_text_trailer"
    (!(Exe.Cert.checkTrailer eKat.coreBytes eKat.e909Bytes tamText))
    "tampered ELF .text was ACCEPTED by Exe.Cert.checkTrailer"

  -- 7c. Tampered `0xCC` RX page-tail sled rejected
  let sledOff := eKat.coreBytes.size
  let tamSled := if h : sledOff < eKat.fullElfBytes.size then eKat.fullElfBytes.set sledOff 0x90 else eKat.fullElfBytes
  checkCond failures "neg_tamper_sled_cert"
    (!(verifyUnifiedCertAgainstElfV1 tamSled eKat.coreBytes.size eKat.e909Bytes).isOk)
    "tampered 0xCC sled was ACCEPTED by verifyUnifiedCertAgainstElfV1"
  checkCond failures "neg_tamper_sled_trailer"
    (!(Exe.Cert.checkTrailer eKat.coreBytes eKat.e909Bytes tamSled))
    "tampered 0xCC sled was ACCEPTED by Exe.Cert.checkTrailer"

  -- 7d. Tampered worker `.o` `.text` rejected by `ELF.check`
  let tamWorker := flipBit friWorkerObjBytes 80 0x01
  checkCond failures "neg_tamper_worker_obj" (!ELF.check friWorkerObjInput tamWorker)
    "tampered worker.o was ACCEPTED by ELF.check"

  -- 7e. Missing `AT_RANDOM` in synthetic `auxv` exits `78` (`ProverMessage.seedErr.status`)
  let noAtBytes ← IO.ofExcept buildMissingAtRandomControlElf
  let noAtExe := workDir / "neg_missing_at_random"
  IO.FS.writeBinFile noAtExe noAtBytes
  let _ ← IO.Process.output { cmd := "chmod", args := #["+x", noAtExe.toString] }
  let noAtOut ← IO.Process.output { cmd := noAtExe.toString, args := #[] }
  checkCond failures "neg_missing_at_random_exit78"
    (noAtOut.exitCode == 78 && !noAtOut.stderr.isEmpty)
    s!"expected exit=78, got exit={noAtOut.exitCode} stderr={noAtOut.stderr}"

  -- 7f. Post-seccomp `getrandom (318)` killed with `SIGSYS (159)` & `FUTEX_WAKE_PRIVATE (129)` allowed (`exit = 0`)
  let killGrBytes ← IO.ofExcept (buildPostSeccompControlElf true)
  let killGrExe := workDir / "neg_seccomp_getrandom"
  IO.FS.writeBinFile killGrExe killGrBytes
  let _ ← IO.Process.output { cmd := "chmod", args := #["+x", killGrExe.toString] }
  let grOut ← IO.Process.output { cmd := killGrExe.toString, args := #[] }
  checkCond failures "neg_post_seccomp_getrandom_sigsys159" (grOut.exitCode == 159)
    s!"expected SIGSYS (159), got exit={grOut.exitCode}"

  let allowWakeBytes ← IO.ofExcept (buildPostSeccompControlElf false)
  let allowWakeExe := workDir / "ctrl_seccomp_futex_wake"
  IO.FS.writeBinFile allowWakeExe allowWakeBytes
  let _ ← IO.Process.output { cmd := "chmod", args := #["+x", allowWakeExe.toString] }
  let wkOut ← IO.Process.output { cmd := allowWakeExe.toString, args := #[] }
  checkCond failures "ctrl_post_seccomp_futex_wake_ok" (wkOut.exitCode == 0)
    s!"expected exit=0, got exit={wkOut.exitCode} stderr={wkOut.stderr}"

  -- 7g. LIVE Xeon runtime P1-2 all-zero 32B ZK seed fail-closed rejection (1T & 4T, zero barrier deadlock!)
  let zeroSeedBytes ← IO.ofExcept buildZeroSeedFriControlElf
  let zeroSeedExe := workDir / "neg_fri_zero_zk_seed"
  IO.FS.writeBinFile zeroSeedExe zeroSeedBytes
  let _ ← IO.Process.output { cmd := "chmod", args := #["+x", zeroSeedExe.toString] }
  for nt in ([1, 4] : List Nat) do
    let (rcZ, outZ, errZ, _) ← runElfBin zeroSeedExe #[toString nt, "1"] outPath
    checkCond failures s!"neg_live_zero_zkSeed_{nt}T"
      (rcZ == 68 && outZ.size == 0 && !errZ.isEmpty)
      s!"expected exit=68 & 0B stdout, got exit={rcZ} stdout={outZ.size} B stderr={errZ}"
  -- Transparent mode (zkFlag = 0) with zero seed still succeeds cleanly
  let (rcZt, outZt, errZt, _) ← runElfBin zeroSeedExe #["2", "0"] outPath
  checkCond failures "ctrl_live_zero_seed_transparent_ok"
    (rcZt == 0 && outZt == refV7)
    s!"transparent mode failed with zero seed: rc={rcZt} err={errZt}"

  let nFail ← failures.get
  if nFail == 0 then
    IO.println "PASS: FriProverElfTests (ALL static ELF64 || E9 09 checks, objdump 0 bad + AVX-512 kernels, LIVE Xeon 1T/2T/4T KAT v7 & v7-zk 0-bit-diff parity, LIVE OS-entropy AT_RANDOM||getrandom randomized v7-zk proofs, and ALL fail-closed negative controls [tamper/sled/AT_RANDOM=78/seccomp-SIGSYS=159] PASSED!)"
    return 0
  else
    IO.eprintln s!"FAIL: FriProverElfTests ({nFail} failures)"
    return 1

end IxCCTests.Exe.FriProverElfTests

def main : IO UInt32 := IxCCTests.Exe.FriProverElfTests.runAll
