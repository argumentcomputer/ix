/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import Lean
import IxCC.X86.Exe.Thread.IxckNativeElf

/-!
# `IxCCTests.Exe.IxckNativeElfTests`: Live Xeon Zero-C `IxckNativeElf` E2E & Benchmark Suite

Verifies `IxCC.X86.Exe.Thread.IxckNativeElf` end-to-end on real Linux x86-64 AVX-512 hardware:

1. **Compile-Time Programmatic `Lean.collectAxioms` Fences:**
   - Strictly `⊆ [propext, Classical.choice, Quot.sound]` on every certified theorem in
     `IxCC.X86.Exe.Thread.IxckNativeElf` (`ixckNativeElf_valid`,
     `ixckNativeElf_seccomp_and_seal`, `ixckNativeElf_b2m16_leaf_certified`,
     `ixckNativeElf_trailer_integrity`, plus supporting lemmas).
2. **Static `file` / `readelf` / `objdump` Inspection of Emitted Zero-C `ELF64 || E9 09`:**
   - Zero C, zero `pthread`, zero `glibc`, `PT_INTERP = 0`, `PT_DYNAMIC = 0`, `.ix.cert`,
     `env_region` at `0x018000000000`, `0` `(bad)` in BOTH shell+stubs AND combined `.text`,
     `lock xadd` (`F0 48 0F C1 07`), `ldmxcsr`, and AVX-512 EVEX `vprorq`/`vpaddq`/`vpxorq`!
3. **AVX-512 8-Way `B2M16` KAT Parity & 1-Bit Tamper Rejection:**
   - Exact bit-for-bit parity between embedded `fn_b2m16_root` (running verbatim `8,880 B`
     `blake2b512_compress_8way_zmm`) and pure-Lean `IxCC.Crypto.B2M16.root` across every
     block/chunk/8-way boundary (`1 B` .. `300 KiB`, including exact `16 KiB` and `128 KiB`!).
   - 100% fail-closed rejection (`exit = 1`) on every 1-bit flip in `CFKA` header, digest, or payload!
4. **Built-In 7-Root Ref Kernel Live Xeon Verification (`1T, 4T, 8T, 16T, 32T`):**
   - Exact multi-chunk `CFKA` checking (`totalTasks = 0` auto-detect AND explicit count);
   - Adversarial invalid declaration (`cfSelfTestChunk 0`, 136 B, 64 B `B2M16` addr) rejected (`exit = 1`);
   - Rogue `env_region` write killed by hardware **`SIGSEGV` (`exit = 139`)** on `1T` & `4T`;
   - Post-seccomp `mprotect(10)` & `openat(257)` killed by seccomp **`SIGSYS` (`exit = 159`)** on `1T` & `4T`;
   - `.text`, `0xCC`-sled, `E9 09` trailer, and worker `.o` tamper all rejected fail-closed.
5. **Live `32T` Zero-C Parallel AVX-512 `B2M16` Throughput Benchmark (`1T, 8T, 16T, 32T`):**
   - Exact `1T == 8T == 16T == 32T` XOR parity + live `GiB/s` measurement.
6. **Real `IxCC`-Compiled `ixck_native.o` Live Xeon E2E & Benchmarks (`IXCK_NATIVE_OBJ` / `IXCK_WORKLOADS`):**
   - Links the real `~6.1 MiB` ZFC-sound `ixck_native.o` into a standalone zero-C static `ELF64 || E9 09`
     executable, verifies valid + adversarial self-test + 1-bit `CFKA` tamper controls, and benchmarks
     real 64 B `B2M16` workloads (`Fib`, `Rbmap`, `SumLoop`, `Init`) at `1T, 8T, 16T, 32T`!
-/

set_option autoImplicit false

namespace IxCCTests.Exe.IxckNativeElfTests

open IxCC.Crypto.B2M16
open IxCC.Recheck.BinaryCert
open IxCC.Sys.Thread.Syscall
open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.ThreadShell
open IxCC.X86.Exe.Thread.IxckShell
open IxCC.X86.Exe.Thread.IxckNativeElf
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
  `IxCC.X86.Exe.Thread.IxckNativeElf.wrapCfka_size,
  `IxCC.X86.Exe.Thread.IxckNativeElf.prodConfig32_check,
  `IxCC.X86.Exe.Thread.IxckNativeElf.compactConfig32_check,
  `IxCC.X86.Exe.Thread.IxckNativeElf.refConfig4_check,
  `IxCC.X86.Exe.Thread.IxckNativeElf.ixckNativeClaimRoot_size,
  `IxCC.X86.Exe.Thread.IxckNativeElf.nopPadTo16_length,
  `IxCC.X86.Exe.Thread.IxckNativeElf.mkIxckNativeUnifiedCert_wf,
  `IxCC.X86.Exe.Thread.IxckNativeElf.ixckNativeElf_valid,
  `IxCC.X86.Exe.Thread.IxckNativeElf.ixckNativeElf_seccomp_and_seal,
  `IxCC.X86.Exe.Thread.IxckNativeElf.ixckNativeElf_b2m16_leaf_certified,
  `IxCC.X86.Exe.Thread.IxckNativeElf.ixckNativeElf_trailer_integrity
]

end CompileTimeFences

/-! ## Part 2: Pure Helpers, 64 B `B2M16` `CFK1`/`CFKC` Fixtures & Rogue-Kernel Builders -/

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

private def pushBytes (a : ByteArray) (bs : List UInt8) : ByteArray :=
  a ++ ⟨bs.toArray⟩

private def le32Bytes (n : Nat) : ByteArray :=
  ⟨#[UInt8.ofNat (n % 256), UInt8.ofNat ((n / 256) % 256),
     UInt8.ofNat ((n / 65536) % 256), UInt8.ofNat ((n / 16777216) % 256)]⟩

private def le64Bytes (w : UInt64) : ByteArray :=
  ⟨#[w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8,
     (w >>> 32).toUInt8, (w >>> 40).toUInt8, (w >>> 48).toUInt8, (w >>> 56).toUInt8]⟩

private def wordsToBytes (ws : Array UInt32) : ByteArray :=
  ws.foldl (fun acc w => pushWord32 acc w) (ByteArray.emptyWithCapacity (ws.size * 4))

/-- Exact 64 B `B2M16` valid `CFK1` fixture matching `Ix.Kernel.cfSelfTestChunk 1` word-for-word
(52 words / 208 B): mode=2 `polyId : ∀ (A : Prop), A → A := λ A x, x`. -/
private def validSelfTestCfk1 : ByteArray :=
  wordsToBytes #[
    0x314B4643, 1, 1, 1, 0, 7,
    2, 0, 0, 0, 0, 1, 6, 1,
    2, 0, 6, 0, 3, 0, 5, 1,
    1, 0, 5, 0, 5, 0, 0, 0,
    2, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 4, 6, 1
  ]

/-- Exact 64 B `B2M16` adversarial invalid `CFK1` fixture matching `Ix.Kernel.cfSelfTestChunk 0`
word-for-word (34 words / 136 B): mode=1 ill-typed `Prop : Prop := Prop` (`Sort 0 : Sort 0`). -/
private def invalidSelfTestCfk1 : ByteArray :=
  wordsToBytes #[
    0x314B4643, 1, 1, 1, 0, 1,
    2, 0, 0, 0, 1, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 1, 0, 0
  ]

/-- Build a multi-chunk `CFKC` container holding `n` copies of `chunk`. -/
private def buildCfkcContainer (chunk : ByteArray) (n : Nat) : ByteArray :=
  let hdr := pushWord32 (pushWord32 (ByteArray.emptyWithCapacity (8 + n * (4 + chunk.size))) cfkcMagic) n.toUInt32
  let frame := pushWord32 (ByteArray.emptyWithCapacity (4 + chunk.size)) chunk.size.toUInt32 ++ chunk
  (List.range n).foldl (fun acc _ => acc ++ frame) hdr

/-- Deterministic non-trivial test buffer of exact length `n` bytes (for AVX-512 `B2M16` KATs). -/
private def mkDetBytes (n : Nat) : ByteArray := Id.run do
  let mut arr := Array.emptyWithCapacity n
  for i in [:n] do
    let v : UInt8 := UInt8.ofNat (((i * 131) + (i / 257) * 37 + 0x5A) % 256)
    arr := arr.push v
  return ⟨arr⟩

/-- Build a minimal 7-root negative-control kernel `.o` whose `cx_native_check_batch_cached.placed`
performs either:
- `kind = 0`: rogue 1-byte write to sealed `PROT_READ` `env_region` (`[rsi] = 0x5A`) → MUST `SIGSEGV (139)`!
- `kind = 1`: rogue post-seccomp `SYS_mprotect (10)` → MUST `SIGSYS (159)`!
- `kind = 2`: rogue post-seccomp `SYS_openat (257)` → MUST `SIGSYS (159)`! -/
private def buildRogueNativeKernelObj (kind : Nat) : Except String ByteArray := do
  let mut code : ByteArray := ByteArray.empty
  -- cx_init(rdi=region, rsi=size, rdx=budget)
  let initOff := code.size
  code := pushBytes code [0x48, 0x89, 0x57, 0x10]                                  -- mov [rdi+16], rdx
  code := pushBytes code [0x48, 0x8D, 0x87] ++ le32Bytes 128                       -- lea rax, [rdi+128]
  code := pushBytes code [0x48, 0x89, 0x47, 0x18]                                  -- mov [rdi+24], rax
  code := pushBytes code [0x31, 0xC0, 0xC3]                                        -- xor eax, eax; ret
  -- cx_native_env_empty.placed: allocate 1-cell env at [rdi+128] (rc=1, scan=0)
  let emptyOff := code.size
  code := pushBytes code [0x48, 0x8D, 0x97] ++ le32Bytes 128                       -- lea rdx, [rdi+128]
  code := pushBytes code [0x48, 0xB8] ++ le64Bytes 0x0000000100000000              -- movabs rax, rc=1,scan=0
  code := pushBytes code [0x48, 0x89, 0x02, 0x31, 0xC0, 0xC3]                      -- mov [rdx], rax; xor eax,eax; ret
  -- cx_native_env_add_batch.placed: return existing env_word (rsi) unchanged
  let addOff := code.size
  code := pushBytes code [0x48, 0x89, 0xF2, 0x31, 0xC0, 0xC3]                      -- mov rdx, rsi; xor eax,eax; ret
  -- cx_native_env_task_count.placed: return tag(1) = 3
  let tcOff := code.size
  code := pushBytes code [0xBA, 0x03, 0x00, 0x00, 0x00, 0x31, 0xC0, 0xC3]          -- mov edx, 3; xor eax,eax; ret
  -- cx_native_worker_cache_empty.placed: return tag(0) = 1
  let cacheOff := code.size
  code := pushBytes code [0xBA, 0x01, 0x00, 0x00, 0x00, 0x31, 0xC0, 0xC3]          -- mov edx, 1; xor eax,eax; ret
  -- cx_native_check_batch_cached.placed: ROGUE ACTION!
  let chkOff := code.size
  if kind == 0 then
    -- Rogue 1-byte write to sealed PROT_READ env_region ([rsi]) -> MUST SIGSEGV (139)!
    code := pushBytes code [0xC6, 0x06, 0x5A, 0x31, 0xC0, 0xBA, 0x03, 0x00, 0x00, 0x00, 0xC3]
  else
    let nr := if kind == 1 then nrMprotect else nrOpenat
    -- Rogue post-seccomp syscall -> MUST SIGSYS (159)!
    code := pushBytes code [0x48, 0xBF] ++ le64Bytes (UInt64.ofNat ixckEnvRegionBase)
    code := pushBytes code [0xBE] ++ le32Bytes 65536
    code := pushBytes code [0xBA] ++ le32Bytes 3
    code := pushBytes code [0xB8] ++ le32Bytes nr
    code := pushBytes code [0x0F, 0x05]
    code := pushBytes code [0x31, 0xC0, 0xBA, 0x03, 0x00, 0x00, 0x00, 0xC3]
  -- cx_native_self_test.placed
  let stOff := code.size
  code := pushBytes code [0xBA, 0x03, 0x00, 0x00, 0x00, 0x31, 0xC0, 0xC3]

  (ELF.write {
    encoded := {
      text := code
      blockOffsets := #[initOff, emptyOff, addOff, tcOff, cacheOff, chkOff, stOff]
      relocations := #[]
    }
    entryBlock := 0
    exportName := "cx_init"
    exports := [
      ("cx_native_env_empty.placed", 1),
      ("cx_native_env_add_batch.placed", 2),
      ("cx_native_env_task_count.placed", 3),
      ("cx_native_worker_cache_empty.placed", 4),
      ("cx_native_check_batch_cached.placed", 5),
      ("cx_native_self_test.placed", 6)
    ]
    provenance := ixckNativeProvenance
  }).mapError fun _ => "buildRogueNativeKernelObj: ELF.write failed"

private def runTimed (exe : FilePath) (args : Array String) : IO (UInt32 × String × String × Nat) := do
  let t0 ← IO.monoNanosNow
  let out ← IO.Process.output { cmd := exe.toString, args }
  let t1 ← IO.monoNanosNow
  return (out.exitCode, out.stdout.trimAscii.toString, out.stderr, (t1 - t0) / 1000)

private def checkNativeTrailer (failures : IO.Ref Nat) (tag : String) (useLegacyExtract : Bool)
    {cfg : IxckShellConfig} (e : EmittedIxckNativeElf cfg) : IO Unit := do
  match extractTrailerMultiPhdr e.fullElfBytes with
  | .error err => checkCond failures s!"{tag}_extractTrailerMultiPhdr" false err.render
  | .ok (exCoreSz, exCertBytes) =>
      checkCond failures s!"{tag}_coreSz" (exCoreSz == e.coreBytes.size)
        s!"got {exCoreSz}, exp {e.coreBytes.size}"
      checkCond failures s!"{tag}_certBytes" (exCertBytes == e.e909Bytes) "payload mismatch"
      match verifyUnifiedCertAgainstElfV1 e.fullElfBytes exCoreSz exCertBytes with
      | .error msg => checkCond failures s!"{tag}_verifyUnifiedCert" false msg
      | .ok cert =>
          checkCond failures s!"{tag}_fpContract_00"
            (cert.payload.fpContract == .noHwFp && cert.payload.fpContract.toUInt8 == 0x00)
            s!"got {repr cert.payload.fpContract}"
          checkCond failures s!"{tag}_coreRoot_64B" (cert.payload.coreB2m16Root.hash.size == 64)
            s!"size={cert.payload.coreB2m16Root.hash.size}"
          checkCond failures s!"{tag}_claimRoot" (cert.payload.publicPropertyClaim == ixckNativeClaimRoot)
            "publicPropertyClaim mismatch"
          checkCond failures s!"{tag}_isaMask" (cert.payload.isaFeatureMask == ixckNativeIsaMask)
            s!"isaMask={cert.payload.isaFeatureMask}"
          checkCond failures s!"{tag}_seccomp_enabled" cert.payload.bounds.seccompEnabled
            "seccompEnabled=false"
  if useLegacyExtract then
    match Exe.Cert.extractTrailer e.fullElfBytes with
    | .error err => checkCond failures s!"{tag}_legacy_extractTrailer" false err.render
    | .ok (sz, pl) =>
        checkCond failures s!"{tag}_legacy_extractTrailer_eq"
          (sz == e.coreBytes.size && pl == e.e909Bytes) "legacy trailer mismatch"

/-! ## Part 3: Full Live Xeon End-to-End Verification & Benchmarks -/

def runAll : IO UInt32 := do
  let failures ← IO.mkRef 0
  IO.println "=== IxckNativeElf Zero-C Static ELF64 || E9 09 (IxckShell + AVX-512 B2M16 + IxCK) Suite ==="

  let workDir : FilePath := "/tmp/ixcc-ixck-native-elf-tests"
  IO.FS.createDirAll workDir

  -- 1. Emit built-in 7-root reference kernel IxckNativeElf (32T & 4T) + 32T AVX-512 B2M16 bench ELF
  let eRef32 ← IO.ofExcept (emitIxckNativeElf ixckNativeRefKernelObj compactConfig32 true)
  let eRef4  ← IO.ofExcept (emitIxckNativeElf ixckNativeRefKernelObj refConfig4 true)
  let b2mBenchBytes ← IO.ofExcept (emitB2m16BenchElfBytes compactConfig32)

  IO.println s!"[emit] ref32: core={eRef32.coreBytes.size} B, E9 09={eRef32.e909Bytes.size} B, full ELF64||E909={eRef32.fullElfBytes.size} B"
  IO.println s!"[emit] ref4:  core={eRef4.coreBytes.size} B, E9 09={eRef4.e909Bytes.size} B, full ELF64||E909={eRef4.fullElfBytes.size} B"
  IO.println s!"[emit] b2m16-bench32: full ELF64||E909={b2mBenchBytes.size} B"

  checkNativeTrailer failures "ref32" false eRef32
  checkNativeTrailer failures "ref4" true eRef4

  let ref32Exe := workDir / "ixck_native_ref_32t"
  let ref4Exe  := workDir / "ixck_native_ref_4t"
  let b2mExe   := workDir / "ixck_b2m16_bench_32t"
  IO.FS.writeBinFile ref32Exe eRef32.fullElfBytes
  IO.FS.writeBinFile ref4Exe eRef4.fullElfBytes
  IO.FS.writeBinFile b2mExe b2mBenchBytes
  let chmodOut ← IO.Process.output {
    cmd := "chmod", args := #["+x", ref32Exe.toString, ref4Exe.toString, b2mExe.toString]
  }
  checkCond failures "chmod" (chmodOut.exitCode == 0) chmodOut.stderr

  -- 2. Static `file` / `readelf` / `objdump` verification (zero C/pthread/glibc, 0 `(bad)`, AVX-512 + lock xadd + ldmxcsr)
  let fileOut ← IO.Process.output { cmd := "file", args := #[ref32Exe.toString] }
  checkCond failures "file_static_elf64"
    (fileOut.exitCode == 0 && hasSubstr fileOut.stdout "ELF 64-bit" &&
     hasSubstr fileOut.stdout "x86-64" && hasSubstr fileOut.stdout "statically linked")
    s!"unexpected `file`: {fileOut.stdout.trimAscii.toString}"
  IO.println s!"[inspect] file: {fileOut.stdout.trimAscii.toString}"

  let readelfOut ← IO.Process.output { cmd := "readelf", args := #["-h", "-l", "-S", ref32Exe.toString] }
  checkCond failures "readelf_rc" (readelfOut.exitCode == 0) readelfOut.stderr
  checkCond failures "readelf_no_interp" (!hasSubstr readelfOut.stdout "INTERP") "unexpected PT_INTERP"
  checkCond failures "readelf_no_dynamic" (!hasSubstr readelfOut.stdout "DYNAMIC") "unexpected PT_DYNAMIC"
  checkCond failures "readelf_ix_cert" (hasSubstr readelfOut.stdout ".ix.cert") "missing .ix.cert"
  checkCond failures "readelf_env_region" (hasSubstr readelfOut.stdout "0000018000000000")
    "missing env_region at 0x018000000000"

  let p := eRef32.shellCert.checked.plan.placement
  let shellBin := workDir / "ixck_native_shell_stubs.bin"
  IO.FS.writeBinFile shellBin (eRef32.coreBytes.extract p.shellOffset (ixckRxFileSize p))
  let objdumpShell ← IO.Process.output {
    cmd := "objdump", args := #["-D", "-b", "binary", "-m", "i386:x86-64", "-M", "intel", shellBin.toString]
  }
  checkCond failures "objdump_shell_no_bad"
    (objdumpShell.exitCode == 0 && !hasSubstr objdumpShell.stdout "(bad)")
    "found (bad) in shell"
  checkCond failures "objdump_shell_lock_xadd"
    (hasSubstr objdumpShell.stdout "lock xadd" && hasSubstr objdumpShell.stdout "f0 48 0f c1 07")
    "missing lock xadd (F0 48 0F C1 07)"
  checkCond failures "objdump_shell_ldmxcsr" (hasSubstr objdumpShell.stdout "ldmxcsr") "missing ldmxcsr"

  let textBin := workDir / "ixck_native_worker_text.bin"
  IO.FS.writeBinFile textBin (eRef32.coreBytes.extract p.textOffset (p.textOffset + p.textSize))
  let objdumpText ← IO.Process.output {
    cmd := "objdump", args := #["-D", "-b", "binary", "-m", "i386:x86-64", "-M", "intel", textBin.toString]
  }
  checkCond failures "objdump_text_no_bad"
    (objdumpText.exitCode == 0 && !hasSubstr objdumpText.stdout "(bad)")
    "found (bad) in combined worker .text"
  checkCond failures "objdump_text_avx512"
    (hasSubstr objdumpText.stdout "vprorq" && hasSubstr objdumpText.stdout "vpaddq" &&
     hasSubstr objdumpText.stdout "vpxorq" && hasSubstr objdumpText.stdout "vzeroupper")
    "missing AVX-512 EVEX instructions (vprorq/vpaddq/vpxorq/vzeroupper)"
  IO.println "[inspect] readelf: PT_INTERP=0, PT_DYNAMIC=0, .ix.cert=ok, env=0x018000000000 | objdump: 0 (bad), lock xadd + ldmxcsr + AVX-512 EVEX (vprorq/vpaddq/vpxorq/vzeroupper) verified"

  -- 3. Exact AVX-512 `fn_b2m16_root` KAT parity vs pure-Lean `IxCC.Crypto.B2M16.root` across ALL boundaries!
  let katSizes : List Nat :=
    [1, 127, 128, 129, 208, 16383, 16384, 16385, 32768, 49152, 114688, 131072, 131073, 262144, 300000]
  for sz in katSizes do
    let buf := mkDetBytes sz
    let expWord := ((IxCC.Crypto.B2M16.root buf).w0 &&& 0x7FFFFFFF).toNat
    let katPath := workDir / s!"kat_{sz}.bin"
    IO.FS.writeBinFile katPath buf
    let (rc, out, err, _) ← runTimed b2mExe #[katPath.toString, "1", "1", "1", toString sz]
    checkCond failures s!"b2m16_avx512_kat_{sz}" (rc == 0 && out == toString expWord)
      s!"sz={sz}: rc={rc} got='{out}' exp='{expWord}' err='{err}'"
  IO.println s!"[AVX-512 B2M16 KAT] 15/15 sizes ({katSizes.head!} B .. {katSizes.getLast!} B, incl. 16 KiB, 128 KiB 8-way, 128 KiB+1, 256 KiB, 300 KiB) matched pure-Lean B2M16.root bit-for-bit!"

  -- 4. Built-in 7-root ref kernel live Xeon verification (`1T, 4T, 8T, 16T, 32T`) + 1-bit `CFKA` tamper controls
  let cfk1ValidCfka := wrapCfka validSelfTestCfk1
  let cfk1InvalidCfka := wrapCfka invalidSelfTestCfk1
  let cfkc1024 := buildCfkcContainer validSelfTestCfk1 1024 -- 8 + 1024*212 = 217,096 B (> 128 KiB => exercises 8-way AVX-512!)
  let cfkc1024Cfka := wrapCfka cfkc1024

  let fValid1 := workDir / "selftest_valid.cfka"
  let fInvalid1 := workDir / "selftest_invalid.cfka"
  let fRaw1 := workDir / "selftest_raw.cfk1"
  let fMulti1024 := workDir / "multi_1024.cfka"
  IO.FS.writeBinFile fValid1 cfk1ValidCfka
  IO.FS.writeBinFile fInvalid1 cfk1InvalidCfka
  IO.FS.writeBinFile fRaw1 validSelfTestCfk1
  IO.FS.writeBinFile fMulti1024 cfkc1024Cfka

  -- Single valid 64 B B2M16 CFK1 wrapped in CFKA (4T and 32T binaries)
  let (rcV4, outV4, errV4, _) ← runTimed ref4Exe #[fValid1.toString, "4", "0", "1", "100000"]
  checkCond failures "ref4_valid_cfka" (rcV4 == 0 && outV4 == "1") s!"rc={rcV4} out='{outV4}' err='{errV4}'"

  -- 1024-chunk CFKA (> 217 KiB, exercises 8-way AVX-512 B2M16 + lock xadd dynamic work-stealing!) across 1T..32T
  for nt in ([1, 4, 8, 16, 32] : List Nat) do
    let (rc, out, err, us) ← runTimed ref32Exe #[fMulti1024.toString, toString nt, "0", "16", "100000"]
    checkCond failures s!"ref32_cfka1024_auto_{nt}T" (rc == 0 && out == "1024")
      s!"rc={rc} out='{out}' err='{err}'"
    if nt == 1 || nt == 32 then
      IO.println s!"[live ref32] CFKA 1024-chunk (217 KiB AVX-512 B2M16 auth + Phase A + seal + seccomp + Phase B) {nt}T: tasks={out} wall={us} us"

  -- Explicit totalTasks mismatch must reject fail-closed (exit = 1)
  let (rcMis, _, _, _) ← runTimed ref32Exe #[fMulti1024.toString, "4", "1023", "16", "100000"]
  checkCond failures "neg_ref32_taskcount_mismatch" (rcMis == 1) s!"expected exit=1, got rc={rcMis}"

  -- Raw unauthenticated CFK1 rejected fail-closed (exit = 1) when requireAuth = true
  let (rcRaw, _, _, _) ← runTimed ref32Exe #[fRaw1.toString, "1", "0", "1", "100000"]
  checkCond failures "neg_ref32_unauthenticated_cfk1" (rcRaw == 1) s!"expected exit=1, got rc={rcRaw}"

  -- Missing CFKA file rejected fail-closed (exit = 80 = mmapErr)
  let (rcMiss, _, _, _) ← runTimed ref32Exe #[(workDir / "missing.cfka").toString, "1", "0", "1", "100000"]
  checkCond failures "neg_ref32_missing_file" (rcMiss == 80) s!"expected exit=80, got rc={rcMiss}"

  -- Adversarial invalid 64 B B2M16 declaration (cfSelfTestChunk 0) in VALID CFKA -> exit = 1!
  for nt in ([1, 4, 16] : List Nat) do
    let (rcInv, _, _, _) ← runTimed ref32Exe #[fInvalid1.toString, toString nt, "0", "1", "100000"]
    checkCond failures s!"neg_ref32_adversarial_decl_{nt}T" (rcInv == 1) s!"expected exit=1, got rc={rcInv}"
  IO.println "[neg decl] adversarial 64 B B2M16 invalid declaration rejected fail-closed (exit=1) across 1T, 4T, 16T!"

  -- 1-bit CFKA tamper controls on BOTH small (288 B) and 8-way AVX-512 (217 KiB) inputs
  let tamperCases : List (String × ByteArray × Nat) := [
    ("small_hdr_magic",  cfk1ValidCfka, 0),
    ("small_hdr_flags",  cfk1ValidCfka, 4),
    ("small_digest_0",   cfk1ValidCfka, 16),
    ("small_digest_63",  cfk1ValidCfka, 79),
    ("small_payload_0",  cfk1ValidCfka, 80),
    ("small_payload_end", cfk1ValidCfka, cfk1ValidCfka.size - 1),
    ("large_digest_32",  cfkc1024Cfka,  48),
    ("large_payload_0",  cfkc1024Cfka,  80),
    ("large_payload_mid", cfkc1024Cfka, 131072 + 17),
    ("large_payload_end", cfkc1024Cfka, cfkc1024Cfka.size - 1)
  ]
  for (lbl, orig, pos) in tamperCases do
    let tamPath := workDir / s!"tamper_{lbl}.cfka"
    IO.FS.writeBinFile tamPath (flipBit orig pos 0x01)
    let (rcTam, _, _, _) ← runTimed ref32Exe #[tamPath.toString, "4", "0", "16", "100000"]
    checkCond failures s!"neg_cfka_tamper_{lbl}" (rcTam == 1) s!"1-bit tamper at {pos} NOT caught: rc={rcTam}"
  IO.println s!"[neg B2M16 tamper] {tamperCases.length}/{tamperCases.length} 1-bit CFKA flips (header, digest, 8-way payload) caught fail-closed (exit=1) by AVX-512 B2M16!"

  -- 5. Hardware `mprotect(PROT_READ)` SIGSEGV (139) & Post-Seccomp `mprotect`/`openat` SIGSYS (159) negative controls
  let rogueWriteObj ← IO.ofExcept (buildRogueNativeKernelObj 0)
  let eRogueWrite ← IO.ofExcept (emitIxckNativeElf rogueWriteObj refConfig4 true)
  let rogueWriteExe := workDir / "neg_native_rogue_write_sigsegv"
  IO.FS.writeBinFile rogueWriteExe eRogueWrite.fullElfBytes
  let _ ← IO.Process.output { cmd := "chmod", args := #["+x", rogueWriteExe.toString] }
  for nt in ([1, 4] : List Nat) do
    let (rc, _, _, _) ← runTimed rogueWriteExe #[fValid1.toString, toString nt, "0", "1", "100000"]
    checkCond failures s!"neg_hw_mprotect_sigsegv_{nt}T" (rc == 139) s!"expected SIGSEGV (139), got rc={rc}"
  IO.println "[neg SIGSEGV] rogue write to sealed PROT_READ env_region killed with exit=139 (SIGSEGV=11) on 1T & 4T!"

  for (lbl, kind) in ([("mprotect", 1), ("openat", 2)] : List (String × Nat)) do
    let rogueSysObj ← IO.ofExcept (buildRogueNativeKernelObj kind)
    let eRogueSys ← IO.ofExcept (emitIxckNativeElf rogueSysObj refConfig4 true)
    let rogueSysExe := workDir / s!"neg_native_seccomp_{lbl}_sigsys"
    IO.FS.writeBinFile rogueSysExe eRogueSys.fullElfBytes
    let _ ← IO.Process.output { cmd := "chmod", args := #["+x", rogueSysExe.toString] }
    for nt in ([1, 4] : List Nat) do
      let (rc, _, _, _) ← runTimed rogueSysExe #[fValid1.toString, toString nt, "0", "1", "100000"]
      checkCond failures s!"neg_seccomp_{lbl}_sigsys_{nt}T" (rc == 159)
        s!"expected SIGSYS (159) for {lbl}, got rc={rc}"
  IO.println "[neg SIGSYS] post-seccomp SYS_mprotect(10) & SYS_openat(257) killed with exit=159 (SIGSYS=31) on 1T & 4T!"

  -- 6. Binary `.text`, `0xCC` sled, `E9 09` trailer, and worker `.o` tamper rejections
  let tamText := flipBit eRef32.fullElfBytes p.textOffset 0x01
  checkCond failures "neg_tamper_elf_text"
    (!(verifyUnifiedCertAgainstElfV1 tamText eRef32.coreBytes.size eRef32.e909Bytes).isOk)
    "tampered ELF .text accepted"
  let sledOff := eRef32.coreBytes.size
  if sledOff < Exe.alignUp eRef32.coreBytes.size Exe.Cert.certPageSize then
    let tamSled := if h : sledOff < eRef32.fullElfBytes.size then eRef32.fullElfBytes.set sledOff 0x90 else eRef32.fullElfBytes
    checkCond failures "neg_tamper_elf_sled"
      (!(verifyUnifiedCertAgainstElfV1 tamSled eRef32.coreBytes.size eRef32.e909Bytes).isOk)
      "tampered 0xCC sled accepted"
  let tamE909 := flipBit eRef32.e909Bytes 16 0x01
  checkCond failures "neg_tamper_e909_root"
    (!(verifyUnifiedCertAgainstElfV1 eRef32.fullElfBytes eRef32.coreBytes.size tamE909).isOk)
    "tampered E9 09 root accepted"
  let tamWorkerObj := flipBit ixckNativeRefWorkerObjBytes 70 0x01
  checkCond failures "neg_tamper_worker_obj"
    (!ELF.check ixckNativeRefWorkerObjInput tamWorkerObj)
    "tampered worker .o accepted"
  IO.println "[neg elf-tamper] .text, 0xCC-sled, E9 09 root, and worker .o tamper ALL rejected fail-closed!"

  -- 7. Live `32T` Zero-C Parallel AVX-512 `B2M16` Throughput Benchmark (`1T, 8T, 16T, 32T`)
  let benchDataPath := workDir / "b2m16_bench_8mib.bin"
  let page64k := mkDetBytes 65536
  let mut buf8MiB := ByteArray.emptyWithCapacity (8 * 1024 * 1024)
  for _ in [:128] do
    buf8MiB := buf8MiB ++ page64k
  IO.FS.writeBinFile benchDataPath buf8MiB
  let mut b2mRefOut := ""
  for nt in ([1, 8, 16, 32] : List Nat) do
    -- 2049 tasks x 128 KiB = 256.125 MiB total hashed per run (odd count => strictly nonzero XOR!)
    let (rc, out, err, us) ← runTimed b2mExe #[benchDataPath.toString, toString nt, "2049", "8", "131072"]
    if nt == 1 then b2mRefOut := out
    checkCond failures s!"b2m16_bench_{nt}T" (rc == 0 && out == b2mRefOut && !out.isEmpty && out != "0")
      s!"rc={rc} out='{out}' ref='{b2mRefOut}' err='{err}'"
    let gibPerSec := if us > 0 then (2049.0 * 131072.0 / 1073741824.0) / (us.toFloat / 1e6) else 0.0
    IO.println s!"[bench AVX-512 B2M16 zero-C] {nt}T (256.1 MiB): wall={us} us (~{gibPerSec} GiB/s) xor={out}"

  -- 8. Real `IxCC`-compiled `ixck_native.o` live Xeon E2E & Benchmarks (when IXCK_NATIVE_OBJ is set!)
  if let some objPathStr ← IO.getEnv "IXCK_NATIVE_OBJ" then
    IO.println s!"=== REAL IxCC-Compiled IxCK Native Object Mode: {objPathStr} ==="
    let realObj ← IO.FS.readBinFile ⟨objPathStr⟩
    let eReal ← IO.ofExcept (emitIxckNativeElf realObj prodConfig32 true)
    checkNativeTrailer failures "real_prod32" false eReal
    let realExe := workDir / "ixck_native_real_prod32"
    IO.FS.writeBinFile realExe eReal.fullElfBytes
    let _ ← IO.Process.output { cmd := "chmod", args := #["+x", realExe.toString] }
    IO.println s!"[real emit] ixck_native.o ({realObj.size} B) -> zero-C static ELF64||E909 = {eReal.fullElfBytes.size} B (core={eReal.coreBytes.size} B, E9 09={eReal.e909Bytes.size} B)"

    let rFile ← IO.Process.output { cmd := "file", args := #[realExe.toString] }
    checkCond failures "real_file_static"
      (rFile.exitCode == 0 && hasSubstr rFile.stdout "statically linked") rFile.stdout
    let rReadelf ← IO.Process.output { cmd := "readelf", args := #["-l", "-S", realExe.toString] }
    checkCond failures "real_readelf_no_interp_dyn"
      (rReadelf.exitCode == 0 && !hasSubstr rReadelf.stdout "INTERP" &&
       !hasSubstr rReadelf.stdout "DYNAMIC" && hasSubstr rReadelf.stdout ".ix.cert" &&
       hasSubstr rReadelf.stdout "0000018000000000") "real readelf check failed"
    let rp := eReal.shellCert.checked.plan.placement
    let rShellBin := workDir / "real_shell_stubs.bin"
    IO.FS.writeBinFile rShellBin (eReal.coreBytes.extract rp.shellOffset (ixckRxFileSize rp))
    let rObjdump ← IO.Process.output {
      cmd := "objdump", args := #["-D", "-b", "binary", "-m", "i386:x86-64", "-M", "intel", rShellBin.toString]
    }
    checkCond failures "real_objdump_shell_no_bad"
      (rObjdump.exitCode == 0 && !hasSubstr rObjdump.stdout "(bad)" &&
       hasSubstr rObjdump.stdout "lock xadd" && hasSubstr rObjdump.stdout "ldmxcsr")
      "real shell objdump check failed"
    IO.println s!"[real inspect] file: {rFile.stdout.trimAscii.toString} | PT_INTERP=0, PT_DYNAMIC=0, .ix.cert=ok, 0 (bad)"

    -- Real IxCK.Native valid + adversarial + 1-bit tamper controls!
    let (rcRV, outRV, errRV, usRV) ← runTimed realExe #[fValid1.toString, "4", "0", "1", "100000"]
    checkCond failures "real_selftest_valid" (rcRV == 0 && outRV == "1")
      s!"rc={rcRV} out='{outRV}' err='{errRV}'"
    let (rcRI, _, _, _) ← runTimed realExe #[fInvalid1.toString, "4", "0", "1", "100000"]
    checkCond failures "real_selftest_invalid" (rcRI == 1)
      s!"real IxCK.Native did NOT reject adversarial invalid decl: rc={rcRI}"
    let tamRealPath := workDir / "real_tamper_valid.cfka"
    IO.FS.writeBinFile tamRealPath (flipBit cfk1ValidCfka 96 0x01)
    let (rcRT, _, _, _) ← runTimed realExe #[tamRealPath.toString, "4", "0", "1", "100000"]
    checkCond failures "real_selftest_b2m16_tamper" (rcRT == 1)
      s!"real IxckNativeElf did NOT catch 1-bit CFKA tamper: rc={rcRT}"
    IO.println s!"[real controls] valid polyId => exit=0 tasks={outRV} ({usRV} us) | adversarial Prop:Prop => exit=1 | 1-bit B2M16 tamper => exit=1!"

    -- Benchmark real 64 B B2M16 workloads (`IXCK_WORKLOADS="fib:/path/fib.cfkc,rbmap:/path/rbmap.cfkc,..."`)
    if let some wlSpec ← IO.getEnv "IXCK_WORKLOADS" then
      for entry in wlSpec.splitOn "," do
        let trimmed := entry.trimAscii.toString
        if !trimmed.isEmpty then
          match trimmed.splitOn ":" with
          | [name, pathStr] =>
              let rawPayload ← IO.FS.readBinFile ⟨pathStr⟩
              let cfkaBytes := wrapCfka rawPayload
              let cfkaPath := workDir / s!"wl_{name}.cfka"
              IO.FS.writeBinFile cfkaPath cfkaBytes
              let mut expectedTasks := ""
              for nt in ([1, 8, 16, 32] : List Nat) do
                let (rc, out, err, us) ← runTimed realExe #[cfkaPath.toString, toString nt, "0", "16", "100000"]
                if nt == 1 then expectedTasks := out
                checkCond failures s!"real_wl_{name}_{nt}T"
                  (rc == 0 && out == expectedTasks && !out.isEmpty)
                  s!"{name} {nt}T: rc={rc} out='{out}' exp='{expectedTasks}' err='{err}'"
                IO.println s!"[REAL IxckNativeElf {name}] {nt}T: rc={rc} tasks={out} payload={rawPayload.size} B wall={us} us ({us.toFloat / 1000.0} ms)"
          | _ =>
              IO.eprintln s!"warning: ignoring malformed IXCK_WORKLOADS entry '{trimmed}'"

  let nFail ← failures.get
  if nFail == 0 then
    IO.println "PASS: IxckNativeElfTests (ALL compile-time axiom fences, static file/readelf/objdump 0 bad + AVX-512 EVEX + lock xadd + ldmxcsr, 15/15 AVX-512 B2M16 KATs, 10/10 1-bit CFKA tamper catches, 1T..32T live zero-C execution, adversarial decl reject, hardware SIGSEGV=139, post-seccomp SIGSYS=159, binary/trailer tamper controls, and 32T AVX-512 B2M16 bench PASSED!)"
    return 0
  else
    IO.eprintln s!"FAIL: IxckNativeElfTests ({nFail} failures)"
    return 1

end IxCCTests.Exe.IxckNativeElfTests

def main : IO UInt32 := IxCCTests.Exe.IxckNativeElfTests.runAll
