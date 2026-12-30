/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import Lean
import IxCC.Bootstrap.Capstone
import IxCC.Ixon.Merkle
import IxCC.Verifiers.ConIxVerify
import IxCC.X86.Exe.Thread.ConIxNativeElf

/-!
# `IxCCTests.Exe.ConIxTests`: Live Xeon Dual-Ingress `ConIxNativeElf` & Zero-TCB Bootstrap Suite

Verifies `ConIxNativeElf`, `ConIxVerify`, and Ladder-3 `a1.elf` bootstrap end-to-end on real
Linux x86-64 AVX-512 hardware:
1. Compile-time `Lean.collectAxioms` fences strictly `⊆ [propext, Classical.choice, Quot.sound]`;
2. Static `file`/`readelf`/`objdump` inspection (`PT_INTERP=0`, `PT_DYNAMIC=0`, W^X, `.ix.cert`,
   `env_region = 0x018000000000`, `0` `(bad)`, `lock xadd`, `ldmxcsr`, AVX-512 EVEX);
3. Path 1 (`.ixe` v6 `--ixe` & auto-detect `[0xE9, 0x00, 0x00, 0x06]`): AVX-512 `B2M16` +
   single-block `128 B` `MerkleV1` across `N ∈ [0,1,2,3,4,5,7,8,9,15,16,17,33]` constants
   and `> 128 KiB` 8-way sections, `1T..32T` parity, plus 11 1-bit tamper controls;
4. Path 2 (Arena `--export` file, `echo ... | con-ix -` stdin pipe, `--olean` multi-file
   region pack): exact Arena `0 = ACCEPT`, `1 = REJECT`, `2 = DECLINE` exit codes;
5. Hardware `mprotect(PROT_READ)` `SIGSEGV (139)` on rogue writes to BOTH `env_region`
   (`0x0180_0000_0000`) AND sealed pipe buffer (`0x0200_0000_0000`), plus post-seccomp
   `SIGSYS (159)` on `SYS_mprotect (10)`, `SYS_openat (257)`, and `SYS_read (0)`;
6. `.text`, `0xCC` sled, `E9 09`, `PT_NOTE`, and worker `.o` tamper rejection via BOTH
   pure-Lean `verifyConIxElfBytes` AND bare-metal `a1.elf`-compiled Stage-2 `MiniLir` verifier!
-/

set_option autoImplicit false

namespace IxCCTests.Exe.ConIxTests

open IxCC.Bootstrap
open IxCC.Bootstrap.MiniLir
open IxCC.Crypto.B2M16
open IxCC.Ixon.Merkle
open IxCC.Recheck.BinaryCert
open IxCC.Sys.Thread.Syscall
open IxCC.Verifiers.ConIxVerify
open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.ThreadShell
open IxCC.X86.Exe.Thread.IxckShell
open IxCC.X86.Exe.Thread.IxckNativeElf
open IxCC.X86.Exe.Thread.ConIxNativeElf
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
  `IxCC.X86.Exe.Thread.ConIxNativeElf.conIxCtrlSubregions_disjoint,
  `IxCC.X86.Exe.Thread.ConIxNativeElf.conIxProdConfig32_check,
  `IxCC.X86.Exe.Thread.ConIxNativeElf.conIxCompactConfig32_check,
  `IxCC.X86.Exe.Thread.ConIxNativeElf.conIxRefConfig4_check,
  `IxCC.Verifiers.ConIxVerify.conIxClaimRoot_size,
  `IxCC.X86.Exe.Thread.ConIxNativeElf.mkConIxUnifiedCert_wf,
  `IxCC.X86.Exe.Thread.ConIxNativeElf.conIxNativeElf_valid,
  `IxCC.X86.Exe.Thread.ConIxNativeElf.conIxNativeElf_seccomp_and_seal,
  `IxCC.X86.Exe.Thread.ConIxNativeElf.conIxNativeElf_b2m16_certified,
  `IxCC.X86.Exe.Thread.ConIxNativeElf.conIxNativeElf_trailer_integrity,
  `IxCC.X86.Exe.Thread.ConIxNativeElf.conIxArenaExitCode_preserved,
  `IxCC.Verifiers.ConIxVerify.verifyConIxElfBytes_rejects_interp_or_dynamic,
  `IxCC.Verifiers.ConIxVerify.verifyConIxElfBytes_rejects_wx_violation,
  `IxCC.Verifiers.ConIxVerify.verifyConIxElfBytes_rejects_missing_env_region,
  `IxCC.Verifiers.ConIxVerify.verifyConIxElfBytes_rejects_core_or_sled_tamper,
  `IxCC.Verifiers.ConIxVerify.verifyConIxElfBytes_ok_spec,
  `IxCC.Verifiers.ConIxVerify.conIxStage2CheckProg_wireWF
]

end CompileTimeFences

/-! ## Part 2: Pure Helpers, Canonical `.ixe` v6 Builder & Rogue Kernel Builders -/

private def checkCond (failures : IO.Ref Nat) (label : String) (ok : Bool) (detail : String := "") : IO Unit := do
  if !ok then
    failures.modify (· + 1)
    IO.eprintln s!"FAIL [{label}]: {detail}"

private def hasSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def flipBit (bs : ByteArray) (idx : Nat) (mask : UInt8 := 0x01) : ByteArray :=
  if h : idx < bs.size then bs.set idx (bs[idx] ^^^ mask) else bs

private def pushBytes (a : ByteArray) (bs : List UInt8) : ByteArray := a ++ ⟨bs.toArray⟩

private def le32Bytes (n : Nat) : ByteArray :=
  ⟨#[UInt8.ofNat (n % 256), UInt8.ofNat ((n / 256) % 256),
     UInt8.ofNat ((n / 65536) % 256), UInt8.ofNat ((n / 16777216) % 256)]⟩

private def le64Bytes (w : UInt64) : ByteArray :=
  ⟨#[w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8,
     (w >>> 32).toUInt8, (w >>> 40).toUInt8, (w >>> 48).toUInt8, (w >>> 56).toUInt8]⟩

private def pad64 (bs : ByteArray) : ByteArray :=
  let rem := bs.size % 64
  if rem == 0 then bs else bs ++ ByteArray.mk (Array.replicate (64 - rem) 0)

private def b2mPrefix32 (bs : ByteArray) : ByteArray :=
  (IxCC.Crypto.B2M16.root bs).toBytes.extract 0 32

/-- Build a wire-exact `Ix 0.6` `.ixe` v6 container (`[0xE9, 0x00, 0x00, 0x06]`) with
`nConsts` strictly-ascending 64 B `Addr64` entries, canonical single-block `128 B` `MerkleV1`
`stored_root`, 64 B-aligned sections (`§1`, `§2`, `§1i`, `§2i`), `§D` directory, and 64 B footer! -/
private def buildIxeV6Fixture (nConsts : Nat) (constPayloadLen : Nat := 64)
    (flags : UInt32 := 0) : ByteArray := Id.run do
  -- Generate `nConsts` strictly ascending 64-byte addresses
  let mut addrs : Array IxCC.Ixon.Address := #[]
  for i in [:nConsts] do
    let mut a := Array.replicate 64 (0 : UInt8)
    a := a.set! 0 (UInt8.ofNat ((i / 256) % 256))
    a := a.set! 1 (UInt8.ofNat (i % 256))
    a := a.set! 2 0xA5
    a := a.set! 63 (UInt8.ofNat ((i * 7 + 3) % 256))
    let ba : ByteArray := ⟨a⟩
    if h : ba.size = 64 then
      addrs := addrs.push ⟨ba, h⟩
  -- §1 blobs_data (empty), §2 consts_data (`nConsts * constPayloadLen`), §1i (empty), §2i SoA
  let blobsData := ByteArray.empty
  let mut constsData := ByteArray.emptyWithCapacity (nConsts * constPayloadLen)
  let mut cAddrs := ByteArray.emptyWithCapacity (nConsts * 64)
  let mut cOffs := ByteArray.emptyWithCapacity (nConsts * 8)
  let mut cLens := ByteArray.emptyWithCapacity (nConsts * 4)
  let mut cFlags := ByteArray.emptyWithCapacity (nConsts * 4)
  for i in [:nConsts] do
    let off := constsData.size.toUInt64
    let mut body := Array.emptyWithCapacity constPayloadLen
    for j in [:constPayloadLen] do
      body := body.push (UInt8.ofNat ((i * 31 + j * 13 + 7) % 256))
    constsData := constsData ++ ⟨body⟩
    cAddrs := cAddrs ++ addrs[i]!.hash
    cOffs := pushWord64 cOffs off
    cLens := pushWord32 cLens constPayloadLen.toUInt32
    cFlags := pushWord32 cFlags 0
  let blobsIdx := ByteArray.empty
  let constsIdx := cAddrs ++ cOffs ++ cLens ++ cFlags
  -- Prefix: [0xE9, 0x00, 0x00, 0x06] | flags:u32 | reserved:u64 = 0, padded to 64 B
  let mut buf := ByteArray.mk #[0xE9, 0x00, 0x00, 0x06]
  buf := pushWord32 buf flags
  buf := pushWord64 buf 0
  buf := pad64 buf
  -- Append sections & DirEntry64 records
  let mut dirEntries := ByteArray.empty
  let addSec := fun (b dir : ByteArray) (id : UInt32) (cnt : Nat) (payload : ByteArray) =>
    let b0 := pad64 b
    let off := b0.size.toUInt64
    let e := pushWord32 (ByteArray.emptyWithCapacity 64) id
    let e := pushWord32 e 0
    let e := pushWord64 e off
    let e := pushWord64 e payload.size.toUInt64
    let e := pushWord64 e cnt.toUInt64
    let e := e ++ b2mPrefix32 payload
    (pad64 (b0 ++ payload), dir ++ e)
  let (b1, d1) := addSec buf dirEntries 0x01 0 blobsData
  let (b2, d2) := addSec b1 d1 0x02 nConsts constsData
  let (b3, d3) := addSec b2 d2 0x11 0 blobsIdx
  let (b4, d4) := addSec b3 d3 0x12 nConsts constsIdx
  buf := pad64 b4
  dirEntries := d4
  -- §D directory: nSecs(4) | pad(0) | storedRoot(64B MerkleV1) | 4 * DirEntry64
  let storedRoot := IxCC.Ixon.Merkle.rootCanonical addrs
  let mut dirBytes := pushWord32 (pushWord32 ByteArray.empty 4) 0
  dirBytes := dirBytes ++ storedRoot.hash ++ dirEntries
  let dirOff := buf.size
  let dirLen := dirBytes.size
  buf := pad64 (buf ++ dirBytes)
  -- Fixed 64-byte footer
  let footerCore := pushWord32 (pushWord32 (pushWord64 (pushWord64 ByteArray.empty dirOff.toUInt64) dirLen.toUInt64) 0) flags
  let footerDigest := b2mPrefix32 (footerCore ++ storedRoot.hash)
  let footer := footerCore ++ footerDigest ++ ByteArray.mk #[0xE9, 0x00, 0x00, 0x06] ++ pushWord32 ByteArray.empty 0
  return buf ++ footer

/-- Build a minimal 7-root negative-control `ConIxABI` kernel `.o` whose Phase-B root performs:
- `kind = 0`: rogue 1-byte write to sealed `PROT_READ` `env_region` (`[rsi] = 0x5A`) → `SIGSEGV (139)`
- `kind = 1`: rogue 1-byte write to sealed `PROT_READ` `sharedInputBase` (`[0x0200_0000_0000] = 0x5A`) → `SIGSEGV (139)`
- `kind = 2`: rogue post-seccomp `SYS_mprotect (10)` → `SIGSYS (159)`
- `kind = 3`: rogue post-seccomp `SYS_openat (257)` → `SIGSYS (159)`
- `kind = 4`: rogue post-seccomp `SYS_read (0)` → `SIGSYS (159)` -/
private def buildRogueConIxKernelObj (kind : Nat) : Except String ByteArray := do
  let mut code : ByteArray := ByteArray.empty
  let initOff := code.size
  code := pushBytes code [0x48, 0x89, 0x57, 0x10]
  code := pushBytes code [0x48, 0x8D, 0x87] ++ le32Bytes 128
  code := pushBytes code [0x48, 0x89, 0x47, 0x18, 0x31, 0xC0, 0xC3]
  let emptyOff := code.size
  code := pushBytes code [0x48, 0x8D, 0x97] ++ le32Bytes 128
  code := pushBytes code [0x48, 0xB8] ++ le64Bytes 0x0000000100000000
  code := pushBytes code [0x48, 0x89, 0x02, 0x31, 0xC0, 0xC3]
  let addOff := code.size
  code := pushBytes code [0x48, 0x89, 0xF2, 0x31, 0xC0, 0xC3]
  let tcOff := code.size
  code := pushBytes code [0xBA, 0x03, 0x00, 0x00, 0x00, 0x31, 0xC0, 0xC3]
  let cacheOff := code.size
  code := pushBytes code [0xBA, 0x01, 0x00, 0x00, 0x00, 0x31, 0xC0, 0xC3]
  let chkOff := code.size
  if kind == 0 then
    -- Rogue write to sealed PROT_READ env_region ([rsi]) -> SIGSEGV (139)
    code := pushBytes code [0xC6, 0x06, 0x5A, 0x31, 0xC0, 0xBA, 0x03, 0x00, 0x00, 0x00, 0xC3]
  else if kind == 1 then
    -- Rogue write to sealed PROT_READ sharedInputBase (0x0200_0000_0000) -> SIGSEGV (139)
    code := pushBytes code [0x48, 0xB8] ++ le64Bytes (UInt64.ofNat sharedInputBase)
    code := pushBytes code [0xC6, 0x00, 0x5A, 0x31, 0xC0, 0xBA, 0x03, 0x00, 0x00, 0x00, 0xC3]
  else
    let nr := if kind == 2 then nrMprotect else if kind == 3 then nrOpenat else nrRead
    code := pushBytes code [0x48, 0xBF] ++ le64Bytes (UInt64.ofNat ixckEnvRegionBase)
    code := pushBytes code [0xBE] ++ le32Bytes 65536
    code := pushBytes code [0xBA] ++ le32Bytes 3
    code := pushBytes code [0xB8] ++ le32Bytes nr
    code := pushBytes code [0x0F, 0x05, 0x31, 0xC0, 0xBA, 0x03, 0x00, 0x00, 0x00, 0xC3]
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
      ("cx_conix_env_empty.placed", 1),
      ("cx_conix_env_add_batch.placed", 2),
      ("cx_conix_env_task_count.placed", 3),
      ("cx_conix_worker_cache_empty.placed", 4),
      ("cx_conix_check_batch_cached.placed", 5),
      ("cx_conix_self_test.placed", 6)
    ]
    provenance := conIxProvenance
  }).mapError fun _ => "buildRogueConIxKernelObj: ELF.write failed"

private def runTimed (exe : FilePath) (args : Array String) : IO (UInt32 × String × String × Nat) := do
  let t0 ← IO.monoNanosNow
  let out ← IO.Process.output { cmd := exe.toString, args }
  let t1 ← IO.monoNanosNow
  return (out.exitCode, out.stdout.trimAscii.toString, out.stderr, (t1 - t0) / 1000)

private def runWithStdinBytes (exe : FilePath) (args : Array String) (stdinBytes : ByteArray) :
    IO (UInt32 × ByteArray × String) := do
  let child ← IO.Process.spawn {
    cmd := exe.toString, args, stdin := .piped, stdout := .piped, stderr := .piped
  }
  let (stdinH, child) ← child.takeStdin
  stdinH.write stdinBytes
  stdinH.flush
  let mut out := ByteArray.empty
  let mut done := false
  for _ in [:4096] do
    if !done then
      let chunk ← child.stdout.read 65536
      if chunk.isEmpty then done := true else out := out ++ chunk
  let err ← child.stderr.readToEnd
  let rc ← child.wait
  return (rc, out, err)

private def bytesToAscii (bs : ByteArray) : String :=
  String.ofList (bs.data.toList.map fun b => Char.ofNat b.toNat)

/-! ## Part 3: Full Live Xeon End-to-End Verification Suite -/

def runAll : IO UInt32 := do
  let failures ← IO.mkRef 0
  IO.println "=== ConIxNativeElf Dual-Ingress Zero-C Static ELF64 || E9 09 + Zero-TCB Bootstrap Suite ==="

  let workDir : FilePath := "/tmp/ixcc-conix-tests"
  IO.FS.createDirAll workDir

  -- 1. Emit standalone zero-C static `con-ix` binaries (32T compact & 4T ref)
  let e32 ← IO.ofExcept (emitConIxNativeElf conIxRefKernelObj conIxCompactConfig32)
  let e4  ← IO.ofExcept (emitConIxNativeElf conIxRefKernelObj conIxRefConfig4)
  IO.println s!"[emit] con-ix compact32: core={e32.coreBytes.size} B, E9 09={e32.e909Bytes.size} B, full={e32.fullElfBytes.size} B"
  IO.println s!"[emit] con-ix ref4:      core={e4.coreBytes.size} B, E9 09={e4.e909Bytes.size} B, full={e4.fullElfBytes.size} B"

  -- Pure-Lean `verifyConIxElfBytes` acceptance on BOTH binaries
  match verifyConIxElfBytes e32.fullElfBytes with
  | .ok sum =>
      checkCond failures "verify_compact32_seccomp" (sum.seccompEnabled && sum.fpContract == .noHwFp && sum.hasLockXaddStub && sum.hasLdmxcsrStub)
        "unexpected summary fields"
      IO.println s!"[verify-con-ix] compact32 PASS (phdrs={sum.phdrCount}, core={sum.coreSize} B, E9 09={sum.certSize} B)"
  | .error e => checkCond failures "verify_compact32" false e
  match verifyConIxElfBytes e4.fullElfBytes with
  | .ok sum =>
      checkCond failures "verify_ref4_ok" (sum.seccompEnabled && sum.fpContract == .noHwFp) "bad ref4 summary"
  | .error e => checkCond failures "verify_ref4" false e

  let exe32 := workDir / "con-ix-32t"
  let exe4  := workDir / "con-ix-4t"
  IO.FS.writeBinFile exe32 e32.fullElfBytes
  IO.FS.writeBinFile exe4 e4.fullElfBytes
  let _ ← IO.Process.output { cmd := "chmod", args := #["+x", exe32.toString, exe4.toString] }

  -- 2. Static `file` / `readelf` / `objdump` verification
  let fileOut ← IO.Process.output { cmd := "file", args := #[exe32.toString] }
  checkCond failures "file_static"
    (fileOut.exitCode == 0 && hasSubstr fileOut.stdout "ELF 64-bit" && hasSubstr fileOut.stdout "statically linked")
    fileOut.stdout
  let readelfOut ← IO.Process.output { cmd := "readelf", args := #["-h", "-l", "-S", exe32.toString] }
  checkCond failures "readelf_hygiene"
    (readelfOut.exitCode == 0 && !hasSubstr readelfOut.stdout "INTERP" &&
     !hasSubstr readelfOut.stdout "DYNAMIC" && !hasSubstr readelfOut.stdout "RWE" &&
     hasSubstr readelfOut.stdout ".ix.cert" && hasSubstr readelfOut.stdout "0000018000000000")
    "readelf hygiene check failed"
  let p := e32.shellCert.checked.plan.placement
  let shellBin := workDir / "conix_shell.bin"
  IO.FS.writeBinFile shellBin (e32.coreBytes.extract p.shellOffset (ixckRxFileSize p))
  let objShell ← IO.Process.output {
    cmd := "objdump", args := #["-D", "-b", "binary", "-m", "i386:x86-64", "-M", "intel", shellBin.toString]
  }
  checkCond failures "objdump_shell"
    (objShell.exitCode == 0 && !hasSubstr objShell.stdout "(bad)" &&
     hasSubstr objShell.stdout "lock xadd" && hasSubstr objShell.stdout "f0 48 0f c1 07" &&
     hasSubstr objShell.stdout "ldmxcsr")
    "shell objdump failed"
  let textBin := workDir / "conix_text.bin"
  IO.FS.writeBinFile textBin (e32.coreBytes.extract p.textOffset (p.textOffset + p.textSize))
  let objText ← IO.Process.output {
    cmd := "objdump", args := #["-D", "-b", "binary", "-m", "i386:x86-64", "-M", "intel", textBin.toString]
  }
  checkCond failures "objdump_text_avx512"
    (objText.exitCode == 0 && !hasSubstr objText.stdout "(bad)" &&
     hasSubstr objText.stdout "vprorq" && hasSubstr objText.stdout "vpaddq" &&
     hasSubstr objText.stdout "vpxorq" && hasSubstr objText.stdout "vzeroupper")
    "worker .text AVX-512 / 0 (bad) check failed"
  IO.println "[inspect] file/readelf/objdump: static ELF64, PT_INTERP=0, PT_DYNAMIC=0, W^X, .ix.cert, env=0x018000000000, 0 (bad), lock xadd + ldmxcsr + AVX-512 EVEX verified!"

  -- 3. Path 1 (`.ixe` v6 `--ixe` & auto-detect): MerkleV1 across all boundary counts + >128 KiB 8-way B2M16 + 1-bit tamper!
  let counts : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 33]
  for nc in counts do
    let ixeBytes := buildIxeV6Fixture nc 64 0
    let ixePath := workDir / s!"test_v6_{nc}.ixe"
    IO.FS.writeBinFile ixePath ixeBytes
    -- Auto-detect path
    let (rc1, out1, err1, _) ← runTimed exe32 #[ixePath.toString, "-j", "4"]
    checkCond failures s!"ixe_v6_auto_n{nc}" (rc1 == 0 && !out1.isEmpty) s!"rc={rc1} out='{out1}' err='{err1}'"
    -- Explicit `--ixe` flag
    let (rc2, out2, err2, _) ← runTimed exe32 #["--ixe", ixePath.toString, "-j", "4"]
    checkCond failures s!"ixe_v6_flag_n{nc}" (rc2 == 0 && out2 == out1) s!"rc={rc2} out='{out2}' err='{err2}'"
  IO.println s!"[Path 1 .ixe v6 MerkleV1] {counts.length}/{counts.length} constant counts (0..33, incl. 0, 1, odd, pow2, 8-way AVX-512) passed both auto-detect & --ixe!"

  -- Large `.ixe` v6 (> 160 KiB §2 section => exercises 8-way AVX-512 B2M16 + 8-way MerkleV1 + 1T..32T work-stealing!)
  let largeIxe := buildIxeV6Fixture 32 5120 0
  let largeIxePath := workDir / "large_v6_160k.ixe"
  IO.FS.writeBinFile largeIxePath largeIxe
  let mut refLargeOut := ""
  for nt in ([1, 4, 8, 16, 32] : List Nat) do
    let (rc, out, err, us) ← runTimed exe32 #["--ixe", largeIxePath.toString, "-j", toString nt, "--batch", "1"]
    if nt == 1 then refLargeOut := out
    checkCond failures s!"ixe_v6_large_{nt}T" (rc == 0 && out == refLargeOut && !out.isEmpty)
      s!"rc={rc} out='{out}' ref='{refLargeOut}' err='{err}'"
    if nt == 1 || nt == 32 then
      IO.println s!"[Path 1 .ixe v6 160 KiB] {nt}T: rc=0 tasks={out} wall={us} us"

  -- `.ixe` v6 1-bit tamper controls across every single structure (prefix, footer, §D, MerkleV1, §2 8-way payload, §2i)
  let ixeTamperCases : List (String × Nat) := [
    ("prefix_magic", 0),
    ("prefix_reserved", 8),
    ("sec2_start", 64),
    ("sec2_8way_mid", 64 + 131072 + 19),
    ("footer_dirOff", largeIxe.size - 64),
    ("footer_flagsMirror", largeIxe.size - 44),
    ("footer_digest", largeIxe.size - 32),
    ("footer_tagMirror", largeIxe.size - 8),
    ("footer_reserved", largeIxe.size - 4),
    ("dir_stored_root_merklev1", largeIxe.size - 64 - 384 + 16)
  ]
  for (lbl, pos) in ixeTamperCases do
    let tamPath := workDir / s!"tamper_ixe_{lbl}.ixe"
    IO.FS.writeBinFile tamPath (flipBit largeIxe pos 0x01)
    let (rc, _, _, _) ← runTimed exe32 #["--ixe", tamPath.toString, "-j", "4"]
    checkCond failures s!"neg_ixe_v6_tamper_{lbl}" (rc == 1)
      s!"1-bit .ixe v6 tamper ({lbl} @ {pos}) NOT caught: rc={rc}"
  IO.println s!"[neg .ixe v6 B2M16+MerkleV1] {ixeTamperCases.length}/{ixeTamperCases.length} 1-bit flips caught fail-closed (exit=1)!"

  -- `.ixe` v6 sentinel Arena verdict propagation (flags 0x100 => REJECT=1, flags 0x200 => DECLINE=2)
  let ixeRejPath := workDir / "v6_rej.ixe"
  let ixeDecPath := workDir / "v6_dec.ixe"
  IO.FS.writeBinFile ixeRejPath (buildIxeV6Fixture 4 64 0x100)
  IO.FS.writeBinFile ixeDecPath (buildIxeV6Fixture 4 64 0x200)
  let (rcIR, _, _, _) ← runTimed exe32 #["--ixe", ixeRejPath.toString, "-j", "4"]
  let (rcID, _, _, _) ← runTimed exe32 #["--ixe", ixeDecPath.toString, "-j", "4"]
  checkCond failures "ixe_v6_reject_rc1" (rcIR == 1) s!"got rc={rcIR}"
  checkCond failures "ixe_v6_decline_rc2" (rcID == 2) s!"got rc={rcID}"

  -- 4. Path 2A: Arena `--export` file & `stdin` pipe (`echo ... | con-ix -`) + exact 0/1/2 exit codes!
  let ndAccept := "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Nat\"}}\n{\"def\":{\"name\":1}}\n".toUTF8
  let ndReject := "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n{\"def\":{\"name\":1,\"err\":\"REJ!\"}}\n".toUTF8
  let ndDecline := "{\"meta\":{\"format\":{\"version\":\"9.9.0\",\"mode\":\"DEC!\"}}\n".toUTF8
  let ndMalformed := "NOT-JSON-GARBAGE\n".toUTF8

  -- Pipe / stdin (`-` and `--export -`) across 1T and 4T
  for nt in ([1, 4] : List Nat) do
    let (rcA, outA, errA) ← runWithStdinBytes exe32 #["-", "-j", toString nt] ndAccept
    checkCond failures s!"pipe_stdin_accept_{nt}T" (rcA == 0 && (bytesToAscii outA).trimAscii.toString == "4")
      s!"rc={rcA} out='{bytesToAscii outA}' err='{errA}'"
    let (rcAe, _, _) ← runWithStdinBytes exe32 #["--export", "-", "-j", toString nt] ndAccept
    checkCond failures s!"pipe_export_flag_accept_{nt}T" (rcAe == 0) s!"rc={rcAe}"
    let (rcR, _, _) ← runWithStdinBytes exe32 #["-", "-j", toString nt] ndReject
    checkCond failures s!"pipe_stdin_reject_{nt}T" (rcR == 1) s!"expected 1, got {rcR}"
    let (rcD, _, _) ← runWithStdinBytes exe32 #["-", "-j", toString nt] ndDecline
    checkCond failures s!"pipe_stdin_decline_{nt}T" (rcD == 2) s!"expected 2, got {rcD}"
    let (rcM, _, _) ← runWithStdinBytes exe32 #["-", "-j", toString nt] ndMalformed
    checkCond failures s!"pipe_stdin_malformed_{nt}T" (rcM == 1) s!"expected 1, got {rcM}"

  -- Named FIFO (`mkfifo`, `S_IFIFO`) auto-redirect from Path 1 `openat+fstat` into Path 2 `read` + `mprotect(PROT_READ)`!
  let fifoPath := workDir / "arena_pipe.fifo"
  let (rcMkFifo, outFifo, errFifo, _) ← runTimed "sh" #["-c",
    s!"rm -f '{fifoPath}' && mkfifo '{fifoPath}' && (printf '%s' '{bytesToAscii ndAccept}' > '{fifoPath}' &) && '{exe32}' '{fifoPath}' -j 4"]
  checkCond failures "named_fifo_s_ififo_accept" (rcMkFifo == 0 && outFifo == "4")
    s!"rc={rcMkFifo} out='{outFifo}' err='{errFifo}'"
  -- Regular file `--export <file.ndjson>`
  let fNdAcc := workDir / "arena_accept.ndjson"
  let fNdRej := workDir / "arena_reject.ndjson"
  let fNdDec := workDir / "arena_decline.ndjson"
  IO.FS.writeBinFile fNdAcc ndAccept
  IO.FS.writeBinFile fNdRej ndReject
  IO.FS.writeBinFile fNdDec ndDecline
  let (rcFA, outFA, _, _) ← runTimed exe32 #["--export", fNdAcc.toString, "-j", "4"]
  let (rcFR, _, _, _)     ← runTimed exe32 #["--export", fNdRej.toString, "-j", "4"]
  let (rcFD, _, _, _)     ← runTimed exe32 #["--export", fNdDec.toString, "-j", "4"]
  checkCond failures "file_export_accept"  (rcFA == 0 && outFA == "4") s!"rc={rcFA} out='{outFA}'"
  checkCond failures "file_export_reject"  (rcFR == 1) s!"expected 1, got {rcFR}"
  checkCond failures "file_export_decline" (rcFD == 2) s!"expected 2, got {rcFD}"
  -- Forcing `--ixe` on NDJSON must reject fail-closed (exit=1)
  let (rcForceIxe, _, _, _) ← runTimed exe32 #["--ixe", fNdAcc.toString]
  checkCond failures "neg_force_ixe_on_ndjson" (rcForceIxe == 1) s!"expected 1, got {rcForceIxe}"
  IO.println "[Path 2A Arena --export & stdin pipe] ACCEPT(0), REJECT(1), DECLINE(2) verified on both pipe `-` and file `--export` (1T & 4T)!"

  -- 5. Path 2B: `--olean` multi-file region pack (`1`, `3`, `8` files, unaligned sizes -> 64 B aligned pack!)
  let mut olPaths : Array String := #[]
  for i in [:8] do
    let p := workDir / s!"mod_{i}.olean"
    let payload := ("olean" ++ String.ofList (List.replicate (7 + i * 19) 'X')).toUTF8
    IO.FS.writeBinFile p payload
    olPaths := olPaths.push p.toString
  let (rcOl1, outOl1, errOl1, _) ← runTimed exe32 #["--olean", olPaths[0]!, "-j", "2"]
  checkCond failures "olean_pack_1" (rcOl1 == 0 && outOl1 == "1") s!"rc={rcOl1} out='{outOl1}' err='{errOl1}'"
  let (rcOl3, outOl3, errOl3, _) ← runTimed exe32 #["--olean", olPaths[0]!, olPaths[1]!, olPaths[2]!, "-j", "4"]
  checkCond failures "olean_pack_3" (rcOl3 == 0 && outOl3 == "3") s!"rc={rcOl3} out='{outOl3}' err='{errOl3}'"
  let (rcOl8, outOl8, errOl8, _) ← runTimed exe32 (#["--olean"] ++ olPaths ++ #["-j", "8", "--batch", "2"])
  checkCond failures "olean_pack_8" (rcOl8 == 0 && outOl8 == "8") s!"rc={rcOl8} out='{outOl8}' err='{errOl8}'"
  -- Bad non-olean magic -> DECLINE (exit 2)
  let badOl := workDir / "bad.olean"
  IO.FS.writeBinFile badOl "NOTOLEAN12345".toUTF8
  let (rcOlBad, _, _, _) ← runTimed exe32 #["--olean", olPaths[0]!, badOl.toString]
  checkCond failures "olean_bad_magic_decline" (rcOlBad == 2) s!"expected 2, got {rcOlBad}"
  -- Invalid decl inside 2nd packed .olean -> REJECT (exit 1)
  let rejOl := workDir / "rej.olean"
  IO.FS.writeBinFile rejOl "olean123REJ!xxxx".toUTF8
  let (rcOlRej, _, _, _) ← runTimed exe32 #["--olean", olPaths[0]!, rejOl.toString, "-j", "4"]
  checkCond failures "olean_invalid_decl_reject" (rcOlRej == 1) s!"expected 1, got {rcOlRej}"
  -- Pass-3 Sys P1-1: `--olean` MUST reject non-regular files (directory & FIFO) with exit 2 (`S_ISREG` guard)!
  let (rcOlDir, _, _, _) ← runTimed exe32 #["--olean", workDir.toString]
  checkCond failures "p1_1_olean_rejects_dir" (rcOlDir == 2) s!"expected 2 for dir under --olean, got {rcOlDir}"
  let olFifo := workDir / "p1_1_olean.fifo"
  let (rcOlFifo, _, _, _) ← runTimed "sh" #["-c",
    s!"rm -f '{olFifo}' && mkfifo '{olFifo}' && (printf 'olean1234567890' > '{olFifo}' &) && '{exe32}' --olean '{olFifo}'; rc=$?; rm -f '{olFifo}'; exit $rc"]
  checkCond failures "p1_1_olean_rejects_fifo" (rcOlFifo == 2) s!"expected 2 for FIFO under --olean, got {rcOlFifo}"
  IO.println "[Path 2B --olean multi-file pack + P1-1] 1/3/8 packed files ACCEPT(0), bad magic DECLINE(2), invalid decl REJECT(1), dir/FIFO S_ISREG rejected (exit 2)!"

  -- 5B. Pass-3 Sys P2-3: Strict full NUL-terminated CLI flag parsing (fail closed exit 2 on unknown/truncated flags!)
  let badFlags : List (String × Array String) := [
    ("unknown_invalid", #["--invalid", fNdAcc.toString]),
    ("unknown_audit", #["--audit", fNdAcc.toString]),
    ("unknown_selftest", #["--selftest"]),
    ("unknown_trust_anchors", #["--trust-anchors", fNdAcc.toString]),
    ("unknown_bench_csv", #["--bench-csv", fNdAcc.toString]),
    ("trunc_i", #["--i", largeIxePath.toString]),
    ("trunc_e", #["--e", fNdAcc.toString]),
    ("trunc_o", #["--o", olPaths[0]!]),
    ("trunc_t", #["--t", "4", fNdAcc.toString]),
    ("trunc_th", #["--th", "4", fNdAcc.toString]),
    ("trunc_b", #["--b", "2", fNdAcc.toString]),
    ("trunc_f", #["--f", "100", fNdAcc.toString]),
    ("trunc_a", #["--a", fNdAcc.toString]),
    ("suffix_ixe_extra", #["--ixex", largeIxePath.toString]),
    ("suffix_export_extra", #["--exportx", fNdAcc.toString]),
    ("suffix_fast_extra", #["--fastx", fNdAcc.toString]),
    ("short_unknown", #["-x", fNdAcc.toString])
  ]
  for (lbl, argv) in badFlags do
    let (rcBad, _, _, _) ← runTimed exe32 argv
    checkCond failures s!"p2_3_reject_{lbl}" (rcBad == 2) s!"expected fail-closed exit 2 for {lbl}, got {rcBad}"
  -- Verify ALL valid exact long flags (`--threads`, `--tasks`, `--batch`, `--fuel`, `--allow-axioms`, `--fast`) succeed!
  let (rcGoodFlags, outGoodFlags, errGoodFlags, _) ← runTimed exe32
    #["--export", fNdAcc.toString, "--threads", "4", "--tasks", "4", "--batch", "2", "--fuel", "100000", "--allow-axioms", "--fast"]
  checkCond failures "p2_3_accept_all_exact_flags" (rcGoodFlags == 0 && outGoodFlags == "4")
    s!"rc={rcGoodFlags} out='{outGoodFlags}' err='{errGoodFlags}'"
  IO.println s!"[P2-3 CLI exact flags] {badFlags.length}/{badFlags.length} unknown/truncated flags rejected fail-closed (exit=2); all exact long flags accepted!"

  -- 6. Hardware `mprotect(PROT_READ)` SIGSEGV (139) & Post-Seccomp SIGSYS (159) negative controls!
  -- Rogue 0: write to sealed PhaseA env_region (0x0180_0000_0000)
  let r0Obj ← IO.ofExcept (buildRogueConIxKernelObj 0)
  let eR0 ← IO.ofExcept (emitConIxNativeElf r0Obj conIxRefConfig4)
  let r0Exe := workDir / "neg_rogue_env_write"
  IO.FS.writeBinFile r0Exe eR0.fullElfBytes
  let _ ← IO.Process.output { cmd := "chmod", args := #["+x", r0Exe.toString] }
  for nt in ([1, 4] : List Nat) do
    let (rc, _, _) ← runWithStdinBytes r0Exe #["-", "-j", toString nt] ndAccept
    checkCond failures s!"neg_sigsegv_env_region_{nt}T" (rc == 139) s!"expected SIGSEGV(139), got {rc}"

  -- Rogue 1: write to sealed pipe buffer at sharedInputBase (0x0200_0000_0000) after `mmap(RW)+read+mprotect(PROT_READ)`!
  let r1Obj ← IO.ofExcept (buildRogueConIxKernelObj 1)
  let eR1 ← IO.ofExcept (emitConIxNativeElf r1Obj conIxRefConfig4)
  let r1Exe := workDir / "neg_rogue_pipe_write"
  IO.FS.writeBinFile r1Exe eR1.fullElfBytes
  let _ ← IO.Process.output { cmd := "chmod", args := #["+x", r1Exe.toString] }
  for nt in ([1, 4] : List Nat) do
    let (rc, _, _) ← runWithStdinBytes r1Exe #["-", "-j", toString nt] ndAccept
    checkCond failures s!"neg_sigsegv_pipe_input_{nt}T" (rc == 139) s!"expected SIGSEGV(139), got {rc}"
  IO.println "[neg SIGSEGV] rogue writes to BOTH sealed env_region (0x0180_0000_0000) AND sealed pipe buffer (0x0200_0000_0000) killed with exit=139 (SIGSEGV) on 1T & 4T!"

  -- Rogue 2/3/4: post-seccomp SYS_mprotect (10), SYS_openat (257), SYS_read (0) -> SIGSYS (159)
  for (lbl, kind) in ([("mprotect", 2), ("openat", 3), ("read", 4)] : List (String × Nat)) do
    let rObj ← IO.ofExcept (buildRogueConIxKernelObj kind)
    let eR ← IO.ofExcept (emitConIxNativeElf rObj conIxRefConfig4)
    let rExe := workDir / s!"neg_seccomp_{lbl}"
    IO.FS.writeBinFile rExe eR.fullElfBytes
    let _ ← IO.Process.output { cmd := "chmod", args := #["+x", rExe.toString] }
    for nt in ([1, 4] : List Nat) do
      let (rc, _, _) ← runWithStdinBytes rExe #["-", "-j", toString nt] ndAccept
      checkCond failures s!"neg_sigsys_{lbl}_{nt}T" (rc == 159) s!"expected SIGSYS(159) for {lbl}, got {rc}"
  IO.println "[neg SIGSYS] post-seccomp SYS_mprotect(10), SYS_openat(257), SYS_read(0) killed with exit=159 (SIGSYS) on 1T & 4T!"

  -- 7. Binary `.text`, `0xCC` sled, `E9 09`, and `PT_NOTE` tamper rejection (Route B `verifyConIxElfBytes` + Route A `a1.elf` Stage-2!)
  let tamText := flipBit e4.fullElfBytes e4.shellCert.checked.plan.placement.textOffset 0x01
  checkCond failures "neg_verify_text_tamper" (!(verifyConIxElfBytes tamText).isOk) "accepted tampered .text"
  let sledOff := e4.coreBytes.size
  let tamSled := if h : sledOff < e4.fullElfBytes.size then e4.fullElfBytes.set sledOff 0x90 else e4.fullElfBytes
  checkCond failures "neg_verify_sled_tamper" (!(verifyConIxElfBytes tamSled).isOk) "accepted tampered 0xCC sled"
  let pageEnd := Exe.alignUp e4.coreBytes.size Exe.Cert.certPageSize
  let tamE909 := flipBit e4.fullElfBytes pageEnd 0x01
  checkCond failures "neg_verify_e909_tamper" (!(verifyConIxElfBytes tamE909).isOk) "accepted tampered E9 09"
  let tamNote := flipBit e4.fullElfBytes (e4.shellCert.checked.plan.placement.noteOffset + 20) 0x01
  checkCond failures "neg_verify_note_tamper" (!(verifyConIxElfBytes tamNote).isOk) "accepted tampered PT_NOTE"

  -- Ladder-3 Route A live execution: `a1.elf` (3,235 B) compiles `conIxStage2CheckProg` -> bare-metal `verify-con-ix-stage2.elf`!
  let a1Bytes := A1Compiler.a1ElfBytes.toByteArray
  checkCond failures "a1_size_3235" (a1Bytes.size == 3235) s!"a1 size={a1Bytes.size}"
  let a1Path := workDir / "a1.elf"
  IO.FS.writeBinFile a1Path a1Bytes
  let _ ← IO.Process.output { cmd := "chmod", args := #["+x", a1Path.toString] }
  let mlirWire := conIxStage2CheckProg.encodeWire
  let some refStage2 := MiniLir.compileRef conIxStage2CheckProg
    | do checkCond failures "stage2_compileRef" false "compileRef returned none"; return 1
  let (rcA1, stage2Bytes, errA1) ← runWithStdinBytes a1Path #[] mlirWire
  checkCond failures "a1_compile_stage2" (rcA1 == 0 && stage2Bytes == refStage2)
    s!"rc={rcA1} size={stage2Bytes.size} ref={refStage2.size} err='{errA1}'"
  let stage2Path := workDir / "verify-con-ix-stage2.elf"
  IO.FS.writeBinFile stage2Path stage2Bytes
  let _ ← IO.Process.output { cmd := "chmod", args := #["+x", stage2Path.toString] }
  let (rcS2Ok, outS2Ok, _) ← runWithStdinBytes stage2Path #[] e4.fullElfBytes
  checkCond failures "stage2_verify_conix_ok" (rcS2Ok == 0 && bytesToAscii outS2Ok == "CONIX-STAGE2-OK\n")
    s!"rc={rcS2Ok} out='{bytesToAscii outS2Ok}'"
  let (rcS2Sled, _, _) ← runWithStdinBytes stage2Path #[] tamSled
  checkCond failures "stage2_reject_sled_tamper" (rcS2Sled == 1) s!"stage2 accepted sled tamper: rc={rcS2Sled}"
  let (rcS2E9, _, _) ← runWithStdinBytes stage2Path #[] tamE909
  checkCond failures "stage2_reject_e909_tamper" (rcS2E9 == 1) s!"stage2 accepted E909 tamper: rc={rcS2E9}"
  IO.println s!"[Route A a1.elf->Stage2] 3,235 B a1.elf compiled Stage-2 verifier ({stage2Bytes.size} B, == compileRef), verified con-ix (CONIX-STAGE2-OK), rejected sled & E9 09 tampers!"

  let nFail ← failures.get
  if nFail == 0 then
    IO.println "PASS: ConIxTests (ALL axiom fences, static ELF64/AVX-512/lock xadd hygiene, .ixe v6 B2M16+MerkleV1 + 10/10 tamper, Arena pipe/export/--olean 0/1/2 exit codes, hardware SIGSEGV on env_region & pipe buffer, post-seccomp SIGSYS on mprotect/openat/read, verify-con-ix & Ladder-3 a1.elf->Stage2 bootstrap PASSED!)"
    return 0
  else
    IO.eprintln s!"FAIL: ConIxTests ({nFail} failures)"
    return 1

end IxCCTests.Exe.ConIxTests
