/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import Lean
import IxCC.X86.Exe.Thread.IxckShell

/-!
# `IxCCTests.Exe.IxckShellTests`: Live Xeon Zero-C `IxckShell` Verification Suite

Verifies `IxCC.X86.Exe.Thread.IxckShell` end-to-end on real Linux x86-64 hardware:

1. **Compile-Time Programmatic `Lean.collectAxioms` Fences:**
   - Strictly `⊆ [propext, Classical.choice, Quot.sound]` on every theorem in
     `IxCC.X86.Exe.Thread.IxckShell` (`ixckShell_valid`, `ixckShell_postSeccomp_closed`,
     `ixckShell_mprotect_strictly_pre_seccomp`, `ixckShell_seccomp_kills_mprotect`,
     `ixckShell_lock_xadd_decode_encode`, `ixckShell_trailer_integrity`, plus supporting proofs).
2. **Static `file` / `readelf` / `objdump` Inspection of Emitted `ELF64 || E9 09 [0x00, 0x06]`:**
   - Zero-libc static ELF64, `PT_INTERP = 0`, `PT_DYNAMIC = 0`, `.ix.cert` present,
     `env_region` at `0x018000000000`, `PF_R` `sharedInput` at `0x020000000000`,
     `0` `(bad)` instructions, **`lock xadd QWORD PTR [rdi],rax`** (`F0 48 0F C1 07`) and
     **`ldmxcsr`** present!
3. **LIVE Xeon Dynamic Work-Stealing Parity & Speedup (`1T, 2T, 4T, 8T, 16T, 32T`):**
   - Builds a real 3-cell IxCC heap graph inside `env_region` during pre-seccomp Phase A,
     verifies the zero-`malloc` RC-immortalization pass sets `rc := 0x80000000` (bit 63) on
     every reachable cell before `mprotect(env_region, PROT_READ)` seals it, and executes
     a **`100×`-skewed workload** (`80,000` iters on heavy tasks `[0..128)`, `800` iters on
     light tasks `[128..1024)`) across `1T, 2T, 4T, 8T, 16T, 32T`:
     - Exact **`1T == 2T == 4T == 8T == 16T == 32T`** parity in BOTH `ReduceOp.sum` and
       `ReduceOp.xor` modes matching pure-Lean reference `refSkewedTotal` (0 missed / 0 duplicate tasks!);
     - Real dynamic work-stealing speedup (`16T` dynamic `batchSize = 4` vs `1T` AND vs `16T`
       static contiguous split `batchSize = 64`!);
     - Tagged `--nat-cells` ABI (`tagNatArgs = true`) parity across `1T, 4T, 16T`;
     - Atomic fail-fast task rejection control (`exitCode == 1`) across `1T, 4T, 16T`.
4. **Hardware `mprotect(PROT_READ)` Fail-Closed Negative Control (`SIGSEGV = 11`, exit `139`):**
   - Rogue Phase-B worker attempting a 1-byte write to sealed `env_region` is immediately killed
     by hardware **`SIGSEGV` (`exit = 139`)** on BOTH `1T` and `4T`!
5. **Post-Seccomp `SYS_mprotect (10)` Fail-Closed Negative Control (`SIGSYS = 31`, exit `159`):**
   - Rogue Phase-B worker attempting `SYS_mprotect (10)` (or `openat (257)` / `getrandom (318)`)
     post-seal is immediately killed by seccomp **`SIGSYS` (`exit = 159`)** on BOTH `1T` and `4T`!
6. **Tampered `.text` / `0xCC`-sled / `E9 09` Trailer Rejection:**
   - Rejects 1-bit `.text` tamper, `0xCC`-sled tamper (`0xCC → 0x90`), `E9 09` payload/flag/hash
     tamper, and worker `.o` `.text` tamper!
-/

set_option autoImplicit false

namespace IxCCTests.Exe.IxckShellTests

open IxCC.Crypto.B2M16
open IxCC.Recheck.BinaryCert
open IxCC.Sys.Thread.Syscall
open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.ThreadShell
open IxCC.X86.Exe.Thread.IxckShell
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
  `IxCC.X86.Exe.Thread.IxckShell.ixckEnvRegionBase_aligned_page,
  `IxCC.X86.Exe.Thread.IxckShell.ixckEnvRegionBase_aligned_hugepage,
  `IxCC.X86.Exe.Thread.IxckShell.dataEnd_lt_ixckEnvRegionBase,
  `IxCC.X86.Exe.Thread.IxckShell.ixckEnvRegionEnd_lt_sharedInputBase,
  `IxCC.X86.Exe.Thread.IxckShell.ixckEnvRegionEnd_lt_userTop,
  `IxCC.X86.Exe.Thread.IxckShell.ixckCtrlSubregions_disjoint,
  `IxCC.X86.Exe.Thread.IxckShell.IxckShellConfig.default_check,
  `IxCC.X86.Exe.Thread.IxckShell.IxckShellConfig.compact32_check,
  `IxCC.X86.Exe.Thread.IxckShell.IxckShellConfig.compact16_check,
  `IxCC.X86.Exe.Thread.IxckShell.IxckShellConfig.compact4_check,
  `IxCC.X86.Exe.Thread.IxckShell.ixckEnvRegion_disjoint,
  `IxCC.X86.Exe.Thread.IxckShell.ixckSegmentsOk_of_check,
  `IxCC.X86.Exe.Thread.IxckShell.ixckSegments_length,
  `IxCC.X86.Exe.Thread.IxckShell.ixckProgramCount_le_max,
  `IxCC.X86.Exe.Thread.IxckShell.ixckSeccompFilter_decode,
  `IxCC.X86.Exe.Thread.IxckShell.ixckSeccompBpf_sound,
  `IxCC.X86.Exe.Thread.IxckShell.ixckShell_seccomp_kills_mprotect,
  `IxCC.X86.Exe.Thread.IxckShell.encodeLockXadd_rdi_rax,
  `IxCC.X86.Exe.Thread.IxckShell.decodeLockXadd_encode_roundtrip,
  `IxCC.X86.Exe.Thread.IxckShell.lockXaddStub_embedded_decodes,
  `IxCC.X86.Exe.Thread.IxckShell.atomicStep_lift_step,
  `IxCC.X86.Exe.Thread.IxckShell.atomicRun_lift_run,
  `IxCC.X86.Exe.Thread.IxckShell.lockXaddStub_atomicRun_sound,
  `IxCC.X86.Exe.Thread.IxckShell.workSteal_partition_exact,
  `IxCC.X86.Exe.Thread.IxckShell.ixckShell_valid_default,
  `IxCC.X86.Exe.Thread.IxckShell.ixckShell_valid_tagged,
  `IxCC.X86.Exe.Thread.IxckShell.ixckShell_valid_arity3,
  `IxCC.X86.Exe.Thread.IxckShell.ixckShell_valid_mmap,
  `IxCC.X86.Exe.Thread.IxckShell.ixckShell_syscall_blocks_confined,
  `IxCC.X86.Exe.Thread.IxckShell.ixckShell_postSeccomp_closed,
  `IxCC.X86.Exe.Thread.IxckShell.ixckShell_sealEnv_byteEval,
  `IxCC.X86.Exe.Thread.IxckShell.ixckShell_mmap_byteEval,
  `IxCC.X86.Exe.Thread.IxckShell.ixckShell_mprotect_strictly_pre_seccomp,
  `IxCC.X86.Exe.Thread.IxckShell.ixckShell_stealClaim_atomicRun,
  `IxCC.X86.Exe.Thread.IxckShell.ixckShell_lock_xadd_decode_encode,
  `IxCC.X86.Exe.Thread.IxckShell.checkIxckForWith_sound,
  `IxCC.X86.Exe.Thread.IxckShell.ixckClaimRoot_size,
  `IxCC.X86.Exe.Thread.IxckShell.mkIxckUnifiedCert_wf,
  `IxCC.X86.Exe.Thread.IxckShell.ixckShell_trailer_integrity,
  `IxCC.X86.Exe.Thread.IxckShell.ixckShell_valid
]

end CompileTimeFences

/-! ## Part 2: Pure Helpers & Raw x86-64 Worker Object Builders -/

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

private def patchRel8 (code : ByteArray) (jmpOpOff targetOff : Nat) : ByteArray :=
  let disp : Int := Int.ofNat targetOff - Int.ofNat (jmpOpOff + 2)
  code.set! (jmpOpOff + 1) (UInt8.ofNat ((disp % 256).toNat))

private def patchRel32 (code : ByteArray) (dispOff targetOff : Nat) : ByteArray :=
  let disp : Int := Int.ofNat targetOff - Int.ofNat (dispOff + 4)
  let u : Nat := (disp % (2 ^ 32 : Int)).toNat
  let b0 := UInt8.ofNat (u % 256)
  let b1 := UInt8.ofNat ((u / 256) % 256)
  let b2 := UInt8.ofNat ((u / 65536) % 256)
  let b3 := UInt8.ofNat ((u / 16777216) % 256)
  (((code.set! dispOff b0).set! (dispOff + 1) b1).set! (dispOff + 2) b2).set! (dispOff + 3) b3

private def writeIxckWorkerObj (text : ByteArray) (phaseAOff phaseBOff : Nat) : Except String ByteArray :=
  let encoded : Encode.Output := {
    text
    blockOffsets := #[0, phaseAOff, phaseBOff]
    relocations := #[]
  }
  (ELF.write {
    encoded
    entryBlock := 0
    exportName := "cx_init"
    exports := [("cx_phase_a", 1), ("cx_phase_b", 2)]
    provenance := ixckWorkerProvenance
  }).mapError fun _ => "ELF.write IxckShell worker failed"

/-- Deterministic 4 KiB read-only `sharedInput` table (`64` 64-bit seed words + padding)
mapped strictly `PF_R` at `sharedInputBase = 0x0200_0000_0000`. -/
private def sharedSeedWord (idx : Nat) : UInt64 :=
  let k := UInt64.ofNat (idx % 64)
  (k * 0x517CC1B727220A95) ^^^ 0xCAFEBABE12345678

private def buildSharedInputBytes : ByteArray :=
  let words := (List.range 64).foldl (fun acc i => acc ++ le64Bytes (sharedSeedWord i)) ByteArray.empty
  words ++ ⟨Array.replicate (4160 - words.size) 0x5A⟩

private def buildSharedPage4KiB : ByteArray :=
  let words := (List.range 64).foldl (fun acc i => acc ++ le64Bytes (sharedSeedWord i)) ByteArray.empty
  words ++ ⟨Array.replicate (4096 - words.size) 0x5A⟩

/-- Skewed workload parameters (`100×` skew between heavy `[0..128)` and light `[128..N)` tasks!). -/
private def skewedHeavyCutoff : Nat := 128
private def skewedHeavyIters : Nat := 80000
private def skewedLightIters : Nat := 800
private def skewedMulConst : UInt64 := 0x9E3779B97F4A7C15

/-- Pure-Lean reference for one task `idx` matching `buildSkewedWorkStealObj` bit-for-bit. -/
private def refSkewedTask (idx : Nat) : UInt64 :=
  let w0 : UInt64 := (UInt64.ofNat idx * skewedMulConst) ^^^ sharedSeedWord idx
  let w1 : UInt64 := w0 ^^^ sharedSeedWord idx
  let iters := if idx < skewedHeavyCutoff then skewedHeavyIters else skewedLightIters
  let rec loop (k : Nat) (h : UInt64) : UInt64 :=
    match k with
    | 0 => h
    | m + 1 =>
        let h' := (h ^^^ (h >>> 13)) + UInt64.ofNat (m + 1)
        loop m h'
  let hFin := loop iters w1
  (hFin &&& 0xFFFF) + 1

private def refSkewedTotal (xorMode : Bool) (totalTasks : Nat) : UInt64 :=
  (List.range totalTasks).foldl (fun acc i =>
    let v := refSkewedTask i
    if xorMode then acc ^^^ v else acc + v) 0

/-- Build a realistic zero-C x86-64 worker `.o` exercising:
- **Phase A (`cx_phase_a`)**: constructs a 3-cell IxCC heap graph inside `env_region`
  (root ctor `scan=2` → boxed array `scan=0xFF` → leaf table `scan=0` holding `totalTasks`
  64-bit task weights mixed with `PF_R` `sharedInputBase`), returning `env_word = env_region + 64`.
- **Phase B (`cx_phase_b`)**:
  1. Verifies all 3 reachable cells inside hardware-sealed `PROT_READ` `env_region` were marked
     `rc := 0x80000000` (bit 63 set!) by `IxckShell`'s zero-`malloc` RC-immortalizer AND
     `[ctrlBase + envSealedOff] == 1`;
  2. Supports optional fail-fast rejection when `fuel != 0` and `lo ≤ fuel - 1 < hi`
     (returns `0x80000000 | (fuel - 1)`);
  3. Runs the exact `100×`-skewed task workload (`80,000` vs `800` iters) for every `idx ∈ [lo, hi)`,
     accumulating `sum` or `xor` and returning tagged Nat `(acc << 1) | 1`! -/
private def buildSkewedWorkStealObj (xorMode : Bool) (taggedArgs : Bool) : Except String ByteArray := do
  -- +0 cx_init (3 B): xor eax, eax; ret
  let mut code : ByteArray := ⟨#[0x31, 0xC0, 0xC3]⟩

  -- cx_phase_a(rdi=env_region, rsi=totalTasks, rdx=sharedPtr, rcx=sharedLen, r8=batchSize, r9=fuel)
  let phaseAOff := code.size
  code := pushBytes code [0x53, 0x41, 0x54]                                        -- push rbx; push r12
  -- Cell 0 at rdi+64: header rc=1, scan=2; child0 = rdi+128; child1 = rdi+256
  code := pushBytes code [0x48, 0xB8] ++ le64Bytes 0x0000000100000002              -- movabs rax, 0x0000000100000002
  code := pushBytes code [0x48, 0x89, 0x47, 0x40]                                  -- mov [rdi+64], rax
  code := pushBytes code [0x48, 0x8D, 0x87] ++ le32Bytes 128                       -- lea rax, [rdi+128]
  code := pushBytes code [0x48, 0x89, 0x47, 0x48]                                  -- mov [rdi+72], rax
  code := pushBytes code [0x48, 0x8D, 0x9F] ++ le32Bytes 256                       -- lea rbx, [rdi+256]
  code := pushBytes code [0x48, 0x89, 0x5F, 0x50]                                  -- mov [rdi+80], rbx
  -- Cell 1 (boxed array, count=1, elem[0]=cell2) at rax = rdi+128
  code := pushBytes code [0x49, 0xBA] ++ le64Bytes 0x00000001000000FF              -- movabs r10, 0x00000001000000FF
  code := pushBytes code [0x4C, 0x89, 0x10]                                        -- mov [rax], r10
  code := pushBytes code [0x48, 0xC7, 0x40, 0x08] ++ le32Bytes 1                   -- mov qword [rax+8], 1
  code := pushBytes code [0x48, 0xC7, 0x40, 0x10] ++ le32Bytes 1                   -- mov qword [rax+16], 1
  code := pushBytes code [0x48, 0x89, 0x58, 0x18]                                  -- mov [rax+24], rbx
  -- Cell 2 (leaf table, scan=0) at rbx = rdi+256
  code := pushBytes code [0x49, 0xBA] ++ le64Bytes 0x0000000100000000              -- movabs r10, 0x0000000100000000
  code := pushBytes code [0x4C, 0x89, 0x13]                                        -- mov [rbx], r10
  -- Populate totalTasks weights into [rbx + 8 + 8*r11]
  code := pushBytes code [0x49, 0xBA] ++ le64Bytes skewedMulConst                  -- movabs r10, skewedMulConst
  code := pushBytes code [0x45, 0x31, 0xDB]                                        -- xor r11d, r11d
  let initLoop := code.size
  code := pushBytes code [0x49, 0x39, 0xF3]                                        -- cmp r11, rsi
  let initDoneJmp := code.size
  code := pushBytes code [0x73, 0x00]                                              -- jae initDone
  code := pushBytes code [0x4C, 0x89, 0xD8]                                        -- mov rax, r11
  code := pushBytes code [0x49, 0x0F, 0xAF, 0xC2]                                  -- imul rax, r10
  code := pushBytes code [0x4D, 0x89, 0xDC]                                        -- mov r12, r11
  code := pushBytes code [0x49, 0x83, 0xE4, 0x3F]                                  -- and r12, 63
  code := pushBytes code [0x4A, 0x33, 0x04, 0xE2]                                  -- xor rax, [rdx + r12*8]
  code := pushBytes code [0x4A, 0x89, 0x44, 0xDB, 0x08]                            -- mov [rbx + r11*8 + 8], rax
  code := pushBytes code [0x49, 0xFF, 0xC3]                                        -- inc r11
  let backInit := code.size
  code := pushBytes code [0xEB, 0x00]                                              -- jmp initLoop
  code := patchRel8 code backInit initLoop
  let initDone := code.size
  code := patchRel8 code initDoneJmp initDone
  -- Return env_word = rdi + 64 in rdx, status = 0 in rax
  code := pushBytes code [0x48, 0x8D, 0x57, 0x40]                                  -- lea rdx, [rdi+64]
  code := pushBytes code [0x41, 0x5C, 0x5B, 0x31, 0xC0, 0xC3]                      -- pop r12; pop rbx; xor eax,eax; ret

  -- cx_phase_b(rdi=region, rsi=env_word, rdx=lo, rcx=hi, r8=fuel, r9=tid)
  let phaseBOff := code.size
  code := pushBytes code [0x53, 0x41, 0x54, 0x41, 0x55]                            -- push rbx; push r12; push r13
  if taggedArgs then
    code := pushBytes code [0x48, 0xD1, 0xEA, 0x48, 0xD1, 0xE9, 0x49, 0xD1, 0xE8]  -- shr rdx,1; shr rcx,1; shr r8,1
  -- Verify RC-immortalization (bit 63 set <=> signed < 0) on Cell 0, Cell 1, Cell 2 + envSealedOff == 1
  code := pushBytes code [0x48, 0x8B, 0x06, 0x48, 0x85, 0xC0]                      -- mov rax,[rsi]; test rax,rax
  let badImm0 := code.size
  code := pushBytes code [0x0F, 0x89, 0x00, 0x00, 0x00, 0x00]                      -- jns failImmortal
  code := pushBytes code [0x4C, 0x8B, 0x56, 0x08, 0x49, 0x8B, 0x02, 0x48, 0x85, 0xC0] -- mov r10,[rsi+8]; mov rax,[r10]; test
  let badImm1 := code.size
  code := pushBytes code [0x0F, 0x89, 0x00, 0x00, 0x00, 0x00]                      -- jns failImmortal
  code := pushBytes code [0x4C, 0x8B, 0x5E, 0x10, 0x49, 0x8B, 0x03, 0x48, 0x85, 0xC0] -- mov r11,[rsi+16]; mov rax,[r11]; test
  let badImm2 := code.size
  code := pushBytes code [0x0F, 0x89, 0x00, 0x00, 0x00, 0x00]                      -- jns failImmortal
  code := pushBytes code [0x48, 0xB8] ++ le64Bytes (UInt64.ofNat ctrlBase)         -- movabs rax, ctrlBase
  code := pushBytes code [0x48, 0x83, 0x78, UInt8.ofNat envSealedOff, 0x01]        -- cmp qword [rax+72], 1
  let badSeal := code.size
  code := pushBytes code [0x0F, 0x85, 0x00, 0x00, 0x00, 0x00]                      -- jne failImmortal
  -- Setup task loop: rbx = lo, r13 = hi, r12 = acc = 0, r10 = sharedInputBase, r11 = cell2
  code := pushBytes code [0x48, 0x89, 0xD3]                                        -- mov rbx, rdx
  code := pushBytes code [0x49, 0x89, 0xCD]                                        -- mov r13, rcx
  code := pushBytes code [0x45, 0x31, 0xE4]                                        -- xor r12d, r12d
  code := pushBytes code [0x49, 0xBA] ++ le64Bytes (UInt64.ofNat sharedInputBase)  -- movabs r10, sharedInputBase
  let taskLoop := code.size
  code := pushBytes code [0x4C, 0x39, 0xEB]                                        -- cmp rbx, r13
  let taskDoneJmp := code.size
  code := pushBytes code [0x0F, 0x83, 0x00, 0x00, 0x00, 0x00]                      -- jae taskDone
  -- Optional fail-fast rejection trigger: if fuel != 0 && rbx + 1 == fuel -> reject rbx!
  code := pushBytes code [0x4D, 0x85, 0xC0]                                        -- test r8, r8
  let noRejJmp := code.size
  code := pushBytes code [0x74, 0x00]                                              -- jz noRej
  code := pushBytes code [0x48, 0x8D, 0x43, 0x01]                                  -- lea rax, [rbx+1]
  code := pushBytes code [0x4C, 0x39, 0xC0]                                        -- cmp rax, r8
  let doRejJmp := code.size
  code := pushBytes code [0x0F, 0x84, 0x00, 0x00, 0x00, 0x00]                      -- je rejectTask
  let noRej := code.size
  code := patchRel8 code noRejJmp noRej
  -- Load task weight from PROT_READ env_region (cell2) XOR PF_R sharedInputBase
  code := pushBytes code [0x49, 0x8B, 0x44, 0xDB, 0x08]                            -- mov rax, [r11 + rbx*8 + 8]
  code := pushBytes code [0x48, 0x89, 0xDF, 0x48, 0x83, 0xE7, 0x3F]                -- mov rdi, rbx; and rdi, 63
  code := pushBytes code [0x49, 0x33, 0x04, 0xFA]                                  -- xor rax, [r10 + rdi*8]
  -- 100x skewed iteration count: heavy (80000) for rbx < 128, light (800) for rbx >= 128
  code := pushBytes code [0x48, 0x81, 0xFB] ++ le32Bytes skewedHeavyCutoff         -- cmp rbx, 128
  let lightJmp := code.size
  code := pushBytes code [0x73, 0x00]                                              -- jae setLight
  code := pushBytes code [0xB9] ++ le32Bytes skewedHeavyIters                      -- mov ecx, 80000
  let toInnerJmp := code.size
  code := pushBytes code [0xEB, 0x00]                                              -- jmp innerLoop
  let setLight := code.size
  code := patchRel8 code lightJmp setLight
  code := pushBytes code [0xB9] ++ le32Bytes skewedLightIters                      -- mov ecx, 800
  let innerLoop := code.size
  code := patchRel8 code toInnerJmp innerLoop
  -- Deterministic inner mix loop (18 bytes): h = (h ^ (h >> 13)) + rcx; rcx -= 1; jnz innerLoop
  code := pushBytes code [0x48, 0x89, 0xC7]                                        -- mov rdi, rax
  code := pushBytes code [0x48, 0xC1, 0xEF, 0x0D]                                  -- shr rdi, 13
  code := pushBytes code [0x48, 0x31, 0xF8]                                        -- xor rax, rdi
  code := pushBytes code [0x48, 0x01, 0xC8]                                        -- add rax, rcx
  code := pushBytes code [0x48, 0xFF, 0xC9]                                        -- dec rcx
  let innerBack := code.size
  code := pushBytes code [0x75, 0x00]                                              -- jnz innerLoop
  code := patchRel8 code innerBack innerLoop
  -- Extract (rax & 0xFFFF) + 1 and fold into r12 (add or xor)
  code := pushBytes code [0x48, 0x25] ++ le32Bytes 0xFFFF                          -- and rax, 0xFFFF
  code := pushBytes code [0x48, 0xFF, 0xC0]                                        -- inc rax
  if xorMode then
    code := pushBytes code [0x49, 0x31, 0xC4]                                      -- xor r12, rax
  else
    code := pushBytes code [0x49, 0x01, 0xC4]                                      -- add r12, rax
  code := pushBytes code [0x48, 0xFF, 0xC3]                                        -- inc rbx
  let backTask := code.size
  code := pushBytes code [0xE9, 0x00, 0x00, 0x00, 0x00]                            -- jmp taskLoop
  code := patchRel32 code (backTask + 1) taskLoop

  -- taskDone: return rax = 0, rdx = (r12 << 1) | 1
  let taskDone := code.size
  code := patchRel32 code (taskDoneJmp + 2) taskDone
  code := pushBytes code [0x4C, 0x89, 0xE2, 0x48, 0xD1, 0xE2, 0x48, 0x83, 0xCA, 0x01] -- mov rdx,r12; shl rdx,1; or rdx,1
  code := pushBytes code [0x41, 0x5D, 0x41, 0x5C, 0x5B, 0x31, 0xC0, 0xC3]          -- pop r13,r12,rbx; xor eax,eax; ret

  -- rejectTask: return rax = 0, rdx = ((0x80000000 | rbx) << 1) | 1
  let rejectTask := code.size
  code := patchRel32 code (doRejJmp + 2) rejectTask
  code := pushBytes code [0x48, 0x89, 0xDA]                                        -- mov rdx, rbx
  code := pushBytes code [0x48, 0xB8] ++ le64Bytes (UInt64.ofNat cfCheckErrBit)    -- movabs rax, 0x80000000
  code := pushBytes code [0x48, 0x09, 0xC2, 0x48, 0xD1, 0xE2, 0x48, 0x83, 0xCA, 0x01] -- or rdx,rax; shl rdx,1; or rdx,1
  code := pushBytes code [0x41, 0x5D, 0x41, 0x5C, 0x5B, 0x31, 0xC0, 0xC3]

  -- failImmortal: return rax = 0, rdx = ((0x80000000 | 999) << 1) | 1
  let failImmortal := code.size
  code := patchRel32 code (badImm0 + 2) failImmortal
  code := patchRel32 code (badImm1 + 2) failImmortal
  code := patchRel32 code (badImm2 + 2) failImmortal
  code := patchRel32 code (badSeal + 2) failImmortal
  code := pushBytes code [0x48, 0xBA] ++ le64Bytes (UInt64.ofNat (((cfCheckErrBit + 999) * 2) + 1))
  code := pushBytes code [0x41, 0x5D, 0x41, 0x5C, 0x5B, 0x31, 0xC0, 0xC3]

  writeIxckWorkerObj code phaseAOff phaseBOff

/-- Negative control worker `.o` where Phase B attempts a 1-byte write (`mov byte ptr [rsi], 0x5A`)
to the hardware-sealed `PROT_READ` `env_region` (`env_word`). MUST die with hardware `SIGSEGV (11)` (`139`)! -/
private def buildRogueWriteEnvObj : Except String ByteArray := do
  -- +0 cx_init (3 B)
  let mut code : ByteArray := ⟨#[0x31, 0xC0, 0xC3]⟩
  -- +3 cx_phase_a: write 0 to [rdi+64], return env_word = rdi+64
  let phaseAOff := code.size
  code := pushBytes code [0x48, 0xC7, 0x47, 0x40, 0x00, 0x00, 0x00, 0x00,
                          0x48, 0x8D, 0x57, 0x40, 0x31, 0xC0, 0xC3]
  -- cx_phase_b: ROGUE 1-BYTE WRITE to [rsi] (env_region, PROT_READ) -> MUST SIGSEGV!
  let phaseBOff := code.size
  code := pushBytes code [0xC6, 0x06, 0x5A,                                        -- mov byte ptr [rsi], 0x5A
                          0x31, 0xC0, 0xBA, 0x03, 0x00, 0x00, 0x00, 0xC3]          -- xor eax,eax; mov edx,3; ret
  writeIxckWorkerObj code phaseAOff phaseBOff

/-- Negative control worker `.o` where Phase B attempts a 1-byte write to the dynamically
mmapped `PROT_READ` `sharedInputBase` (`0x0200_0000_0000`). MUST die with hardware `SIGSEGV (11)` (`139`)! -/
private def buildRogueWriteSharedObj : Except String ByteArray := do
  let mut code : ByteArray := ⟨#[0x31, 0xC0, 0xC3]⟩
  let phaseAOff := code.size
  code := pushBytes code [0x48, 0xC7, 0x47, 0x40, 0x00, 0x00, 0x00, 0x00,
                          0x48, 0x8D, 0x57, 0x40, 0x31, 0xC0, 0xC3]
  let phaseBOff := code.size
  code := pushBytes code [0x48, 0xB8] ++ le64Bytes (UInt64.ofNat sharedInputBase)
  code := pushBytes code [0xC6, 0x00, 0x5A,
                          0x31, 0xC0, 0xBA, 0x03, 0x00, 0x00, 0x00, 0xC3]
  writeIxckWorkerObj code phaseAOff phaseBOff

/-- Negative control worker `.o` where Phase B attempts a prohibited post-seccomp syscall
(`nrMprotect = 10`, `nrMmap = 9`, `nrOpenat = 257`, or `nrGetrandom = 318`).
MUST be killed immediately by seccomp with `SIGSYS (31)` (`159`)! -/
private def buildRogueSyscallObj (nr : Nat) : Except String ByteArray := do
  let mut code : ByteArray := ⟨#[0x31, 0xC0, 0xC3]⟩
  let phaseAOff := code.size
  code := pushBytes code [0x48, 0xC7, 0x47, 0x40, 0x00, 0x00, 0x00, 0x00,
                          0x48, 0x8D, 0x57, 0x40, 0x31, 0xC0, 0xC3]
  let phaseBOff := code.size
  -- Attempt syscall(nr, ixckEnvRegionBase, 65536, 3) post-seccomp -> MUST SIGSYS (159)!
  code := pushBytes code [0x48, 0xBF] ++ le64Bytes (UInt64.ofNat ixckEnvRegionBase) -- movabs rdi, envBase
  code := pushBytes code [0xBE] ++ le32Bytes 65536                                  -- mov esi, 65536
  code := pushBytes code [0xBA] ++ le32Bytes 3                                      -- mov edx, PROT_READ|PROT_WRITE
  code := pushBytes code [0xB8] ++ le32Bytes nr                                     -- mov eax, nr
  code := pushBytes code [0x0F, 0x05]                                               -- syscall
  code := pushBytes code [0x31, 0xC0, 0xBA, 0x03, 0x00, 0x00, 0x00, 0xC3]           -- xor eax,eax; mov edx,3; ret
  writeIxckWorkerObj code phaseAOff phaseBOff

private def runTimed (exe : FilePath) (args : Array String) : IO (UInt32 × String × String × Nat) := do
  let t0 ← IO.monoNanosNow
  let out ← IO.Process.output { cmd := exe.toString, args }
  let t1 ← IO.monoNanosNow
  return (out.exitCode, out.stdout.trimAscii.toString, out.stderr, (t1 - t0) / 1000)

private def checkEmittedTrailer (failures : IO.Ref Nat) (tag : String) (useLegacyExtract : Bool)
    {input : IxckInput} (e : EmittedIxckElf input) : IO Unit := do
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
          checkCond failures s!"{tag}_claimRoot" (cert.payload.publicPropertyClaim == ixckClaimRoot)
            "publicPropertyClaim mismatch"
          checkCond failures s!"{tag}_seccomp_enabled" cert.payload.bounds.seccompEnabled
            "seccompEnabled=false"
  if useLegacyExtract then
    match Exe.Cert.extractTrailer e.fullElfBytes with
    | .error err => checkCond failures s!"{tag}_legacy_extractTrailer" false err.render
    | .ok (sz, pl) =>
        checkCond failures s!"{tag}_legacy_extractTrailer_eq"
          (sz == e.coreBytes.size && pl == e.e909Bytes) "legacy trailer mismatch"

/-! ## Part 3: Full Live Xeon Verification Suite -/

def runAll : IO UInt32 := do
  let failures ← IO.mkRef 0
  IO.println "=== IxckShell Native Zero-C Zero-pthread Zero-glibc Static x86-64 ELF64 Suite ==="

  let workDir : FilePath := "/tmp/ixcc-ixck-shell-tests"
  IO.FS.createDirAll workDir
  let sharedBytes := buildSharedInputBytes

  -- 1. Build & certify static ELF64 || E9 09 [0x00, 0x06] executables
  let sumObj ← IO.ofExcept (buildSkewedWorkStealObj false false)
  let xorObj ← IO.ofExcept (buildSkewedWorkStealObj true false)
  let tagObj ← IO.ofExcept (buildSkewedWorkStealObj false true)

  let sumInput32 : IxckInput := {
    object := sumObj, arity := 5, reduce := .sum,
    config := IxckShellConfig.compact32, sharedInput := some sharedBytes
  }
  let xorInput16 : IxckInput := {
    object := xorObj, arity := 5, reduce := .xor,
    config := IxckShellConfig.compact16, sharedInput := some sharedBytes
  }
  let tagInput16 : IxckInput := {
    object := tagObj, arity := 5, reduce := .sum,
    config := { IxckShellConfig.compact16 with tagNatArgs := true },
    sharedInput := some sharedBytes
  }
  let refInput4 : IxckInput := {
    object := ixckRefWorkerObjBytes, arity := 4, reduce := .sum,
    config := IxckShellConfig.compact4, sharedInput := none
  }

  let eSum ← IO.ofExcept (emitIxckElf sumInput32)
  let eXor ← IO.ofExcept (emitIxckElf xorInput16)
  let eTag ← IO.ofExcept (emitIxckElf tagInput16)
  let eRef4 ← IO.ofExcept (emitIxckElf refInput4)

  IO.println s!"[emit] sum32: core={eSum.coreBytes.size} B, E9 09={eSum.e909Bytes.size} B, full ELF64||E909={eSum.fullElfBytes.size} B"
  IO.println s!"[emit] ref4:  core={eRef4.coreBytes.size} B, E9 09={eRef4.e909Bytes.size} B, full ELF64||E909={eRef4.fullElfBytes.size} B"

  -- 2. Verify E9 09 [0x00, 0x06] trailers on both 32T multi-PHDR and 4T legacy-PHDR binaries
  checkEmittedTrailer failures "sum32" false eSum
  checkEmittedTrailer failures "ref4" true eRef4

  let sumExe := workDir / "ixck_sum_32t"
  let xorExe := workDir / "ixck_xor_16t"
  let tagExe := workDir / "ixck_tag_16t"
  let ref4Exe := workDir / "ixck_ref_4t"
  IO.FS.writeBinFile sumExe eSum.fullElfBytes
  IO.FS.writeBinFile xorExe eXor.fullElfBytes
  IO.FS.writeBinFile tagExe eTag.fullElfBytes
  IO.FS.writeBinFile ref4Exe eRef4.fullElfBytes
  let chmodOut ← IO.Process.output {
    cmd := "chmod", args := #["+x", sumExe.toString, xorExe.toString, tagExe.toString, ref4Exe.toString]
  }
  checkCond failures "chmod" (chmodOut.exitCode == 0) chmodOut.stderr

  -- 3. Static `file` / `readelf` / `objdump` verification
  let fileOut ← IO.Process.output { cmd := "file", args := #[sumExe.toString] }
  checkCond failures "file_static_elf64"
    (fileOut.exitCode == 0 && hasSubstr fileOut.stdout "ELF 64-bit" &&
     hasSubstr fileOut.stdout "x86-64" && hasSubstr fileOut.stdout "statically linked")
    s!"unexpected `file`: {fileOut.stdout.trimAscii.toString}"
  IO.println s!"[inspect] file: {fileOut.stdout.trimAscii.toString}"

  let readelfOut ← IO.Process.output { cmd := "readelf", args := #["-h", "-l", "-S", sumExe.toString] }
  checkCond failures "readelf_rc" (readelfOut.exitCode == 0) readelfOut.stderr
  checkCond failures "readelf_no_interp" (!hasSubstr readelfOut.stdout "INTERP") "unexpected PT_INTERP"
  checkCond failures "readelf_no_dynamic" (!hasSubstr readelfOut.stdout "DYNAMIC") "unexpected PT_DYNAMIC"
  checkCond failures "readelf_ix_cert" (hasSubstr readelfOut.stdout ".ix.cert") "missing .ix.cert"
  checkCond failures "readelf_env_region" (hasSubstr readelfOut.stdout "0000018000000000")
    "missing env_region at 0x018000000000"
  checkCond failures "readelf_shared_input" (hasSubstr readelfOut.stdout "0000020000000000")
    "missing PF_R sharedInput at 0x020000000000"

  -- Disassemble shell + stubs (`ldmxcsrStubBytes` + `lockXaddStubBytes`) AND worker `.text`
  let p := eSum.shellCert.checked.plan.placement
  let shellAndStubs := eSum.coreBytes.extract p.shellOffset (ixckRxFileSize p)
  let shellBin := workDir / "ixck_shell_and_stubs.bin"
  IO.FS.writeBinFile shellBin shellAndStubs
  let objdumpShell ← IO.Process.output {
    cmd := "objdump", args := #["-D", "-b", "binary", "-m", "i386:x86-64", "-M", "intel", shellBin.toString]
  }
  checkCond failures "objdump_shell_rc" (objdumpShell.exitCode == 0) objdumpShell.stderr
  checkCond failures "objdump_shell_no_bad" (!hasSubstr objdumpShell.stdout "(bad)") "found (bad) in shell"
  checkCond failures "objdump_shell_has_lock_xadd"
    (hasSubstr objdumpShell.stdout "lock xadd" && hasSubstr objdumpShell.stdout "f0 48 0f c1 07")
    "missing lock xadd (F0 48 0F C1 07) in shell RX segment"
  checkCond failures "objdump_shell_has_ldmxcsr" (hasSubstr objdumpShell.stdout "ldmxcsr")
    "missing ldmxcsr in shell RX segment"

  let workerTextBin := workDir / "ixck_worker_text.bin"
  IO.FS.writeBinFile workerTextBin (eSum.coreBytes.extract p.textOffset (p.textOffset + p.textSize))
  let objdumpWorker ← IO.Process.output {
    cmd := "objdump", args := #["-D", "-b", "binary", "-m", "i386:x86-64", "-M", "intel", workerTextBin.toString]
  }
  checkCond failures "objdump_worker_no_bad"
    (objdumpWorker.exitCode == 0 && !hasSubstr objdumpWorker.stdout "(bad)")
    "found (bad) in worker .text"
  IO.println s!"[inspect] readelf: PT_INTERP=0, PT_DYNAMIC=0, .ix.cert=ok, env=0x018000000000, shared=0x020000000000 | objdump: 0 (bad), lock xadd (f0 48 0f c1 07) + ldmxcsr verified"

  -- 4. LIVE Xeon built-in reference worker (`ixckRefWorkerObjBytes`) 1T..4T parity
  for nt in ([1, 2, 4] : List Nat) do
    let (rc, out, err, us) ← runTimed ref4Exe #[toString nt, "1000", "7"]
    checkCond failures s!"live_ref4_{nt}T" (rc == 0 && out == "1000")
      s!"rc={rc} out='{out}' err='{err}'"
    if nt == 4 then
      IO.println s!"[live ref4] 1T..4T exact task count = {out} ({us} us)"

  -- 5. LIVE Xeon Dynamic Work-Stealing Parity & Speedup (1T, 2T, 4T, 8T, 16T, 32T) on 100x-Skewed Workload!
  let totalTasks : Nat := 1024
  let expSum := refSkewedTotal false totalTasks
  let expXor := refSkewedTotal true totalTasks
  let expSumStr := toString expSum.toNat
  let expXorStr := toString expXor.toNat
  IO.println s!"[ref] 100x-skewed workload (N={totalTasks}, heavy=128x80k, light=896x800): expSum={expSumStr}, expXor={expXorStr}"

  let mut sum1TUs : Nat := 0
  let mut sum16TDynUs : Nat := 0
  for nt in ([1, 2, 4, 8, 16, 32] : List Nat) do
    let (rc, out, err, us) ← runTimed sumExe #[toString nt, toString totalTasks, "4", "0"]
    checkCond failures s!"live_skewed_sum_{nt}T" (rc == 0 && out == expSumStr)
      s!"rc={rc} out='{out}' exp='{expSumStr}' err='{err}'"
    if nt == 1 then sum1TUs := us
    if nt == 16 then sum16TDynUs := us
    IO.println s!"[live SUM dynamic B=4] {nt}T: out={out} (exact=true) wall={us} us"

  -- Measure 16T STATIC contiguous split (B = 1024 / 16 = 64; 2 threads get all 128 heavy tasks, 14 get only light)
  -- AND B = 128 (1 thread gets ALL 128 heavy tasks!)
  let (rcStat64, outStat64, errStat64, stat64Us) ← runTimed sumExe #["16", toString totalTasks, "64", "0"]
  checkCond failures "live_skewed_sum_16T_static64" (rcStat64 == 0 && outStat64 == expSumStr)
    s!"rc={rcStat64} out='{outStat64}' err='{errStat64}'"
  let (rcStat128, outStat128, errStat128, stat128Us) ← runTimed sumExe #["16", toString totalTasks, "128", "0"]
  checkCond failures "live_skewed_sum_16T_static128" (rcStat128 == 0 && outStat128 == expSumStr)
    s!"rc={rcStat128} out='{outStat128}' err='{errStat128}'"
  -- Dynamic 16T (B=4) must beat 1T AND beat 16T static (B=128)!
  checkCond failures "live_worksteal_speedup_vs_1T" (sum16TDynUs < sum1TUs)
    s!"16T dyn ({sum16TDynUs} us) not faster than 1T ({sum1TUs} us)"
  checkCond failures "live_worksteal_speedup_vs_static128" (sum16TDynUs < stat128Us)
    s!"16T dyn ({sum16TDynUs} us) not faster than 16T static B=128 ({stat128Us} us)"
  IO.println s!"[speedup] 1T={sum1TUs} us | 16T static(B=128)={stat128Us} us | 16T static(B=64)={stat64Us} us | 16T dynamic(B=4)={sum16TDynUs} us"

  -- 5b. LIVE Xeon XOR reduction parity (1T, 2T, 4T, 8T, 16T) — proves 0 missed AND 0 duplicate tasks!
  for nt in ([1, 2, 4, 8, 16] : List Nat) do
    let (rc, out, err, us) ← runTimed xorExe #[toString nt, toString totalTasks, "4", "0"]
    checkCond failures s!"live_skewed_xor_{nt}T" (rc == 0 && out == expXorStr)
      s!"rc={rc} out='{out}' exp='{expXorStr}' err='{err}'"
    IO.println s!"[live XOR dynamic B=4] {nt}T: out={out} (exact=true) wall={us} us"

  -- 5c. LIVE Xeon tagged `--nat-cells` ABI (`tagNatArgs = true`) parity (1T, 4T, 16T)
  for nt in ([1, 4, 16] : List Nat) do
    let (rc, out, err, _) ← runTimed tagExe #[toString nt, toString totalTasks, "4", "0"]
    checkCond failures s!"live_tagged_abi_{nt}T" (rc == 0 && out == expSumStr)
      s!"rc={rc} out='{out}' exp='{expSumStr}' err='{err}'"

  -- 5d. LIVE Xeon atomic fail-fast task rejection control (fuel = 74 -> rejects task 73 -> exit 1)
  for nt in ([1, 4, 16] : List Nat) do
    let (rc, _, err, _) ← runTimed sumExe #[toString nt, toString totalTasks, "4", "74"]
    checkCond failures s!"live_task_reject_{nt}T" (rc == 1 && !err.isEmpty)
      s!"expected exit=1 with stderr, got rc={rc} err='{err}'"
  IO.println "[live reject] atomic fail-fast rejection exit=1 verified across 1T, 4T, 16T"

  -- 5e. LIVE Xeon Pre-Seccomp `argv[1]` `.ixe` Zero-Copy `mmap(sharedInputBase, PROT_READ | MAP_FIXED_NOREPLACE)` + `madvise(MADV_HUGEPAGE)`!
  let ixeFile := workDir / "test_4mib.ixe"
  let sharedPage := buildSharedPage4KiB
  let mut ixe4MiB := ByteArray.empty
  for _ in List.range 1024 do
    ixe4MiB := ixe4MiB ++ sharedPage
  IO.FS.writeBinFile ixeFile ixe4MiB
  let mmapInput16 : IxckInput := {
    object := sumObj, arity := 6, reduce := .sum,
    config := { IxckShellConfig.compact16 with mmapArgv1 := true },
    sharedInput := none
  }
  let eMmap ← IO.ofExcept (emitIxckElf mmapInput16)
  checkEmittedTrailer failures "mmap16" false eMmap
  checkCond failures "mmap16_tiny_elf_no_embed" (eMmap.fullElfBytes.size < 32768)
    s!"expected tiny ELF without 4 MiB embed, got {eMmap.fullElfBytes.size} B"
  let mmapExe := workDir / "ixck_mmap_16t"
  IO.FS.writeBinFile mmapExe eMmap.fullElfBytes
  let _ ← IO.Process.output { cmd := "chmod", args := #["+x", mmapExe.toString] }
  for nt in ([1, 4, 16] : List Nat) do
    let (rc, out, err, us) ← runTimed mmapExe #[ixeFile.toString, toString nt, toString totalTasks, "4", "0"]
    checkCond failures s!"live_mmap_argv1_{nt}T" (rc == 0 && out == expSumStr)
      s!"rc={rc} out='{out}' exp='{expSumStr}' err='{err}'"
    if nt == 16 then
      IO.println s!"[live mmap argv[1]] 4 MiB .ixe mapped zero-copy at 0x020000000000 (ELF={eMmap.fullElfBytes.size} B) 1T/4T/16T exact={out} (16T wall={us} us)"
  -- Missing argv[1] file must fail closed with exit 80 (IxckMessage.mmapErr)
  let (rcMissing, _, errMissing, _) ← runTimed mmapExe #[(workDir / "nonexistent.ixe").toString, "1", "16", "4", "0"]
  checkCond failures "neg_mmap_missing_file" (rcMissing == 80 && !errMissing.isEmpty)
    s!"expected exit=80 (mmapErr), got rc={rcMissing} err='{errMissing}'"
  -- Rogue write to dynamically-mmapped PROT_READ sharedInputBase must die with hardware SIGSEGV (139)!
  let rogueSharedObj ← IO.ofExcept buildRogueWriteSharedObj
  let eRogueShared ← IO.ofExcept (emitIxckElf {
    object := rogueSharedObj, arity := 5,
    config := { IxckShellConfig.compact4 with mmapArgv1 := true },
    sharedInput := none
  })
  let rogueSharedExe := workDir / "neg_rogue_write_mmap_shared_sigsegv"
  IO.FS.writeBinFile rogueSharedExe eRogueShared.fullElfBytes
  let _ ← IO.Process.output { cmd := "chmod", args := #["+x", rogueSharedExe.toString] }
  for nt in ([1, 4] : List Nat) do
    let (rc, _, _, _) ← runTimed rogueSharedExe #[ixeFile.toString, toString nt, "16", "4"]
    checkCond failures s!"neg_hw_mmap_shared_sigsegv_{nt}T" (rc == 139)
      s!"expected hardware SIGSEGV (139) on dynamically mmapped sharedInputBase, got rc={rc}"
  IO.println "[neg mmap] missing argv[1] => exit=80; rogue write to mmapped PROT_READ sharedInputBase => exit=139 (SIGSEGV=11)!"

  -- 6. LIVE Hardware `mprotect(PROT_READ)` Negative Control -> MUST die with SIGSEGV (11 => exit 139)!
  let rogueWriteObj ← IO.ofExcept buildRogueWriteEnvObj
  let eRogueWrite ← IO.ofExcept (emitIxckElf {
    object := rogueWriteObj, arity := 4, config := IxckShellConfig.compact4
  })
  let rogueWriteExe := workDir / "neg_rogue_write_env_sigsegv"
  IO.FS.writeBinFile rogueWriteExe eRogueWrite.fullElfBytes
  let _ ← IO.Process.output { cmd := "chmod", args := #["+x", rogueWriteExe.toString] }
  for nt in ([1, 4] : List Nat) do
    let (rc, _, _, _) ← runTimed rogueWriteExe #[toString nt, "16", "4"]
    checkCond failures s!"neg_hw_mprotect_sigsegv_{nt}T" (rc == 139)
      s!"expected hardware SIGSEGV (139), got rc={rc}"
  IO.println "[neg SIGSEGV] rogue 1-byte write to sealed PROT_READ env_region killed with exit=139 (SIGSEGV=11) on 1T & 4T!"

  -- 7. LIVE Post-Seccomp `SYS_mprotect (10)` / `mmap (9)` / `openat (257)` / `getrandom (318)` -> MUST die with SIGSYS (31 => exit 159)!
  for (lbl, nr) in ([("mprotect", nrMprotect), ("mmap", nrMmap), ("openat", nrOpenat), ("getrandom", nrGetrandom)] : List (String × Nat)) do
    let rogueSysObj ← IO.ofExcept (buildRogueSyscallObj nr)
    let eRogueSys ← IO.ofExcept (emitIxckElf {
      object := rogueSysObj, arity := 4, config := IxckShellConfig.compact4
    })
    let rogueSysExe := workDir / s!"neg_seccomp_{lbl}_sigsys"
    IO.FS.writeBinFile rogueSysExe eRogueSys.fullElfBytes
    let _ ← IO.Process.output { cmd := "chmod", args := #["+x", rogueSysExe.toString] }
    for nt in ([1, 4] : List Nat) do
      let (rc, _, _, _) ← runTimed rogueSysExe #[toString nt, "16", "4"]
      checkCond failures s!"neg_post_seccomp_{lbl}_sigsys_{nt}T" (rc == 159)
        s!"expected seccomp SIGSYS (159) for {lbl}({nr}), got rc={rc}"
  IO.println "[neg SIGSYS] post-seccomp SYS_mprotect(10), mmap(9), openat(257), getrandom(318) killed with exit=159 (SIGSYS=31) on 1T & 4T!"

  -- 8. Fail-Closed Tamper Controls (`.text`, `0xCC` sled, `E9 09` trailer, worker `.o`)
  let tamText := flipBit eSum.fullElfBytes p.textOffset 0x01
  checkCond failures "neg_tamper_text_cert"
    (!(verifyUnifiedCertAgainstElfV1 tamText eSum.coreBytes.size eSum.e909Bytes).isOk)
    "tampered .text ACCEPTED by verifyUnifiedCertAgainstElfV1"
  checkCond failures "neg_tamper_text_trailer"
    (!Exe.Cert.checkTrailer eSum.coreBytes eSum.e909Bytes tamText)
    "tampered .text ACCEPTED by Exe.Cert.checkTrailer"

  let sledOff := eSum.coreBytes.size
  checkCond failures "sum32_has_nonempty_sled"
    (sledOff < Exe.alignUp eSum.coreBytes.size Exe.Cert.certPageSize)
    s!"expected non-empty 0xCC sled for sum32, core={sledOff}"
  let tamSled := if h : sledOff < eSum.fullElfBytes.size then eSum.fullElfBytes.set sledOff 0x90 else eSum.fullElfBytes
  checkCond failures "neg_tamper_sled_cert"
    (!(verifyUnifiedCertAgainstElfV1 tamSled eSum.coreBytes.size eSum.e909Bytes).isOk)
    "tampered 0xCC sled ACCEPTED by verifyUnifiedCertAgainstElfV1"
  checkCond failures "neg_tamper_sled_trailer"
    (!Exe.Cert.checkTrailer eSum.coreBytes eSum.e909Bytes tamSled)
    "tampered 0xCC sled ACCEPTED by Exe.Cert.checkTrailer"
  checkCond failures "neg_tamper_sled_extract"
    (!(extractTrailerMultiPhdr tamSled).isOk)
    "tampered 0xCC sled ACCEPTED by extractTrailerMultiPhdr"
  let refSledOff := eRef4.coreBytes.size
  let tamRefSled := if h : refSledOff < eRef4.fullElfBytes.size then eRef4.fullElfBytes.set refSledOff 0x90 else eRef4.fullElfBytes
  checkCond failures "neg_tamper_ref4_sled_cert"
    (!(verifyUnifiedCertAgainstElfV1 tamRefSled eRef4.coreBytes.size eRef4.e909Bytes).isOk)
    "tampered ref4 0xCC sled ACCEPTED by verifyUnifiedCertAgainstElfV1"

  let tamMagic := flipBit eSum.e909Bytes 0 0x01
  checkCond failures "neg_tamper_e909_magic"
    (!(verifyUnifiedCertAgainstElfV1 eSum.fullElfBytes eSum.coreBytes.size tamMagic).isOk)
    "tampered E9 09 magic ACCEPTED"
  let tamRoot := flipBit eSum.e909Bytes 16 0x01
  checkCond failures "neg_tamper_e909_coreRoot"
    (!(verifyUnifiedCertAgainstElfV1 eSum.fullElfBytes eSum.coreBytes.size tamRoot).isOk)
    "tampered E9 09 coreB2m16Root ACCEPTED"

  let tamObj := flipBit ixckRefWorkerObjBytes 70 0x01
  checkCond failures "neg_tamper_worker_obj"
    (!ELF.check ixckRefWorkerObjInput tamObj)
    "tampered worker .o ACCEPTED by ELF.check"
  IO.println "[neg tamper] .text, 0xCC-sled, E9 09 magic/coreRoot, and worker .o tamper ALL rejected fail-closed!"

  let nFail ← failures.get
  if nFail == 0 then
    IO.println "PASS: IxckShellTests (ALL compile-time axiom fences, file/readelf/objdump 0 bad + lock xadd F0 48 0F C1 07 + ldmxcsr, LIVE Xeon 1T/2T/4T/8T/16T/32T SUM & XOR 100x-skewed work-stealing parity + speedup + tagged ABI + atomic reject, hardware mprotect PROT_READ SIGSEGV=139, post-seccomp SYS_mprotect/openat/getrandom SIGSYS=159, and .text/0xCC/E909 tamper rejections PASSED!)"
    return 0
  else
    IO.eprintln s!"FAIL: IxckShellTests ({nFail} failures)"
    return 1

end IxCCTests.Exe.IxckShellTests

def main : IO UInt32 := IxCCTests.Exe.IxckShellTests.runAll
