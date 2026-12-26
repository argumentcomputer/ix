import IxCC.X86.Exe.Thread.FpBridge
import IxCC.X86.Avx2.Avx512.LeafKernel
import IxCC.X86.Exe.Thread.ProverShell
import IxCC.X86.ELF

/-!
# Wave 5D Track 4: `FpBridge`, `LeafKernel` (G1) & `ProverShell` (G2/G3) End-to-End Tests

Verifies all Wave 5D Track 4 deliverables with pure theorem checks, `objdump -D -b binary`
disassembly on x86-64, and live Linux x86-64 / AVX-512 ELF64 execution:

1. **`FpBridge` (`ldmxcsr` ↔ `ByteEval.FpState`)**:
   - Concrete `ByteEval.fpRun` checks on `ldmxcsrStubBytes` resetting dirty `MXCSR`
     (`0xFFC0`, `0xFFFF`, `0x0000`) to `0x1F80` while preserving all GPRs and return address;
   - Fail-closed unreadable-stack fault check (`ldmxcsrStub_fpRun_fault_unreadable`);
   - Certified `ThreadShell` `TB.start` 12-step `fpRun` from dirty `0xFFC0` to `prctl` syscall
     with `mxcsr = 0x1F80`.
2. **`LeafKernel` (G1 — `blake2b512_compress_8way_zmm`, `goldilocks_butterfly_8way_zmm`, `f32_fma_tree16_zmm`)**:
   - `ELF.writeChecked` certification of all 4 static leaf `.o` objects;
   - Real `objdump -D -b binary -m i386:x86-64 -M intel` disassembly confirming zero `(bad)`
     instructions, exact AVX-512 EVEX mnemonics, and `vzeroupper; ret` epilogue;
   - **Live Xeon AVX-512 execution** inside certified `ProverShell` ELFs streaming raw binary
     outputs via `OutputMode.rawBytesSlice`:
     - `blake2b512_compress_8way_zmm`: 8-lane simultaneous RFC 7693 compression verified
       bit-for-bit against `IxCC.Crypto.B2M16.compress` (including `""` and `"abc"` KATs!);
     - `goldilocks_butterfly_8way_zmm`: 8-lane NTT butterfly verified bit-for-bit against
       exact `Nat` modulo $p = 2^{64} - 2^{32} + 1$ across edge cases (`0, 1, p-1, 2^32, ...`);
     - `f32_fma_tree16_zmm`: 16-lane single-round IEEE-754 FMA + balanced binary-tree reduction
       verified on adversarial inputs `(1 + 2^-23)*(1 + 2^-23) - (1 + 2^-22) = 2^-46` where
       unfused `mul + add` produces `0.0` while fused FMA produces exact `4 * 2^-46 = 2^-44`
       (`0x29800000`)!
3. **`ProverShell` (G2/G3 — `0x0180_0000_0000` RW Arena, Persistent `futex` Barrier, Binary `stdout`, Pre-Seccomp `AT_RANDOM`/`getrandom` Seed)**:
   - Live multi-thread (`1T`, `2T`, `4T`) persistent sense-reversing `futex` barrier across
     multiple phases over `proverSharedArenaBase = 0x0180_0000_0000` + binary `stdout`;
   - Live G3 pre-seccomp `AT_RANDOM` (`16 B`) + `getrandom` (`32 B`) non-zero distinct entropy
     harvesting across two independent runs;
   - Live G3 deterministic KAT seed mode (`deterministicSeed? = some ...`) bit-exact match
     against `deriveProverSeedBytes`;
   - Live Linux kernel seccomp controls: `FUTEX_WAKE_PRIVATE (129)` allowed (`exit = 0`),
     post-confinement `getrandom (318)` killed with `SIGSYS` (`exit = 159`).

Zero `sorry`, zero `native_decide`, zero `partial`, strictly standard axioms!
-/

set_option autoImplicit false

namespace IxCCTests.Exe.ProverShellTests

open IxCC
open IxCC.Crypto.B2M16
open IxCC.Sys.Thread.Syscall
open IxCC.X86
open IxCC.X86.Avx2.Avx512
open IxCC.X86.Avx2.Avx512.LeafKernel
open IxCC.X86.Exe
open IxCC.X86.Exe.CallSpec
open IxCC.X86.Exe.ThreadShell
open IxCC.X86.Exe.Thread.Proof
open IxCC.X86.Exe.Thread.FpBridge
open IxCC.X86.Exe.Thread.ProverShell
open System

/-! ## Axiom Inventory Witnesses (Verified at Elaboration Time) -/

-- Reference all key delivered theorems so building this module checks them end-to-end.
example := @ldmxcsrStub_fpRun_sets_defaultMxcsr
example := @start_ldmxcsr_call_and_return_fpRun
example := @workerRun_ldmxcsr_call_and_return_fpRun
example := @all_92_blocks_fpByteEval_verified
example := @certified_threadShell_fpState_invariant
example := @leafKernel_decode_encode
example := @leafKernel_no_denied_control
example := @leafKernel_preserves_callee_saved
example := @leafKernel_ends_vzeroupper_ret
example := @blake2bG8Way_sound
example := @goldilocksButterflyCore_8way_sound
example := @goldilocks_butterfly_8way_sound
example := @all_shipped_leafKernels_verified
example := @f32_fma_tree16_elf_no_denied_control
example := @proverSharedArena_disjoint
example := @phasePartition_disjoint
example := @proverSegmentsOk_of_check
example := @barrierArrive_preserves_inv
example := @barrierArrive_generation_monotone
example := @barrier_no_deadlock_progress
example := @barrier_multiPhase_completes
example := @proverSeccompBpf_sound
example := @proverSeccompBpf_kills_getrandom
example := @proverShell_syscall_blocks_confined
example := @proverShell_postSeccomp_closed
example := @proverShell_getrandom_strictly_pre_seccomp
example := @proverShell_seedMix_pre_seccomp_and_auxv_fail_closed
example := @proverShell_seed_zeroized_on_exit
example := @ProverShellConfig.check_seed_fail_closed
example := @writeChecked_seed_fail_closed

/-! ## Helpers -/

private def checkCond (failures : IO.Ref Nat) (label : String) (ok : Bool) (detail : String := "") : IO Unit := do
  if !ok then
    failures.modify (· + 1)
    IO.eprintln s!"FAIL [{label}]: {detail}"

private def dummyProvenance : ELF.Provenance :=
  .ixir2 ⟨⟨Array.replicate 64 0x7d⟩, by decide⟩

private def writeRawWorkerObj (text : ByteArray) (workerOff : Nat) : Except String ByteArray :=
  let encoded : Encode.Output := {
    text
    blockOffsets := #[0, workerOff]
    relocations := #[]
  }
  (ELF.write {
    encoded
    entryBlock := 0
    exportName := "cx_init"
    exports := [("cx_worker", 1)]
    provenance := dummyProvenance
  }).mapError fun _ => "ELF.write raw worker failed"

private def pushBytes (a : ByteArray) (bs : List UInt8) : ByteArray :=
  a ++ ⟨bs.toArray⟩

private def le32List (n : Nat) : List UInt8 :=
  [UInt8.ofNat (n % 256), UInt8.ofNat ((n / 256) % 256),
   UInt8.ofNat ((n / 65536) % 256), UInt8.ofNat ((n / 16777216) % 256)]

private def le32Nat (n : Nat) : ByteArray :=
  ⟨(le32List n).toArray⟩

private def le64Bytes (w : UInt64) : ByteArray :=
  ⟨#[w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8,
     (w >>> 32).toUInt8, (w >>> 40).toUInt8, (w >>> 48).toUInt8, (w >>> 56).toUInt8]⟩

private def le32Bytes (w : UInt32) : ByteArray :=
  ⟨#[w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8]⟩

private def rel32Bytes (fromNext target : Nat) : List UInt8 :=
  let disp : Int := Int.ofNat target - Int.ofNat fromNext
  let u : Nat := (disp % (2 ^ 32 : Int)).toNat
  le32List u

private def readU64Le (bs : ByteArray) (off : Nat) : UInt64 :=
  IxCC.Crypto.B2M16.word64 bs off

private def readU32Le (bs : ByteArray) (off : Nat) : UInt32 :=
  let b0 := (IxCC.Crypto.B2M16.byteOrZero bs off).toUInt32
  let b1 := (IxCC.Crypto.B2M16.byteOrZero bs (off + 1)).toUInt32
  let b2 := (IxCC.Crypto.B2M16.byteOrZero bs (off + 2)).toUInt32
  let b3 := (IxCC.Crypto.B2M16.byteOrZero bs (off + 3)).toUInt32
  b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)

private def hexOfBytes (bs : ByteArray) : String :=
  String.ofList <| bs.data.toList.flatMap fun (b : UInt8) =>
    [Digest64.hexDigit (b >>> 4), Digest64.hexDigit (b &&& 15)]

/-- Run an ELF executable and capture raw binary `stdout` via a temp file (preserving NUL and arbitrary bytes!). -/
private def runElfBin (exe : FilePath) (args : Array String) (outFile : FilePath) : IO (UInt32 × ByteArray × String) := do
  let argStr := String.intercalate " " (args.toList.map fun a => s!"'{a}'")
  let cmdStr := s!"'{exe}' {argStr} > '{outFile}'"
  let out ← IO.Process.output { cmd := "/bin/sh", args := #["-c", cmdStr] }
  let rawBytes ←
    if ← outFile.pathExists then IO.FS.readBinFile outFile else pure ByteArray.empty
  return (out.exitCode, rawBytes, out.stderr)

private def hasSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

/-- Run `objdump -D -b binary -m i386:x86-64 -M intel` on a raw machine-code blob. -/
private def disassembleBlob (workDir : FilePath) (name : String) (bytes : ByteArray) :
    IO (UInt32 × String × String) := do
  let binPath := workDir / s!"{name}.bin"
  IO.FS.writeBinFile binPath bytes
  let out ← IO.Process.output {
    cmd := "objdump"
    args := #["-D", "-b", "binary", "-m", "i386:x86-64", "-M", "intel", binPath.toString]
  }
  return (out.exitCode, out.stdout, out.stderr)

/-! ## Raw x86-64 Workers Wrapping Our Verified AVX-512 Leaf Kernels & ProverShell Features -/

/-- Build a worker `.o` that embeds a leaf kernel `k` verbatim, invokes it with
`(rdi = sharedInputBase + off0, rsi = sharedInputBase + off1, rdx = outPtr, rcx = sharedInputBase + off3)`
(after copying writable in-place buffers into `proverSharedArenaBase` if needed), publishes
`(proverSharedArenaBase, outLen)` to `[ctrlBase + proverOutPtrOff/LenOff]`, and returns tagged `1`. -/
private def buildBlake2bLeafWorkerObj : Except String ByteArray := do
  -- offset 0: cx_init (3 B): xor eax, eax; ret
  let mut code : ByteArray := ⟨#[0x31, 0xC0, 0xC3]⟩
  let leafOff := code.size
  code := code ++ blake2b512_compress_8way_zmm.emitBytes
  let workerOff := code.size
  -- sharedInput layout:
  --   [0 .. 1024):   v_init[0..15] (16 * 64 B)
  --   [1024 .. 2048): m[0..15]      (16 * 64 B)
  -- Output: [proverSharedArenaBase + 0 .. 512): h_out[0..7] (8 * 64 B)
  code := pushBytes code [0x48, 0xBF] ++ le64Bytes (UInt64.ofNat sharedInputBase)             -- movabs rdi, sharedInputBase
  code := pushBytes code [0x48, 0xBE] ++ le64Bytes (UInt64.ofNat (sharedInputBase + 1024))    -- movabs rsi, sharedInputBase+1024
  code := pushBytes code [0x48, 0xBA] ++ le64Bytes (UInt64.ofNat proverSharedArenaBase)       -- movabs rdx, proverSharedArenaBase
  let callNext := code.size + 5
  code := pushBytes code (0xE8 :: rel32Bytes callNext leafOff)                                -- call blake2b512_compress_8way_zmm
  -- Publish (proverSharedArenaBase, 512) into [ctrlBase + proverOutPtrOff/LenOff]
  code := pushBytes code [0x48, 0xB8] ++ le64Bytes (UInt64.ofNat ctrlBase)                    -- movabs rax, ctrlBase
  code := pushBytes code [0x48, 0xB9] ++ le64Bytes (UInt64.ofNat proverSharedArenaBase)       -- movabs rcx, proverSharedArenaBase
  code := pushBytes code [0x48, 0x89, 0x88] ++ le32Nat proverOutPtrOff                       -- mov [rax + 136], rcx
  code := pushBytes code [0x48, 0xC7, 0x80] ++ le32Nat proverOutLenOff ++ le32Nat 512       -- mov qword [rax + 144], 512
  code := pushBytes code [0x31, 0xC0, 0xBA, 0x01, 0x00, 0x00, 0x00, 0xC3]                     -- xor eax, eax; mov edx, 1; ret
  writeRawWorkerObj code workerOff

private def buildGoldilocksLeafWorkerObj : Except String ByteArray := do
  -- offset 0: cx_init
  let mut code : ByteArray := ⟨#[0x31, 0xC0, 0xC3]⟩
  let leafOff := code.size
  code := code ++ goldilocks_butterfly_8way_zmm.emitBytes
  let workerOff := code.size
  -- sharedInput layout:
  --   [0..64):    u[0..7]
  --   [64..128):  v[0..7]
  --   [128..192): w[0..7]
  --   [192..216): consts (eps, p, allOnes)
  -- Copy u, v (128 bytes = 16 qwords) from sharedInputBase to proverSharedArenaBase
  code := pushBytes code [0x48, 0xBE] ++ le64Bytes (UInt64.ofNat sharedInputBase)             -- movabs rsi, sharedInputBase
  code := pushBytes code [0x48, 0xBF] ++ le64Bytes (UInt64.ofNat proverSharedArenaBase)       -- movabs rdi, proverSharedArenaBase
  code := pushBytes code [0xB9, 0x10, 0x00, 0x00, 0x00]                                       -- mov ecx, 16
  let copyLoop := code.size
  code := pushBytes code [0x48, 0x8B, 0x06]                                                   -- mov rax, [rsi]
  code := pushBytes code [0x48, 0x89, 0x07]                                                   -- mov [rdi], rax
  code := pushBytes code [0x48, 0x83, 0xC6, 0x08]                                             -- add rsi, 8
  code := pushBytes code [0x48, 0x83, 0xC7, 0x08]                                             -- add rdi, 8
  code := pushBytes code [0xFF, 0xC9]                                                         -- dec ecx
  let jnzDisp := Int.ofNat copyLoop - Int.ofNat (code.size + 2)
  code := pushBytes code [0x75, UInt8.ofNat ((jnzDisp % 256).toNat)]                          -- jnz copyLoop
  -- Call goldilocks_butterfly_8way_zmm(arena+0, arena+64, shared+128, shared+192)
  code := pushBytes code [0x48, 0xBF] ++ le64Bytes (UInt64.ofNat proverSharedArenaBase)
  code := pushBytes code [0x48, 0xBE] ++ le64Bytes (UInt64.ofNat (proverSharedArenaBase + 64))
  code := pushBytes code [0x48, 0xBA] ++ le64Bytes (UInt64.ofNat (sharedInputBase + 128))
  code := pushBytes code [0x48, 0xB9] ++ le64Bytes (UInt64.ofNat (sharedInputBase + 192))
  let callNext := code.size + 5
  code := pushBytes code (0xE8 :: rel32Bytes callNext leafOff)
  -- Publish (proverSharedArenaBase, 128)
  code := pushBytes code [0x48, 0xB8] ++ le64Bytes (UInt64.ofNat ctrlBase)
  code := pushBytes code [0x48, 0xB9] ++ le64Bytes (UInt64.ofNat proverSharedArenaBase)
  code := pushBytes code [0x48, 0x89, 0x88] ++ le32Nat proverOutPtrOff
  code := pushBytes code [0x48, 0xC7, 0x80] ++ le32Nat proverOutLenOff ++ le32Nat 128
  code := pushBytes code [0x31, 0xC0, 0xBA, 0x01, 0x00, 0x00, 0x00, 0xC3]
  writeRawWorkerObj code workerOff

private def buildF32FmaLeafWorkerObj : Except String ByteArray := do
  -- offset 0: cx_init
  let mut code : ByteArray := ⟨#[0x31, 0xC0, 0xC3]⟩
  let leafOff := code.size
  code := code ++ f32_fma_tree16_zmm.emitBytes
  let workerOff := code.size
  -- sharedInput layout: [0..256) acc[0..3], [256..512) a[0..3], [512..768) b[0..3]
  -- Call f32_fma_tree16_zmm(shared+0, shared+256, shared+512, arena+0)
  code := pushBytes code [0x48, 0xBF] ++ le64Bytes (UInt64.ofNat sharedInputBase)
  code := pushBytes code [0x48, 0xBE] ++ le64Bytes (UInt64.ofNat (sharedInputBase + 256))
  code := pushBytes code [0x48, 0xBA] ++ le64Bytes (UInt64.ofNat (sharedInputBase + 512))
  code := pushBytes code [0x48, 0xB9] ++ le64Bytes (UInt64.ofNat proverSharedArenaBase)
  let callNext := code.size + 5
  code := pushBytes code (0xE8 :: rel32Bytes callNext leafOff)
  -- Publish (proverSharedArenaBase, 64)
  code := pushBytes code [0x48, 0xB8] ++ le64Bytes (UInt64.ofNat ctrlBase)
  code := pushBytes code [0x48, 0xB9] ++ le64Bytes (UInt64.ofNat proverSharedArenaBase)
  code := pushBytes code [0x48, 0x89, 0x88] ++ le32Nat proverOutPtrOff
  code := pushBytes code [0x48, 0xC7, 0x80] ++ le32Nat proverOutLenOff ++ le32Nat 64
  code := pushBytes code [0x31, 0xC0, 0xBA, 0x01, 0x00, 0x00, 0x00, 0xC3]
  writeRawWorkerObj code workerOff

/-- Worker reading the 64-byte seed slot `[ctrlBase + 48 .. +112)` plus 8-byte `seedMode` flag
`[ctrlBase + 112 .. +120)` into `proverSharedArenaBase` (`72` bytes) and emitting it via
`OutputMode.rawBytesSlice`. -/
private def buildSeedDumpWorkerObj : Except String ByteArray := do
  let mut code : ByteArray := ⟨#[0x31, 0xC0, 0xC3]⟩
  let workerOff := code.size
  code := pushBytes code [0x48, 0xBE] ++ le64Bytes (UInt64.ofNat (ctrlBase + proverSeedOff))
  code := pushBytes code [0x48, 0xBF] ++ le64Bytes (UInt64.ofNat proverSharedArenaBase)
  code := pushBytes code [0xB9, 0x09, 0x00, 0x00, 0x00] -- 9 qwords = 72 bytes (64 seed + 8 mode)
  let loop := code.size
  code := pushBytes code [0x48, 0x8B, 0x06, 0x48, 0x89, 0x07,
                          0x48, 0x83, 0xC6, 0x08, 0x48, 0x83, 0xC7, 0x08, 0xFF, 0xC9]
  let d := Int.ofNat loop - Int.ofNat (code.size + 2)
  code := pushBytes code [0x75, UInt8.ofNat ((d % 256).toNat)]
  code := pushBytes code [0x48, 0xB8] ++ le64Bytes (UInt64.ofNat ctrlBase)
  code := pushBytes code [0x48, 0xB9] ++ le64Bytes (UInt64.ofNat proverSharedArenaBase)
  code := pushBytes code [0x48, 0x89, 0x88] ++ le32Nat proverOutPtrOff
  code := pushBytes code [0x48, 0xC7, 0x80] ++ le32Nat proverOutLenOff ++ le32Nat 72
  code := pushBytes code [0x31, 0xC0, 0xBA, 0x01, 0x00, 0x00, 0x00, 0xC3]
  writeRawWorkerObj code workerOff

/-- Multi-phase persistent `futex` barrier worker across `N ∈ {1, 2, 4}` threads:
1. Phase 0: worker `tid` writes `0x1100 + tid` to `[proverSharedArenaBase + 64 + 8 * tid]`;
2. Barrier 0 (`lock xadd` on `arrived` at `ctrlBase + 4096 + 64`, last thread resets `arrived := 0`,
   `lock inc` `phaseSeq` at `ctrlBase + 4096`, calls `futex(phaseSeq, FUTEX_WAKE_PRIVATE, INT32_MAX)`;
   earlier threads wait on `futex(phaseSeq, FUTEX_WAIT_PRIVATE, 0)`);
3. Phase 1: worker `tid` reads ALL `N` phase-0 slots, computes their sum, and writes `sum + tid` to
   `[proverSharedArenaBase + 128 + 8 * tid]`;
4. Barrier 1 (generation `1 → 2` using the exact same barrier subroutine!);
5. Phase 2 (`tid == 0`): writes a 24-byte binary proof envelope `[0xF9, 0x05, 0x00, 0x06, 0x00, 0xFF, 0xA5, 0x5A]`
   + `phaseSeq` (must equal `2`!) + sum of phase-1 results into `[proverSharedArenaBase + 0 .. 24)`
   and publishes `(proverSharedArenaBase, 24)` to `OutputMode.rawBytesSlice`! -/
private def buildMultiPhaseBarrierWorkerObj : Except String ByteArray := do
  -- offset 0: cx_init
  let mut code : ByteArray := ⟨#[0x31, 0xC0, 0xC3]⟩
  -- Helper subroutine barrier_wait(rdi = nThreads, esi = expectedGen) — clobbers rax,rcx,rdx,r8,r9,r10,r11
  let barrierOff := code.size
  -- r8 := barrierPhaseSeqAddr (ctrlBase + 4096), r9 := barrierArrivedAddr (ctrlBase + 4096 + 64)
  code := pushBytes code [0x49, 0xB8] ++ le64Bytes (UInt64.ofNat barrierPhaseSeqAddr) -- movabs r8, phaseSeq
  code := pushBytes code [0x49, 0xB9] ++ le64Bytes (UInt64.ofNat barrierArrivedAddr)  -- movabs r9, arrived
  -- eax := 1; lock xadd dword [r9], eax => eax = old_arrived; eax + 1 == edi ?
  code := pushBytes code [0xB8, 0x01, 0x00, 0x00, 0x00]                               -- mov eax, 1
  code := pushBytes code [0xF0, 0x41, 0x0F, 0xC1, 0x01]                               -- lock xadd [r9], eax
  code := pushBytes code [0xFF, 0xC0]                                                 -- inc eax
  code := pushBytes code [0x39, 0xF8]                                                 -- cmp eax, edi
  let jnePatch := code.size
  code := pushBytes code [0x75, 0x00]                                                 -- jne wait_loop
  -- Last thread: reset arrived = 0, inc phaseSeq, futex(r8, FUTEX_WAKE_PRIVATE, INT32_MAX, 0, 0, 0)
  code := pushBytes code [0x41, 0xC7, 0x01, 0x00, 0x00, 0x00, 0x00]                   -- mov dword [r9], 0
  code := pushBytes code [0xF0, 0x41, 0xFF, 0x00]                                     -- lock inc dword [r8]
  code := pushBytes code [0x4C, 0x89, 0xC7]                                           -- mov rdi, r8
  code := pushBytes code [0xBE] ++ le32Nat futexWakePrivate                          -- mov esi, 129
  code := pushBytes code [0xBA] ++ le32Nat futexWakeAll                              -- mov edx, 0x7FFFFFFF
  code := pushBytes code [0x45, 0x31, 0xD2, 0x45, 0x31, 0xC0, 0x45, 0x31, 0xC9]       -- xor r10d..r9d
  code := pushBytes code [0xB8] ++ le32Nat nrFutex                                   -- mov eax, 202
  code := pushBytes code [0x0F, 0x05, 0xC3]                                           -- syscall; ret
  -- wait_loop:
  let waitLoop := code.size
  code := code.set! (jnePatch + 1) (UInt8.ofNat (waitLoop - (jnePatch + 2)))
  code := pushBytes code [0x41, 0x8B, 0x00]                                           -- mov eax, [r8]
  code := pushBytes code [0x39, 0xF0]                                                 -- cmp eax, esi (expectedGen)
  let donePatch := code.size
  code := pushBytes code [0x75, 0x00]                                                 -- jne wait_done
  code := pushBytes code [0x57, 0x56]                                                 -- push rdi; push rsi
  code := pushBytes code [0x4C, 0x89, 0xC7]                                           -- mov rdi, r8
  code := pushBytes code [0x89, 0xF2]                                                 -- mov edx, esi (val = expectedGen)
  code := pushBytes code [0xBE] ++ le32Nat futexWaitPrivate                          -- mov esi, 128
  code := pushBytes code [0x45, 0x31, 0xD2, 0x45, 0x31, 0xC0, 0x45, 0x31, 0xC9]       -- xor r10d, r8d, r9d
  code := pushBytes code [0xB8] ++ le32Nat nrFutex                                   -- mov eax, 202
  code := pushBytes code [0x0F, 0x05]                                                 -- syscall
  code := pushBytes code [0x5E, 0x5F]                                                 -- pop rsi; pop rdi
  code := pushBytes code [0x49, 0xB8] ++ le64Bytes (UInt64.ofNat barrierPhaseSeqAddr) -- restore r8
  let backDisp := Int.ofNat waitLoop - Int.ofNat (code.size + 2)
  code := pushBytes code [0xEB, UInt8.ofNat ((backDisp % 256).toNat)]                 -- jmp wait_loop
  let waitDone := code.size
  code := code.set! (donePatch + 1) (UInt8.ofNat (waitDone - (donePatch + 2)))
  code := pushBytes code [0xC3]                                                       -- ret

  -- cx_worker(rdi = region, rsi = nThreads, rdx = tid)
  let workerOff := code.size
  -- Save callee-saved rbx, r12, r13
  code := pushBytes code [0x53, 0x41, 0x54, 0x41, 0x55]                               -- push rbx; push r12; push r13
  code := pushBytes code [0x49, 0x89, 0xF4]                                           -- mov r12, rsi (nThreads)
  code := pushBytes code [0x49, 0x89, 0xD5]                                           -- mov r13, rdx (tid)
  code := pushBytes code [0x48, 0xBB] ++ le64Bytes (UInt64.ofNat proverSharedArenaBase) -- movabs rbx, arena
  -- Phase 0: arena[64 + 8 * tid] := 0x100 + tid
  code := pushBytes code [0x49, 0x8D, 0x85, 0x00, 0x01, 0x00, 0x00]                   -- lea rax, [r13 + 0x100]
  code := pushBytes code [0x4A, 0x89, 0x44, 0xEB, 0x40]                               -- mov [rbx + 8*r13 + 64], rax
  -- Barrier 0 (expectedGen = 0)
  code := pushBytes code [0x4C, 0x89, 0xE7, 0x31, 0xF6]                               -- mov rdi, r12; xor esi, esi
  code := pushBytes code (0xE8 :: rel32Bytes (code.size + 5) barrierOff)
  -- Phase 1: sum all nThreads values from arena[64 + 8*k], write sum + tid to arena[128 + 8*tid]
  code := pushBytes code [0x31, 0xC0, 0x31, 0xC9]                                     -- xor eax, eax; xor ecx, ecx
  let sumLoop1 := code.size
  code := pushBytes code [0x4C, 0x39, 0xE1]                                           -- cmp rcx, r12
  let sumDone1Patch := code.size
  code := pushBytes code [0x73, 0x00]                                                 -- jae sumDone1
  code := pushBytes code [0x48, 0x03, 0x44, 0xCB, 0x40]                               -- add rax, [rbx + 8*rcx + 64]
  code := pushBytes code [0x48, 0xFF, 0xC1]                                           -- inc rcx
  let s1Back := Int.ofNat sumLoop1 - Int.ofNat (code.size + 2)
  code := pushBytes code [0xEB, UInt8.ofNat ((s1Back % 256).toNat)]
  let sumDone1 := code.size
  code := code.set! (sumDone1Patch + 1) (UInt8.ofNat (sumDone1 - (sumDone1Patch + 2)))
  code := pushBytes code [0x4C, 0x01, 0xE8]                                           -- add rax, r13
  code := pushBytes code [0x4A, 0x89, 0x84, 0xEB] ++ le32Nat 128                     -- mov [rbx + 8*r13 + 128], rax
  -- Barrier 1 (expectedGen = 1)
  code := pushBytes code [0x4C, 0x89, 0xE7, 0xBE, 0x01, 0x00, 0x00, 0x00]             -- mov rdi, r12; mov esi, 1
  code := pushBytes code (0xE8 :: rel32Bytes (code.size + 5) barrierOff)
  -- Phase 2: only tid == 0 constructs 24-byte raw binary proof output at arena[0..24)
  code := pushBytes code [0x4D, 0x85, 0xED]                                           -- test r13, r13
  let skipPubPatch := code.size
  code := pushBytes code [0x75, 0x00]                                                 -- jne finish
  -- Write 8-byte binary header [F9, 05, 00, 06, 00, FF, A5, 5A] (includes NUL and 0xFF!)
  code := pushBytes code [0x48, 0xB8, 0xF9, 0x05, 0x00, 0x06, 0x00, 0xFF, 0xA5, 0x5A]
  code := pushBytes code [0x48, 0x89, 0x03]                                           -- mov [rbx], rax
  -- Write final barrier phaseSeq (qword) at arena[8..16)
  code := pushBytes code [0x48, 0xB8] ++ le64Bytes (UInt64.ofNat barrierPhaseSeqAddr)
  code := pushBytes code [0x48, 0x8B, 0x00]                                           -- mov rax, [phaseSeq]
  code := pushBytes code [0x48, 0x89, 0x43, 0x08]                                     -- mov [rbx + 8], rax
  -- Write sum of phase-1 outputs at arena[16..24)
  code := pushBytes code [0x31, 0xC0, 0x31, 0xC9]
  let sumLoop2 := code.size
  code := pushBytes code [0x4C, 0x39, 0xE1]
  let sumDone2Patch := code.size
  code := pushBytes code [0x73, 0x00]
  code := pushBytes code [0x48, 0x03, 0x84, 0xCB] ++ le32Nat 128                     -- add rax, [rbx + 8*rcx + 128]
  code := pushBytes code [0x48, 0xFF, 0xC1]
  let s2Back := Int.ofNat sumLoop2 - Int.ofNat (code.size + 2)
  code := pushBytes code [0xEB, UInt8.ofNat ((s2Back % 256).toNat)]
  let sumDone2 := code.size
  code := code.set! (sumDone2Patch + 1) (UInt8.ofNat (sumDone2 - (sumDone2Patch + 2)))
  code := pushBytes code [0x48, 0x89, 0x43, 0x10]                                     -- mov [rbx + 16], rax
  -- Publish (arena, 24) to ctrlBase + proverOutPtrOff/LenOff
  code := pushBytes code [0x48, 0xB8] ++ le64Bytes (UInt64.ofNat ctrlBase)
  code := pushBytes code [0x48, 0x89, 0x98] ++ le32Nat proverOutPtrOff               -- mov [rax+136], rbx
  code := pushBytes code [0x48, 0xC7, 0x80] ++ le32Nat proverOutLenOff ++ le32Nat 24
  let finish := code.size
  code := code.set! (skipPubPatch + 1) (UInt8.ofNat (finish - (skipPubPatch + 2)))
  -- Restore r13, r12, rbx; return rax=0, rdx=1 (tagged 0)
  code := pushBytes code [0x41, 0x5D, 0x41, 0x5C, 0x5B]                               -- pop r13; pop r12; pop rbx
  code := pushBytes code [0x31, 0xC0, 0xBA, 0x01, 0x00, 0x00, 0x00, 0xC3]
  writeRawWorkerObj code workerOff

/-- Standalone ELF64 installing `proverSeccompFilter` and then calling either
`getrandom(dataBase, 32, 0)` (MUST be killed with `SIGSYS = 159`) or
`futex(dataBase, FUTEX_WAKE_PRIVATE, 1, 0, 0, 0)` (MUST exit `0`). -/
private def buildProverSeccompControlElf (testGetrandom : Bool) : Except String ByteArray := do
  let movI (r : GPR) (v : Nat) : Shell.Instr := .instr (X86.Instr.mov .w64 r (.imm (UInt64.ofNat v)))
  let obj ← writeRawWorkerObj ⟨#[0x31, 0xC0, 0xC3, 0x31, 0xC0, 0xC3]⟩ 3
  let probeInstrs : Array Shell.Instr :=
    if testGetrandom then
      #[movI .rdi dataBase, movI .rsi 32, movI .rdx 0, movI .rax nrGetrandom, .syscall,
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
    data := proverDataBytes 2 none
    code := sh
    exports := []
    segments := [(dataBase, 0x10000)]
  }
  let c ← (writeFor fr obj).mapError fun e => s!"writeFor prover seccomp control failed: {e.render}"
  return c.bytes

/-- Standalone ELF64 exercising the EXACT `ProverShell` pre-seccomp `seedMixInitInstrs` +
`seedMixLoopInstrs` + `seedMixFinInstrs` on a fixed 48-byte `(atRandom16 || getrandom32)` KAT
input, emitting `[ctrlBase+48..+112) (64 B digest) || [ctrlBase+256..+512) (256 B scratch) || r15 (8 B)`
(`328` bytes total) to `stdout` so we verify bit-for-bit equality with `deriveProverSeedBytes`,
full 256-byte scratch zeroization, and exact `r15` preservation on live Xeon silicon! -/
private def buildSeedMixKatControlElf (atRandom16 getrandom32 : ByteArray) : Except String ByteArray := do
  let movI (r : GPR) (v : Nat) : Shell.Instr := .instr (X86.Instr.mov .w64 r (.imm (UInt64.ofNat v)))
  let st (b : GPR) (disp : Nat) (s : GPR) : Shell.Instr :=
    .instr (X86.Instr.store .w64 { base := some b, displacement := UInt32.ofNat disp } s)
  let raw48 := atRandom16 ++ getrandom32
  let obj ← writeRawWorkerObj ⟨#[0x31, 0xC0, 0xC3, 0x31, 0xC0, 0xC3]⟩ 3
  let seedWords : Array Shell.Instr :=
    (Array.range 6).foldl (fun acc i =>
      let w := readU64Le raw48 (8 * i)
      acc ++ #[.instr (X86.Instr.mov .w64 .rax (.imm w)), st .r14 (proverSeedOff + 8 * i) .rax])
      #[movI .r14 ctrlBase, movI .r15 0x123456789ABCDEF0]
  let sh (dataAddr : Nat) : Shell.Program :=
    { blocks := #[
        -- 0: write raw48 into [ctrlBase+48..+96), sentinel into r15, then run exact seedMixInitInstrs
        { instructions := seedWords ++ seedMixInitInstrs dataAddr, terminator := .jump 1 },
        -- 1: exact seedMixLoopInstrs (96 iterations)
        { instructions := seedMixLoopInstrs,
          terminator := Terminator.compare { width := .w64, left := .r12, right := .imm 96 } .unsignedLt 1 2 },
        -- 2: exact seedMixFinInstrs, then write(1, ctrlBase+48, 64), write(1, ctrlBase+256, 256), write(1, saved_r15, 8)
        { instructions := seedMixFinInstrs dataAddr ++ #[
            movI .r14 ctrlBase, st .r14 160 .r15,
            movI .rax nrWrite, movI .rdi 1, movI .rsi (ctrlBase + proverSeedOff), movI .rdx 64, .syscall,
            movI .rax nrWrite, movI .rdi 1, movI .rsi (ctrlBase + proverSeedScratchOff), movI .rdx 256, .syscall,
            movI .rax nrWrite, movI .rdi 1, movI .rsi (ctrlBase + 160), movI .rdx 8, .syscall,
            movI .rdi 0, movI .rax nrExitGroup, .syscall, .ud2],
          terminator := .jump 2 }
      ] }
  let fr : Frame := {
    data := proverDataBytes 2 none
    code := sh
    exports := []
    segments := [(ctrlBase, 0x10000)]
  }
  let c ← (writeFor fr obj).mapError fun e => s!"writeFor seedMix KAT control failed: {e.render}"
  return c.bytes

/-- Standalone ELF64 exercising `ProverShell`'s `PB.seedAuxvInit..PB.seedAuxvCheck` on a synthetic
stack whose `auxv` omits `AT_RANDOM (25)` (`[AT_PAGESZ(6), 4096, AT_NULL(0), 0]`), proving
fail-closed exit `78` (`ProverMessage.seedErr.status`) with diagnostic written to `stderr`! -/
private def buildMissingAtRandomControlElf : Except String ByteArray := do
  let movI (r : GPR) (v : Nat) : Shell.Instr := .instr (X86.Instr.mov .w64 r (.imm (UInt64.ofNat v)))
  let st (b : GPR) (disp : Nat) (s : GPR) : Shell.Instr :=
    .instr (X86.Instr.store .w64 { base := some b, displacement := UInt32.ofNat disp } s)
  let obj ← writeRawWorkerObj ⟨#[0x31, 0xC0, 0xC3, 0x31, 0xC0, 0xC3]⟩ 3
  -- Build full proverShell blocks, except block 0 constructs a synthetic argc/argv/envp/auxv without AT_RANDOM
  -- at ctrlBase + 1024, points r15 to it, and jumps directly to PB.seedAuxvInit (block 1)!
  let sh (dataAddr : Nat) : Shell.Program :=
    let baseProg := proverShell { arity := 2, root := "cx_worker", config := ProverShellConfig.compact, data := dataAddr }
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
    { blocks := baseProg.blocks.set! 0 { instructions := synthStack, terminator := .jump (UInt32.ofNat PB.seedAuxvInit) } }
  let fr : Frame := {
    data := proverDataBytes 2 none
    code := sh
    exports := [initSymbol, "cx_worker"]
    segments := ProverShellConfig.compact.segments
  }
  let c ← (writeThreadForWith fr obj none).mapError fun e => s!"writeThreadForWith missing AT_RANDOM control failed: {e.render}"
  return c.bytes

/-! ## Pure Reference Input Generators for Live AVX-512 Leaf Tests -/

private def buildBlake2bTestInput : ByteArray × List Digest64 :=
  -- 8 test messages: "", "abc", plus 6 distinct 1-block payloads
  let msgs : List ByteArray :=
    [ ByteArray.empty,
      katBytesAbc,
      ⟨#[0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08]⟩,
      ⟨Array.replicate 64 0xA5⟩,
      ⟨Array.replicate 128 0x5A⟩,
      seedMixPersonal,
      ixB2mLeafPersonal,
      ixB2mNodePersonal ]
  let hInits := msgs.map fun _ => initState512Plain
  let states := (msgs.zip hInits).map fun (msg, h) =>
    initCompressState h msg.size.toUInt64 0 true
  let blocks := msgs.map fun msg => bytesBlock msg 0
  let expected := msgs.map fun msg => hash msg
  let stateWord (st : IxCC.Crypto.B2M16.State) (i : Nat) : UInt64 :=
    match i with
    | 0 => st.v0 | 1 => st.v1 | 2 => st.v2 | 3 => st.v3
    | 4 => st.v4 | 5 => st.v5 | 6 => st.v6 | 7 => st.v7
    | 8 => st.v8 | 9 => st.v9 | 10 => st.v10 | 11 => st.v11
    | 12 => st.v12 | 13 => st.v13 | 14 => st.v14 | _ => st.v15
  let blockWord (b : IxCC.Crypto.B2M16.Block) (i : Nat) : UInt64 :=
    match i with
    | 0 => b.m0 | 1 => b.m1 | 2 => b.m2 | 3 => b.m3
    | 4 => b.m4 | 5 => b.m5 | 6 => b.m6 | 7 => b.m7
    | 8 => b.m8 | 9 => b.m9 | 10 => b.m10 | 11 => b.m11
    | 12 => b.m12 | 13 => b.m13 | 14 => b.m14 | _ => b.m15
  let vBytes := (List.range 16).foldl (fun acc wi =>
    states.foldl (fun acc2 st => acc2 ++ le64Bytes (stateWord st wi)) acc) ByteArray.empty
  let mBytes := (List.range 16).foldl (fun acc wi =>
    blocks.foldl (fun acc2 blk => acc2 ++ le64Bytes (blockWord blk wi)) acc) ByteArray.empty
  (vBytes ++ mBytes, expected)

private def buildGoldilocksTestInput : ByteArray × List UInt64 × List UInt64 :=
  let p : Nat := goldilocksP.toNat
  let us : List UInt64 :=
    [0, 1, goldilocksP - 1, 0x100000000, 0xFFFFFFFF, 0x8000000000000000, goldilocksP - 0x100000000, 0x123456789ABCDEF0]
  let vs : List UInt64 :=
    [0, 1, goldilocksP - 1, 0xFFFFFFFF, 0x100000000, 0x7FFFFFFFFFFFFFFF, goldilocksP - 7, 0xFEDCBA9876543210]
  let ws : List UInt64 :=
    [1, 7, goldilocksP - 1, goldilocksP - 2, 0x100000001, 0x0000000100000001, 0xDEADBEEFCAFEBABE, 0x0123456789ABCDEF]
  let expU := ((us.zip vs).zip ws).map fun ((u, v), w) =>
    let vw := (v.toNat * w.toNat) % p
    UInt64.ofNat ((u.toNat + vw) % p)
  let expV := ((us.zip vs).zip ws).map fun ((u, v), w) =>
    let vw := (v.toNat * w.toNat) % p
    UInt64.ofNat ((u.toNat + p - vw) % p)
  let packList (xs : List UInt64) := xs.foldl (fun acc w => acc ++ le64Bytes w) ByteArray.empty
  let consts := packList [goldilocksEps, goldilocksP, 0xFFFFFFFFFFFFFFFF]
  (packList us ++ packList vs ++ packList ws ++ consts, expU, expV)

private def buildF32FmaTestInput : ByteArray × UInt32 :=
  -- Adversarial single-round FMA vector:
  -- a = 1.0 + 2^-23 (0x3F800001), b = 1.0 + 2^-23 (0x3F800001), acc = -(1.0 + 2^-22) (0xBF800002)
  -- Unfused mul+add gives 0.0 (0x00000000); fused single-round FMA gives exact 2^-46 (0x28800000)!
  -- Tree reduction of 4 identical vectors: (2^-46 + 2^-46) + (2^-46 + 2^-46) = 2^-44 (0x29800000)!
  let rep64 (w : UInt32) : ByteArray :=
    (List.range 64).foldl (fun acc _ => acc ++ le32Bytes w) ByteArray.empty
  let accBytes := rep64 0xBF800002
  let aBytes := rep64 0x3F800001
  let bBytes := rep64 0x3F800001
  (accBytes ++ aBytes ++ bBytes, 0x29800000)

/-! ## Test Runner -/

def runAll : IO UInt32 := do
  let failures ← IO.mkRef 0
  let workDir : FilePath := "/tmp/ixcc-prover-shell-tests"
  IO.FS.createDirAll workDir

  -- 1. Pure FpBridge concrete `ByteEval.fpRun` tests (dirty MXCSR -> 0x1F80)
  for dirty in ([0xFFC0, 0xFFFF, 0x0000, 0x9FC0] : List UInt32) do
    let rspInit : Word := 0x70000000
    let retAddr : Word := 0x00401234
    let mem0 : Memory := {
      bytes := fun _ => 0
      readable := fun _ => true
      writable := fun _ => true
    }
    let mem1 := mem0.write64 rspInit retAddr
    let c0 : Core := {
      registers := fun r => if r == .rsp then rspInit else if r == .rbx then 0xCAFEBABE else 0x11223344
      memory := mem1
      xmms := fun _ => 0
    }
    let st0 : ByteEval.FpState := { base := ⟨c0, 0x00400000, {}⟩, mxcsr := dirty }
    match ByteEval.fpRun ldmxcsrStubBytes 0x00400000 5 st0 with
    | .ok st1 =>
        checkCond failures s!"fpBridge_dirty_{dirty.toNat}"
          (st1.mxcsr == ByteEval.defaultMxcsr &&
           st1.base.rip == retAddr &&
           st1.base.core.readReg .rsp == rspInit + 8 &&
           st1.base.core.readReg .rbx == 0xCAFEBABE &&
           st1.base.core.readReg .r12 == 0x11223344)
          s!"mxcsr={st1.mxcsr.toNat} rip={st1.base.rip.toNat}"
    | .error e =>
        checkCond failures s!"fpBridge_dirty_{dirty.toNat}" false s!"unexpected error: {repr e}"

  -- 1b. Fail-closed unreadable stack slot on `ldmxcsr [rsp]`
  let memNR : Memory := {
    bytes := fun _ => 0
    readable := fun _ => false
    writable := fun _ => true
  }
  let stNR : ByteEval.FpState :=
    { base := ⟨{ registers := fun _ => 0x70000000, memory := memNR, xmms := fun _ => 0 }, 0x00400000, {}⟩
      mxcsr := 0xFFC0 }
  match ByteEval.fpRun ldmxcsrStubBytes 0x00400000 3 stNR with
  | .error (.memory f) =>
      checkCond failures "fpBridge_unreadable_fault" (f.access == .read && f.bytes == 4)
        s!"got fault {repr f}"
  | other =>
      checkCond failures "fpBridge_unreadable_fault" false s!"expected read fault, got {other.isOk}"

  -- 2. LeafKernel (G1) ELF certification & real `objdump -D -b binary` disassembly
  let kernels : List (Kernel × List String) :=
    [ (blake2b512_g_8way_zmm, ["vmovdqu64", "vpaddq", "vpxorq", "vprorq", "vzeroupper", "ret"]),
      (blake2b512_compress_8way_zmm, ["vmovdqu64", "vpaddq", "vpxorq", "vprorq", "vzeroupper", "ret"]),
      (goldilocks_butterfly_8way_zmm, ["vmovdqu64", "vpbroadcastq", "vpmullq", "vpaddq", "vpsubq", "vzeroupper", "ret"]),
      (f32_fma_tree16_zmm, ["vmovups", "vfmadd213ps", "vaddps", "vzeroupper", "ret"]) ]
  for (k, expectedMnemonics) in kernels do
    checkCond failures s!"leaf_elf_{k.symbol}"
      ((ELF.writeChecked (k.toElfInput dummyProvenance)).isOk)
      "ELF.writeChecked failed"
    let (rc, disasm, err) ← disassembleBlob workDir k.symbol k.emitBytes
    let hasBad := hasSubstr disasm "(bad)"
    let hasAll := expectedMnemonics.all fun m => hasSubstr disasm m
    checkCond failures s!"leaf_objdump_{k.symbol}" (rc == 0 && !hasBad && hasAll)
      s!"rc={rc} hasBad={hasBad} hasAll={hasAll} err={err}"

  -- 3. Live Xeon AVX-512 execution of all 3 leaf kernels inside certified `ProverShell` ELFs!
  -- 3a. `blake2b512_compress_8way_zmm` (8 lanes simultaneous vs pure `IxCC.Crypto.B2M16.hash`)
  let (b2In, b2Exp) := buildBlake2bTestInput
  let b2Obj ← IO.ofExcept buildBlake2bLeafWorkerObj
  let b2Cert ← IO.ofExcept ((Thread.ProverShell.writeChecked {
    object := b2Obj, root := "cx_worker", arity := 2,
    config := ProverShellConfig.compact, sharedInput := some b2In
  }).mapError Error.render)
  let b2Exe := workDir / "leaf_blake2b_8way"
  IO.FS.writeBinFile b2Exe b2Cert.checked.bytes
  IO.setAccessRights b2Exe { user := { read := true, write := true, execution := true } }
  let (rcB2, outB2, errB2) ← runElfBin b2Exe #["1"] (workDir / "blake2b_out.bin")
  let mut b2Ok := rcB2 == 0 && outB2.size == 512
  if b2Ok then
    for lane in List.range 8 do
      let got : Digest64 :=
        ⟨readU64Le outB2 (0 * 64 + lane * 8), readU64Le outB2 (1 * 64 + lane * 8),
         readU64Le outB2 (2 * 64 + lane * 8), readU64Le outB2 (3 * 64 + lane * 8),
         readU64Le outB2 (4 * 64 + lane * 8), readU64Le outB2 (5 * 64 + lane * 8),
         readU64Le outB2 (6 * 64 + lane * 8), readU64Le outB2 (7 * 64 + lane * 8)⟩
      let exp := b2Exp.getD lane Digest64.zero
      if got != exp then
        b2Ok := false
        IO.eprintln s!"  blake2b lane {lane} mismatch: got {got.toHex} != exp {exp.toHex}"
  checkCond failures "live_blake2b512_compress_8way_zmm" b2Ok
    s!"rc={rcB2} outSize={outB2.size} stderr={errB2}"

  -- 3b. `goldilocks_butterfly_8way_zmm` (8-way NTT butterfly vs exact `Nat % p`)
  let (glIn, glExpU, glExpV) := buildGoldilocksTestInput
  let glObj ← IO.ofExcept buildGoldilocksLeafWorkerObj
  let glCert ← IO.ofExcept ((Thread.ProverShell.writeChecked {
    object := glObj, root := "cx_worker", arity := 2,
    config := ProverShellConfig.compact, sharedInput := some glIn
  }).mapError Error.render)
  let glExe := workDir / "leaf_goldilocks_8way"
  IO.FS.writeBinFile glExe glCert.checked.bytes
  IO.setAccessRights glExe { user := { read := true, write := true, execution := true } }
  let (rcGl, outGl, errGl) ← runElfBin glExe #["1"] (workDir / "goldilocks_out.bin")
  let mut glOk := rcGl == 0 && outGl.size == 128
  if glOk then
    for lane in List.range 8 do
      let gu := readU64Le outGl (lane * 8)
      let gv := readU64Le outGl (64 + lane * 8)
      let eu := glExpU.getD lane 0
      let ev := glExpV.getD lane 0
      if gu != eu || gv != ev then
        glOk := false
        IO.eprintln s!"  goldilocks lane {lane} mismatch: got ({gu}, {gv}) != exp ({eu}, {ev})"
  checkCond failures "live_goldilocks_butterfly_8way_zmm" glOk
    s!"rc={rcGl} outSize={outGl.size} stderr={errGl}"

  -- 3c. `f32_fma_tree16_zmm` (16-lane single-round IEEE-754 FMA + balanced tree)
  let (fmaIn, fmaExpWord) := buildF32FmaTestInput
  let fmaObj ← IO.ofExcept buildF32FmaLeafWorkerObj
  let fmaCert ← IO.ofExcept ((Thread.ProverShell.writeChecked {
    object := fmaObj, root := "cx_worker", arity := 2,
    config := ProverShellConfig.compact, sharedInput := some fmaIn
  }).mapError Error.render)
  let fmaExe := workDir / "leaf_f32_fma_tree16"
  IO.FS.writeBinFile fmaExe fmaCert.checked.bytes
  IO.setAccessRights fmaExe { user := { read := true, write := true, execution := true } }
  let (rcFma, outFma, errFma) ← runElfBin fmaExe #["1"] (workDir / "fma_out.bin")
  let mut fmaOk := rcFma == 0 && outFma.size == 64
  if fmaOk then
    for lane in List.range 16 do
      let got := readU32Le outFma (lane * 4)
      if got != fmaExpWord then
        fmaOk := false
        IO.eprintln s!"  f32_fma lane {lane} mismatch: got 0x{Nat.toDigits 16 got.toNat |> String.ofList} != 0x29800000"
  checkCond failures "live_f32_fma_tree16_zmm" fmaOk
    s!"rc={rcFma} outSize={outFma.size} stderr={errFma}"

  -- 4. Live G2 Multi-Phase Persistent `futex` Barrier + `proverSharedArena` + Binary `stdout` (1T, 2T, 4T)
  let mpObj ← IO.ofExcept buildMultiPhaseBarrierWorkerObj
  let mpCert ← IO.ofExcept ((Thread.ProverShell.writeChecked {
    object := mpObj, root := "cx_worker", arity := 2,
    config := { ProverShellConfig.compact with sharedArenaBytes := 2097152, numPhases := 2 }
  }).mapError Error.render)
  let mpExe := workDir / "prover_multiphase_barrier"
  IO.FS.writeBinFile mpExe mpCert.checked.bytes
  IO.setAccessRights mpExe { user := { read := true, write := true, execution := true } }
  let expHdr : ByteArray := ⟨#[0xF9, 0x05, 0x00, 0x06, 0x00, 0xFF, 0xA5, 0x5A]⟩
  for nt in ([1, 2, 4] : List Nat) do
    let (rcMp, outMp, errMp) ← runElfBin mpExe #[toString nt] (workDir / s!"mp_{nt}T.bin")
    -- Phase 0 sum = nt * 0x100 + nt*(nt-1)/2; Phase 1 sum = nt * phase0Sum + nt*(nt-1)/2
    let p0Sum := nt * 0x100 + nt * (nt - 1) / 2
    let p1Sum := nt * p0Sum + nt * (nt - 1) / 2
    let gotHdr := outMp.extract 0 8
    let gotGen := readU64Le outMp 8
    let gotSum := readU64Le outMp 16
    checkCond failures s!"live_prover_multiphase_barrier_{nt}T"
      (rcMp == 0 && outMp.size == 24 && gotHdr == expHdr &&
       gotGen == 2 && gotSum == UInt64.ofNat p1Sum)
      s!"rc={rcMp} size={outMp.size} gen={gotGen} sum={gotSum} expSum={p1Sum} err={errMp}"

  -- 5. Live G3 Pre-Seccomp `AT_RANDOM` + `getrandom` Seed Harvesting vs Deterministic KAT Mode
  let seedObj ← IO.ofExcept buildSeedDumpWorkerObj
  let osSeedCert ← IO.ofExcept ((Thread.ProverShell.writeChecked {
    object := seedObj, root := "cx_worker", arity := 2,
    config := { ProverShellConfig.compact with deterministicSeed? := none }
  }).mapError Error.render)
  let osSeedExe := workDir / "prover_seed_os"
  IO.FS.writeBinFile osSeedExe osSeedCert.checked.bytes
  IO.setAccessRights osSeedExe { user := { read := true, write := true, execution := true } }
  let (rcS1, outS1, errS1) ← runElfBin osSeedExe #["1"] (workDir / "seed_os_1.bin")
  let (rcS2, outS2, errS2) ← runElfBin osSeedExe #["1"] (workDir / "seed_os_2.bin")
  let hasNonZero (bs : ByteArray) : Bool := bs.data.any (· != 0)
  checkCond failures "live_g3_os_at_random_and_getrandom"
    (rcS1 == 0 && rcS2 == 0 && outS1.size == 72 && outS2.size == 72 &&
     hasNonZero (outS1.extract 0 16) && hasNonZero (outS1.extract 16 48) && hasNonZero (outS1.extract 48 64) &&
     hasNonZero (outS2.extract 0 16) && hasNonZero (outS2.extract 16 48) && hasNonZero (outS2.extract 48 64) &&
     outS1.extract 0 64 != outS2.extract 0 64 &&
     readU64Le outS1 64 == 0 && readU64Le outS2 64 == 0)
    s!"rc=({rcS1},{rcS2}) sz=({outS1.size},{outS2.size}) tail1={hexOfBytes (outS1.extract 48 64)} tail2={hexOfBytes (outS2.extract 48 64)} err=({errS1},{errS2})"

  -- 5b. Live G3 OS-mode in-place BLAKE2b-512("ix/v7zk/seedmix\0") KAT bit-exactness + 256 B scratch zeroization + r15 preservation
  let katAtRandom : ByteArray := ⟨#[0x10, 0x21, 0x32, 0x43, 0x54, 0x65, 0x76, 0x87,
                                    0x98, 0xA9, 0xBA, 0xCB, 0xDC, 0xED, 0xFE, 0x0F]⟩
  let katGetrandom : ByteArray := ⟨#[0x01, 0x12, 0x23, 0x34, 0x45, 0x56, 0x67, 0x78,
                                     0x89, 0x9A, 0xAB, 0xBC, 0xCD, 0xDE, 0xEF, 0xF0,
                                     0xAA, 0xBB, 0xCC, 0xDD, 0xEE, 0xFF, 0x11, 0x22,
                                     0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99, 0x00]⟩
  let expMixBytes := deriveProverSeedBytes none katAtRandom katGetrandom
  let mixKatBytes ← IO.ofExcept (buildSeedMixKatControlElf katAtRandom katGetrandom)
  let mixKatExe := workDir / "prover_seedmix_kat"
  IO.FS.writeBinFile mixKatExe mixKatBytes
  IO.setAccessRights mixKatExe { user := { read := true, write := true, execution := true } }
  let (rcMix, outMix, errMix) ← runElfBin mixKatExe #[] (workDir / "seedmix_kat.bin")
  let gotMixDigest := outMix.extract 0 64
  let gotMixScratch := outMix.extract 64 320
  let gotMixR15 := readU64Le outMix 320
  checkCond failures "live_g3_os_seedmix_kat_exact"
    (rcMix == 0 && outMix.size == 328 &&
     gotMixDigest == expMixBytes &&
     !(hasNonZero gotMixScratch) &&
     gotMixR15 == 0x123456789ABCDEF0)
    s!"rc={rcMix} sz={outMix.size} digestEq={gotMixDigest == expMixBytes} got={hexOfBytes gotMixDigest} exp={hexOfBytes expMixBytes} scratchZero={!hasNonZero gotMixScratch} r15={gotMixR15} err={errMix}"

  -- 5c. Live G3 missing AT_RANDOM fail-closed control (must exit 78 = ProverMessage.seedErr.status!)
  let noAtRandBytes ← IO.ofExcept buildMissingAtRandomControlElf
  let noAtRandExe := workDir / "prover_missing_at_random"
  IO.FS.writeBinFile noAtRandExe noAtRandBytes
  IO.setAccessRights noAtRandExe { user := { read := true, write := true, execution := true } }
  let noAtOut ← IO.Process.output { cmd := noAtRandExe.toString, args := #[] }
  checkCond failures "live_g3_missing_at_random_fails_closed"
    (noAtOut.exitCode == 78 && !noAtOut.stderr.isEmpty)
    s!"expected exit=78, got exit={noAtOut.exitCode} stderr={noAtOut.stderr}"

  -- 5d. P1-2 Fail-Closed Deterministic Seed Validation (< 32B or all-zero 32B prefix rejected!)
  for (lbl, badSeed) in ([
      ("empty", ByteArray.empty),
      ("4B", ⟨#[1, 2, 3, 4]⟩),
      ("31B", ⟨Array.replicate 31 0xAA⟩),
      ("zero32B", ⟨Array.replicate 32 0x00⟩),
      ("zero32B_prefix_64B", ⟨Array.replicate 32 0x00 ++ Array.replicate 32 0xFF⟩)
    ] : List (String × ByteArray)) do
    let badCfg : ProverShellConfig :=
      { ProverShellConfig.compact with deterministicSeed? := some badSeed }
    checkCond failures s!"p1_2_config_check_rejects_{lbl}" (!badCfg.check)
      s!"ProverShellConfig.check accepted invalid seed ({lbl})"
    let badRes := Thread.ProverShell.writeChecked {
      object := seedObj, root := "cx_worker", arity := 2, config := badCfg
    }
    checkCond failures s!"p1_2_writeChecked_rejects_{lbl}" (!badRes.isOk)
      s!"ProverShell.writeChecked accepted invalid seed ({lbl})"

  let katSeed : ByteArray := "ix-v7zk-kat-test-seed-0.6-32byte".toUTF8
  let expKatBytes := deriveProverSeedBytes (some katSeed) ByteArray.empty ByteArray.empty
  let katCert ← IO.ofExcept ((Thread.ProverShell.writeChecked {
    object := seedObj, root := "cx_worker", arity := 2,
    config := { ProverShellConfig.compact with deterministicSeed? := some katSeed }
  }).mapError Error.render)
  let katExe := workDir / "prover_seed_kat"
  IO.FS.writeBinFile katExe katCert.checked.bytes
  IO.setAccessRights katExe { user := { read := true, write := true, execution := true } }
  let (rcK1, outK1, errK1) ← runElfBin katExe #["1"] (workDir / "seed_kat_1.bin")
  let (rcK2, outK2, _) ← runElfBin katExe #["1"] (workDir / "seed_kat_2.bin")
  checkCond failures "live_g3_deterministic_kat_seed"
    (rcK1 == 0 && rcK2 == 0 && outK1.size == 72 && outK2.size == 72 &&
     outK1.extract 0 64 == expKatBytes && outK2.extract 0 64 == expKatBytes &&
     readU64Le outK1 64 == 1)
    s!"rc={rcK1} got={hexOfBytes (outK1.extract 0 64)} exp={hexOfBytes expKatBytes} err={errK1}"

  -- 6. Live Post-Seccomp Controls (`getrandom` killed SIGSYS=159, `FUTEX_WAKE_PRIVATE` allowed=0)
  let killGrBytes ← IO.ofExcept (buildProverSeccompControlElf true)
  let killGrExe := workDir / "seccomp_kill_getrandom"
  IO.FS.writeBinFile killGrExe killGrBytes
  IO.setAccessRights killGrExe { user := { read := true, write := true, execution := true } }
  let grOut ← IO.Process.output { cmd := killGrExe.toString, args := #[] }
  checkCond failures "live_seccomp_kills_post_confinement_getrandom" (grOut.exitCode == 159)
    s!"expected SIGSYS (159), got exit={grOut.exitCode}"

  let allowWakeBytes ← IO.ofExcept (buildProverSeccompControlElf false)
  let allowWakeExe := workDir / "seccomp_allow_futex_wake"
  IO.FS.writeBinFile allowWakeExe allowWakeBytes
  IO.setAccessRights allowWakeExe { user := { read := true, write := true, execution := true } }
  let wkOut ← IO.Process.output { cmd := allowWakeExe.toString, args := #[] }
  checkCond failures "live_seccomp_allows_futex_wake_private" (wkOut.exitCode == 0)
    s!"expected exit=0, got exit={wkOut.exitCode} stderr={wkOut.stderr}"

  let nFail ← failures.get
  if nFail == 0 then
    IO.println s!"PASS: ProverShellTests (FpBridge dirty->0x1F80 + unreadable fault; objdump 0 bad + live Xeon AVX-512 BLAKE2b-512 8-way KAT + Goldilocks 8-way butterfly + FP32 single-round FMA tree16 = 0x29800000; multi-phase futex barrier 1T/2T/4T over 0x0180_0000_0000 + raw binary stdout; G3 AT_RANDOM/getrandom live + KAT bit-exact + post-seccomp getrandom SIGSYS=159)"
    return 0
  else
    IO.eprintln s!"FAIL: ProverShellTests ({nFail} failures)"
    return 1

end IxCCTests.Exe.ProverShellTests

def main : IO UInt32 := IxCCTests.Exe.ProverShellTests.runAll
