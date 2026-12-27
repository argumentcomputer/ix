import IxCC.Backend
import IxCC.Crypto.B2M16
import IxCC.Recheck.BinaryCert
import IxCC.X86.Avx2.Avx512.LeafKernel
import IxCC.X86.ELFCheckK
import IxCC.X86.ELFWriteK
import IxCC.X86.Encode
import IxCC.X86.Exe.Cert
import IxCC.X86.Exe.Thread.ProverShell
import IxCCAiurNative.PopulateMir
import IxCCAiurNative.BatchInvLir
import IxCCAiurNative.LowerExec

/-!
# `IxCCAiurNative.LowerPopulate`: `AiurPopulateMir → IxCC.Lir + AVX-512 + ProverShell ELF64`

Lowers any backend-agnostic `PopulatePlan` (`AiurPopulateMir`) directly into a standalone,
zero-libc, zero-Rust, multi-threaded static Linux x86-64 `ProverShell` `ELF64 || E9 09 [0x00, 0x06]`
Stage-1 trace-matrix writer featuring:
1. **7 Certified 8-Lane AVX-512 Goldilocks SoA Column Writer `LeafKernel`s** (`usesHwFp = false`,
   zero mask registers, zero stack spills, zero GPR mutations, `vzeroupper; ret`):
   - `goldilocks_copy_64row_zmm` (`8 × 8 = 64` rows / call)
   - `goldilocks_bcast_64row_zmm` (`64` rows / call)
   - `goldilocks_add_64row_zmm` (`64` rows / call, canonical `< p`)
   - `goldilocks_sub_64row_zmm` (`64` rows / call, canonical `< p`)
   - `goldilocks_mul_32row_zmm` (`4 × 8 = 32` rows / call, exact 128-bit Goldilocks reduce)
   - `goldilocks_select_64row_zmm` (`64` rows / call, branchless `cond != 0 ? t : f`)
   - `goldilocks_eqzero_64row_zmm` (`64` rows / call, branchless `x == 0 ? 1 : 0`)
2. **Proved Montgomery `B = 256` Batch Goldilocks Inversion (`BatchInvLir`)** (`1` Fermat `p - 2`
   inversion + `765` muls per 256-row tile, zero-safe `0 ↦ 0` sentinel + fail-closed active-zero check);
3. **Multi-Threaded `ProverShell` (`1T`..`32T`) Row-Stripe Parallelism** over `MADV_HUGEPAGE`
   64B-aligned SoA column slabs in `proverSharedArenaBase` (`0x0180_0000_0000`), synchronized via
   `ProverShell`'s sense-reversing `futex` barrier (`ctrlBase + 4096`);
4. **Parallel Deterministic `B2M16` Matrix Digest** (`1T == 4T == 16T == 32T` bit-identical and
   matching `IxCC.Crypto.B2M16.AddressV1.b2m16Pure` bit-for-bit!) + optional raw SoA slice output
   (`AIURPOP1` binary envelope).
-/

set_option autoImplicit false

namespace IxCCAiurNative

open IxCC
open IxCC.Lir
open IxCC.Crypto.B2M16
open IxCC.Recheck.BinaryCert
open IxCC.Sys.Thread.Syscall
open IxCC.X86
open IxCC.X86.Avx2.Avx512
open IxCC.X86.Avx2.Avx512.LeafKernel
open IxCC.X86.Exe
open IxCC.X86.Exe.ThreadShell
open IxCC.X86.Exe.Thread.ProverShell

/-! ## 1. Certified 8-Lane AVX-512 Goldilocks Column Writer `LeafKernel`s -/

private def popMemDisp (g : GPR) (d : Nat) : MemAddr :=
  { base := some g, displacement := UInt32.ofNat d }

/-- Branchless 8-lane Goldilocks `(a - b) mod p` with borrow-`ε` correction (canonical `< p` on canonical inputs). -/
def popAvxSubWithBorrow (out a b t0 t1 t2 zEps zOnes : Zmm) : List Avx512Instr :=
  [ .vpsubq out a b,
    .vpxorq t0 a zOnes,
    .vpandq t1 t0 b,
    .vporq  t2 t0 b,
    .vpandq t2 t2 out,
    .vporq  t1 t1 t2,
    .vpsrlqImm t1 t1 63,
    .vpmullq t1 t1 zEps,
    .vpsubq out out t1 ]

/-- Branchless 8-lane Goldilocks `(a + b) + carry * ε`. -/
def popAvxAddWithCarry (out a b t0 t1 t2 zEps zOnes : Zmm) : List Avx512Instr :=
  [ .vpaddq out a b,
    .vpandq t0 a b,
    .vporq  t1 a b,
    .vpxorq t2 out zOnes,
    .vpandq t1 t1 t2,
    .vporq  t0 t0 t1,
    .vpsrlqImm t0 t0 63,
    .vpmullq t0 t0 zEps,
    .vpaddq out out t0 ]

/-- Branchless 8-lane Goldilocks canonicalize `x < p ? x : x - p`. -/
def popAvxCanon (out x t0 t1 t2 t3 zZero zP zOnes : Zmm) : List Avx512Instr :=
  [ .vpsubq t0 x zP,
    .vpxorq t1 x zOnes,
    .vpandq t2 t1 zP,
    .vporq  t3 t1 zP,
    .vpandq t3 t3 t0,
    .vporq  t2 t2 t3,
    .vpsrlqImm t2 t2 63,
    .vpsubq t2 zZero t2,
    .vpxorq t3 x t0,
    .vpandq t3 t3 t2,
    .vpxorq out t0 t3 ]

/-- Exact 8-lane 64×64 → 128-bit product `(lo=zmm10, hi=zmm11)` of `zmm1 * zmm2` + Goldilocks
reduction into canonical `zmm1 < p` (`zmm28=0, zmm29=eps, zmm30=p, zmm31=allOnes`). -/
def popAvxMulCore : List Avx512Instr :=
  [ .vpandq .zmm3 .zmm1 .zmm29,
    .vpsrlqImm .zmm4 .zmm1 32,
    .vpandq .zmm5 .zmm2 .zmm29,
    .vpsrlqImm .zmm6 .zmm2 32,
    .vpmullq .zmm7  .zmm3 .zmm5,
    .vpmullq .zmm8  .zmm3 .zmm6,
    .vpmullq .zmm9  .zmm4 .zmm5,
    .vpmullq .zmm11 .zmm4 .zmm6,
    .vpsrlqImm .zmm12 .zmm7 32,
    .vpandq .zmm13 .zmm8 .zmm29,
    .vpandq .zmm14 .zmm9 .zmm29,
    .vpaddq .zmm12 .zmm12 .zmm13,
    .vpaddq .zmm12 .zmm12 .zmm14,
    .vpandq .zmm13 .zmm7 .zmm29,
    .vpsllqImm .zmm14 .zmm12 32,
    .vporq .zmm10 .zmm13 .zmm14,
    .vpsrlqImm .zmm13 .zmm8 32,
    .vpsrlqImm .zmm14 .zmm9 32,
    .vpsrlqImm .zmm15 .zmm12 32,
    .vpaddq .zmm11 .zmm11 .zmm13,
    .vpaddq .zmm11 .zmm11 .zmm14,
    .vpaddq .zmm11 .zmm11 .zmm15,
    .vpandq .zmm12 .zmm11 .zmm29,
    .vpsrlqImm .zmm13 .zmm11 32 ] ++
  popAvxSubWithBorrow .zmm14 .zmm10 .zmm13 .zmm15 .zmm16 .zmm17 .zmm29 .zmm31 ++
  [ .vpmullq .zmm12 .zmm12 .zmm29 ] ++
  popAvxAddWithCarry .zmm15 .zmm14 .zmm12 .zmm16 .zmm17 .zmm18 .zmm29 .zmm31 ++
  popAvxCanon .zmm1 .zmm15 .zmm16 .zmm17 .zmm18 .zmm19 .zmm28 .zmm30 .zmm31

/-- **AVX-512 Kernel 1 (`goldilocks_copy_64row_zmm`)**: copies 64 consecutive Goldilocks `u64`
elements (`512 B`, 8 × `zmm`) from `[rsi + 0..448]` to `[rdi + 0..448]`. -/
def goldilocks_copy_64row_zmm : Kernel :=
  let loads : List Avx512Instr :=
    [ .vmovdqu64Load .zmm0 (popMemDisp .rsi 0),
      .vmovdqu64Load .zmm1 (popMemDisp .rsi 64),
      .vmovdqu64Load .zmm2 (popMemDisp .rsi 128),
      .vmovdqu64Load .zmm3 (popMemDisp .rsi 192),
      .vmovdqu64Load .zmm4 (popMemDisp .rsi 256),
      .vmovdqu64Load .zmm5 (popMemDisp .rsi 320),
      .vmovdqu64Load .zmm6 (popMemDisp .rsi 384),
      .vmovdqu64Load .zmm7 (popMemDisp .rsi 448) ]
  let stores : List Avx512Instr :=
    [ .vmovdqu64Store (popMemDisp .rdi 0)   .zmm0,
      .vmovdqu64Store (popMemDisp .rdi 64)  .zmm1,
      .vmovdqu64Store (popMemDisp .rdi 128) .zmm2,
      .vmovdqu64Store (popMemDisp .rdi 192) .zmm3,
      .vmovdqu64Store (popMemDisp .rdi 256) .zmm4,
      .vmovdqu64Store (popMemDisp .rdi 320) .zmm5,
      .vmovdqu64Store (popMemDisp .rdi 384) .zmm6,
      .vmovdqu64Store (popMemDisp .rdi 448) .zmm7 ]
  { symbol := "goldilocks_copy_64row_zmm"
    body := (loads ++ stores).map LeafOp.avx512
    argCount := 2
    usesHwFp := false }

/-- **AVX-512 Kernel 2 (`goldilocks_bcast_64row_zmm`)**: broadcasts `[rsi]` across 64 consecutive
Goldilocks `u64` elements (`512 B`) at `[rdi + 0..448]`. -/
def goldilocks_bcast_64row_zmm : Kernel :=
  let ops : List Avx512Instr :=
    .vpbroadcastqMem .zmm0 (popMemDisp .rsi 0) ::
    (List.range 8).map fun k => .vmovdqu64Store (popMemDisp .rdi (k * 64)) .zmm0
  { symbol := "goldilocks_bcast_64row_zmm"
    body := ops.map LeafOp.avx512
    argCount := 2
    usesHwFp := false }

/-- **AVX-512 Kernel 3 (`goldilocks_add_64row_zmm`)**: 64-row (8 × 8-lane) canonical
Goldilocks column addition `dst[i] = (a[i] + b[i]) mod p` (`rdi=dst, rsi=a, rdx=b, rcx=consts`). -/
def goldilocks_add_64row_zmm : Kernel :=
  let pre : List Avx512Instr :=
    [ .vpxorq .zmm28 .zmm28 .zmm28,
      .vpbroadcastqMem .zmm29 (popMemDisp .rcx 0),
      .vpbroadcastqMem .zmm30 (popMemDisp .rcx 8),
      .vpbroadcastqMem .zmm31 (popMemDisp .rcx 16) ]
  let chunk (k : Nat) : List Avx512Instr :=
    let off := k * 64
    [ .vmovdqu64Load .zmm0 (popMemDisp .rsi off),
      .vmovdqu64Load .zmm1 (popMemDisp .rdx off) ] ++
    popAvxAddWithCarry .zmm2 .zmm0 .zmm1 .zmm3 .zmm4 .zmm5 .zmm29 .zmm31 ++
    popAvxCanon .zmm6 .zmm2 .zmm3 .zmm4 .zmm5 .zmm7 .zmm28 .zmm30 .zmm31 ++
    [ .vmovdqu64Store (popMemDisp .rdi off) .zmm6 ]
  { symbol := "goldilocks_add_64row_zmm"
    body := (pre ++ (List.range 8).flatMap chunk).map LeafOp.avx512
    argCount := 4
    usesHwFp := false }

/-- **AVX-512 Kernel 4 (`goldilocks_sub_64row_zmm`)**: 64-row (8 × 8-lane) canonical
Goldilocks column subtraction `dst[i] = (a[i] - b[i]) mod p` (`rdi=dst, rsi=a, rdx=b, rcx=consts`). -/
def goldilocks_sub_64row_zmm : Kernel :=
  let pre : List Avx512Instr :=
    [ .vpbroadcastqMem .zmm29 (popMemDisp .rcx 0),
      .vpbroadcastqMem .zmm31 (popMemDisp .rcx 16) ]
  let chunk (k : Nat) : List Avx512Instr :=
    let off := k * 64
    [ .vmovdqu64Load .zmm0 (popMemDisp .rsi off),
      .vmovdqu64Load .zmm1 (popMemDisp .rdx off) ] ++
    popAvxSubWithBorrow .zmm2 .zmm0 .zmm1 .zmm3 .zmm4 .zmm5 .zmm29 .zmm31 ++
    [ .vmovdqu64Store (popMemDisp .rdi off) .zmm2 ]
  { symbol := "goldilocks_sub_64row_zmm"
    body := (pre ++ (List.range 8).flatMap chunk).map LeafOp.avx512
    argCount := 4
    usesHwFp := false }

/-- **AVX-512 Kernel 5 (`goldilocks_mul_32row_zmm`)**: 32-row (4 × 8-lane) canonical
Goldilocks column multiplication `dst[i] = (a[i] * b[i]) mod p` (`rdi=dst, rsi=a, rdx=b, rcx=consts`). -/
def goldilocks_mul_32row_zmm : Kernel :=
  let pre : List Avx512Instr :=
    [ .vpxorq .zmm28 .zmm28 .zmm28,
      .vpbroadcastqMem .zmm29 (popMemDisp .rcx 0),
      .vpbroadcastqMem .zmm30 (popMemDisp .rcx 8),
      .vpbroadcastqMem .zmm31 (popMemDisp .rcx 16) ]
  let chunk (k : Nat) : List Avx512Instr :=
    let off := k * 64
    [ .vmovdqu64Load .zmm1 (popMemDisp .rsi off),
      .vmovdqu64Load .zmm2 (popMemDisp .rdx off) ] ++
    popAvxMulCore ++
    [ .vmovdqu64Store (popMemDisp .rdi off) .zmm1 ]
  { symbol := "goldilocks_mul_32row_zmm"
    body := (pre ++ (List.range 4).flatMap chunk).map LeafOp.avx512
    argCount := 4
    usesHwFp := false }

/-- **AVX-512 Kernel 6 (`goldilocks_select_64row_zmm`)**: 64-row (8 × 8-lane) branchless
predicated column select `dst[i] = (cond[i] != 0 ? t[i] : f[i])` (`rdi=dst, rsi=cond, rdx=t, rcx=f`). -/
def goldilocks_select_64row_zmm : Kernel :=
  let pre : List Avx512Instr := [ .vpxorq .zmm28 .zmm28 .zmm28 ]
  let chunk (k : Nat) : List Avx512Instr :=
    let off := k * 64
    [ .vmovdqu64Load .zmm0 (popMemDisp .rsi off),
      .vmovdqu64Load .zmm1 (popMemDisp .rdx off),
      .vmovdqu64Load .zmm2 (popMemDisp .rcx off),
      .vpsubq .zmm3 .zmm28 .zmm0,
      .vporq  .zmm3 .zmm0  .zmm3,
      .vpsrlqImm .zmm3 .zmm3 63,
      .vpsubq .zmm3 .zmm28 .zmm3,
      .vpxorq .zmm4 .zmm1  .zmm2,
      .vpandq .zmm4 .zmm4  .zmm3,
      .vpxorq .zmm4 .zmm2  .zmm4,
      .vmovdqu64Store (popMemDisp .rdi off) .zmm4 ]
  { symbol := "goldilocks_select_64row_zmm"
    body := (pre ++ (List.range 8).flatMap chunk).map LeafOp.avx512
    argCount := 4
    usesHwFp := false }

/-- **AVX-512 Kernel 7 (`goldilocks_eqzero_64row_zmm`)**: 64-row (8 × 8-lane) branchless
zero-test `dst[i] = (src[i] == 0 ? 1 : 0)` (`rdi=dst, rsi=src, rdx=consts`). -/
def goldilocks_eqzero_64row_zmm : Kernel :=
  let pre : List Avx512Instr :=
    [ .vpxorq .zmm28 .zmm28 .zmm28,
      .vpbroadcastqMem .zmm29 (popMemDisp .rdx 24) ]
  let chunk (k : Nat) : List Avx512Instr :=
    let off := k * 64
    [ .vmovdqu64Load .zmm0 (popMemDisp .rsi off),
      .vpsubq .zmm1 .zmm28 .zmm0,
      .vporq  .zmm1 .zmm0  .zmm1,
      .vpsrlqImm .zmm1 .zmm1 63,
      .vpsubq .zmm1 .zmm29 .zmm1,
      .vmovdqu64Store (popMemDisp .rdi off) .zmm1 ]
  { symbol := "goldilocks_eqzero_64row_zmm"
    body := (pre ++ (List.range 8).flatMap chunk).map LeafOp.avx512
    argCount := 3
    usesHwFp := false }

/-- All 7 certified 8-lane AVX-512 Goldilocks column writer `LeafKernel`s. -/
def allPopulateAvx512Kernels : List Kernel :=
  [ goldilocks_copy_64row_zmm,
    goldilocks_bcast_64row_zmm,
    goldilocks_add_64row_zmm,
    goldilocks_sub_64row_zmm,
    goldilocks_mul_32row_zmm,
    goldilocks_select_64row_zmm,
    goldilocks_eqzero_64row_zmm ]

theorem goldilocks_copy_64row_wf : goldilocks_copy_64row_zmm.wellFormed = true := by decide +kernel
theorem goldilocks_bcast_64row_wf : goldilocks_bcast_64row_zmm.wellFormed = true := by decide +kernel
theorem goldilocks_add_64row_wf : goldilocks_add_64row_zmm.wellFormed = true := by decide +kernel
theorem goldilocks_sub_64row_wf : goldilocks_sub_64row_zmm.wellFormed = true := by decide +kernel
theorem goldilocks_mul_32row_wf : goldilocks_mul_32row_zmm.wellFormed = true := by decide +kernel
theorem goldilocks_select_64row_wf : goldilocks_select_64row_zmm.wellFormed = true := by decide +kernel
theorem goldilocks_eqzero_64row_wf : goldilocks_eqzero_64row_zmm.wellFormed = true := by decide +kernel

theorem populateAvx512Kernels_zero_hwfp :
    allPopulateAvx512Kernels.all (fun k => k.fpSeq.isEmpty) = true := by
  decide +kernel

/-! ## 2. Sense-Reversing `futex` Barrier Stub (`ProverShell` G2 Protocol) -/

private def le32SignedBytes (v : Int) : List UInt8 :=
  let u : UInt32 := UInt32.ofNat (Int.toNat (v % (2 ^ 32 : Int)))
  [u.toUInt8, (u >>> 8).toUInt8, (u >>> 16).toUInt8, (u >>> 24).toUInt8]

private def le64Bytes (v : UInt64) : List UInt8 :=
  [v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8,
   (v >>> 32).toUInt8, (v >>> 40).toUInt8, (v >>> 48).toUInt8, (v >>> 56).toUInt8]

private def le32UBytes (v : UInt32) : List UInt8 :=
  [v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8]

/-- Self-contained, callee-saved-GPR-preserving x86-64 sense-reversing `futex` barrier
`pop_barrier_wait(rdi = nThreads, rsi = expectedGen) -> rax = 0` matching `ProverShell` G2
(`barrierPhaseSeqAddr = ctrlBase + 4096`, `barrierArrivedAddr = ctrlBase + 4160`,
`FUTEX_WAIT_PRIVATE = 128`, `FUTEX_WAKE_PRIVATE = 129`, allowed by `proverSeccompBpf`!).
Returns immediately with zero syscalls when `nThreads ≤ 1`. -/
def popBarrierWaitBytes : ByteArray := Id.run do
  -- Assemble with exact two-pass label resolution
  let p1 : List UInt8 :=
    -- cmp rdi, 1 ; jbe .done (patched)
    [0x48, 0x83, 0xFF, 0x01]
  let p2 : List UInt8 :=
    -- mov r8, barrierPhaseSeqAddr ; mov r9, barrierArrivedAddr
    [0x49, 0xB8] ++ le64Bytes (UInt64.ofNat barrierPhaseSeqAddr) ++
    [0x49, 0xB9] ++ le64Bytes (UInt64.ofNat barrierArrivedAddr) ++
    -- mov eax, 1 ; lock xadd dword [r9], eax ; add eax, 1 ; cmp eax, edi
    [0xB8, 0x01, 0x00, 0x00, 0x00,
     0xF0, 0x41, 0x0F, 0xC1, 0x01,
     0x83, 0xC0, 0x01,
     0x39, 0xF8]
  -- jne .wait_loop (6 B: 0F 85 rel32)
  let lastPath : List UInt8 :=
    -- xor ecx, ecx ; mov dword [r9], ecx ; lock inc dword [r8]
    [0x31, 0xC9,
     0x41, 0x89, 0x09,
     0xF0, 0x41, 0xFF, 0x00,
     -- mov rdi, r8
     0x4C, 0x89, 0xC7,
     -- mov esi, 129 (FUTEX_WAKE_PRIVATE)
     0xBE] ++ le32UBytes (UInt32.ofNat futexWakePrivate) ++
    -- mov edx, 0x7FFFFFFF (INT32_MAX)
    [0xBA] ++ le32UBytes (UInt32.ofNat futexWakeAll) ++
    -- xor r10d, r10d ; xor r8d, r8d ; xor r9d, r9d ; mov eax, 202 ; syscall ; xor eax, eax ; ret
    [0x45, 0x31, 0xD2,
     0x45, 0x31, 0xC0,
     0x45, 0x31, 0xC9,
     0xB8] ++ le32UBytes (UInt32.ofNat nrFutex) ++
    [0x0F, 0x05,
     0x31, 0xC0,
     0xC3]
  -- .wait_loop:
  let waitHead : List UInt8 :=
    -- mov eax, dword [r8] ; cmp eax, esi
    [0x41, 0x8B, 0x00,
     0x39, 0xF0]
  -- jne .done (6 B: 0F 85 rel32)
  let waitBody : List UInt8 :=
    -- push rdi ; push rsi ; mov rdi, r8 ; mov edx, esi ; mov esi, 128 (FUTEX_WAIT_PRIVATE)
    [0x57, 0x56,
     0x4C, 0x89, 0xC7,
     0x89, 0xF2,
     0xBE] ++ le32UBytes (UInt32.ofNat futexWaitPrivate) ++
    -- xor r10d, r10d ; xor r8d, r8d ; xor r9d, r9d ; mov eax, 202 ; syscall
    [0x45, 0x31, 0xD2,
     0x45, 0x31, 0xC0,
     0x45, 0x31, 0xC9,
     0xB8] ++ le32UBytes (UInt32.ofNat nrFutex) ++
    [0x0F, 0x05,
     -- pop rsi ; pop rdi ; mov r8, barrierPhaseSeqAddr
     0x5E, 0x5F,
     0x49, 0xB8] ++ le64Bytes (UInt64.ofNat barrierPhaseSeqAddr)
  -- jmp .wait_loop (5 B: E9 rel32)
  let doneTail : List UInt8 :=
    -- .done: xor eax, eax ; ret
    [0x31, 0xC0, 0xC3]
  let offJbeDone := p1.length
  let offP2 := offJbeDone + 6
  let offJneWait := offP2 + p2.length
  let offLast := offJneWait + 6
  let offWaitLoop := offLast + lastPath.length
  let offJneDone := offWaitLoop + waitHead.length
  let offWaitBody := offJneDone + 6
  let offJmpWait := offWaitBody + waitBody.length
  let offDone := offJmpWait + 5
  let jbeDone := [0x0F, 0x86] ++ le32SignedBytes (Int.ofNat offDone - Int.ofNat (offJbeDone + 6))
  let jneWait := [0x0F, 0x85] ++ le32SignedBytes (Int.ofNat offWaitLoop - Int.ofNat (offJneWait + 6))
  let jneDone := [0x0F, 0x85] ++ le32SignedBytes (Int.ofNat offDone - Int.ofNat (offJneDone + 6))
  let jmpWait := [0xE9] ++ le32SignedBytes (Int.ofNat offWaitLoop - Int.ofNat (offJmpWait + 5))
  let all := p1 ++ jbeDone ++ p2 ++ jneWait ++ lastPath ++ waitHead ++ jneDone ++ waitBody ++ jmpWait ++ doneTail
  return ⟨all.toArray⟩

/-! ## 3. Constants, Context Offsets, `PF_R` `.rodata`, & `AIURPOP1` Envelope -/

/-- `PF_R` `.rodata` magic for Stage-1 populate inputs (`"AIURPOP0"`). -/
def popRodataMagic : UInt64 := 0x30504F5052554941

/-- Binary `stdout` envelope magic (`"AIURPOP1"`). -/
def popOutMagic : UInt64 := 0x31504F5052554941

/-- Fixed byte size of the `AIURPOP1` output envelope header (`144 B = 18 × u64`). -/
def popOutHeaderBytes : Nat := 0x90

-- Mode flags passed as CLI arg `<modeFlags>` to the emitted Stage-1 populate binary.
namespace PopMode
  def digestOnly   : Nat := 1   -- compute parallel B2M16 matrix digest
  def benchNoHash  : Nat := 2   -- pure population throughput (skip B2M16)
  def dumpSlice    : Nat := 4   -- append raw SoA slice after AIURPOP1 header
  def digestAndDump : Nat := 5  -- both B2M16 digest + raw SoA slice
  def saltRows     : Nat := 8   -- add tileBase salt to input col 0 for unique 1M-row benches
end PopMode

-- Per-worker `PopThreadCtx` offsets inside `[r15 + 0x000 .. +0xFFF]`.
namespace PopCtxOff
  def errCode       : Int := 0x000
  def numRows       : Int := 0x008
  def colStride     : Int := 0x010
  def avx512Calls   : Int := 0x018
  def batchInvRows  : Int := 0x020
  def matrixBase    : Int := 0x028
  def zeroTilePtr   : Int := 0x030
  def batchPrefPtr  : Int := 0x038
  def batchInPtr    : Int := 0x040
  def tmpsBase      : Int := 0x048
  def bcastVal      : Int := 0x050
  def glConstsPtr   : Int := 0x058
  def b2bIvPtr      : Int := 0x060
  def nThreads      : Int := 0x068
  def tid           : Int := 0x070
  def modeFlags     : Int := 0x078
  def roNumRows     : Int := 0x080
  /-- Transient scalar argument/key buffer `[r15 + 0x100 .. +0x4FF]` (128 u64 words). -/
  def keyBuf        : Int := 0x100
  /-- Transient scalar output buffer `[r15 + 0x500 .. +0x7FF]` (96 u64 words). -/
  def outBuf        : Int := 0x500
  /-- L1D-hot 256 B scratch for RFC 7693 `BLAKE2b-512` (`v[0..15]` at `+0x800`, `m[0..15]` at `+0x880`). -/
  def b2bScratch    : Int := 0x800
  /-- 64 B digest temporary at `[r15 + 0x900 .. +0x93F]`. -/
  def b2bDigestTmp  : Int := 0x900
  /-- 128 B padded message block buffer at `[r15 + 0x940 .. +0x9BF]`. -/
  def b2bBlockTmp   : Int := 0x940
  /-- Worker RW slab allocations starting at `[r15 + 0x1000]`:
      - `+0x1000..+0x17FF`: `zeroTile` (`2 KiB`, OS-zeroed)
      - `+0x1800..+0x1FFF`: `batchPref` (`2 KiB`, Montgomery `prefix[0..255]`)
      - `+0x2000..+0x27FF`: `batchIn` (`2 KiB`, predicated Montgomery masked input)
      - `+0x2800..+0x38FF`: `b2m16CvStack` (`64 × 64 B = 4 KiB` + `64 × 8 B = 512 B` size stack)
      - `+0x4000..`       : `tmpsBase` (`numTmps × 2 KiB` L1D/L2 tile temporaries) -/
  def zeroTileOff   : Int := 0x1000
  def batchPrefOff  : Int := 0x1800
  def batchInOff    : Int := 0x2000
  def cvStackOff    : Int := 0x2800
  def cvSizesOff    : Int := 0x3800
  def tmpsStartOff  : Int := 0x4000
end PopCtxOff

-- Fixed `Lir.FunId` layout for Stage-1 populate binaries.
namespace PopIds
  def cxInit         : FunId := 0
  def popEntry       : FunId := 1
  def glSqrN         : FunId := 2
  def glInv          : FunId := 3
  def batchInv       : FunId := 4
  def batchInvPred   : FunId := 5
  def stubBarrier    : FunId := 6
  def stubCopy64     : FunId := 7
  def stubBcast64    : FunId := 8
  def stubAdd64      : FunId := 9
  def stubSub64      : FunId := 10
  def stubMul32      : FunId := 11
  def stubSelect64   : FunId := 12
  def stubEqZero64   : FunId := 13
  def vecCopy        : FunId := 14
  def vecBcast       : FunId := 15
  def vecAdd         : FunId := 16
  def vecSub         : FunId := 17
  def vecMul         : FunId := 18
  def vecSelect      : FunId := 19
  def vecEqZero      : FunId := 20
  def b2bCompressRaw : FunId := 21
  def b2m16HashLeaf  : FunId := 22
  def b2m16Reduce    : FunId := 23
  def popQueryLookup : FunId := 24
  def popRomStore    : FunId := 25
  def popRomLoad     : FunId := 26
  def popHintLookup  : FunId := 27
  def popRunTile     : FunId := 28
end PopIds

private def pushPopU64LE (bs : ByteArray) (v : UInt64) : ByteArray :=
  pushWord64 bs v

private def padZero8 (bs : ByteArray) : ByteArray :=
  let rem := bs.size % 8
  if rem == 0 then bs else bs ++ ByteArray.mk (Array.replicate (8 - rem) 0)

private def padZero64 (bs : ByteArray) : ByteArray :=
  let rem := bs.size % 64
  if rem == 0 then bs else bs ++ ByteArray.mk (Array.replicate (64 - rem) 0)

private def setPopU64LE (bs : ByteArray) (off : Nat) (v : UInt64) : ByteArray := Id.run do
  let mut out := bs
  for i in [:8] do
    if off + i < out.size then
      out := out.set! (off + i) ((v >>> UInt64.ofNat (8 * i)).toUInt8)
  return out

private def popBlake2bIV : Array UInt64 :=
  #[0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
    0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179]

private def popBlake2bSigma : Array (Array UInt8) :=
  #[#[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    #[14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
    #[11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
    #[7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
    #[9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
    #[2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
    #[12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
    #[13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
    #[6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
    #[10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0],
    #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    #[14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3]]

/-- Encode `FrozenTraceInput` + Goldilocks SIMD constants + RFC 7693 `BLAKE2b-512` / `B2M16`
tables into a self-describing `PF_R` `.rodata` arena (mapped at `0x0800_0000`).
`rowInputs` are stored in **SoA column-major** layout (`inCol[k][0..numRows-1]`, 64B-padded per
input column!) so input-column initialization runs via 8-lane AVX-512 `goldilocks_copy_64row_zmm`! -/
def encodePopRodata (plan : PopulatePlan) (inp : FrozenTraceInput) : ByteArray := Id.run do
  let numRows := inp.rowInputs.size
  let inW := plan.inputCols.size
  let inColStride := soaColStrideBytes numRows
  let mut buf := ByteArray.mk (Array.replicate 128 0)
  buf := setPopU64LE buf 0x00 popRodataMagic
  buf := setPopU64LE buf 0x08 (UInt64.ofNat numRows)
  buf := setPopU64LE buf 0x10 (UInt64.ofNat inW)
  buf := setPopU64LE buf 0x18 (UInt64.ofNat inp.queries.size)
  buf := setPopU64LE buf 0x20 (UInt64.ofNat inp.roms.size)
  buf := setPopU64LE buf 0x28 (UInt64.ofNat inp.ioChannels.size)
  buf := setPopU64LE buf 0x30 (UInt64.ofNat inp.staticHints.size)
  buf := setPopU64LE buf 0x78 (UInt64.ofNat inColStride)
  -- 1. SoA input columns (`inW * inColStride` bytes, 64B aligned!)
  buf := padZero64 buf
  let rowInOff := buf.size
  for k in [:inW] do
    let colStart := buf.size
    for r in [:numRows] do
      let v := (inp.rowInputs[r]?.bind (·[k]?)).getD 0
      buf := pushPopU64LE buf (IxMP.Field.Goldilocks.canonicalize ⟨v⟩).val
    let pad := inColStride - (buf.size - colStart)
    if pad > 0 then buf := buf ++ ByteArray.mk (Array.replicate pad 0)
  -- 2. Row multiplicities (`inColStride` bytes, 64B aligned, canonicalized `< p`, P1-3!)
  buf := padZero64 buf
  let rowMultOff := buf.size
  let mStart := buf.size
  for r in [:numRows] do
    let m := inp.rowMults[r]?.getD 1
    buf := pushPopU64LE buf (IxMP.Field.Goldilocks.canonicalize ⟨m⟩).val
  let mPad := inColStride - (buf.size - mStart)
  if mPad > 0 then buf := buf ++ ByteArray.mk (Array.replicate mPad 0)
  -- 3. Frozen Pass-1 QueryMap directory & rows (all field words canonicalized `< p`, P1-3!)
  buf := padZero8 buf
  let qDirOff := buf.size
  let mut qData := ByteArray.empty
  let qDataBase := qDirOff + inp.queries.size * 32
  for qt in inp.queries do
    buf := pushPopU64LE buf (UInt64.ofNat qt.inWords)
    buf := pushPopU64LE buf (UInt64.ofNat qt.outWords)
    buf := pushPopU64LE buf (UInt64.ofNat qt.rows.size)
    buf := pushPopU64LE buf (UInt64.ofNat (qDataBase + qData.size))
    for (kArr, oArr) in qt.rows do
      for w in kArr do qData := pushPopU64LE qData (IxMP.Field.Goldilocks.canonicalize ⟨w⟩).val
      for w in oArr do qData := pushPopU64LE qData (IxMP.Field.Goldilocks.canonicalize ⟨w⟩).val
  buf := buf ++ qData
  -- 4. Frozen Pass-1 interned ROM directory & rows (all field words canonicalized `< p`, P1-3!)
  buf := padZero8 buf
  let romDirOff := buf.size
  let mut romData := ByteArray.empty
  let romDataBase := romDirOff + inp.roms.size * 32
  for rb in inp.roms do
    buf := pushPopU64LE buf (UInt64.ofNat rb.width)
    buf := pushPopU64LE buf (UInt64.ofNat rb.rows.size)
    buf := pushPopU64LE buf (UInt64.ofNat (romDataBase + romData.size))
    buf := pushPopU64LE buf 0
    for row in rb.rows do
      for w in row do romData := pushPopU64LE romData (IxMP.Field.Goldilocks.canonicalize ⟨w⟩).val
  buf := buf ++ romData
  -- 5. Frozen IOBuffer channel directory & words (all field words canonicalized `< p`, P1-3!)
  buf := padZero8 buf
  let ioDirOff := buf.size
  let mut ioData := ByteArray.empty
  let ioDataBase := ioDirOff + inp.ioChannels.size * 32
  for ch in inp.ioChannels do
    buf := pushPopU64LE buf (IxMP.Field.Goldilocks.canonicalize ⟨ch.channelId⟩).val
    buf := pushPopU64LE buf (UInt64.ofNat ch.words.size)
    buf := pushPopU64LE buf (UInt64.ofNat (ioDataBase + ioData.size))
    buf := pushPopU64LE buf 0
    for w in ch.words do ioData := pushPopU64LE ioData (IxMP.Field.Goldilocks.canonicalize ⟨w⟩).val
  buf := buf ++ ioData
  -- 6. Frozen static hints (all field words canonicalized `< p`, P1-3!)
  buf := padZero8 buf
  let hintsOff := buf.size
  buf := pushPopU64LE buf (UInt64.ofNat inp.staticHints.size)
  for h in inp.staticHints do
    buf := pushPopU64LE buf (hashChannelName h.channel)
    buf := pushPopU64LE buf (UInt64.ofNat h.key.size)
    buf := pushPopU64LE buf (UInt64.ofNat h.output.size)
    for w in h.key do buf := pushPopU64LE buf (IxMP.Field.Goldilocks.canonicalize ⟨w⟩).val
    for w in h.output do buf := pushPopU64LE buf (IxMP.Field.Goldilocks.canonicalize ⟨w⟩).val
  -- 7. Goldilocks AVX-512 constants `[eps, p, allOnes, 1]` (64B aligned)
  buf := padZero64 buf
  let glConstsOff := buf.size
  buf := pushPopU64LE buf glEpsU64
  buf := pushPopU64LE buf glModU64
  buf := pushPopU64LE buf 0xFFFFFFFFFFFFFFFF
  buf := pushPopU64LE buf 1
  -- 8. RFC 7693 BLAKE2b-512 IV[0..7] (64 B) + SIGMA[12×16] byte offsets (192 B)
  --    + B2M16 leaf/node personal words (32 B)
  buf := padZero64 buf
  let b2bIvOff := buf.size
  for w in popBlake2bIV do buf := pushPopU64LE buf w
  for row in popBlake2bSigma do
    for idx in row do buf := buf.push (idx * 8)
  -- +256: ixB2mLeafPersonal (p6, p7)
  buf := pushPopU64LE buf (word64 ixB2mLeafPersonal 0)
  buf := pushPopU64LE buf (word64 ixB2mLeafPersonal 8)
  -- +272: ixB2mNodePersonal (p6, p7)
  buf := pushPopU64LE buf (word64 ixB2mNodePersonal 0)
  buf := pushPopU64LE buf (word64 ixB2mNodePersonal 8)
  buf := padZero64 buf
  -- Patch header offsets
  buf := setPopU64LE buf 0x38 (UInt64.ofNat rowInOff)
  buf := setPopU64LE buf 0x40 (UInt64.ofNat rowMultOff)
  buf := setPopU64LE buf 0x48 (UInt64.ofNat qDirOff)
  buf := setPopU64LE buf 0x50 (UInt64.ofNat romDirOff)
  buf := setPopU64LE buf 0x58 (UInt64.ofNat ioDirOff)
  buf := setPopU64LE buf 0x60 (UInt64.ofNat hintsOff)
  buf := setPopU64LE buf 0x68 (UInt64.ofNat glConstsOff)
  buf := setPopU64LE buf 0x70 (UInt64.ofNat b2bIvOff)
  return buf

/-! ## 4. Pure `IxCC.Lir` Runtime Procedures for Stage-1 Populate -/

/-- Build a non-inlinable, non-read-only, non-shared trampoline stub patched post-compile
with `jmp rel32` to a verified AVX-512 `LeafKernel` or `popBarrierWaitBytes`. -/
private def buildTrampolineStub (symName : String) (selfId : FunId)
    (arity : Nat) (uniqueMagic : UInt64) : Func :=
  let params := List.range arity
  buildFunc symName params 1 (.sysvExport symName) do
    let _ ← fbClose (.br .eq .w64 (.v 0) (.imm uniqueMagic) { target := 1 } { target := 2 })
    fbBegin [] true
    fbEmit (.store .w64 { base := some (.v 0), disp := 0 } (.imm uniqueMagic))
    let r ← fbCall1 selfId (params.map Arg.v)
    let _ ← fbClose (.ret [.v r])
    fbBegin
    fbEmit (.store .w64 { base := some (.v 0), disp := 0 } (.imm (uniqueMagic + 1)))
    let _ ← fbClose (.ret [.imm uniqueMagic])

/-- `FunId 0`: `cx_init(regionSize, budget) -> 0` (`.sysvExport "cx_init"`). -/
private def buildPopCxInitFunc : Func :=
  buildFunc "cx_init" [0, 1] 1 (.sysvExport "cx_init") do
    let ro ← fbAssign (.arg (.imm rodataBaseU64))
    let glOff ← fbLoadMem ro 0x68
    let glPtr ← fbAssign (.bin .add .w64 (.v ro) (.v glOff))
    let ivOff ← fbLoadMem ro 0x70
    let ivPtr ← fbAssign (.bin .add .w64 (.v ro) (.v ivOff))
    let zPtr ← fbAssign (.addr { base := some .ctx, disp := PopCtxOff.zeroTileOff })
    let pPtr ← fbAssign (.addr { base := some .ctx, disp := PopCtxOff.batchPrefOff })
    let iPtr ← fbAssign (.addr { base := some .ctx, disp := PopCtxOff.batchInOff })
    let tPtr ← fbAssign (.addr { base := some .ctx, disp := PopCtxOff.tmpsStartOff })
    fbStoreCtx PopCtxOff.errCode (.imm 0)
    fbStoreCtx PopCtxOff.avx512Calls (.imm 0)
    fbStoreCtx PopCtxOff.batchInvRows (.imm 0)
    fbStoreCtx PopCtxOff.matrixBase (.imm (UInt64.ofNat (proverSharedArenaBase + 0x1000)))
    fbStoreCtx PopCtxOff.zeroTilePtr (.v zPtr)
    fbStoreCtx PopCtxOff.batchPrefPtr (.v pPtr)
    fbStoreCtx PopCtxOff.batchInPtr (.v iPtr)
    fbStoreCtx PopCtxOff.tmpsBase (.v tPtr)
    fbStoreCtx PopCtxOff.glConstsPtr (.v glPtr)
    fbStoreCtx PopCtxOff.b2bIvPtr (.v ivPtr)
    let _ ← fbClose (.ret [.imm 0])

/-- Build `fn_vec_copy(dst, src, count) -> 0`: 64-row AVX-512 loop + scalar tail. -/
private def buildVecCopyFunc : Func :=
  buildFunc "pop_vec_copy" [0, 1, 2] 1 .internal do
    let bS ← fbClose (.jump { target := 0 })
    let vi ← fbFresh
    fbBegin [vi]
    let next64 ← fbAssign (.bin .add .w64 (.v vi) (.imm 64))
    let bH64 ← fbClose (.br .ugt .w64 (.v next64) (.v 2) { target := 0 } { target := 0 })
    fbBegin
    let off ← fbAssign (.bin .shl .w64 (.v vi) (.imm 3))
    let dP ← fbAssign (.bin .add .w64 (.v 0) (.v off))
    let sP ← fbAssign (.bin .add .w64 (.v 1) (.v off))
    let _ ← fbCall1 PopIds.stubCopy64 [.v dP, .v sP]
    let c0 ← fbLoadCtx PopCtxOff.avx512Calls
    let c1 ← fbAssign (.bin .add .w64 (.v c0) (.imm 1))
    fbStoreCtx PopCtxOff.avx512Calls (.v c1)
    let _ ← fbClose (.jump { target := bH64, args := [.v next64] })
    -- Scalar tail [vi2 .. count)
    let vi2 ← fbFresh
    let bTailHead := (← get).blocks.size
    fbBegin [vi2]
    let bTailBr ← fbClose (.br .uge .w64 (.v vi2) (.v 2) { target := 0 } { target := 0 })
    fbBegin
    let w ← fbAssign (.load .w64 .zero { base := some (.v 1), index := some (vi2, .eight), disp := 0 })
    fbEmit (.store .w64 { base := some (.v 0), index := some (vi2, .eight), disp := 0 } (.v w))
    let vi2' ← fbAssign (.bin .add .w64 (.v vi2) (.imm 1))
    let _ ← fbClose (.jump { target := bTailHead, args := [.v vi2'] })
    let bDone := (← get).blocks.size
    fbBegin
    let _ ← fbClose (.ret [.imm 0])
    fbPatchTerm bS (.jump { target := bH64, args := [.imm 0] })
    fbPatchTerm bH64 (.br .ugt .w64 (.v next64) (.v 2) { target := bTailHead, args := [.v vi] } { target := bH64 + 1 })
    fbPatchTerm bTailBr (.br .uge .w64 (.v vi2) (.v 2) { target := bDone } { target := bTailBr + 1 })

/-- Build `fn_vec_bcast(dst, val, count) -> 0`: 64-row AVX-512 loop + scalar tail. -/
private def buildVecBcastFunc : Func :=
  buildFunc "pop_vec_bcast" [0, 1, 2] 1 .internal do
    fbStoreCtx PopCtxOff.bcastVal (.v 1)
    let valPtr ← fbAssign (.addr { base := some .ctx, disp := PopCtxOff.bcastVal })
    let bS ← fbClose (.jump { target := 0 })
    let vi ← fbFresh
    fbBegin [vi]
    let next64 ← fbAssign (.bin .add .w64 (.v vi) (.imm 64))
    let bH64 ← fbClose (.br .ugt .w64 (.v next64) (.v 2) { target := 0 } { target := 0 })
    fbBegin
    let off ← fbAssign (.bin .shl .w64 (.v vi) (.imm 3))
    let dP ← fbAssign (.bin .add .w64 (.v 0) (.v off))
    let _ ← fbCall1 PopIds.stubBcast64 [.v dP, .v valPtr]
    let c0 ← fbLoadCtx PopCtxOff.avx512Calls
    let c1 ← fbAssign (.bin .add .w64 (.v c0) (.imm 1))
    fbStoreCtx PopCtxOff.avx512Calls (.v c1)
    let _ ← fbClose (.jump { target := bH64, args := [.v next64] })
    let vi2 ← fbFresh
    let bTailHead := (← get).blocks.size
    fbBegin [vi2]
    let bTailBr ← fbClose (.br .uge .w64 (.v vi2) (.v 2) { target := 0 } { target := 0 })
    fbBegin
    fbEmit (.store .w64 { base := some (.v 0), index := some (vi2, .eight), disp := 0 } (.v 1))
    let vi2' ← fbAssign (.bin .add .w64 (.v vi2) (.imm 1))
    let _ ← fbClose (.jump { target := bTailHead, args := [.v vi2'] })
    let bDone := (← get).blocks.size
    fbBegin
    let _ ← fbClose (.ret [.imm 0])
    fbPatchTerm bS (.jump { target := bH64, args := [.imm 0] })
    fbPatchTerm bH64 (.br .ugt .w64 (.v next64) (.v 2) { target := bTailHead, args := [.v vi] } { target := bH64 + 1 })
    fbPatchTerm bTailBr (.br .uge .w64 (.v vi2) (.v 2) { target := bDone } { target := bTailBr + 1 })

/-- Build binary Goldilocks column op (`add`/`sub`/`mul`) using AVX-512 `LeafKernel` (`stepRows`
= `64` or `32`) + branchless scalar `Lir` tail. Signature: `(dst, a, b, count) -> 0`. -/
private def buildVecBinOpFunc (name : String) (stubId : FunId) (stepRows : Nat)
    (scalarOp : Lir.Arg → Lir.Arg → LirB VReg) : Func :=
  buildFunc name [0, 1, 2, 3] 1 .internal do
    let consts ← fbLoadCtx PopCtxOff.glConstsPtr
    let bS ← fbClose (.jump { target := 0 })
    let vi ← fbFresh
    fbBegin [vi]
    let nextN ← fbAssign (.bin .add .w64 (.v vi) (.imm (UInt64.ofNat stepRows)))
    let bH ← fbClose (.br .ugt .w64 (.v nextN) (.v 3) { target := 0 } { target := 0 })
    fbBegin
    let off ← fbAssign (.bin .shl .w64 (.v vi) (.imm 3))
    let dP ← fbAssign (.bin .add .w64 (.v 0) (.v off))
    let aP ← fbAssign (.bin .add .w64 (.v 1) (.v off))
    let bP ← fbAssign (.bin .add .w64 (.v 2) (.v off))
    let _ ← fbCall1 stubId [.v dP, .v aP, .v bP, .v consts]
    let c0 ← fbLoadCtx PopCtxOff.avx512Calls
    let c1 ← fbAssign (.bin .add .w64 (.v c0) (.imm 1))
    fbStoreCtx PopCtxOff.avx512Calls (.v c1)
    let _ ← fbClose (.jump { target := bH, args := [.v nextN] })
    let vi2 ← fbFresh
    let bTailHead := (← get).blocks.size
    fbBegin [vi2]
    let bTailBr ← fbClose (.br .uge .w64 (.v vi2) (.v 3) { target := 0 } { target := 0 })
    fbBegin
    let va ← fbAssign (.load .w64 .zero { base := some (.v 1), index := some (vi2, .eight), disp := 0 })
    let vb ← fbAssign (.load .w64 .zero { base := some (.v 2), index := some (vi2, .eight), disp := 0 })
    let vr ← fbLiftLirB (scalarOp (.v va) (.v vb))
    fbEmit (.store .w64 { base := some (.v 0), index := some (vi2, .eight), disp := 0 } (.v vr))
    let vi2' ← fbAssign (.bin .add .w64 (.v vi2) (.imm 1))
    let _ ← fbClose (.jump { target := bTailHead, args := [.v vi2'] })
    let bDone := (← get).blocks.size
    fbBegin
    let _ ← fbClose (.ret [.imm 0])
    fbPatchTerm bS (.jump { target := bH, args := [.imm 0] })
    fbPatchTerm bH (.br .ugt .w64 (.v nextN) (.v 3) { target := bTailHead, args := [.v vi] } { target := bH + 1 })
    fbPatchTerm bTailBr (.br .uge .w64 (.v vi2) (.v 3) { target := bDone } { target := bTailBr + 1 })

/-- Build `fn_vec_select(dst, cond, tPtr, fPtr, count) -> 0`: 64-row AVX-512 loop + scalar tail. -/
private def buildVecSelectFunc : Func :=
  buildFunc "pop_vec_select" [0, 1, 2, 3, 4] 1 .internal do
    let bS ← fbClose (.jump { target := 0 })
    let vi ← fbFresh
    fbBegin [vi]
    let next64 ← fbAssign (.bin .add .w64 (.v vi) (.imm 64))
    let bH64 ← fbClose (.br .ugt .w64 (.v next64) (.v 4) { target := 0 } { target := 0 })
    fbBegin
    let off ← fbAssign (.bin .shl .w64 (.v vi) (.imm 3))
    let dP ← fbAssign (.bin .add .w64 (.v 0) (.v off))
    let cP ← fbAssign (.bin .add .w64 (.v 1) (.v off))
    let tP ← fbAssign (.bin .add .w64 (.v 2) (.v off))
    let fP ← fbAssign (.bin .add .w64 (.v 3) (.v off))
    let _ ← fbCall1 PopIds.stubSelect64 [.v dP, .v cP, .v tP, .v fP]
    let c0 ← fbLoadCtx PopCtxOff.avx512Calls
    let c1 ← fbAssign (.bin .add .w64 (.v c0) (.imm 1))
    fbStoreCtx PopCtxOff.avx512Calls (.v c1)
    let _ ← fbClose (.jump { target := bH64, args := [.v next64] })
    let vi2 ← fbFresh
    let bTailHead := (← get).blocks.size
    fbBegin [vi2]
    let bTailBr ← fbClose (.br .uge .w64 (.v vi2) (.v 4) { target := 0 } { target := 0 })
    fbBegin
    let vc ← fbAssign (.load .w64 .zero { base := some (.v 1), index := some (vi2, .eight), disp := 0 })
    let vt ← fbAssign (.load .w64 .zero { base := some (.v 2), index := some (vi2, .eight), disp := 0 })
    let vf ← fbAssign (.load .w64 .zero { base := some (.v 3), index := some (vi2, .eight), disp := 0 })
    let vr ← fbAssign (.select .ne .w64 (.v vc) (.imm 0) (.v vt) (.v vf))
    fbEmit (.store .w64 { base := some (.v 0), index := some (vi2, .eight), disp := 0 } (.v vr))
    let vi2' ← fbAssign (.bin .add .w64 (.v vi2) (.imm 1))
    let _ ← fbClose (.jump { target := bTailHead, args := [.v vi2'] })
    let bDone := (← get).blocks.size
    fbBegin
    let _ ← fbClose (.ret [.imm 0])
    fbPatchTerm bS (.jump { target := bH64, args := [.imm 0] })
    fbPatchTerm bH64 (.br .ugt .w64 (.v next64) (.v 4) { target := bTailHead, args := [.v vi] } { target := bH64 + 1 })
    fbPatchTerm bTailBr (.br .uge .w64 (.v vi2) (.v 4) { target := bDone } { target := bTailBr + 1 })

/-- Build `fn_vec_eqzero(dst, src, count) -> 0`: 64-row AVX-512 loop + scalar tail. -/
private def buildVecEqZeroFunc : Func :=
  buildFunc "pop_vec_eqzero" [0, 1, 2] 1 .internal do
    let consts ← fbLoadCtx PopCtxOff.glConstsPtr
    let bS ← fbClose (.jump { target := 0 })
    let vi ← fbFresh
    fbBegin [vi]
    let next64 ← fbAssign (.bin .add .w64 (.v vi) (.imm 64))
    let bH64 ← fbClose (.br .ugt .w64 (.v next64) (.v 2) { target := 0 } { target := 0 })
    fbBegin
    let off ← fbAssign (.bin .shl .w64 (.v vi) (.imm 3))
    let dP ← fbAssign (.bin .add .w64 (.v 0) (.v off))
    let sP ← fbAssign (.bin .add .w64 (.v 1) (.v off))
    let _ ← fbCall1 PopIds.stubEqZero64 [.v dP, .v sP, .v consts]
    let c0 ← fbLoadCtx PopCtxOff.avx512Calls
    let c1 ← fbAssign (.bin .add .w64 (.v c0) (.imm 1))
    fbStoreCtx PopCtxOff.avx512Calls (.v c1)
    let _ ← fbClose (.jump { target := bH64, args := [.v next64] })
    let vi2 ← fbFresh
    let bTailHead := (← get).blocks.size
    fbBegin [vi2]
    let bTailBr ← fbClose (.br .uge .w64 (.v vi2) (.v 2) { target := 0 } { target := 0 })
    fbBegin
    let vx ← fbAssign (.load .w64 .zero { base := some (.v 1), index := some (vi2, .eight), disp := 0 })
    let vr ← fbAssign (.test .eq .w64 (.v vx) (.imm 0))
    fbEmit (.store .w64 { base := some (.v 0), index := some (vi2, .eight), disp := 0 } (.v vr))
    let vi2' ← fbAssign (.bin .add .w64 (.v vi2) (.imm 1))
    let _ ← fbClose (.jump { target := bTailHead, args := [.v vi2'] })
    let bDone := (← get).blocks.size
    fbBegin
    let _ ← fbClose (.ret [.imm 0])
    fbPatchTerm bS (.jump { target := bH64, args := [.imm 0] })
    fbPatchTerm bH64 (.br .ugt .w64 (.v next64) (.v 2) { target := bTailHead, args := [.v vi] } { target := bH64 + 1 })
    fbPatchTerm bTailBr (.br .uge .w64 (.v vi2) (.v 2) { target := bDone } { target := bTailBr + 1 })

/-! ## 5. Exact Parallel `B2M16` Matrix Digest in Pure `IxCC.Lir` -/

private def emitPopB2bG (ia ib ic id : Int) (mx my : VReg) : FB Unit := do
  let a0 ← fbLoadCtx (PopCtxOff.b2bScratch + ia * 8)
  let b0 ← fbLoadCtx (PopCtxOff.b2bScratch + ib * 8)
  let c0 ← fbLoadCtx (PopCtxOff.b2bScratch + ic * 8)
  let d0 ← fbLoadCtx (PopCtxOff.b2bScratch + id * 8)
  let a1 ← fbAssign (.bin .add .w64 (.v a0) (.v b0))
  let a2 ← fbAssign (.bin .add .w64 (.v a1) (.v mx))
  let d1 ← fbAssign (.bin .xor .w64 (.v d0) (.v a2))
  let d2 ← fbAssign (.bin .ror .w64 (.v d1) (.imm 32))
  let c1 ← fbAssign (.bin .add .w64 (.v c0) (.v d2))
  let b1 ← fbAssign (.bin .xor .w64 (.v b0) (.v c1))
  let b2 ← fbAssign (.bin .ror .w64 (.v b1) (.imm 24))
  let a3 ← fbAssign (.bin .add .w64 (.v a2) (.v b2))
  let a4 ← fbAssign (.bin .add .w64 (.v a3) (.v my))
  let d3 ← fbAssign (.bin .xor .w64 (.v d2) (.v a4))
  let d4 ← fbAssign (.bin .ror .w64 (.v d3) (.imm 16))
  let c2 ← fbAssign (.bin .add .w64 (.v c1) (.v d4))
  let b3 ← fbAssign (.bin .xor .w64 (.v b2) (.v c2))
  let b4 ← fbAssign (.bin .ror .w64 (.v b3) (.imm 63))
  fbStoreCtx (PopCtxOff.b2bScratch + ia * 8) (.v a4)
  fbStoreCtx (PopCtxOff.b2bScratch + ib * 8) (.v b4)
  fbStoreCtx (PopCtxOff.b2bScratch + ic * 8) (.v c2)
  fbStoreCtx (PopCtxOff.b2bScratch + id * 8) (.v d4)

/-- `FunId 21`: `b2b_compress_raw(hPtr, mPtr, tLo, isLast) -> 0`.
In-place RFC 7693 12-round `BLAKE2b-512` compression on 64-bit little-endian `h[0..7]` and
`m[0..15]`, writing updated `h[0..7]` back to `hPtr`. Matches `IxCC.Crypto.B2M16.compress` bit-for-bit! -/
private def buildPopB2bCompressRawFunc : Func :=
  buildFunc "pop_b2b_compress_raw" [0, 1, 2, 3] 1 .internal do
    let ivBase ← fbLoadCtx PopCtxOff.b2bIvPtr
    let sigmaBase ← fbAssign (.bin .add .w64 (.v ivBase) (.imm 64))
    -- Load h[0..7] into scratch v[0..7]
    for i in [:8] do
      let hw ← fbLoadMem 0 (Int.ofNat (i * 8))
      fbStoreCtx (PopCtxOff.b2bScratch + Int.ofNat (i * 8)) (.v hw)
    -- Init v[8..15] from IV[0..7], XORing tLo into v[12] and f0 into v[14]
    let f0 ← fbAssign (.select .ne .w64 (.v 3) (.imm 0) (.imm 0xFFFFFFFFFFFFFFFF) (.imm 0))
    for i in [:8] do
      let iv ← fbLoadMem ivBase (Int.ofNat (i * 8))
      let vInit ←
        if i == 4 then fbAssign (.bin .xor .w64 (.v iv) (.v 2))
        else if i == 6 then fbAssign (.bin .xor .w64 (.v iv) (.v f0))
        else pure iv
      fbStoreCtx (PopCtxOff.b2bScratch + Int.ofNat ((8 + i) * 8)) (.v vInit)
    let bS ← fbClose (.jump { target := 0 })
    let vR ← fbFresh
    fbBegin [vR]
    let bH ← fbClose (.br .uge .w64 (.v vR) (.imm 12) { target := 0 } { target := 0 })
    fbBegin
    let rOff ← fbAssign (.bin .shl .w64 (.v vR) (.imm 4))
    let rowPtr ← fbAssign (.bin .add .w64 (.v sigmaBase) (.v rOff))
    let loadM (k : Nat) : FB VReg := do
      let byteOff ← fbLoadMem rowPtr (Int.ofNat k) .w8
      fbAssign (.load .w64 .zero { base := some (.v 1), index := some (byteOff, .one), disp := 0 })
    let m0 ← loadM 0; let m1 ← loadM 1; emitPopB2bG 0 4 8 12 m0 m1
    let m2 ← loadM 2; let m3 ← loadM 3; emitPopB2bG 1 5 9 13 m2 m3
    let m4 ← loadM 4; let m5 ← loadM 5; emitPopB2bG 2 6 10 14 m4 m5
    let m6 ← loadM 6; let m7 ← loadM 7; emitPopB2bG 3 7 11 15 m6 m7
    let m8 ← loadM 8; let m9 ← loadM 9; emitPopB2bG 0 5 10 15 m8 m9
    let m10 ← loadM 10; let m11 ← loadM 11; emitPopB2bG 1 6 11 12 m10 m11
    let m12 ← loadM 12; let m13 ← loadM 13; emitPopB2bG 2 7 8 13 m12 m13
    let m14 ← loadM 14; let m15 ← loadM 15; emitPopB2bG 3 4 9 14 m14 m15
    let r' ← fbAssign (.bin .add .w64 (.v vR) (.imm 1))
    let _ ← fbClose (.jump { target := bH, args := [.v r'] })
    -- Finalize h[i] ^= v[i] ^ v[i+8]
    fbBegin
    for i in [:8] do
      let hIn ← fbLoadMem 0 (Int.ofNat (i * 8))
      let vi ← fbLoadCtx (PopCtxOff.b2bScratch + Int.ofNat (i * 8))
      let vi8 ← fbLoadCtx (PopCtxOff.b2bScratch + Int.ofNat ((8 + i) * 8))
      let x1 ← fbAssign (.bin .xor .w64 (.v hIn) (.v vi))
      let hOut ← fbAssign (.bin .xor .w64 (.v x1) (.v vi8))
      fbStoreMem 0 (.v hOut) (Int.ofNat (i * 8))
    let bDone ← fbClose (.ret [.imm 0])
    fbPatchTerm bS (.jump { target := bH, args := [.imm 0] })
    fbPatchTerm bH (.br .uge .w64 (.v vR) (.imm 12) { target := bDone } { target := bH + 1 })

/-- `FunId 22`: `b2m16_hash_leaf(chunkPtr, chunkLen, chunkIdx, isRoot, outDigestPtr) -> 0`.
Exact RFC 7693 / `IxCC.Crypto.B2M16.hashLeaf` for any `chunkLen` multiple of 8 (`0 ≤ chunkLen ≤ 16384`). -/
private def buildB2m16HashLeafFunc : Func :=
  buildFunc "pop_b2m16_hash_leaf" [0, 1, 2, 3, 4] 1 .internal do
    let ivBase ← fbLoadCtx PopCtxOff.b2bIvPtr
    -- Initialize h[0..7] at outDigestPtr (v4) = initState512(leafSalt(idx, len, isRoot), ixB2mLeafPersonal)
    -- p0 = 0x01010040, p4 = chunkIdx, p5 = (len_u32) | (isRoot_u32 << 32), p6/p7 = leafPersonal
    let p5Hi ← fbAssign (.bin .shl .w64 (.v 3) (.imm 32))
    let p5 ← fbAssign (.bin .or .w64 (.v 1) (.v p5Hi))
    let p6 ← fbLoadMem ivBase 256
    let p7 ← fbLoadMem ivBase 264
    for i in [:8] do
      let iv ← fbLoadMem ivBase (Int.ofNat (i * 8))
      let hw ←
        if i == 0 then fbAssign (.bin .xor .w64 (.v iv) (.imm 0x01010040))
        else if i == 4 then fbAssign (.bin .xor .w64 (.v iv) (.v 2))
        else if i == 5 then fbAssign (.bin .xor .w64 (.v iv) (.v p5))
        else if i == 6 then fbAssign (.bin .xor .w64 (.v iv) (.v p6))
        else if i == 7 then fbAssign (.bin .xor .w64 (.v iv) (.v p7))
        else pure iv
      fbStoreMem 4 (.v hw) (Int.ofNat (i * 8))
    let blkTmp ← fbAssign (.addr { base := some .ctx, disp := PopCtxOff.b2bBlockTmp })
    let bEmpty ← fbClose (.br .eq .w64 (.v 1) (.imm 0) { target := 0 } { target := 0 })
    -- Empty chunk (len == 0): zero 128 B blkTmp, compress(h, zero, 0, true)
    let bZeroChunk := (← get).blocks.size
    fbBegin
    for i in [:16] do fbStoreMem blkTmp (.imm 0) (Int.ofNat (i * 8))
    let _ ← fbCall1 PopIds.b2bCompressRaw [.v 4, .v blkTmp, .imm 0, .imm 1]
    let _ ← fbClose (.ret [.imm 0])
    -- Non-empty chunk: `numFull = (len - 1) / 128`
    let bNonEmpty := (← get).blocks.size
    fbBegin
    let lenM1 ← fbAssign (.bin .sub .w64 (.v 1) (.imm 1))
    let numFull ← fbAssign (.bin .shr .w64 (.v lenM1) (.imm 7))
    let bLoopStart ← fbClose (.jump { target := 0 })
    let vBi ← fbFresh
    let vTLo ← fbFresh
    fbBegin [vBi, vTLo]
    let bLoopHead ← fbClose (.br .uge .w64 (.v vBi) (.v numFull) { target := 0 } { target := 0 })
    fbBegin
    let bOff ← fbAssign (.bin .shl .w64 (.v vBi) (.imm 7))
    let mPtr ← fbAssign (.bin .add .w64 (.v 0) (.v bOff))
    let tNext ← fbAssign (.bin .add .w64 (.v vTLo) (.imm 128))
    let _ ← fbCall1 PopIds.b2bCompressRaw [.v 4, .v mPtr, .v tNext, .imm 0]
    let bi' ← fbAssign (.bin .add .w64 (.v vBi) (.imm 1))
    let _ ← fbClose (.jump { target := bLoopHead, args := [.v bi', .v tNext] })
    -- Final block: copy `remBytes = len - numFull * 128` (always multiple of 8!) into zeroed blkTmp
    let vFinT ← fbFresh
    let bFinalBlk := (← get).blocks.size
    fbBegin [vFinT]
    let fullBytes ← fbAssign (.bin .shl .w64 (.v numFull) (.imm 7))
    let remBytes ← fbAssign (.bin .sub .w64 (.v 1) (.v fullBytes))
    let remWords ← fbAssign (.bin .shr .w64 (.v remBytes) (.imm 3))
    let srcFin ← fbAssign (.bin .add .w64 (.v 0) (.v fullBytes))
    for i in [:16] do fbStoreMem blkTmp (.imm 0) (Int.ofNat (i * 8))
    let bCopyStart ← fbClose (.jump { target := 0 })
    let vWi ← fbFresh
    fbBegin [vWi]
    let bCopyHead ← fbClose (.br .uge .w64 (.v vWi) (.v remWords) { target := 0 } { target := 0 })
    fbBegin
    let w ← fbAssign (.load .w64 .zero { base := some (.v srcFin), index := some (vWi, .eight), disp := 0 })
    fbEmit (.store .w64 { base := some (.v blkTmp), index := some (vWi, .eight), disp := 0 } (.v w))
    let wi' ← fbAssign (.bin .add .w64 (.v vWi) (.imm 1))
    let _ ← fbClose (.jump { target := bCopyHead, args := [.v wi'] })
    let bFinCompress := (← get).blocks.size
    fbBegin
    let _ ← fbCall1 PopIds.b2bCompressRaw [.v 4, .v blkTmp, .v 1, .imm 1]
    let _ ← fbClose (.ret [.imm 0])
    fbPatchTerm bEmpty (.br .eq .w64 (.v 1) (.imm 0) { target := bZeroChunk } { target := bNonEmpty })
    fbPatchTerm bLoopStart (.jump { target := bLoopHead, args := [.imm 0, .imm 0] })
    fbPatchTerm bLoopHead (.br .uge .w64 (.v vBi) (.v numFull)
      { target := bFinalBlk, args := [.v vTLo] } { target := bLoopHead + 1 })
    fbPatchTerm bCopyStart (.jump { target := bCopyHead, args := [.imm 0] })
    fbPatchTerm bCopyHead (.br .uge .w64 (.v vWi) (.v remWords) { target := bFinCompress } { target := bCopyHead + 1 })

/-- Helper emitting one `B2M16.hashNode(leftPtr, rightPtr, isRoot, dstPtr)` inline in `FB`. -/
private def emitB2m16HashNode (ivBase leftPtr rightPtr dstPtr : VReg) (isRootArg : Lir.Arg) : FB Unit := do
  let blkTmp ← fbAssign (.addr { base := some .ctx, disp := PopCtxOff.b2bBlockTmp })
  let digTmp ← fbAssign (.addr { base := some .ctx, disp := PopCtxOff.b2bDigestTmp })
  for i in [:8] do
    let lw ← fbLoadMem leftPtr (Int.ofNat (i * 8))
    let rw ← fbLoadMem rightPtr (Int.ofNat (i * 8))
    fbStoreMem blkTmp (.v lw) (Int.ofNat (i * 8))
    fbStoreMem blkTmp (.v rw) (Int.ofNat (64 + i * 8))
  -- nodeSalt: p4 = isRoot_u32, p5 = 0, p6/p7 = ixB2mNodePersonal (+272/+280)
  let p6 ← fbLoadMem ivBase 272
  let p7 ← fbLoadMem ivBase 280
  for i in [:8] do
    let iv ← fbLoadMem ivBase (Int.ofNat (i * 8))
    let hw ←
      if i == 0 then fbAssign (.bin .xor .w64 (.v iv) (.imm 0x01010040))
      else if i == 4 then fbAssign (.bin .xor .w64 (.v iv) isRootArg)
      else if i == 6 then fbAssign (.bin .xor .w64 (.v iv) (.v p6))
      else if i == 7 then fbAssign (.bin .xor .w64 (.v iv) (.v p7))
      else pure iv
    fbStoreMem digTmp (.v hw) (Int.ofNat (i * 8))
  let _ ← fbCall1 PopIds.b2bCompressRaw [.v digTmp, .v blkTmp, .imm 128, .imm 1]
  for i in [:8] do
    let w ← fbLoadMem digTmp (Int.ofNat (i * 8))
    fbStoreMem dstPtr (.v w) (Int.ofNat (i * 8))

/-- `FunId 23`: `b2m16_reduce_root(leafDigestsPtr, numChunks, outRootPtr) -> 0`.
Exact streaming `leftSplit` binary Merkle tree reduction matching `IxCC.Crypto.B2M16.root`
for ANY `numChunks ≥ 1` in `O(log₂ numChunks)` stack space (`[r15 + PopCtxOff.cvStackOff]`)! -/
private def buildB2m16ReduceFunc : Func :=
  buildFunc "pop_b2m16_reduce" [0, 1, 2] 1 .internal do
    let ivBase ← fbLoadCtx PopCtxOff.b2bIvPtr
    let bOne ← fbClose (.br .ule .w64 (.v 1) (.imm 1) { target := 0 } { target := 0 })
    -- Single chunk: copy leaf 0 directly (already hashed with isRoot = 1!)
    let bCopy1 := (← get).blocks.size
    fbBegin
    for i in [:8] do
      let w ← fbLoadMem 0 (Int.ofNat (i * 8))
      fbStoreMem 2 (.v w) (Int.ofNat (i * 8))
    let _ ← fbClose (.ret [.imm 0])
    -- Multi-chunk streaming leftSplit CV stack!
    let bMulti := (← get).blocks.size
    fbBegin
    let cvBase ← fbAssign (.addr { base := some .ctx, disp := PopCtxOff.cvStackOff })
    let szBase ← fbAssign (.addr { base := some .ctx, disp := PopCtxOff.cvSizesOff })
    let bLeafStart ← fbClose (.jump { target := 0 })
    let vCi ← fbFresh
    let vSp ← fbFresh
    fbBegin [vCi, vSp]
    let bLeafHead ← fbClose (.br .uge .w64 (.v vCi) (.v 1) { target := 0 } { target := 0 })
    -- Push leaf vCi onto CV stack at slot vSp with size = 1
    fbBegin
    let srcOff ← fbAssign (.bin .shl .w64 (.v vCi) (.imm 6))
    let srcPtr ← fbAssign (.bin .add .w64 (.v 0) (.v srcOff))
    let dstOff ← fbAssign (.bin .shl .w64 (.v vSp) (.imm 6))
    let dstPtr ← fbAssign (.bin .add .w64 (.v cvBase) (.v dstOff))
    for i in [:8] do
      let w ← fbLoadMem srcPtr (Int.ofNat (i * 8))
      fbStoreMem dstPtr (.v w) (Int.ofNat (i * 8))
    fbEmit (.store .w64 { base := some (.v szBase), index := some (vSp, .eight), disp := 0 } (.imm 1))
    let sp1 ← fbAssign (.bin .add .w64 (.v vSp) (.imm 1))
    let bMergeStart ← fbClose (.jump { target := 0 })
    -- While sp >= 2 && sz[sp-1] == sz[sp-2] && sz[sp-1] + sz[sp-2] < numChunks: merge non-root!
    let vMsp ← fbFresh
    fbBegin [vMsp]
    let bMergeChkSp ← fbClose (.br .ult .w64 (.v vMsp) (.imm 2) { target := 0 } { target := 0 })
    fbBegin
    let idxA ← fbAssign (.bin .sub .w64 (.v vMsp) (.imm 2))
    let idxB ← fbAssign (.bin .sub .w64 (.v vMsp) (.imm 1))
    let szA ← fbAssign (.load .w64 .zero { base := some (.v szBase), index := some (idxA, .eight), disp := 0 })
    let szB ← fbAssign (.load .w64 .zero { base := some (.v szBase), index := some (idxB, .eight), disp := 0 })
    let bMergeEq ← fbClose (.br .ne .w64 (.v szA) (.v szB) { target := 0 } { target := 0 })
    fbBegin
    let combSz ← fbAssign (.bin .add .w64 (.v szA) (.v szB))
    let bMergeLt ← fbClose (.br .uge .w64 (.v combSz) (.v 1) { target := 0 } { target := 0 })
    fbBegin
    let offA ← fbAssign (.bin .shl .w64 (.v idxA) (.imm 6))
    let ptrA ← fbAssign (.bin .add .w64 (.v cvBase) (.v offA))
    let offB ← fbAssign (.bin .shl .w64 (.v idxB) (.imm 6))
    let ptrB ← fbAssign (.bin .add .w64 (.v cvBase) (.v offB))
    emitB2m16HashNode ivBase ptrA ptrB ptrA (.imm 0)
    fbEmit (.store .w64 { base := some (.v szBase), index := some (idxA, .eight), disp := 0 } (.v combSz))
    let _ ← fbClose (.jump { target := bMergeChkSp, args := [.v idxB] })
    -- Next leaf
    let vNextSp ← fbFresh
    let bNextLeaf := (← get).blocks.size
    fbBegin [vNextSp]
    let ci' ← fbAssign (.bin .add .w64 (.v vCi) (.imm 1))
    let _ ← fbClose (.jump { target := bLeafHead, args := [.v ci', .v vNextSp] })
    -- Final right-to-left stack fold: merge top two with isRoot = (sp == 2 ? 1 : 0)
    let vFsp ← fbFresh
    let bFoldHead := (← get).blocks.size
    fbBegin [vFsp]
    let bFoldBr ← fbClose (.br .ule .w64 (.v vFsp) (.imm 1) { target := 0 } { target := 0 })
    fbBegin
    let fA ← fbAssign (.bin .sub .w64 (.v vFsp) (.imm 2))
    let fB ← fbAssign (.bin .sub .w64 (.v vFsp) (.imm 1))
    let fOffA ← fbAssign (.bin .shl .w64 (.v fA) (.imm 6))
    let fPtrA ← fbAssign (.bin .add .w64 (.v cvBase) (.v fOffA))
    let fOffB ← fbAssign (.bin .shl .w64 (.v fB) (.imm 6))
    let fPtrB ← fbAssign (.bin .add .w64 (.v cvBase) (.v fOffB))
    let isR ← fbAssign (.test .eq .w64 (.v vFsp) (.imm 2))
    emitB2m16HashNode ivBase fPtrA fPtrB fPtrA (.v isR)
    let _ ← fbClose (.jump { target := bFoldHead, args := [.v fB] })
    -- Copy final root from cvStack[0] to outRootPtr (v2)
    let bWriteRoot := (← get).blocks.size
    fbBegin
    for i in [:8] do
      let w ← fbLoadMem cvBase (Int.ofNat (i * 8))
      fbStoreMem 2 (.v w) (Int.ofNat (i * 8))
    let _ ← fbClose (.ret [.imm 0])
    fbPatchTerm bOne (.br .ule .w64 (.v 1) (.imm 1) { target := bCopy1 } { target := bMulti })
    fbPatchTerm bLeafStart (.jump { target := bLeafHead, args := [.imm 0, .imm 0] })
    fbPatchTerm bLeafHead (.br .uge .w64 (.v vCi) (.v 1)
      { target := bFoldHead, args := [.v vSp] } { target := bLeafHead + 1 })
    fbPatchTerm bMergeStart (.jump { target := bMergeChkSp, args := [.v sp1] })
    fbPatchTerm bMergeChkSp (.br .ult .w64 (.v vMsp) (.imm 2)
      { target := bNextLeaf, args := [.v vMsp] } { target := bMergeChkSp + 1 })
    fbPatchTerm bMergeEq (.br .ne .w64 (.v szA) (.v szB)
      { target := bNextLeaf, args := [.v vMsp] } { target := bMergeEq + 1 })
    fbPatchTerm bMergeLt (.br .uge .w64 (.v combSz) (.v 1)
      { target := bNextLeaf, args := [.v vMsp] } { target := bMergeLt + 1 })
    fbPatchTerm bFoldBr (.br .ule .w64 (.v vFsp) (.imm 1) { target := bWriteRoot } { target := bFoldBr + 1 })

/-! ## 6. Frozen Pass-1 Read-Only Table / ROM / Hint Lookups in `Lir` -/

/-- `FunId 24`: `pop_query_lookup(calleeId, inWords, outWords) -> status`.
Looks up `[r15 + PopCtxOff.keyBuf]` in frozen Pass-1 `QueryTable` in `.rodata`, writing
`outWords` into `[r15 + PopCtxOff.outBuf]`. -/
private def buildPopQueryLookupFunc : Func :=
  buildFunc "pop_query_lookup" [0, 1, 2] 1 .internal do
    let ro ← fbAssign (.arg (.imm rodataBaseU64))
    let numQ ← fbLoadMem ro 0x18
    let bBounds ← fbClose (.br .uge .w64 (.v 0) (.v numQ) { target := 0 } { target := 0 })
    fbBegin
    let qDirOff ← fbLoadMem ro 0x48
    let qDir ← fbAssign (.bin .add .w64 (.v ro) (.v qDirOff))
    let eOff ← fbAssign (.bin .shl .w64 (.v 0) (.imm 5)) -- calleeId * 32
    let ent ← fbAssign (.bin .add .w64 (.v qDir) (.v eOff))
    let numRows ← fbLoadMem ent 16
    let dataOff ← fbLoadMem ent 24
    let dataBase ← fbAssign (.bin .add .w64 (.v ro) (.v dataOff))
    let totW ← fbAssign (.bin .add .w64 (.v 1) (.v 2))
    let rowStride ← fbAssign (.bin .shl .w64 (.v totW) (.imm 3))
    let keyPtr ← fbAssign (.addr { base := some .ctx, disp := PopCtxOff.keyBuf })
    let outPtr ← fbAssign (.addr { base := some .ctx, disp := PopCtxOff.outBuf })
    let bStart ← fbClose (.jump { target := 0 })
    let vRi ← fbFresh
    fbBegin [vRi]
    let bHead ← fbClose (.br .uge .w64 (.v vRi) (.v numRows) { target := 0 } { target := 0 })
    fbBegin
    let rOff ← fbAssign (.bin .mul .w64 (.v vRi) (.v rowStride))
    let rPtr ← fbAssign (.bin .add .w64 (.v dataBase) (.v rOff))
    -- Compare `inWords`
    let bCmpStart ← fbClose (.jump { target := 0 })
    let vCi ← fbFresh
    fbBegin [vCi]
    let bCmpHead ← fbClose (.br .uge .w64 (.v vCi) (.v 1) { target := 0 } { target := 0 })
    fbBegin
    let w1 ← fbAssign (.load .w64 .zero { base := some (.v keyPtr), index := some (vCi, .eight), disp := 0 })
    let w2 ← fbAssign (.load .w64 .zero { base := some (.v rPtr), index := some (vCi, .eight), disp := 0 })
    let bEq ← fbClose (.br .ne .w64 (.v w1) (.v w2) { target := 0 } { target := 0 })
    fbBegin
    let ci' ← fbAssign (.bin .add .w64 (.v vCi) (.imm 1))
    let _ ← fbClose (.jump { target := bCmpHead, args := [.v ci'] })
    -- Match! Copy `outWords` to outBuf
    let bMatch := (← get).blocks.size
    fbBegin
    let inBytes ← fbAssign (.bin .shl .w64 (.v 1) (.imm 3))
    let srcOut ← fbAssign (.bin .add .w64 (.v rPtr) (.v inBytes))
    let bCpStart ← fbClose (.jump { target := 0 })
    let vOi ← fbFresh
    fbBegin [vOi]
    let bCpHead ← fbClose (.br .uge .w64 (.v vOi) (.v 2) { target := 0 } { target := 0 })
    fbBegin
    let ow ← fbAssign (.load .w64 .zero { base := some (.v srcOut), index := some (vOi, .eight), disp := 0 })
    fbEmit (.store .w64 { base := some (.v outPtr), index := some (vOi, .eight), disp := 0 } (.v ow))
    let oi' ← fbAssign (.bin .add .w64 (.v vOi) (.imm 1))
    let _ ← fbClose (.jump { target := bCpHead, args := [.v oi'] })
    let bOk := (← get).blocks.size
    fbBegin
    let _ ← fbClose (.ret [.imm 0])
    -- Next row
    let bNext := (← get).blocks.size
    fbBegin
    let ri' ← fbAssign (.bin .add .w64 (.v vRi) (.imm 1))
    let _ ← fbClose (.jump { target := bHead, args := [.v ri'] })
    -- Miss (cold)
    let bErr := (← get).blocks.size
    fbBegin [] true
    fbStoreCtx PopCtxOff.errCode (.imm ErrCode.ioOrHint)
    let _ ← fbClose (.ret [.imm 1])
    fbPatchTerm bBounds (.br .uge .w64 (.v 0) (.v numQ) { target := bErr } { target := bBounds + 1 })
    fbPatchTerm bStart (.jump { target := bHead, args := [.imm 0] })
    fbPatchTerm bHead (.br .uge .w64 (.v vRi) (.v numRows) { target := bErr } { target := bHead + 1 })
    fbPatchTerm bCmpStart (.jump { target := bCmpHead, args := [.imm 0] })
    fbPatchTerm bCmpHead (.br .uge .w64 (.v vCi) (.v 1) { target := bMatch } { target := bCmpHead + 1 })
    fbPatchTerm bEq (.br .ne .w64 (.v w1) (.v w2) { target := bNext } { target := bEq + 1 })
    fbPatchTerm bCpStart (.jump { target := bCpHead, args := [.imm 0] })
    fbPatchTerm bCpHead (.br .uge .w64 (.v vOi) (.v 2) { target := bOk } { target := bCpHead + 1 })

/-- `FunId 25`: `pop_rom_store_lookup(bucketIdx, width) -> (status, addr)` (`results = 2`).
Read-only value→address lookup against frozen Pass-1 ROM in `.rodata`. -/
private def buildPopRomStoreLookupFunc : Func :=
  buildFunc "pop_rom_store_lookup" [0, 1] 2 .internal do
    let ro ← fbAssign (.arg (.imm rodataBaseU64))
    let numR ← fbLoadMem ro 0x20
    let bBounds ← fbClose (.br .uge .w64 (.v 0) (.v numR) { target := 0 } { target := 0 })
    fbBegin
    let romDirOff ← fbLoadMem ro 0x50
    let romDir ← fbAssign (.bin .add .w64 (.v ro) (.v romDirOff))
    let eOff ← fbAssign (.bin .shl .w64 (.v 0) (.imm 5))
    let ent ← fbAssign (.bin .add .w64 (.v romDir) (.v eOff))
    let numRows ← fbLoadMem ent 8
    let dataOff ← fbLoadMem ent 16
    let dataBase ← fbAssign (.bin .add .w64 (.v ro) (.v dataOff))
    let rowStride ← fbAssign (.bin .shl .w64 (.v 1) (.imm 3))
    let keyPtr ← fbAssign (.addr { base := some .ctx, disp := PopCtxOff.keyBuf })
    let bStart ← fbClose (.jump { target := 0 })
    let vRi ← fbFresh
    fbBegin [vRi]
    let bHead ← fbClose (.br .uge .w64 (.v vRi) (.v numRows) { target := 0 } { target := 0 })
    fbBegin
    let rOff ← fbAssign (.bin .mul .w64 (.v vRi) (.v rowStride))
    let rPtr ← fbAssign (.bin .add .w64 (.v dataBase) (.v rOff))
    let bCmpStart ← fbClose (.jump { target := 0 })
    let vCi ← fbFresh
    fbBegin [vCi]
    let bCmpHead ← fbClose (.br .uge .w64 (.v vCi) (.v 1) { target := 0 } { target := 0 })
    fbBegin
    let w1 ← fbAssign (.load .w64 .zero { base := some (.v keyPtr), index := some (vCi, .eight), disp := 0 })
    let w2 ← fbAssign (.load .w64 .zero { base := some (.v rPtr), index := some (vCi, .eight), disp := 0 })
    let bEq ← fbClose (.br .ne .w64 (.v w1) (.v w2) { target := 0 } { target := 0 })
    fbBegin
    let ci' ← fbAssign (.bin .add .w64 (.v vCi) (.imm 1))
    let _ ← fbClose (.jump { target := bCmpHead, args := [.v ci'] })
    let bMatch := (← get).blocks.size
    fbBegin
    let _ ← fbClose (.ret [.imm 0, .v vRi])
    let bNext := (← get).blocks.size
    fbBegin
    let ri' ← fbAssign (.bin .add .w64 (.v vRi) (.imm 1))
    let _ ← fbClose (.jump { target := bHead, args := [.v ri'] })
    let bErr := (← get).blocks.size
    fbBegin [] true
    fbStoreCtx PopCtxOff.errCode (.imm ErrCode.romOob)
    let _ ← fbClose (.ret [.imm 1, .imm 0])
    fbPatchTerm bBounds (.br .uge .w64 (.v 0) (.v numR) { target := bErr } { target := bBounds + 1 })
    fbPatchTerm bStart (.jump { target := bHead, args := [.imm 0] })
    fbPatchTerm bHead (.br .uge .w64 (.v vRi) (.v numRows) { target := bErr } { target := bHead + 1 })
    fbPatchTerm bCmpStart (.jump { target := bCmpHead, args := [.imm 0] })
    fbPatchTerm bCmpHead (.br .uge .w64 (.v vCi) (.v 1) { target := bMatch } { target := bCmpHead + 1 })
    fbPatchTerm bEq (.br .ne .w64 (.v w1) (.v w2) { target := bNext } { target := bEq + 1 })

/-- `FunId 26`: `pop_rom_load_lookup(bucketIdx, addr, width) -> status`.
Read-only address→words lookup against frozen Pass-1 ROM in `.rodata` into `outBuf`. -/
private def buildPopRomLoadLookupFunc : Func :=
  buildFunc "pop_rom_load_lookup" [0, 1, 2] 1 .internal do
    let ro ← fbAssign (.arg (.imm rodataBaseU64))
    let numR ← fbLoadMem ro 0x20
    let bBounds ← fbClose (.br .uge .w64 (.v 0) (.v numR) { target := 0 } { target := 0 })
    fbBegin
    let romDirOff ← fbLoadMem ro 0x50
    let romDir ← fbAssign (.bin .add .w64 (.v ro) (.v romDirOff))
    let eOff ← fbAssign (.bin .shl .w64 (.v 0) (.imm 5))
    let ent ← fbAssign (.bin .add .w64 (.v romDir) (.v eOff))
    let numRows ← fbLoadMem ent 8
    let bAddr ← fbClose (.br .uge .w64 (.v 1) (.v numRows) { target := 0 } { target := 0 })
    fbBegin
    let dataOff ← fbLoadMem ent 16
    let dataBase ← fbAssign (.bin .add .w64 (.v ro) (.v dataOff))
    let stride ← fbAssign (.bin .shl .w64 (.v 2) (.imm 3))
    let rOff ← fbAssign (.bin .mul .w64 (.v 1) (.v stride))
    let srcPtr ← fbAssign (.bin .add .w64 (.v dataBase) (.v rOff))
    let outPtr ← fbAssign (.addr { base := some .ctx, disp := PopCtxOff.outBuf })
    let bCpStart ← fbClose (.jump { target := 0 })
    let vCi ← fbFresh
    fbBegin [vCi]
    let bCpHead ← fbClose (.br .uge .w64 (.v vCi) (.v 2) { target := 0 } { target := 0 })
    fbBegin
    let w ← fbAssign (.load .w64 .zero { base := some (.v srcPtr), index := some (vCi, .eight), disp := 0 })
    fbEmit (.store .w64 { base := some (.v outPtr), index := some (vCi, .eight), disp := 0 } (.v w))
    let ci' ← fbAssign (.bin .add .w64 (.v vCi) (.imm 1))
    let _ ← fbClose (.jump { target := bCpHead, args := [.v ci'] })
    let bOk := (← get).blocks.size
    fbBegin
    let _ ← fbClose (.ret [.imm 0])
    let bErr := (← get).blocks.size
    fbBegin [] true
    fbStoreCtx PopCtxOff.errCode (.imm ErrCode.romOob)
    let _ ← fbClose (.ret [.imm 1])
    fbPatchTerm bBounds (.br .uge .w64 (.v 0) (.v numR) { target := bErr } { target := bBounds + 1 })
    fbPatchTerm bAddr (.br .uge .w64 (.v 1) (.v numRows) { target := bErr } { target := bAddr + 1 })
    fbPatchTerm bCpStart (.jump { target := bCpHead, args := [.imm 0] })
    fbPatchTerm bCpHead (.br .uge .w64 (.v vCi) (.v 2) { target := bOk } { target := bCpHead + 1 })

/-- `FunId 27`: `pop_hint_lookup(chHash, isIoRead, keyLen, outLen) -> status`.
Read-only lookup of frozen `IOBuffer` reads (`isIoRead = 1`: `keyBuf[0] = channelId, keyBuf[1] = offset`)
OR static hint table entries (`isIoRead = 0`) in `.rodata` into `outBuf`. -/
private def buildPopHintLookupFunc : Func :=
  buildFunc "pop_hint_lookup" [0, 1, 2, 3] 1 .internal do
    let ro ← fbAssign (.arg (.imm rodataBaseU64))
    let keyPtr ← fbAssign (.addr { base := some .ctx, disp := PopCtxOff.keyBuf })
    let outPtr ← fbAssign (.addr { base := some .ctx, disp := PopCtxOff.outBuf })
    let bMode ← fbClose (.br .ne .w64 (.v 1) (.imm 0) { target := 0 } { target := 0 })
    -- Path A: `IOBuffer` indexed slice read `(chanId = keyBuf[0], offset = keyBuf[1], len = outLen)`
    let bIo := (← get).blocks.size
    fbBegin
    let wantCh ← fbLoadMem keyPtr 0
    let wantOff ← fbLoadMem keyPtr 8
    let numIo ← fbLoadMem ro 0x28
    let ioDirOff ← fbLoadMem ro 0x58
    let ioDir ← fbAssign (.bin .add .w64 (.v ro) (.v ioDirOff))
    let bIoStart ← fbClose (.jump { target := 0 })
    let vIi ← fbFresh
    fbBegin [vIi]
    let bIoHead ← fbClose (.br .uge .w64 (.v vIi) (.v numIo) { target := 0 } { target := 0 })
    fbBegin
    let eOff ← fbAssign (.bin .shl .w64 (.v vIi) (.imm 5))
    let ent ← fbAssign (.bin .add .w64 (.v ioDir) (.v eOff))
    let cid ← fbLoadMem ent 0
    let bCidEq ← fbClose (.br .eq .w64 (.v cid) (.v wantCh) { target := 0 } { target := 0 })
    fbBegin
    let ii' ← fbAssign (.bin .add .w64 (.v vIi) (.imm 1))
    let bIoNext ← fbClose (.jump { target := bIoHead, args := [.v ii'] })
    -- Channel matched! check offset + outLen <= wordLen
    let bIoHit := (← get).blocks.size
    fbBegin
    let wLen ← fbLoadMem ent 8
    let dOff ← fbLoadMem ent 16
    let endPos ← fbAssign (.bin .add .w64 (.v wantOff) (.v 3))
    let bIoBounds ← fbClose (.br .ugt .w64 (.v endPos) (.v wLen) { target := 0 } { target := 0 })
    fbBegin
    let dBase ← fbAssign (.bin .add .w64 (.v ro) (.v dOff))
    let offB ← fbAssign (.bin .shl .w64 (.v wantOff) (.imm 3))
    let srcPtr ← fbAssign (.bin .add .w64 (.v dBase) (.v offB))
    let bIoCpS ← fbClose (.jump { target := 0 })
    let vCi ← fbFresh
    fbBegin [vCi]
    let bIoCpH ← fbClose (.br .uge .w64 (.v vCi) (.v 3) { target := 0 } { target := 0 })
    fbBegin
    let w ← fbAssign (.load .w64 .zero { base := some (.v srcPtr), index := some (vCi, .eight), disp := 0 })
    fbEmit (.store .w64 { base := some (.v outPtr), index := some (vCi, .eight), disp := 0 } (.v w))
    let ci' ← fbAssign (.bin .add .w64 (.v vCi) (.imm 1))
    let _ ← fbClose (.jump { target := bIoCpH, args := [.v ci'] })
    let bIoOk := (← get).blocks.size
    fbBegin
    let _ ← fbClose (.ret [.imm 0])
    -- Path B: frozen static hints scan
    let bStatic := (← get).blocks.size
    fbBegin
    let hintsOff ← fbLoadMem ro 0x60
    let hBase ← fbAssign (.bin .add .w64 (.v ro) (.v hintsOff))
    let hCount ← fbLoadMem hBase 0
    let firstRec ← fbAssign (.bin .add .w64 (.v hBase) (.imm 8))
    let bStS ← fbClose (.jump { target := 0 })
    let vHi ← fbFresh
    let vCur ← fbFresh
    fbBegin [vHi, vCur]
    let bStH ← fbClose (.br .uge .w64 (.v vHi) (.v hCount) { target := 0 } { target := 0 })
    fbBegin
    let rHash ← fbLoadMem vCur 0
    let rKLen ← fbLoadMem vCur 8
    let rOLen ← fbLoadMem vCur 16
    let kw ← fbAssign (.bin .add .w64 (.v rKLen) (.v rOLen))
    let rw ← fbAssign (.bin .add .w64 (.v kw) (.imm 3))
    let rBytes ← fbAssign (.bin .shl .w64 (.v rw) (.imm 3))
    let nextRec ← fbAssign (.bin .add .w64 (.v vCur) (.v rBytes))
    let bHChk ← fbClose (.br .ne .w64 (.v rHash) (.v 0) { target := 0 } { target := 0 })
    fbBegin
    let bKChk ← fbClose (.br .ne .w64 (.v rKLen) (.v 2) { target := 0 } { target := 0 })
    fbBegin
    let bOChk ← fbClose (.br .ne .w64 (.v rOLen) (.v 3) { target := 0 } { target := 0 })
    fbBegin
    let recKPtr ← fbAssign (.bin .add .w64 (.v vCur) (.imm 24))
    let bKCmpS ← fbClose (.jump { target := 0 })
    let vKi ← fbFresh
    fbBegin [vKi]
    let bKCmpH ← fbClose (.br .uge .w64 (.v vKi) (.v 2) { target := 0 } { target := 0 })
    fbBegin
    let a1 ← fbAssign (.load .w64 .zero { base := some (.v keyPtr), index := some (vKi, .eight), disp := 0 })
    let a2 ← fbAssign (.load .w64 .zero { base := some (.v recKPtr), index := some (vKi, .eight), disp := 0 })
    let bKEq ← fbClose (.br .ne .w64 (.v a1) (.v a2) { target := 0 } { target := 0 })
    fbBegin
    let ki' ← fbAssign (.bin .add .w64 (.v vKi) (.imm 1))
    let _ ← fbClose (.jump { target := bKCmpH, args := [.v ki'] })
    -- Static hint matched! Copy outLen words
    let bStHit := (← get).blocks.size
    fbBegin
    let kBytes ← fbAssign (.bin .shl .w64 (.v 2) (.imm 3))
    let recOPtr ← fbAssign (.bin .add .w64 (.v recKPtr) (.v kBytes))
    let bStCpS ← fbClose (.jump { target := 0 })
    let vOi ← fbFresh
    fbBegin [vOi]
    let bStCpH ← fbClose (.br .uge .w64 (.v vOi) (.v 3) { target := 0 } { target := 0 })
    fbBegin
    let ow ← fbAssign (.load .w64 .zero { base := some (.v recOPtr), index := some (vOi, .eight), disp := 0 })
    fbEmit (.store .w64 { base := some (.v outPtr), index := some (vOi, .eight), disp := 0 } (.v ow))
    let oi' ← fbAssign (.bin .add .w64 (.v vOi) (.imm 1))
    let _ ← fbClose (.jump { target := bStCpH, args := [.v oi'] })
    let bStOk := (← get).blocks.size
    fbBegin
    let _ ← fbClose (.ret [.imm 0])
    -- Next static hint
    let bStNext := (← get).blocks.size
    fbBegin
    let hi' ← fbAssign (.bin .add .w64 (.v vHi) (.imm 1))
    let _ ← fbClose (.jump { target := bStH, args := [.v hi', .v nextRec] })
    -- Not found
    let bErr := (← get).blocks.size
    fbBegin [] true
    fbStoreCtx PopCtxOff.errCode (.imm ErrCode.ioOrHint)
    let _ ← fbClose (.ret [.imm 1])
    fbPatchTerm bMode (.br .ne .w64 (.v 1) (.imm 0) { target := bIo } { target := bStatic })
    fbPatchTerm bIoStart (.jump { target := bIoHead, args := [.imm 0] })
    fbPatchTerm bIoHead (.br .uge .w64 (.v vIi) (.v numIo) { target := bErr } { target := bIoHead + 1 })
    fbPatchTerm bCidEq (.br .eq .w64 (.v cid) (.v wantCh) { target := bIoHit } { target := bIoNext })
    fbPatchTerm bIoBounds (.br .ugt .w64 (.v endPos) (.v wLen) { target := bErr } { target := bIoBounds + 1 })
    fbPatchTerm bIoCpS (.jump { target := bIoCpH, args := [.imm 0] })
    fbPatchTerm bIoCpH (.br .uge .w64 (.v vCi) (.v 3) { target := bIoOk } { target := bIoCpH + 1 })
    fbPatchTerm bStS (.jump { target := bStH, args := [.imm 0, .v firstRec] })
    fbPatchTerm bStH (.br .uge .w64 (.v vHi) (.v hCount) { target := bErr } { target := bStH + 1 })
    fbPatchTerm bHChk (.br .ne .w64 (.v rHash) (.v 0) { target := bStNext } { target := bHChk + 1 })
    fbPatchTerm bKChk (.br .ne .w64 (.v rKLen) (.v 2) { target := bStNext } { target := bKChk + 1 })
    fbPatchTerm bOChk (.br .ne .w64 (.v rOLen) (.v 3) { target := bStNext } { target := bOChk + 1 })
    fbPatchTerm bKCmpS (.jump { target := bKCmpH, args := [.imm 0] })
    fbPatchTerm bKCmpH (.br .uge .w64 (.v vKi) (.v 2) { target := bStHit } { target := bKCmpH + 1 })
    fbPatchTerm bKEq (.br .ne .w64 (.v a1) (.v a2) { target := bStNext } { target := bKEq + 1 })
    fbPatchTerm bStCpS (.jump { target := bStCpH, args := [.imm 0] })
    fbPatchTerm bStCpH (.br .uge .w64 (.v vOi) (.v 3) { target := bStOk } { target := bStCpH + 1 })

/-! ## 7. Lowering `PopulatePlan` (`AiurPopulateMir`) to `pop_run_tile` (`FunId 28`) -/

/-- Emit a pointer to `TileBuf` for the current tile `[rowBase, rowBase + count)`:
- `.col c` → `matrixBase + c * colStride + rowBase * 8`
- `.tmp t` → `tmpsBase + t * 2048` (`256 × 8 B` L1D-hot temp buffer). -/
private def emitTileBufPtr (matrixBase colStride rowBaseBytes tmpsBase : VReg) : TileBuf → FB VReg
  | .col c => do
      let cOff ← fbAssign (.bin .mul .w64 (.v colStride) (.imm (UInt64.ofNat c)))
      let colBase ← fbAssign (.bin .add .w64 (.v matrixBase) (.v cOff))
      fbAssign (.bin .add .w64 (.v colBase) (.v rowBaseBytes))
  | .tmp t =>
      fbAssign (.bin .add .w64 (.v tmpsBase) (.imm (UInt64.ofNat (t * 2048))))

/-- Emit scalar `PopExpr` evaluation for row `vRowIdx` reading directly from SoA columns! -/
private def emitScalarPopExpr (matrixBase colStride vRowBytes : VReg) : PopExpr → FB VReg
  | .const v => fbAssign (.arg (.imm v))
  | .col c => do
      let cOff ← fbAssign (.bin .mul .w64 (.v colStride) (.imm (UInt64.ofNat c)))
      let colBase ← fbAssign (.bin .add .w64 (.v matrixBase) (.v cOff))
      let cellPtr ← fbAssign (.bin .add .w64 (.v colBase) (.v vRowBytes))
      fbLoadMem cellPtr 0
  | .neg a => do
      let va ← emitScalarPopExpr matrixBase colStride vRowBytes a
      fbLiftLirB (emitGlNeg (.v va))
  | .eqZero a => do
      let va ← emitScalarPopExpr matrixBase colStride vRowBytes a
      fbAssign (.test .eq .w64 (.v va) (.imm 0))
  | .add a b => do
      let va ← emitScalarPopExpr matrixBase colStride vRowBytes a
      let vb ← emitScalarPopExpr matrixBase colStride vRowBytes b
      fbLiftLirB (emitGlAdd (.v va) (.v vb))
  | .sub a b => do
      let va ← emitScalarPopExpr matrixBase colStride vRowBytes a
      let vb ← emitScalarPopExpr matrixBase colStride vRowBytes b
      fbLiftLirB (emitGlSub (.v va) (.v vb))
  | .mul a b => do
      let va ← emitScalarPopExpr matrixBase colStride vRowBytes a
      let vb ← emitScalarPopExpr matrixBase colStride vRowBytes b
      fbLiftLirB (emitGlMul (.v va) (.v vb))
  | .select c t f => do
      let vc ← emitScalarPopExpr matrixBase colStride vRowBytes c
      let vt ← emitScalarPopExpr matrixBase colStride vRowBytes t
      let vf ← emitScalarPopExpr matrixBase colStride vRowBytes f
      fbAssign (.select .ne .w64 (.v vc) (.imm 0) (.v vt) (.v vf))

/-- Store scalar value `val` to SoA column `c` at row byte offset `vRowBytes`. -/
private def emitScalarColStore (matrixBase colStride vRowBytes : VReg) (c : ColId) (val : Lir.Arg) : FB Unit := do
  let cOff ← fbAssign (.bin .mul .w64 (.v colStride) (.imm (UInt64.ofNat c)))
  let colBase ← fbAssign (.bin .add .w64 (.v matrixBase) (.v cOff))
  let cellPtr ← fbAssign (.bin .add .w64 (.v colBase) (.v vRowBytes))
  fbStoreMem cellPtr val 0

/-- Emit inline builtin word hint matching `CleanRoomInterp.evalBuiltinHint` bit-for-bit!
Returns `some outVRegs` for builtin hints handled inline, or `none` for runtime lookup. -/
private def emitPopInlineHint (channel : String) (keyVs : List VReg) (outW : Nat) :
    FB (Option (List VReg)) := do
  let packBytes (bs : List VReg) : FB VReg := do
    let mut acc ← fbAssign (.arg (.imm 0))
    let mut shift : Nat := 0
    for b in bs do
      let m ← fbAssign (.bin .and .w64 (.v b) (.imm 255))
      let sh ← fbAssign (.bin .shl .w64 (.v m) (.imm (UInt64.ofNat shift)))
      acc ← fbAssign (.bin .or .w64 (.v acc) (.v sh))
      shift := shift + 8
    pure acc
  let unpackBytes (w : VReg) (n : Nat) : FB (List VReg) := do
    let mut out : List VReg := []
    for i in [:n] do
      let sh ← fbAssign (.bin .shr .w64 (.v w) (.imm (UInt64.ofNat (8 * i))))
      let b ← fbAssign (.bin .and .w64 (.v sh) (.imm 255))
      out := out ++ [b]
    pure out
  match channel with
  | "u32.bytes" =>
      if keyVs.length == 1 && outW == 4 then
        pure (some (← unpackBytes keyVs[0]! 4))
      else pure none
  | "u32.sub" =>
      if keyVs.length == 2 && outW == 4 then
        let d ← fbAssign (.bin .sub .w64 (.v keyVs[0]!) (.v keyVs[1]!))
        pure (some (← unpackBytes d 4))
      else pure none
  | "u32.add" =>
      if keyVs.length == 8 && outW == 4 then
        let w0 ← packBytes (keyVs.take 4)
        let w1 ← packBytes (keyVs.drop 4)
        let s ← fbAssign (.bin .add .w64 (.v w0) (.v w1))
        pure (some (← unpackBytes s 4))
      else pure none
  | "u32.add3" =>
      if keyVs.length == 12 && outW == 4 then
        let w0 ← packBytes (keyVs.take 4)
        let w1 ← packBytes ((keyVs.drop 4).take 4)
        let w2 ← packBytes ((keyVs.drop 8).take 4)
        let s1 ← fbAssign (.bin .add .w64 (.v w0) (.v w1))
        let s2 ← fbAssign (.bin .add .w64 (.v s1) (.v w2))
        pure (some (← unpackBytes s2 4))
      else pure none
  | "u32.lt" =>
      if keyVs.length == 2 && outW == 12 then
        let a := keyVs[0]!; let b := keyVs[1]!
        let d ← fbAssign (.bin .sub .w64 (.v a) (.v b))
        let aB ← unpackBytes a 4
        let dB ← unpackBytes d 4
        let bB ← unpackBytes b 4
        pure (some (aB ++ dB ++ bB))
      else pure none
  | "bytes_le" =>
      if keyVs.length == 1 && outW == 8 then
        pure (some (← unpackBytes keyVs[0]! 8))
      else pure none
  | "u64.add2" =>
      if keyVs.length == 16 && outW == 8 then
        let a ← packBytes (keyVs.take 8)
        let b ← packBytes (keyVs.drop 8)
        let s ← fbAssign (.bin .add .w64 (.v a) (.v b))
        pure (some (← unpackBytes s 8))
      else pure none
  | "u64.add3" =>
      if keyVs.length == 24 && outW == 8 then
        let a ← packBytes (keyVs.take 8)
        let b ← packBytes ((keyVs.drop 8).take 8)
        let c ← packBytes ((keyVs.drop 16).take 8)
        let s1 ← fbAssign (.bin .add .w64 (.v a) (.v b))
        let s2 ← fbAssign (.bin .add .w64 (.v s1) (.v c))
        pure (some (← unpackBytes s2 8))
      else pure none
  | "ixcc.divmod" =>
      if keyVs.length == 2 && outW == 2 then
        let x := keyVs[0]!; let y := keyVs[1]!
        let safeY ← fbAssign (.select .eq .w64 (.v y) (.imm 0) (.imm 1) (.v y))
        let qRaw ← fbAssign (.bin .udiv .w64 (.v x) (.v safeY))
        let rRaw ← fbAssign (.bin .urem .w64 (.v x) (.v safeY))
        let q ← fbAssign (.select .eq .w64 (.v y) (.imm 0) (.imm 0) (.v qRaw))
        let r ← fbAssign (.select .eq .w64 (.v y) (.imm 0) (.v x) (.v rRaw))
        pure (some [q, r])
      else pure none
  | _ => pure none

/-- `FunId 28`: `pop_run_tile(rowBase, count) -> status` (`params = [0, 1]`, `results = 1`).
Populates one tile `[rowBase .. rowBase + count)` (`count ≤ 256`) of ALL columns of `plan`:
1. Copies input columns `plan.inputCols` from `PF_R` `.rodata` SoA buffers via 8-lane AVX-512
   `vecCopy` (handling cycling when `numRows > roNumRows` + optional deterministic row-salt!);
2. Executes every `PopStage.vecTile` via 8-lane AVX-512 column writers + Montgomery `B = 256`
   batch `inv` (`batchInvPred`);
3. Executes every `PopStage.scalarOp` (`callLookup`, `romStoreLookup`, `romLoadLookup`, `hintEval`)
   across `[rowBase .. rowBase + count)` against frozen Pass-1 `.rodata` tables! -/
def buildPopRunTileFunc (plan : PopulatePlan) : Func :=
  let raw := buildFunc "pop_run_tile" [0, 1] 1 .internal do
    let matrixBase ← fbLoadCtx PopCtxOff.matrixBase
    let colStride ← fbLoadCtx PopCtxOff.colStride
    let zeroTile ← fbLoadCtx PopCtxOff.zeroTilePtr
    let batchPref ← fbLoadCtx PopCtxOff.batchPrefPtr
    let batchIn ← fbLoadCtx PopCtxOff.batchInPtr
    let tmpsBase ← fbLoadCtx PopCtxOff.tmpsBase
    let ro ← fbAssign (.arg (.imm rodataBaseU64))
    let roNumRows ← fbLoadCtx PopCtxOff.roNumRows
    let modeFlags ← fbLoadCtx PopCtxOff.modeFlags
    let roInStride ← fbLoadMem ro 0x78
    let rowInOff ← fbLoadMem ro 0x38
    let rowInBase ← fbAssign (.bin .add .w64 (.v ro) (.v rowInOff))
    let rowMultOff ← fbLoadMem ro 0x40
    let rowMultBase ← fbAssign (.bin .add .w64 (.v ro) (.v rowMultOff))
    let rowBaseBytes ← fbAssign (.bin .shl .w64 (.v 0) (.imm 3))
    -- Compute source tile offset inside `.rodata`: `srcRowBase = rowBase % roNumRows`
    -- P0-3 defense-in-depth: clamp `.rodata` copy length to `min tileCnt (roNumRows - srcRowBase)`
    -- so zero OOB `.rodata` reads can ever occur even on partial/unaligned inputs!
    let safeRoRows ← fbAssign (.select .eq .w64 (.v roNumRows) (.imm 0) (.imm 1) (.v roNumRows))
    let srcRowBase ← fbAssign (.bin .urem .w64 (.v 0) (.v safeRoRows))
    let srcRowBytes ← fbAssign (.bin .shl .w64 (.v srcRowBase) (.imm 3))
    let roRem ← fbAssign (.bin .sub .w64 (.v roNumRows) (.v srcRowBase))
    let roCopyRaw ← fbAssign (.select .ugt .w64 (.v 1) (.v roRem) (.v roRem) (.v 1))
    let roCopyCnt ← fbAssign (.select .eq .w64 (.v roNumRows) (.imm 0) (.imm 0) (.v roCopyRaw))
    -- 1. Initialize input columns `plan.inputCols` from `.rodata` SoA buffers via AVX-512 `vecCopy`!
    let mut errJumpLabels : Array Label := #[]
    for k in [:plan.inputCols.size] do
      let c := plan.inputCols[k]!
      let dstP ← emitTileBufPtr matrixBase colStride rowBaseBytes tmpsBase (.col c)
      let kOff ← fbAssign (.bin .mul .w64 (.v roInStride) (.imm (UInt64.ofNat k)))
      let srcColBase ← fbAssign (.bin .add .w64 (.v rowInBase) (.v kOff))
      let srcP ← fbAssign (.bin .add .w64 (.v srcColBase) (.v srcRowBytes))
      let _ ← fbCall1 PopIds.vecCopy [.v dstP, .v srcP, .v roCopyCnt]
      -- If k == 0 and (modeFlags & 8) != 0 and rowBase > 0: add deterministic tile salt via AVX-512!
      if k == 0 then
        let saltBit ← fbAssign (.bin .and .w64 (.v modeFlags) (.imm (UInt64.ofNat PopMode.saltRows)))
        let bSalt ← fbClose (.br .eq .w64 (.v saltBit) (.imm 0) { target := 0 } { target := 0 })
        fbBegin
        let _ ← fbCall1 PopIds.vecBcast [.v batchIn, .v 0, .v 1]
        let _ ← fbCall1 PopIds.vecAdd [.v dstP, .v dstP, .v batchIn, .v 1]
        let bSaltDone ← fbClose (.jump { target := 0 })
        let bAfterSalt := (← get).blocks.size
        fbBegin
        fbPatchTerm bSalt (.br .eq .w64 (.v saltBit) (.imm 0) { target := bAfterSalt } { target := bSalt + 1 })
        fbPatchTerm bSaltDone (.jump { target := bAfterSalt })
    -- 2. Execute every `PopStage` in topological order!
    for stage in plan.stages do
      match stage with
      | .vecTile ops _ =>
          for vop in ops do
            match vop with
            | .bcast dst val =>
                let dP ← emitTileBufPtr matrixBase colStride rowBaseBytes tmpsBase dst
                let _ ← fbCall1 PopIds.vecBcast [.v dP, .imm val, .v 1]
            | .copy dst src =>
                let dP ← emitTileBufPtr matrixBase colStride rowBaseBytes tmpsBase dst
                let sP ← emitTileBufPtr matrixBase colStride rowBaseBytes tmpsBase src
                let _ ← fbCall1 PopIds.vecCopy [.v dP, .v sP, .v 1]
            | .add dst a b =>
                let dP ← emitTileBufPtr matrixBase colStride rowBaseBytes tmpsBase dst
                let aP ← emitTileBufPtr matrixBase colStride rowBaseBytes tmpsBase a
                let bP ← emitTileBufPtr matrixBase colStride rowBaseBytes tmpsBase b
                let _ ← fbCall1 PopIds.vecAdd [.v dP, .v aP, .v bP, .v 1]
            | .sub dst a b =>
                let dP ← emitTileBufPtr matrixBase colStride rowBaseBytes tmpsBase dst
                let aP ← emitTileBufPtr matrixBase colStride rowBaseBytes tmpsBase a
                let bP ← emitTileBufPtr matrixBase colStride rowBaseBytes tmpsBase b
                let _ ← fbCall1 PopIds.vecSub [.v dP, .v aP, .v bP, .v 1]
            | .mul dst a b =>
                let dP ← emitTileBufPtr matrixBase colStride rowBaseBytes tmpsBase dst
                let aP ← emitTileBufPtr matrixBase colStride rowBaseBytes tmpsBase a
                let bP ← emitTileBufPtr matrixBase colStride rowBaseBytes tmpsBase b
                let _ ← fbCall1 PopIds.vecMul [.v dP, .v aP, .v bP, .v 1]
            | .neg dst a =>
                let dP ← emitTileBufPtr matrixBase colStride rowBaseBytes tmpsBase dst
                let aP ← emitTileBufPtr matrixBase colStride rowBaseBytes tmpsBase a
                let _ ← fbCall1 PopIds.vecSub [.v dP, .v zeroTile, .v aP, .v 1]
            | .eqZero dst a =>
                let dP ← emitTileBufPtr matrixBase colStride rowBaseBytes tmpsBase dst
                let aP ← emitTileBufPtr matrixBase colStride rowBaseBytes tmpsBase a
                let _ ← fbCall1 PopIds.vecEqZero [.v dP, .v aP, .v 1]
            | .select dst cond t f =>
                let dP ← emitTileBufPtr matrixBase colStride rowBaseBytes tmpsBase dst
                let cP ← emitTileBufPtr matrixBase colStride rowBaseBytes tmpsBase cond
                let tP ← emitTileBufPtr matrixBase colStride rowBaseBytes tmpsBase t
                let fP ← emitTileBufPtr matrixBase colStride rowBaseBytes tmpsBase f
                let _ ← fbCall1 PopIds.vecSelect [.v dP, .v cP, .v tP, .v fP, .v 1]
            | .batchInv dst src pred? allowZero =>
                let dP ← emitTileBufPtr matrixBase colStride rowBaseBytes tmpsBase dst
                let sP ← emitTileBufPtr matrixBase colStride rowBaseBytes tmpsBase src
                let pArg : Lir.Arg ← match pred? with
                  | none => pure (.imm 0)
                  | some pb => pure (.v (← emitTileBufPtr matrixBase colStride rowBaseBytes tmpsBase pb))
                let azImm : UInt64 := if allowZero then 1 else 0
                let st ← fbCall1 PopIds.batchInvPred
                  [.v dP, .v sP, pArg, .v 1, .imm azImm, .v batchIn, .v batchPref]
                let bi0 ← fbLoadCtx PopCtxOff.batchInvRows
                let bi1 ← fbAssign (.bin .add .w64 (.v bi0) (.v 1))
                fbStoreCtx PopCtxOff.batchInvRows (.v bi1)
                let bChk ← fbClose (.br .ne .w64 (.v st) (.imm 0) { target := 0 } { target := 0 })
                errJumpLabels := errJumpLabels.push bChk
                fbBegin
            | .writeMult dstCol =>
                let dP ← emitTileBufPtr matrixBase colStride rowBaseBytes tmpsBase (.col dstCol)
                let srcP ← fbAssign (.bin .add .w64 (.v rowMultBase) (.v srcRowBytes))
                let _ ← fbCall1 PopIds.vecCopy [.v dP, .v srcP, .v roCopyCnt]
      | .scalarOp op =>
          -- Per-row loop across `localR = 0 .. count - 1`
          let bS ← fbClose (.jump { target := 0 })
          let vLr ← fbFresh
          fbBegin [vLr]
          let bHead ← fbClose (.br .uge .w64 (.v vLr) (.v 1) { target := 0 } { target := 0 })
          fbBegin
          let vRow ← fbAssign (.bin .add .w64 (.v 0) (.v vLr))
          let vRowBytes ← fbAssign (.bin .shl .w64 (.v vRow) (.imm 3))
          -- Check scope predicate
          let pred : PopPred := match op with
            | .callLookup p .. | .romStoreLookup p .. | .romLoadLookup p .. | .hintEval p .. => p
            | .assign p .. | .batchInv p .. | .choose p .. => p
            | .writeMultiplicity _ => .always
          let skipPredLbl? : Option Label ← match pred with
            | .always => pure none
            | .never =>
                let lbl ← fbClose (.jump { target := 0 })
                fbBegin
                pure (some lbl)
            | .expr pe =>
                let pv ← emitScalarPopExpr matrixBase colStride vRowBytes pe
                let lbl ← fbClose (.br .eq .w64 (.v pv) (.imm 0) { target := 0 } { target := 0 })
                fbBegin
                pure (some lbl)
          match op with
          | .callLookup _ calleeId _ argExprs dests =>
              for (ae, idx) in argExprs.zipIdx do
                let v ← emitScalarPopExpr matrixBase colStride vRowBytes ae
                fbStoreCtx (PopCtxOff.keyBuf + Int.ofNat (idx * 8)) (.v v)
              let st ← fbCall1 PopIds.popQueryLookup
                [.imm (UInt64.ofNat calleeId), .imm (UInt64.ofNat argExprs.length), .imm (UInt64.ofNat dests.length)]
              let bChk ← fbClose (.br .ne .w64 (.v st) (.imm 0) { target := 0 } { target := 0 })
              errJumpLabels := errJumpLabels.push bChk
              fbBegin
              for (d, idx) in dests.zipIdx do
                let w ← fbLoadCtx (PopCtxOff.outBuf + Int.ofNat (idx * 8))
                emitScalarColStore matrixBase colStride vRowBytes d (.v w)
          | .romStoreLookup _ bucketIdx width valExprs dest =>
              for (ve, idx) in valExprs.zipIdx do
                let v ← emitScalarPopExpr matrixBase colStride vRowBytes ve
                fbStoreCtx (PopCtxOff.keyBuf + Int.ofNat (idx * 8)) (.v v)
              let (st, addr) ← fbCall2 PopIds.popRomStore [.imm (UInt64.ofNat bucketIdx), .imm (UInt64.ofNat width)]
              let bChk ← fbClose (.br .ne .w64 (.v st) (.imm 0) { target := 0 } { target := 0 })
              errJumpLabels := errJumpLabels.push bChk
              fbBegin
              emitScalarColStore matrixBase colStride vRowBytes dest (.v addr)
          | .romLoadLookup _ bucketIdx width addrExpr dests =>
              let addr ← emitScalarPopExpr matrixBase colStride vRowBytes addrExpr
              let st ← fbCall1 PopIds.popRomLoad [.imm (UInt64.ofNat bucketIdx), .v addr, .imm (UInt64.ofNat width)]
              let bChk ← fbClose (.br .ne .w64 (.v st) (.imm 0) { target := 0 } { target := 0 })
              errJumpLabels := errJumpLabels.push bChk
              fbBegin
              for (d, idx) in dests.zipIdx do
                let w ← fbLoadCtx (PopCtxOff.outBuf + Int.ofNat (idx * 8))
                emitScalarColStore matrixBase colStride vRowBytes d (.v w)
          | .hintEval _ channel keyExprs dests =>
              let mut keyVs : List VReg := []
              for ke in keyExprs do
                keyVs := keyVs ++ [← emitScalarPopExpr matrixBase colStride vRowBytes ke]
              match ← emitPopInlineHint channel keyVs dests.length with
              | some outVs =>
                  for (d, v) in dests.zip outVs do
                    emitScalarColStore matrixBase colStride vRowBytes d (.v v)
              | none =>
                  for (kv, idx) in keyVs.zipIdx do
                    fbStoreCtx (PopCtxOff.keyBuf + Int.ofNat (idx * 8)) (.v kv)
                  let isIoRead : UInt64 :=
                    if channel == "io.read" || channel == "ixvm.io.read" ||
                       channel == "stark.io.read1" || channel == "stark.io.read8" ||
                       channel == "stark.io.read64" then 1 else 0
                  let st ← fbCall1 PopIds.popHintLookup
                    [.imm (hashChannelName channel), .imm isIoRead,
                     .imm (UInt64.ofNat keyVs.length), .imm (UInt64.ofNat dests.length)]
                  let bChk ← fbClose (.br .ne .w64 (.v st) (.imm 0) { target := 0 } { target := 0 })
                  errJumpLabels := errJumpLabels.push bChk
                  fbBegin
                  for (d, idx) in dests.zipIdx do
                    let w ← fbLoadCtx (PopCtxOff.outBuf + Int.ofNat (idx * 8))
                    emitScalarColStore matrixBase colStride vRowBytes d (.v w)
          | _ => pure ()
          let bRowCont ← fbClose (.jump { target := 0 })
          let bNextRow := (← get).blocks.size
          fbBegin
          let lr' ← fbAssign (.bin .add .w64 (.v vLr) (.imm 1))
          let _ ← fbClose (.jump { target := bHead, args := [.v lr'] })
          let bAfterOp := (← get).blocks.size
          fbBegin
          fbPatchTerm bS (.jump { target := bHead, args := [.imm 0] })
          fbPatchTerm bHead (.br .uge .w64 (.v vLr) (.v 1) { target := bAfterOp } { target := bHead + 1 })
          fbPatchTerm bRowCont (.jump { target := bNextRow })
          match skipPredLbl? with
          | none => pure ()
          | some lbl =>
              match (← get).blocks[lbl]!.term with
              | .jump _ => fbPatchTerm lbl (.jump { target := bNextRow })
              | .br c w a b _ _ => fbPatchTerm lbl (.br c w a b { target := bNextRow } { target := lbl + 1 })
              | _ => pure ()
    -- Success!
    let _ ← fbClose (.ret [.imm 0])
    -- Shared cold error block
    let bErr := (← get).blocks.size
    fbBegin [] true
    let _ ← fbClose (.ret [.imm 1])
    for bChk in errJumpLabels do
      match (← get).blocks[bChk]!.term with
      | .br c w a b _ _ => fbPatchTerm bChk (.br c w a b { target := bErr } { target := bChk + 1 })
      | _ => pure ()
  Func.splitCriticalEdges (pruneUnreachableLirBlocks raw)

/-! ## 8. Multi-Threaded `ProverShell` Entry Wrapper (`pop_entry`, `FunId 1`) & Capacity Guards -/

/-- Upper bound on `numRows` preventing 64-bit wraparound in `<< 3` and `colStride * numCols` (`P0-3`). -/
def popMaxSafeRows : Nat := 1 <<< 30

/-- Upper bound on `plan.numCols` ensuring `numCols * colStride < 2^54 << 2^64` (`P0-3`). -/
def popMaxCols : Nat := 1 <<< 20

/-- Fixed `PopThreadCtx.keyBuf` capacity (`+0x100..+0x4FF` = `128` u64 words, `P1-3`). -/
def popMaxKeyWords : Nat := 128

/-- Fixed `PopThreadCtx.outBuf` capacity (`+0x500..+0x7FF` = `96` u64 words, `P1-3`). -/
def popMaxOutWords : Nat := 96

/-- Fail-closed `P1-3` & `P0-3` capacity validation of `PopulatePlan` against `PopThreadCtx`
scratch capacities (`keyWords ≤ 128`, `outWords ≤ 96`, `0x4000 + maxNumTmps * 2048 ≤ regionBytes`)
and column count limits (`numCols ≤ popMaxCols`). -/
def validatePopulateCapacity (plan : PopulatePlan) (regionBytes : Nat := 2 * 1024 * 1024)
    (sharedArenaBytes : Nat := 32 * 1024 * 1024) : Except String Unit := do
  unless plan.numCols ≤ popMaxCols do
    throw s!"PopulatePlan `{plan.name}` exceeds max columns ({plan.numCols} > {popMaxCols})"
  let maxKey := plan.maxKeyWords
  unless maxKey ≤ popMaxKeyWords do
    throw s!"PopulatePlan `{plan.name}` exceeds keyBuf capacity ({maxKey} > {popMaxKeyWords} words)"
  let maxOut := plan.maxOutWords
  unless maxOut ≤ popMaxOutWords do
    throw s!"PopulatePlan `{plan.name}` exceeds outBuf capacity ({maxOut} > {popMaxOutWords} words)"
  let maxTmps := plan.maxNumTmps
  let neededRegion := PopCtxOff.tmpsStartOff.toNat + maxTmps * 2048
  unless neededRegion ≤ regionBytes do
    throw s!"PopulatePlan `{plan.name}` exceeds worker regionBytes ({neededRegion} = 0x4000 + {maxTmps} * 2048 > {regionBytes})"
  unless 0x1000 ≤ sharedArenaBytes do
    throw s!"PopulatePlan `{plan.name}` sharedArenaBytes too small ({sharedArenaBytes} < 0x1000)"
  pure ()

/-- `FunId 1`: `pop_entry(nThreads, tid, numRowsOverride, modeFlags, sliceRows) -> 1`
(`.sysvExport "pop_entry"`).
Executes across ALL `nThreads ∈ [1..32]` workers simultaneously:
0. **Fail-Closed `P0-3` Pre-Phase-1 Bounds Guard** (embedded immediate `sharedArenaBytes`):
   Every worker independently traps (`.trap`) BEFORE writing to `proverSharedArenaBase` or entering
   Barrier 0 unless:
   - `numRows > 0` and `roNumRows > 0`;
   - `numRows ≤ popMaxSafeRows` (preventing 64-bit wraparound in `<< 3` & `colStride * numCols`);
   - if `numRows > roNumRows`, `roNumRows % 256 == 0`;
   - `0x1000 + numCols * colStride + numChunks * 64 + (if dumpSlice then 144 + numCols * effSlice * 8 else 0) ≤ sharedArenaBytes`!
1. **Phase 1 (Parallel 256-Row Stripe Population)**:
   - `totalTiles = (numRows + 255) / 256`;
   - Worker `tid` owns strictly disjoint tiles `[tileStart, tileEnd)` (`0` false sharing!);
   - Calls `pop_run_tile(tileIdx * 256, min(256, numRows - tileIdx * 256))` for each tile!
   - Fails closed via `Lir.Term.trap` if any active division-by-zero or table-miss occurs!
2. **Barrier 0 (`stubBarrier(nThreads, 0)`)**: `ProverShell` sense-reversing `futex` barrier!
3. **Phase 2 (Parallel Deterministic `B2M16` Matrix Digest, when `modeFlags & 1 != 0`)**:
   - `matrixBytes = numCols * colStride`, `numChunks = max(1, (matrixBytes + 16383) / 16384)`;
   - Worker `tid` hashes chunks `c ∈ [cStart(tid), cEnd(tid))` into `digestBuf + c * 64`!
   - Barrier 1 (`stubBarrier(nThreads, 1)`)!
   - Worker `0` reduces `digestBuf[0 .. numChunks - 1]` via exact `leftSplit` `b2m16_reduce`!
4. **Phase 3 (`tid == 0` Publish `AIURPOP1` Envelope + Optional SoA Slice)**:
   - Writes `AIURPOP1` header (magic, status, numRows, numCols, nThreads, modeFlags, sliceRows,
     batchInvRows, 64-byte `B2M16` digest, avx512Calls) + optional raw SoA slice (`modeFlags & 4`),
     publishes `(ptr, len)` to `[ctrlBase + proverOutPtrOff/LenOff]`, and returns `1`! -/
def buildPopEntryFunc (plan : PopulatePlan) (sharedArenaBytes : Nat := 32 * 1024 * 1024) : Func :=
  let numCols := plan.numCols
  let raw := buildFunc "pop_entry" [0, 1, 2, 3, 4] 1 (.sysvExport "pop_entry") do
    let ro ← fbAssign (.arg (.imm rodataBaseU64))
    let roRows ← fbLoadMem ro 0x08
    let numRows ← fbAssign (.select .ne .w64 (.v 2) (.imm 0) (.v 2) (.v roRows))
    -- P0-3 Fail-closed bounds checks BEFORE touching sharedArena or entering any barrier!
    let mut trapJumps : Array Label := #[]
    let bTrapZeroRows ← fbClose (.br .eq .w64 (.v numRows) (.imm 0) { target := 0 } { target := 0 })
    trapJumps := trapJumps.push bTrapZeroRows
    fbBegin
    let bTrapZeroRo ← fbClose (.br .eq .w64 (.v roRows) (.imm 0) { target := 0 } { target := 0 })
    trapJumps := trapJumps.push bTrapZeroRo
    fbBegin
    let bTrapMaxRows ← fbClose (.br .ugt .w64 (.v numRows) (.imm (UInt64.ofNat popMaxSafeRows)) { target := 0 } { target := 0 })
    trapJumps := trapJumps.push bTrapMaxRows
    fbBegin
    -- If numRows > roRows, require roRows % 256 == 0 (no partial wraparound read across `.rodata`!)
    let bNeedMod256 ← fbClose (.br .ule .w64 (.v numRows) (.v roRows) { target := 0 } { target := 0 })
    fbBegin
    let roMod256 ← fbAssign (.bin .and .w64 (.v roRows) (.imm 255))
    let bTrapRoMod ← fbClose (.br .ne .w64 (.v roMod256) (.imm 0) { target := 0 } { target := 0 })
    trapJumps := trapJumps.push bTrapRoMod
    let bAfterRoCheck := (← get).blocks.size
    fbBegin
    -- Safe arithmetic (1 <= numRows <= 2^30, numCols <= 2^20 => all products < 2^55 << 2^64, zero overflow!)
    -- colStride = ((numRows * 8 + 63) / 64) * 64
    let rawBytes ← fbAssign (.bin .shl .w64 (.v numRows) (.imm 3))
    let rawPlus63 ← fbAssign (.bin .add .w64 (.v rawBytes) (.imm 63))
    let colStride ← fbAssign (.bin .and .w64 (.v rawPlus63) (.imm 0xFFFFFFFFFFFFFFC0))
    let matrixBytes ← fbAssign (.bin .mul .w64 (.v colStride) (.imm (UInt64.ofNat numCols)))
    -- numChunks = max(1, (matrixBytes + 16383) / 16384), dBytes = numChunks * 64
    let mbP ← fbAssign (.bin .add .w64 (.v matrixBytes) (.imm 16383))
    let ncRaw ← fbAssign (.bin .shr .w64 (.v mbP) (.imm 14))
    let numChunks ← fbAssign (.select .eq .w64 (.v ncRaw) (.imm 0) (.imm 1) (.v ncRaw))
    let dBytes ← fbAssign (.bin .shl .w64 (.v numChunks) (.imm 6))
    -- Optional slice output footprint when (modeFlags & PopMode.dumpSlice) != 0
    let wantDump ← fbAssign (.bin .and .w64 (.v 3) (.imm (UInt64.ofNat PopMode.dumpSlice)))
    let clampedSlice ← fbAssign (.select .eq .w64 (.v 4) (.imm 0) (.v numRows) (.v 4))
    let effSlice0 ← fbAssign (.select .ugt .w64 (.v clampedSlice) (.v numRows) (.v numRows) (.v clampedSlice))
    let effSlice ← fbAssign (.select .eq .w64 (.v wantDump) (.imm 0) (.imm 0) (.v effSlice0))
    let sliceColBytes ← fbAssign (.bin .shl .w64 (.v effSlice) (.imm 3))
    let totSliceBytes ← fbAssign (.bin .mul .w64 (.v sliceColBytes) (.imm (UInt64.ofNat numCols)))
    let fullSliceLen ← fbAssign (.bin .add .w64 (.v totSliceBytes) (.imm (UInt64.ofNat popOutHeaderBytes)))
    let sliceExtra ← fbAssign (.select .eq .w64 (.v effSlice) (.imm 0) (.imm 0) (.v fullSliceLen))
    -- Total shared arena footprint: 0x1000 + numCols * colStride + numChunks * 64 + sliceExtra <= sharedArenaBytes
    let need0 ← fbAssign (.bin .add .w64 (.v matrixBytes) (.imm 0x1000))
    let need1 ← fbAssign (.bin .add .w64 (.v need0) (.v dBytes))
    let needTotal ← fbAssign (.bin .add .w64 (.v need1) (.v sliceExtra))
    let bTrapArena ← fbClose (.br .ugt .w64 (.v needTotal) (.imm (UInt64.ofNat sharedArenaBytes)) { target := 0 } { target := 0 })
    trapJumps := trapJumps.push bTrapArena
    fbBegin
    let matrixBase ← fbLoadCtx PopCtxOff.matrixBase
    fbStoreCtx PopCtxOff.numRows (.v numRows)
    fbStoreCtx PopCtxOff.colStride (.v colStride)
    fbStoreCtx PopCtxOff.nThreads (.v 0)
    fbStoreCtx PopCtxOff.tid (.v 1)
    fbStoreCtx PopCtxOff.modeFlags (.v 3)
    fbStoreCtx PopCtxOff.roNumRows (.v roRows)
    -- Compute disjoint 256-row tile stripe `[tileStart, tileEnd)` for worker `tid` (`v1`)
    let rowsP255 ← fbAssign (.bin .add .w64 (.v numRows) (.imm 255))
    let totalTiles ← fbAssign (.bin .shr .w64 (.v rowsP255) (.imm 8))
    let t0Prod ← fbAssign (.bin .mul .w64 (.v 1) (.v totalTiles))
    let tileStart ← fbAssign (.bin .udiv .w64 (.v t0Prod) (.v 0))
    let tidP1 ← fbAssign (.bin .add .w64 (.v 1) (.imm 1))
    let t1Prod ← fbAssign (.bin .mul .w64 (.v tidP1) (.v totalTiles))
    let tileEnd ← fbAssign (.bin .udiv .w64 (.v t1Prod) (.v 0))
    -- Phase 1 loop: `t = tileStart .. tileEnd - 1`
    let errFlagAddr ← fbAssign (.arg (.imm (UInt64.ofNat (proverSharedArenaBase + 0x88))))
    let bP1Start ← fbClose (.jump { target := 0 })
    let vT ← fbFresh
    fbBegin [vT]
    let bP1Head ← fbClose (.br .uge .w64 (.v vT) (.v tileEnd) { target := 0 } { target := 0 })
    fbBegin
    let rowBase ← fbAssign (.bin .shl .w64 (.v vT) (.imm 8))
    let remRows ← fbAssign (.bin .sub .w64 (.v numRows) (.v rowBase))
    let tileCnt ← fbAssign (.select .ugt .w64 (.v remRows) (.imm 256) (.imm 256) (.v remRows))
    let st ← fbCall1 PopIds.popRunTile [.v rowBase, .v tileCnt]
    let bTileErr ← fbClose (.br .ne .w64 (.v st) (.imm 0) { target := 0 } { target := 0 })
    fbBegin
    let tNext ← fbAssign (.bin .add .w64 (.v vT) (.imm 1))
    let _ ← fbClose (.jump { target := bP1Head, args := [.v tNext] })
    -- Record global fail-closed error flag before barrier (prevents multi-thread barrier deadlock!)
    let bMarkErr := (← get).blocks.size
    fbBegin [] true
    fbStoreMem errFlagAddr (.imm 1) 0
    let bErrToBar ← fbClose (.jump { target := 0 })
    -- Barrier 0: ALL workers synchronize after Phase 1!
    let bAfterP1 := (← get).blocks.size
    fbBegin
    let _ ← fbCall1 PopIds.stubBarrier [.v 0, .imm 0]
    let globalErr ← fbLoadMem errFlagAddr 0
    let bGlobalErrChk ← fbClose (.br .ne .w64 (.v globalErr) (.imm 0) { target := 0 } { target := 0 })
    trapJumps := trapJumps.push bGlobalErrChk
    fbBegin
    -- Compute digestBuf address (64B aligned directly after matrixBase + matrixBytes)
    let digestBufRaw ← fbAssign (.bin .add .w64 (.v matrixBase) (.v matrixBytes))
    let digestBufP63 ← fbAssign (.bin .add .w64 (.v digestBufRaw) (.imm 63))
    let digestBuf ← fbAssign (.bin .and .w64 (.v digestBufP63) (.imm 0xFFFFFFFFFFFFFFC0))
    -- Check if Phase 2 B2M16 digest is requested (`modeFlags & 1 != 0`)
    let wantHash ← fbAssign (.bin .and .w64 (.v 3) (.imm (UInt64.ofNat PopMode.digestOnly)))
    let bHashChk ← fbClose (.br .eq .w64 (.v wantHash) (.imm 0) { target := 0 } { target := 0 })
    -- Phase 2: parallel 16 KiB B2M16 leaf hashing across all `nThreads`!
    let bHashStart := (← get).blocks.size
    fbBegin
    let isSingleChunk ← fbAssign (.test .eq .w64 (.v numChunks) (.imm 1))
    let c0Prod ← fbAssign (.bin .mul .w64 (.v 1) (.v numChunks))
    let cStart ← fbAssign (.bin .udiv .w64 (.v c0Prod) (.v 0))
    let c1Prod ← fbAssign (.bin .mul .w64 (.v tidP1) (.v numChunks))
    let cEnd ← fbAssign (.bin .udiv .w64 (.v c1Prod) (.v 0))
    let bChunkLoopS ← fbClose (.jump { target := 0 })
    let vCh ← fbFresh
    fbBegin [vCh]
    let bChunkLoopH ← fbClose (.br .uge .w64 (.v vCh) (.v cEnd) { target := 0 } { target := 0 })
    fbBegin
    let chByteOff ← fbAssign (.bin .shl .w64 (.v vCh) (.imm 14)) -- c * 16384
    let chPtr ← fbAssign (.bin .add .w64 (.v matrixBase) (.v chByteOff))
    let remB ← fbAssign (.bin .sub .w64 (.v matrixBytes) (.v chByteOff))
    let chLen ← fbAssign (.select .ugt .w64 (.v remB) (.imm 16384) (.imm 16384) (.v remB))
    let outDOff ← fbAssign (.bin .shl .w64 (.v vCh) (.imm 6))
    let outDPtr ← fbAssign (.bin .add .w64 (.v digestBuf) (.v outDOff))
    let _ ← fbCall1 PopIds.b2m16HashLeaf [.v chPtr, .v chLen, .v vCh, .v isSingleChunk, .v outDPtr]
    let chNext ← fbAssign (.bin .add .w64 (.v vCh) (.imm 1))
    let _ ← fbClose (.jump { target := bChunkLoopH, args := [.v chNext] })
    -- Barrier 1: ALL workers finish 16 KiB leaf hashes before tid 0 reduces root!
    let bAfterLeaves := (← get).blocks.size
    fbBegin
    let _ ← fbCall1 PopIds.stubBarrier [.v 0, .imm 1]
    let bTid0Reduce ← fbClose (.br .ne .w64 (.v 1) (.imm 0) { target := 0 } { target := 0 })
    fbBegin
    let rootDst ← fbAssign (.arg (.imm (UInt64.ofNat (proverSharedArenaBase + 0x40))))
    let _ ← fbCall1 PopIds.b2m16Reduce [.v digestBuf, .v numChunks, .v rootDst]
    let bHashDone ← fbClose (.jump { target := 0 })
    -- Phase 3: Only tid 0 publishes `AIURPOP1` envelope (and optional SoA slice)!
    let bPhase3 := (← get).blocks.size
    fbBegin
    let bOnlyTid0 ← fbClose (.br .ne .w64 (.v 1) (.imm 0) { target := 0 } { target := 0 })
    fbBegin
    let hdrBase ← fbAssign (.arg (.imm (UInt64.ofNat proverSharedArenaBase)))
    let biRows ← fbLoadCtx PopCtxOff.batchInvRows
    let avxCnt ← fbLoadCtx PopCtxOff.avx512Calls
    -- Write AIURPOP1 header at proverSharedArenaBase (+0x40..+0x7F already has B2M16 digest or zeros!)
    fbStoreMem hdrBase (.imm popOutMagic) 0x00
    fbStoreMem hdrBase (.imm 0) 0x08
    fbStoreMem hdrBase (.v numRows) 0x10
    fbStoreMem hdrBase (.imm (UInt64.ofNat numCols)) 0x18
    fbStoreMem hdrBase (.v 0) 0x20
    fbStoreMem hdrBase (.v 3) 0x28
    fbStoreMem hdrBase (.v effSlice) 0x30
    fbStoreMem hdrBase (.v biRows) 0x38
    fbStoreMem hdrBase (.v avxCnt) 0x80
    fbStoreMem hdrBase (.imm 0) 0x88
    let bDumpChk ← fbClose (.br .eq .w64 (.v effSlice) (.imm 0) { target := 0 } { target := 0 })
    -- Stage header (144 B) + tight SoA slice (`numCols * effSlice * 8 B`) right after `digestBuf`!
    let bStageSlice := (← get).blocks.size
    fbBegin
    let outRaw ← fbAssign (.bin .add .w64 (.v digestBuf) (.v dBytes))
    let outP63 ← fbAssign (.bin .add .w64 (.v outRaw) (.imm 63))
    let outStage ← fbAssign (.bin .and .w64 (.v outP63) (.imm 0xFFFFFFFFFFFFFFC0))
    -- Copy 18 header qwords (144 B)
    for i in [:18] do
      let hw ← fbLoadMem hdrBase (Int.ofNat (i * 8))
      fbStoreMem outStage (.v hw) (Int.ofNat (i * 8))
    let sliceDataBase ← fbAssign (.bin .add .w64 (.v outStage) (.imm (UInt64.ofNat popOutHeaderBytes)))
    -- Loop columns `c = 0 .. numCols - 1`
    let bColS ← fbClose (.jump { target := 0 })
    let vCol ← fbFresh
    fbBegin [vCol]
    let bColH ← fbClose (.br .uge .w64 (.v vCol) (.imm (UInt64.ofNat numCols)) { target := 0 } { target := 0 })
    fbBegin
    let sColOff ← fbAssign (.bin .mul .w64 (.v vCol) (.v colStride))
    let sColPtr ← fbAssign (.bin .add .w64 (.v matrixBase) (.v sColOff))
    let dColOff ← fbAssign (.bin .mul .w64 (.v vCol) (.v sliceColBytes))
    let dColPtr ← fbAssign (.bin .add .w64 (.v sliceDataBase) (.v dColOff))
    let _ ← fbCall1 PopIds.vecCopy [.v dColPtr, .v sColPtr, .v effSlice]
    let col' ← fbAssign (.bin .add .w64 (.v vCol) (.imm 1))
    let _ ← fbClose (.jump { target := bColH, args := [.v col'] })
    let bPubSlice := (← get).blocks.size
    fbBegin
    let ctrl1 ← fbAssign (.arg (.imm (UInt64.ofNat ctrlBase)))
    fbStoreMem ctrl1 (.v outStage) (Int.ofNat proverOutPtrOff)
    fbStoreMem ctrl1 (.v fullSliceLen) (Int.ofNat proverOutLenOff)
    let _ ← fbClose (.ret [.imm 1])
    -- Header-only publish (`144` bytes!)
    let bPubHdr := (← get).blocks.size
    fbBegin
    let ctrl0 ← fbAssign (.arg (.imm (UInt64.ofNat ctrlBase)))
    fbStoreMem ctrl0 (.v hdrBase) (Int.ofNat proverOutPtrOff)
    fbStoreMem ctrl0 (.imm (UInt64.ofNat popOutHeaderBytes)) (Int.ofNat proverOutLenOff)
    let _ ← fbClose (.ret [.imm 1])
    -- Non-zero tid exit
    let bWorkerRet := (← get).blocks.size
    fbBegin
    let _ ← fbClose (.ret [.imm 1])
    -- Cold fail-closed trap block
    let bTrap := (← get).blocks.size
    fbBegin [] true
    let _ ← fbClose .trap
    -- Patch all forward edges
    fbPatchTerm bNeedMod256 (.br .ule .w64 (.v numRows) (.v roRows) { target := bAfterRoCheck } { target := bNeedMod256 + 1 })
    for bTj in trapJumps do
      match (← get).blocks[bTj]!.term with
      | .br c w a b _ _ => fbPatchTerm bTj (.br c w a b { target := bTrap } { target := bTj + 1 })
      | _ => pure ()
    fbPatchTerm bP1Start (.jump { target := bP1Head, args := [.v tileStart] })
    fbPatchTerm bP1Head (.br .uge .w64 (.v vT) (.v tileEnd) { target := bAfterP1 } { target := bP1Head + 1 })
    fbPatchTerm bTileErr (.br .ne .w64 (.v st) (.imm 0) { target := bMarkErr } { target := bTileErr + 1 })
    fbPatchTerm bErrToBar (.jump { target := bAfterP1 })
    fbPatchTerm bHashChk (.br .eq .w64 (.v wantHash) (.imm 0) { target := bPhase3 } { target := bHashStart })
    fbPatchTerm bChunkLoopS (.jump { target := bChunkLoopH, args := [.v cStart] })
    fbPatchTerm bChunkLoopH (.br .uge .w64 (.v vCh) (.v cEnd) { target := bAfterLeaves } { target := bChunkLoopH + 1 })
    fbPatchTerm bTid0Reduce (.br .ne .w64 (.v 1) (.imm 0) { target := bWorkerRet } { target := bTid0Reduce + 1 })
    fbPatchTerm bHashDone (.jump { target := bPhase3 })
    fbPatchTerm bOnlyTid0 (.br .ne .w64 (.v 1) (.imm 0) { target := bWorkerRet } { target := bOnlyTid0 + 1 })
    fbPatchTerm bDumpChk (.br .eq .w64 (.v effSlice) (.imm 0) { target := bPubHdr } { target := bStageSlice })
    fbPatchTerm bColS (.jump { target := bColH, args := [.imm 0] })
    fbPatchTerm bColH (.br .uge .w64 (.v vCol) (.imm (UInt64.ofNat numCols)) { target := bPubSlice } { target := bColH + 1 })
  Func.splitCriticalEdges (pruneUnreachableLirBlocks raw)

/-- Assemble the complete, checked, SSA-valid `IxCC.Lir.Program` for Stage-1 trace population! -/
def lowerPopulateToLir (plan : PopulatePlan)
    (regionBytes : Nat := 2 * 1024 * 1024)
    (sharedArenaBytes : Nat := 32 * 1024 * 1024) : Except String Lir.Program := do
  validatePopulateCapacity plan regionBytes sharedArenaBytes
  let funcs : Array Func := #[
    buildPopCxInitFunc,
    buildPopEntryFunc plan sharedArenaBytes,
    buildGlSqrNFunc,
    buildGlInvFunc PopIds.glSqrN,
    buildBatchInvFunc PopIds.glInv,
    buildBatchInvPredFunc PopIds.batchInv,
    buildTrampolineStub "__stub_barrier"  PopIds.stubBarrier  2 0xCAFE000000000001,
    buildTrampolineStub "__stub_copy64"   PopIds.stubCopy64   2 0xCAFE000000000002,
    buildTrampolineStub "__stub_bcast64"  PopIds.stubBcast64  2 0xCAFE000000000003,
    buildTrampolineStub "__stub_add64"    PopIds.stubAdd64    4 0xCAFE000000000004,
    buildTrampolineStub "__stub_sub64"    PopIds.stubSub64    4 0xCAFE000000000005,
    buildTrampolineStub "__stub_mul32"    PopIds.stubMul32    4 0xCAFE000000000006,
    buildTrampolineStub "__stub_select64" PopIds.stubSelect64 4 0xCAFE000000000007,
    buildTrampolineStub "__stub_eqzero64" PopIds.stubEqZero64 3 0xCAFE000000000008,
    buildVecCopyFunc,
    buildVecBcastFunc,
    buildVecBinOpFunc "pop_vec_add" PopIds.stubAdd64 64 emitGlAdd,
    buildVecBinOpFunc "pop_vec_sub" PopIds.stubSub64 64 emitGlSub,
    buildVecBinOpFunc "pop_vec_mul" PopIds.stubMul32 32 emitGlMul,
    buildVecSelectFunc,
    buildVecEqZeroFunc,
    buildPopB2bCompressRawFunc,
    buildB2m16HashLeafFunc,
    buildB2m16ReduceFunc,
    buildPopQueryLookupFunc,
    buildPopRomStoreLookupFunc,
    buildPopRomLoadLookupFunc,
    buildPopHintLookupFunc,
    buildPopRunTileFunc plan
  ]
  let prog : Lir.Program := Lir.Program.splitCriticalEdges { funcs, main := PopIds.popEntry }
  match prog.check with
  | .ok () => pure prog
  | .error e => throw s!"lowerPopulateToLir failed Program.check: {e}"

/-! ## 9. Static `ProverShell` `ELF64 || E9 09` Emitter with Live AVX-512 & Barrier Linking -/

/-- Domain-separated claim descriptor for `IxCCAiurNative` Stage-1 Populate (`E9 09`). -/
def populateClaimDescriptor : ByteArray :=
  "ixcc-aiur-native/v0.6/Stage1-PopulateMir-BatchInv256-AVX512-ProverShell-B2M16/fpContract=0x00/seccomp=1".toUTF8

/-- Exact 64-byte `B2M16` commitment digest for Stage-1 Populate. -/
def populateClaimRoot : IxCC.Crypto.B2M16.AddressV1 :=
  IxCC.Crypto.B2M16.AddressV1.b2m16Pure populateClaimDescriptor

theorem populateClaimRoot_size : populateClaimRoot.hash.size = 64 :=
  IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size populateClaimDescriptor

/-- Mandatory 64-byte `B2M16` `ELF.Provenance.ixir2` note for Stage-1 Populate `.o` objects. -/
def populateProvenance : ELF.Provenance :=
  .ixir2 ⟨populateClaimRoot.hash, populateClaimRoot_size⟩

/-- Deterministic KAT seed for reproducible multi-threaded `ProverShell` execution. -/
def populateKatSeed : ByteArray :=
  "ixcc-aiur-native-v0.6-stage1-populate-kat-seed-2026".toUTF8

/-- Configuration for Stage-1 Populate static ELF64 emission (`1T..32T` `ProverShell`). -/
structure PopulateEmitConfig where
  /-- Maximum `ProverShell` worker threads (default `32`). -/
  maxThreads : Nat := 32
  /-- Per-worker fixed hardware stack size (default `65536` = 64 KiB). -/
  stackBytes : Nat := 65536
  /-- Per-worker RW slab for `PopThreadCtx` + L1D/L2 tile temporaries (default `2 MiB`). -/
  regionBytes : Nat := 2 * 1024 * 1024
  /-- Shared RW `MADV_HUGEPAGE` SoA matrix arena at `0x0180_0000_0000` (default `32 MiB`;
  raise to e.g. `600 MiB` for `1,048,576 × 64` benchmarks!). -/
  sharedArenaBytes : Nat := 32 * 1024 * 1024
  /-- Deterministic KAT mode (`true`) vs OS `AT_RANDOM`/`getrandom` (`false`). -/
  katMode : Bool := true
  /-- Run validated SSA optimizer `Lir.Opt.run` before backend codegen (default `true`). -/
  optimizeLir : Bool := true
  /-- Target ISA (`none` portable x86-64; `some .v3` BMI2). -/
  isa : Option IxCC.Xv.Select.IsaTarget := none
  deriving Inhabited

/-- Canonical 32-thread `ProverShellConfig` for Stage-1 Populate (`MADV_HUGEPAGE` SoA arena,
`OutputMode.rawBytesSlice`, unmapped 4 KiB MMU guard pages). -/
def defaultPopulateProverConfig (katMode : Bool := true) : ProverShellConfig :=
  { layout := { maxThreads := 32, stack := 65536, region := 2 * 1024 * 1024 }
    sharedArenaBytes := 32 * 2 ^ 20
    numPhases := 8
    outputMode := .rawBytesSlice
    deterministicSeed? := if katMode then some populateKatSeed else none }

theorem defaultPopulateProverConfig_check (katMode : Bool) :
    (defaultPopulateProverConfig katMode).check = true := by
  cases katMode <;> decide

def PopulateEmitConfig.toProverConfig (cfg : PopulateEmitConfig) : ProverShellConfig :=
  { layout := { maxThreads := cfg.maxThreads, stack := cfg.stackBytes, region := cfg.regionBytes }
    sharedArenaBytes := cfg.sharedArenaBytes
    numPhases := 8
    outputMode := .rawBytesSlice
    deterministicSeed? := if cfg.katMode then some populateKatSeed else none }

/-- Construct unified `E9 09 [0x00, 0x06]` certificate for Stage-1 Populate. -/
def mkPopulateUnifiedCert (stackBytes : Nat) (coreBytes : ByteArray) : UnifiedBinaryCertV1 :=
  { kind := .recheckCert
    payload := {
      coreB2m16Root := IxCC.Crypto.B2M16.AddressV1.b2m16Pure (Exe.Cert.zeroShdr coreBytes)
      publicPropertyClaim := populateClaimRoot
      isaFeatureMask := 0x0000_0000_0000_0008 -- AVX-512F integer
      ctVerified := false
      fpContract := .noHwFp
      bounds := {
        maxStackBytes := UInt64.ofNat stackBytes
        seccompEnabled := true
        allowedSyscallMask := 0x0000_0000_0000_003F
      }
      privateComm? := none
      innerPayload := encodeRecheckBodyV1 { targetClass := .native, ctVerified := false, allowRbp := false }
    } }

theorem mkPopulateUnifiedCert_wf (stackBytes : Nat) (coreBytes : ByteArray) :
    (mkPopulateUnifiedCert stackBytes coreBytes).wf := by
  refine ⟨IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size _, populateClaimRoot_size, ?_, ?_, rfl⟩
  · intro cm h; cases h
  · change (encodeRecheckBodyV1 { targetClass := .native, ctVerified := false, allowRbp := false }).size < u64Limit
    decide

/-- Construct `ProverShell.ProverInput` (`arity = 5`: `<nThreads> <numRowsOverride> <modeFlags> <sliceRows>`). -/
def mkPopulateProverInput (proverCfg : ProverShellConfig) (objBytes : ByteArray) : ProverInput :=
  { object := objBytes
    root := "pop_entry"
    arity := 5
    reduce := .sum
    config := proverCfg
    sharedInput := none }

/-- Proof-carrying emitted standalone zero-Rust multi-threaded x86-64 Stage-1 trace population
executable `ELF64 || 0xCC-sled || .ix.cert(E9 09 [0x00, 0x06])`! -/
structure EmittedPopulateElf where
  proverConfig : ProverShellConfig
  objInput : ELF.Input
  hObjProv : objInput.provenance = populateProvenance
  objCert : ELF.Certified objInput
  proverCert : IxCC.X86.Exe.Thread.ProverShell.Certified (mkPopulateProverInput proverConfig objCert.bytes)
  coreBytes : ByteArray
  hCoreDef : coreBytes = proverCert.checked.bytes
  unifiedCert : UnifiedBinaryCertV1
  hCertDef : unifiedCert = mkPopulateUnifiedCert proverConfig.layout.stack coreBytes
  e909Bytes : ByteArray
  hE909Def : e909Bytes = encodeUnifiedV1 unifiedCert
  fullElfBytes : ByteArray
  hTrailer : Exe.Cert.attachTrailer coreBytes e909Bytes = .ok fullElfBytes
  textBytes : ByteArray
  rodataBytes : ByteArray
  barrierOff : Nat
  avx512KernelOffsets : List (String × Nat)

private def padPopNop16 (bs : ByteArray) : ByteArray :=
  let rem := bs.size % 16
  if rem == 0 then bs
  else bs ++ ByteArray.mk (Array.replicate (16 - rem) 0x90)

/-- Resolve the exact internal entry `(startOff, endOff)` in `art.encoded.text` of a trampoline
stub exported as `symName` (following its SysV wrapper's `.call internalEntryBlockId`!). -/
private def resolveStubInternalSpan (art : Backend.Artifact) (symName : String) :
    Except String (Nat × Nat) := do
  let some (_, wrapBlk) := art.exports.find? (·.1 == symName)
    | throw s!"missing trampoline wrapper export `{symName}`"
  let some blk := art.program.blocks[wrapBlk.toNat]?
    | throw s!"wrapper block {wrapBlk} out of range for `{symName}`"
  let some calleeBlk := (blk.instructions.toList.findSome? fun
    | .call t => some t
    | _ => none)
    | throw s!"wrapper for `{symName}` missing internal call target"
  let some startOff := art.encoded.blockOffsets[calleeBlk.toNat]?
    | throw s!"internal block {calleeBlk} missing from blockOffsets for `{symName}`"
  let endOff :=
    if calleeBlk.toNat + 1 < art.encoded.blockOffsets.size then
      art.encoded.blockOffsets[calleeBlk.toNat + 1]!
    else art.encoded.text.size
  unless endOff ≥ startOff + 5 do
    throw s!"stub `{symName}` internal block too small ({endOff - startOff} < 5 B)"
  pure (startOff, endOff)

/-- Patch `[startOff .. endOff)` in `text` with `jmp rel32 targetOff` (`0xE9 rel32`) + `0x90` NOPs. -/
private def patchStubJmp (text : ByteArray) (startOff endOff targetOff : Nat) : ByteArray := Id.run do
  let rel : Int := Int.ofNat targetOff - Int.ofNat (startOff + 5)
  let jmpBytes := 0xE9 :: le32SignedBytes rel
  let mut out := text
  for (b, i) in jmpBytes.zipIdx do
    out := out.set! (startOff + i) b
  for pos in [startOff + 5 : endOff] do
    out := out.set! pos 0x90
  return out

/-- Compile a `PopulatePlan` + `FrozenTraceInput` into a certified standalone multi-threaded
x86-64 `ProverShell` `ELF64 || E9 09 [0x00, 0x06]` executable with live AVX-512 8-lane column
writers and `ProverShell` sense-reversing `futex` barriers! -/
def compilePopulateToElf (plan : PopulatePlan) (inp : FrozenTraceInput)
    (cfg : PopulateEmitConfig := {}) : Except String (Lir.Program × EmittedPopulateElf) := do
  -- P1-3 fail-closed input table capacity validation against fixed PopThreadCtx keyBuf/outBuf
  for qt in inp.queries do
    unless qt.inWords ≤ popMaxKeyWords do
      throw s!"FrozenQueryTable `{qt.calleeName}` exceeds keyBuf capacity ({qt.inWords} > {popMaxKeyWords})"
    unless qt.outWords ≤ popMaxOutWords do
      throw s!"FrozenQueryTable `{qt.calleeName}` exceeds outBuf capacity ({qt.outWords} > {popMaxOutWords})"
  for h in inp.staticHints do
    unless h.key.size ≤ popMaxKeyWords do
      throw s!"FrozenHintEntry `{h.channel}` key exceeds keyBuf capacity ({h.key.size} > {popMaxKeyWords})"
    unless h.output.size ≤ popMaxOutWords do
      throw s!"FrozenHintEntry `{h.channel}` output exceeds outBuf capacity ({h.output.size} > {popMaxOutWords})"
  let lirProg ← lowerPopulateToLir plan cfg.regionBytes cfg.sharedArenaBytes
  let repsFn : Lir.FunId → Option (List IxCC.Xv.Stacking.ArgRep) := fun fid =>
    if fid == PopIds.cxInit then some [.word, .word]
    else if fid == PopIds.popEntry then some [.word, .word, .word, .word, .word]
    else if fid == PopIds.stubBarrier || fid == PopIds.stubCopy64 || fid == PopIds.stubBcast64 then
      some [.word, .word]
    else if fid == PopIds.stubEqZero64 then some [.word, .word, .word]
    else if fid == PopIds.stubAdd64 || fid == PopIds.stubSub64 ||
            fid == PopIds.stubMul32 || fid == PopIds.stubSelect64 then
      some [.word, .word, .word, .word]
    else none
  let backendCfg : Backend.Config := {
    reps := repsFn
    provenance := populateProvenance
    isa := cfg.isa
  }
  let art ←
    (if cfg.optimizeLir then Backend.compileOpt lirProg backendCfg
     else Backend.compile lirProg backendCfg).mapError Backend.Error.toString
  let some initOff := ELF.symbol? art.object "cx_init"
    | throw "compiled populate object missing cx_init export"
  let some entryOff := ELF.symbol? art.object "pop_entry"
    | throw "compiled populate object missing pop_entry export"
  -- Resolve internal entry spans of all 8 trampoline stubs
  let barSpan ← resolveStubInternalSpan art "__stub_barrier"
  let cpSpan  ← resolveStubInternalSpan art "__stub_copy64"
  let bcSpan  ← resolveStubInternalSpan art "__stub_bcast64"
  let adSpan  ← resolveStubInternalSpan art "__stub_add64"
  let sbSpan  ← resolveStubInternalSpan art "__stub_sub64"
  let mlSpan  ← resolveStubInternalSpan art "__stub_mul32"
  let slSpan  ← resolveStubInternalSpan art "__stub_select64"
  let ezSpan  ← resolveStubInternalSpan art "__stub_eqzero64"
  -- Append popBarrierWaitBytes + all 7 certified AVX-512 LeafKernels at 16-byte aligned offsets!
  let t0 := padPopNop16 art.encoded.text
  let barrierOff := t0.size
  let t1 := padPopNop16 (t0 ++ popBarrierWaitBytes)
  let copyOff := t1.size
  let t2 := padPopNop16 (t1 ++ goldilocks_copy_64row_zmm.emitBytes)
  let bcastOff := t2.size
  let t3 := padPopNop16 (t2 ++ goldilocks_bcast_64row_zmm.emitBytes)
  let addOff := t3.size
  let t4 := padPopNop16 (t3 ++ goldilocks_add_64row_zmm.emitBytes)
  let subOff := t4.size
  let t5 := padPopNop16 (t4 ++ goldilocks_sub_64row_zmm.emitBytes)
  let mulOff := t5.size
  let t6 := padPopNop16 (t5 ++ goldilocks_mul_32row_zmm.emitBytes)
  let selOff := t6.size
  let t7 := padPopNop16 (t6 ++ goldilocks_select_64row_zmm.emitBytes)
  let eqzOff := t7.size
  let t8 := t7 ++ goldilocks_eqzero_64row_zmm.emitBytes
  -- Patch all 8 trampoline stubs with 1-cycle `jmp rel32` straight into the appended kernels!
  let finalText :=
    patchStubJmp (patchStubJmp (patchStubJmp (patchStubJmp
      (patchStubJmp (patchStubJmp (patchStubJmp (patchStubJmp t8
        barSpan.1 barSpan.2 barrierOff)
        cpSpan.1  cpSpan.2  copyOff)
        bcSpan.1  bcSpan.2  bcastOff)
        adSpan.1  adSpan.2  addOff)
        sbSpan.1  sbSpan.2  subOff)
        mlSpan.1  mlSpan.2  mulOff)
        slSpan.1  slSpan.2  selOff)
        ezSpan.1  ezSpan.2  eqzOff
  let rodata := encodePopRodata plan inp
  let blockOffsets : Array Nat :=
    #[initOff, entryOff, barrierOff, copyOff, bcastOff, addOff, subOff, mulOff, selOff, eqzOff]
  let exportsList : List (String × UInt32) :=
    [ ("pop_entry", 1),
      ("pop_barrier_wait", 2),
      ("goldilocks_copy_64row_zmm", 3),
      ("goldilocks_bcast_64row_zmm", 4),
      ("goldilocks_add_64row_zmm", 5),
      ("goldilocks_sub_64row_zmm", 6),
      ("goldilocks_mul_32row_zmm", 7),
      ("goldilocks_select_64row_zmm", 8),
      ("goldilocks_eqzero_64row_zmm", 9) ]
  let objInput : ELF.Input := {
    encoded := { text := finalText, blockOffsets, relocations := #[] }
    entryBlock := 0
    exportName := "cx_init"
    exports := exportsList
    provenance := populateProvenance
    rodata := some rodata
    rodataExports := [{ name := "aiur_populate_rodata", offset := 0, size := rodata.size }]
  }
  let objCert ← (ELF.writeChecked objInput).mapError fun e => s!"ELF.writeChecked failed: {reprStr e}"
  let proverConfig := cfg.toProverConfig
  let proverCert ← (IxCC.X86.Exe.Thread.ProverShell.writeChecked (mkPopulateProverInput proverConfig objCert.bytes)).mapError
    Exe.Error.render
  let coreBytes := proverCert.checked.bytes
  let unifiedCert := mkPopulateUnifiedCert proverConfig.layout.stack coreBytes
  let e909Bytes := encodeUnifiedV1 unifiedCert
  match hTr : Exe.Cert.attachTrailer coreBytes e909Bytes with
  | .error e => .error s!"attachTrailer failed: {e.render}"
  | .ok fullElfBytes =>
      let avx512KernelOffsets : List (String × Nat) :=
        [ ("goldilocks_copy_64row_zmm", copyOff),
          ("goldilocks_bcast_64row_zmm", bcastOff),
          ("goldilocks_add_64row_zmm", addOff),
          ("goldilocks_sub_64row_zmm", subOff),
          ("goldilocks_mul_32row_zmm", mulOff),
          ("goldilocks_select_64row_zmm", selOff),
          ("goldilocks_eqzero_64row_zmm", eqzOff) ]
      .ok (lirProg, {
        proverConfig, objInput, hObjProv := rfl, objCert, proverCert,
        coreBytes, hCoreDef := rfl,
        unifiedCert, hCertDef := rfl,
        e909Bytes, hE909Def := rfl,
        fullElfBytes, hTrailer := hTr,
        textBytes := finalText, rodataBytes := rodata,
        barrierOff, avx512KernelOffsets
      })

end IxCCAiurNative
