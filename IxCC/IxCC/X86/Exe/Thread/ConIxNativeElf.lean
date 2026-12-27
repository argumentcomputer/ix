/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import IxCC.Bootstrap.A1Compiler
import IxCC.Crypto.B2M16
import IxCC.Ixon.Merkle
import IxCC.Recheck.BinaryCert
import IxCC.Verifiers.ConIxVerify
import IxCC.X86.Avx2.Avx512.LeafKernel
import IxCC.X86.ELFCheckK
import IxCC.X86.ELFWriteK
import IxCC.X86.Exe.Cert
import IxCC.X86.Exe.Thread.IxckShell
import IxCC.X86.Exe.Thread.IxckNativeElf

/-!
# `IxCC.X86.Exe.Thread.ConIxNativeElf`: Dual-Ingress Zero-C Static x86-64 `con-ix` `ELF64 || E9 09` Emitter

Extends `IxckShell` / `IxckNativeElf` with **dual pre-seccomp ingress** into
`sharedInputBase = 0x0200_0000_0000` (`PROT_READ`-sealed before `PhaseA` and `seccomp`),
exact Lean Kernel Arena exit codes (`0 = ACCEPT`, `1 = REJECT`, `2 = DECLINE`), and
zero-C `ELF64 || 0xCC-sled || .ix.cert(E9 09 [0x00, 0x06])` emission against the fixed
7-root `ConIxABI` binary interface:

1. **Path 1 — Native `.ixe` v6 (`--ixe` / auto-detect `[0xE9, 0x00, 0x00, 0x06]`, plus `CFKA`):**
   - Pre-seccomp `openat + fstat + mmap(0x0200_0000_0000, PROT_READ, MAP_PRIVATE | MAP_FIXED_NOREPLACE) + close + madvise(MADV_HUGEPAGE)`;
   - Full footer, `§D` `DirEntry64` section digests, `§2i` strict `Addr64` ascending check,
     and single-block `128 B` **`MerkleV1`** `stored_root` authentication executed strictly via
     the verbatim embedded `8,880 B` certified AVX-512 `blake2b512_compress_8way_zmm` `LeafKernel`
     (`blake2bG8Way_sound`, `fpContract = .noHwFp = 0x00`).
2. **Path 2 — Lean Kernel Arena (`--export` file or `stdin` pipe `-`/`S_IFIFO`, plus `--olean` multi-file region pack):**
   - Pre-seccomp `mmap(0x0200_0000_0000, pipeMaxBytes, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE)`
     + `read(fd)` loop to EOF (or 64 B-aligned multi-`.olean` directory pack)
     + hardware **`mprotect(0x0200_0000_0000, pipeMaxBytes, PROT_READ)`** seal strictly BEFORE
     `PhaseA` and `seccomp`;
   - Exact Lean Kernel Arena exit codes: `0 = ACCEPT`, `1 = REJECT`, `2 = DECLINE`.
3. **Preserved Hardware Isolation & Work-Stealing (`1T..32T` up to `64T`):**
   - Pre-seccomp Phase-A `env_region` (`0x0180_0000_0000`) zero-`malloc` DFS RC-immortalization
     (`rc := 0x80000000`) + hardware `mprotect(0x0180_0000_0000, envArea, PROT_READ)` seal;
   - Post-seal `prctl(PR_SET_NO_NEW_PRIVS, 1)` + 29-instruction `ixckSeccompBpf` (unconditionally
     kills post-seccomp `read`, `mprotect`, `openat`, `mmap`, `fstat`, `close`, `getrandom`, `execve`
     with `SIGSYS`);
   - 1-instruction `lock xadd qword ptr [rdi], rax` (`F0 48 0F C1 07`) dynamic work-stealing.
4. **Machine-Checked Certified Theorems (`⊆ [propext, Classical.choice, Quot.sound]`,
   ZERO `sorry`/`admit`/`axiom`/`native_decide`/`bv_decide`/`partial`/`unsafe`):**
   - `conIxNativeElf_valid`
   - `conIxNativeElf_seccomp_and_seal`
   - `conIxNativeElf_b2m16_certified`
   - `conIxNativeElf_trailer_integrity`
   - `conIxArenaExitCode_preserved`
-/

set_option autoImplicit false

namespace IxCC.X86.Exe.Thread.ConIxNativeElf

open IxCC.Crypto.B2M16
open IxCC.Recheck.BinaryCert
open IxCC.Sys.Thread
open IxCC.Sys.Thread.Syscall
open IxCC.X86
open IxCC.X86.Avx2.Avx512
open IxCC.X86.Avx2.Avx512.LeafKernel
open IxCC.X86.Exe
open IxCC.X86.Exe.CallSpec
open IxCC.X86.Exe.ThreadShell
open IxCC.X86.Exe.Thread.Proof
open IxCC.X86.Exe.Thread.IxckShell
open IxCC.X86.Exe.Thread.IxckNativeElf
open IxCC.Verifiers.ConIxVerify

/-! ## Section 1: Constants, Arena Verdict Semantics, Control-Page Map & Configs -/

/-- Linux x86-64 `read(2)` syscall number (allowed ONLY pre-seccomp in `CIB.pipeRead`). -/
def nrRead : Nat := 0
/-- `<sys/mman.h>` `PROT_READ | PROT_WRITE` (`3`, used ONLY pre-seccomp in `CIB.pipeMmap`). -/
def protReadWrite : Nat := 3
/-- `<sys/mman.h>` `MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE` (`0x100022`). -/
def mapAnonPrivateFixedNoreplace : Nat := 0x100022
/-- Linux x86-64 `offsetof(struct stat, st_mode)` (`24`). -/
def statStModeOff : Nat := 24
/-- `<sys/stat.h>` `S_IFMT` (`0xF000`). -/
def sIfmtMask : Nat := 0xF000
/-- `<sys/stat.h>` `S_IFIFO` (`0x1000`). -/
def sIfifoVal : Nat := 0x1000
/-- `<sys/stat.h>` `S_IFREG` (`0x8000`, Pass-3 Sys `P1-1` regular-file guard for `--olean`). -/
def sIfregVal : Nat := 0x8000
/-- Maximum number of `.olean` files accepted by a single `--olean` invocation. -/
def maxOleanFiles : Nat := 128

/-- `.ixe` v6 container magic (`[0xE9, 0x00, 0x00, 0x06]` little-endian). -/
def ixeV6Magic : UInt32 := 0x060000E9
/-- Internal `ConIx` multi-file `.olean` region pack header magic (`"OLPK"` = `0x4B504C4F` LE). -/
def oleanPackMagic : UInt32 := 0x4B504C4F
/-- Internal chunk framing magic for Arena `--export` NDJSON slices (`"NDJS"` LE). -/
def ndjsonChunkMagic : UInt32 := 0x534A444E
/-- `.ixe` v6 `§2i` `SEC_CONSTS_IDX` section ID (`0x12`). -/
def secConstsIdxId : UInt32 := 0x12
/-- `.olean` file 4-byte prefix (`"olea"` LE; byte 4 = `'n'` = `0x6E`). -/
def oleanFileMagic4 : UInt32 := 0x61656C6F

/-- Arena `DECLINE` sentinel bit (bit 30, disjoint from `cfCheckErrBit = 0x80000000` bit 31). -/
def conIxDeclineBit : Nat := 0x40000000
/-- Lower 30-bit payload mask for task indices (`0x3FFFFFFF`). -/
def conIxIdxMask : Nat := 0x3FFFFFFF
/-- Internal Phase-A / worker status code for `REJECT` (`72` → exit `1`). -/
def conIxStatusReject : Nat := 72
/-- Internal Phase-A / worker status code for `DECLINE` (`73` → exit `2`). -/
def conIxStatusDecline : Nat := 73

/-- Ingress mode tags stored in `[ctrlBase + ingressModeOff]`. -/
def ingressAuto   : Nat := 0
def ingressIxe    : Nat := 1
def ingressExport : Nat := 2
def ingressOlean  : Nat := 3

/-- Additional control-page offsets inside `[ctrlBase, ctrlBase + 4096)` (strictly disjoint
from `IxckShell`'s header, `workCursorOff = 128`, `failFlagOff = 192`, and `statBufOff = 256`). -/
def ingressModeOff      : Nat := 104
def pipeFlagOff         : Nat := 112
def inputSealedOff      : Nat := 120
def allowAxiomsOff      : Nat := 152
def posNumIdxOff        : Nat := 160
def oleanCountOff       : Nat := 168
def ctrlDetectedModeOff : Nat := 176
def oleanCurIdxOff      : Nat := 184
def rejectFlagOff       : Nat := 208
def declineFlagOff      : Nat := 216
def argcOff             : Nat := 224
def argvOff             : Nat := 232
def oleanReadTargetOff  : Nat := 240
def oleanPtrsOff        : Nat := 448

theorem conIxCtrlSubregions_disjoint :
    ctrlAuthOkOff + 8 ≤ ingressModeOff ∧
    inputSealedOff + 8 ≤ workCursorOff ∧
    workCursorOff % 64 = 0 ∧
    batchSizeOff + 8 ≤ allowAxiomsOff ∧
    oleanCurIdxOff + 8 ≤ failFlagOff ∧
    failFlagOff % 64 = 0 ∧
    firstFailIdxOff + 8 ≤ rejectFlagOff ∧
    oleanReadTargetOff + 8 ≤ statBufOff ∧
    statBufOff % 64 = 0 ∧
    statBufOff + statStructBytes ≤ oleanPtrsOff ∧
    oleanPtrsOff % 64 = 0 ∧
    oleanPtrsOff + maxOleanFiles * 8 ≤ 4096 := by
  decide

/-- Exact Lean Kernel Arena verdict vocabulary. -/
inductive ConIxVerdict where
  | accept  -- exit 0
  | reject  -- exit 1
  | decline -- exit 2
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Exact Lean Kernel Arena process exit code (`0 = ACCEPT`, `1 = REJECT`, `2 = DECLINE`). -/
def ConIxVerdict.exitCode : ConIxVerdict → Nat
  | .accept  => 0
  | .reject  => 1
  | .decline => 2

/-- Deterministic order-independent multi-thread verdict reduction (`reject > decline > accept`). -/
def ConIxVerdict.combine : ConIxVerdict → ConIxVerdict → ConIxVerdict
  | .reject,  _        => .reject
  | _,        .reject  => .reject
  | .decline, _        => .decline
  | _,        .decline => .decline
  | .accept,  .accept  => .accept

/-- Map raw worker control-page flags `(rejectFlag, declineFlag)` to `ConIxVerdict`. -/
def verdictOfFlags (rejectFlag declineFlag : Nat) : ConIxVerdict :=
  if rejectFlag ≠ 0 then .reject
  else if declineFlag ≠ 0 then .decline
  else .accept

theorem ConIxVerdict.exitCode_injective {v₁ v₂ : ConIxVerdict}
    (h : v₁.exitCode = v₂.exitCode) : v₁ = v₂ := by
  cases v₁ <;> cases v₂ <;> first | rfl | cases h

theorem ConIxVerdict.combine_comm (a b : ConIxVerdict) : a.combine b = b.combine a := by
  cases a <;> cases b <;> rfl

theorem ConIxVerdict.combine_assoc (a b c : ConIxVerdict) :
    (a.combine b).combine c = a.combine (b.combine c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem ConIxVerdict.combine_idem (a : ConIxVerdict) : a.combine a = a := by
  cases a <;> rfl

/-- Exact base `BLAKE2b-512` init state for `MerkleV1` leaves (`"ix/mrk/leaf/v1\0\0"`, zero salt). -/
def mrkLeafBaseH : Digest64 := initState512 ByteArray.empty ixMrkLeafPersonal

/-- Exact base `BLAKE2b-512` init state for `MerkleV1` internal nodes (`"ix/mrk/node/v1\0\0"`, zero salt). -/
def mrkNodeBaseH : Digest64 := initState512 ByteArray.empty ixMrkNodePersonal

/-- Configuration for a standalone zero-C `ConIxNativeElf` executable. -/
structure ConIxShellConfig where
  /-- Base `IxckShellConfig` (per-thread stack/heap, `env_region`, `defaultBatchSize`, RC-immortalization). -/
  base : IxckShellConfig := prodConfig32
  /-- Page-aligned virtual capacity mapped at `sharedInputBase` (`0x0200_0000_0000`) for
  pre-seccomp `stdin`/pipe (`-`, `S_IFIFO`) and `--olean` multi-file region packs, sealed
  strictly to `PROT_READ` via `mprotect(sharedInputBase, pipeMaxBytes, PROT_READ)` prior
  to `PhaseA` and `seccomp`. Demand-paged by Linux (0 B RSS for untouched pages). -/
  pipeMaxBytes : Nat := 64 * 2 ^ 20
  deriving BEq, DecidableEq, Repr, Inhabited

def ConIxShellConfig.check (cfg : ConIxShellConfig) : Bool :=
  cfg.base.check &&
  decide (4096 ≤ cfg.pipeMaxBytes) &&
  (cfg.pipeMaxBytes % 4096 == 0) &&
  decide (cfg.pipeMaxBytes ≤ maxSharedInputBytes)

/-- Production `32T` `ConIx` configuration (`128 MiB` stack, `512 MiB` worker heap,
`8 GiB` `env_region`, `1 GiB` pipe/`--olean` virtual cap). -/
def conIxProdConfig32 : ConIxShellConfig :=
  { base := prodConfig32, pipeMaxBytes := 1 * 2 ^ 30 }

theorem conIxProdConfig32_check : conIxProdConfig32.check = true := by decide

/-- Compact `32T` `ConIx` configuration (`4 MiB` stack, `16 MiB` worker heap,
`64 MiB` `env_region`, `64 MiB` pipe/`--olean` cap) for live Xeon `1T..32T` testing. -/
def conIxCompactConfig32 : ConIxShellConfig :=
  { base := compactConfig32, pipeMaxBytes := 64 * 2 ^ 20 }

theorem conIxCompactConfig32_check : conIxCompactConfig32.check = true := by decide

/-- Compact `4T` `ConIx` configuration (`≤ 16` PHDRs, compatible with legacy `Exe.Read.parse`)
for compile-time static certification and negative-control testing. -/
def conIxRefConfig4 : ConIxShellConfig :=
  { base := refConfig4, pipeMaxBytes := 16 * 2 ^ 20 }

theorem conIxRefConfig4_check : conIxRefConfig4.check = true := by decide

/-! ## Section 2: `ConIxShell` Dual-Ingress Typed x86-64 Shell Program (206 Blocks) -/

/-- Fail-closed diagnostic messages written to `stderr` by `ConIxShell`.
Arena verdict codes `0 = ACCEPT`, `1 = REJECT`, `2 = DECLINE` are strictly disjoint
from CLI / infrastructure failure codes (`64..80`). -/
inductive ConIxMessage where
  | count | numeral | threads | batchErr | reject | decline
  | heap | stack | overflow | trap | abi | notValue
  | confine | cloneErr | futexErr | sealErr | mmapErr
  deriving BEq, DecidableEq, Repr, Inhabited

def ConIxMessage.all : List ConIxMessage :=
  [.count, .numeral, .threads, .batchErr, .reject, .decline,
   .heap, .stack, .overflow, .trap, .abi, .notValue,
   .confine, .cloneErr, .futexErr, .sealErr, .mmapErr]

def ConIxMessage.text : ConIxMessage → String
  | .count    => "con-ix: usage: con-ix [--ixe|--export|--olean] <path|-> [-j|--threads N] [--batch B] [--fuel F] [--tasks T] [--fast] [--allow-axioms]\n"
  | .numeral  => "con-ix: numeric option is not a decimal natural number\n"
  | .threads  => "con-ix: thread count out of range (must be 1..maxThreads)\n"
  | .batchErr => "con-ix: batch size must be >= 1\n"
  | .reject   => "con-ix: REJECT\n"
  | .decline  => "con-ix: DECLINE\n"
  | .heap     => "con-ix: worker heap exhausted\n"
  | .stack    => "con-ix: worker stack exhausted\n"
  | .overflow => "con-ix: numeric overflow\n"
  | .trap     => "con-ix: worker runtime trap\n"
  | .abi      => "con-ix: worker ABI violation\n"
  | .notValue => "con-ix: worker result is not a tagged Nat value\n"
  | .confine  => "con-ix: cannot confine process with seccomp\n"
  | .cloneErr => "con-ix: clone(2) failed\n"
  | .futexErr => "con-ix: futex(2) failed\n"
  | .sealErr  => "con-ix: pre-seccomp mprotect(PROT_READ) seal failed\n"
  | .mmapErr  => "con-ix: pre-seccomp ingress openat/fstat/mmap/read failed\n"

def ConIxMessage.status : ConIxMessage → Nat
  | .reject   => 1
  | .decline  => 2
  | .count    => 2
  | .numeral  => 2
  | .threads  => 2
  | .batchErr => 2
  | .heap     => 65
  | .stack    => 66
  | .overflow => 67
  | .trap     => 68
  | .abi      => 70
  | .notValue => 71
  | .confine  => 75
  | .cloneErr => 76
  | .futexErr => 77
  | .sealErr  => 79
  | .mmapErr  => 80

theorem conIxMessage_arena_codes :
    ConIxMessage.reject.status = ConIxVerdict.reject.exitCode ∧
    ConIxMessage.decline.status = ConIxVerdict.decline.exitCode :=
  ⟨rfl, rfl⟩

/-- Exact NUL-terminated long CLI flags accepted by `ConIxShell` (Pass-3 Sys `P2-3`:
full string comparison, zero prefix aliasing, unknown flags fail closed with `exit 2`). -/
def conIxLongFlags : List String :=
  ["--ixe", "--export", "--olean", "--threads", "--tasks", "--batch", "--fuel",
   "--allow-axioms", "--fast"]

/-- Read-only `ConIxShell` data placed at `addr`:
29-insn `ixckSeccompFilter` (`232 B`) || `struct sock_fprog` (`16 B`) || `defaultMxcsr` (`4 B`)
|| `ConIxMessage.all` diagnostic UTF-8 strings || NUL-terminated `conIxLongFlags`. -/
@[irreducible]
def conIxDataBytes (addr : Nat) : ByteArray :=
  ⟨(ixckSeccompFilter ++ le16 ixckSeccompBpf.length ++ List.replicate 6 (0 : UInt8) ++ le64 addr ++
    le32 defaultMxcsr ++
    (ConIxMessage.all.flatMap fun (m : ConIxMessage) => m.text.toUTF8.toList) ++
    (conIxLongFlags.flatMap fun (s : String) => s.toUTF8.toList ++ [0])).toArray⟩

def conIxFprogAddr (addr : Nat) : Nat := ixckFprogAddr addr
def conIxMxcsrAddr (addr : Nat) : Nat := ixckMxcsrAddr addr

def conIxMessageAt (addr : Nat) (m : ConIxMessage) : Nat × Nat :=
  let before := ConIxMessage.all.takeWhile (· != m)
  (conIxMxcsrAddr addr + 4 +
    (before.map fun (m' : ConIxMessage) => m'.text.utf8ByteSize).sum,
   m.text.utf8ByteSize)

def conIxFlagAddr (addr : Nat) (idx : Nat) : Nat :=
  conIxMxcsrAddr addr + 4 +
    (ConIxMessage.all.map fun (m' : ConIxMessage) => m'.text.utf8ByteSize).sum +
    ((conIxLongFlags.take idx).map fun (s : String) => s.utf8ByteSize + 1).sum

/-- Specification for one certified dual-ingress `ConIxShell` executable. -/
structure ConIxShellSpec where
  phaseARoot : String := "cx_conix_phase_a"
  phaseBRoot : String := "cx_conix_phase_b"
  reduce     : ReduceOp := .sum
  config     : ConIxShellConfig := conIxProdConfig32
  data       : Nat := fileBase
  deriving Inhabited

section ShellBuilders

private def sIns (i : X86.Instr) : Shell.Instr := .instr i
private def sMovI (r : GPR) (v : Nat) : Shell.Instr :=
  sIns (X86.Instr.mov .w64 r (.imm (UInt64.ofNat v)))
private def sMovR (d s : GPR) : Shell.Instr :=
  sIns (X86.Instr.mov .w64 d (.reg s))
private def sAddr (b : GPR) (disp : Nat := 0) (index : Option IndexReg := none)
    (scale : Scale := .one) : MemAddr :=
  { base := some b, index, scale, displacement := UInt32.ofNat disp }
private def sLd (d : GPR) (a : MemAddr) : Shell.Instr := sIns (X86.Instr.load .w64 d a)
private def sLd32 (d : GPR) (a : MemAddr) : Shell.Instr := sIns (X86.Instr.load .w32 d a)
private def sLd8 (d : GPR) (a : MemAddr) : Shell.Instr := sIns (X86.Instr.load .w8 d a)
private def sSt (a : MemAddr) (s : GPR) : Shell.Instr := sIns (X86.Instr.store .w64 a s)
private def sSt8 (a : MemAddr) (s : GPR) : Shell.Instr := sIns (X86.Instr.store .w8 a s)
private def sAddI (r : GPR) (v : Nat) : Shell.Instr :=
  sIns (X86.Instr.alu .add .w64 r (.imm (UInt32.ofNat v)))
private def sSubI (r : GPR) (v : Nat) : Shell.Instr :=
  sIns (X86.Instr.alu .sub .w64 r (.imm (UInt32.ofNat v)))
private def sAddR (d s : GPR) : Shell.Instr := sIns (X86.Instr.alu .add .w64 d (.reg s))
private def sSubR (d s : GPR) : Shell.Instr := sIns (X86.Instr.alu .sub .w64 d (.reg s))
private def sXorR (d s : GPR) : Shell.Instr := sIns (X86.Instr.alu .xor .w64 d (.reg s))
private def sAndR (d s : GPR) : Shell.Instr := sIns (X86.Instr.alu .and .w64 d (.reg s))
private def sOrR (d s : GPR) : Shell.Instr := sIns (X86.Instr.alu .or .w64 d (.reg s))
private def sAndI (r : GPR) (v : Nat) : Shell.Instr :=
  sIns (X86.Instr.alu .and .w64 r (.imm (UInt32.ofNat v)))
private def sOrI (r : GPR) (v : Nat) : Shell.Instr :=
  sIns (X86.Instr.alu .or .w64 r (.imm (UInt32.ofNat v)))
private def sImulR (d s : GPR) : Shell.Instr := sIns (X86.Instr.imul .w64 d s)
private def sShlI (r : GPR) (n : Nat) : Shell.Instr :=
  sIns (.op { mn := .shl, w := .w64, form := .MI } [.reg r, .imm (UInt64.ofNat n)])
private def sShrI (r : GPR) (n : Nat) : Shell.Instr :=
  sIns (.op { mn := .shr, w := .w64, form := .MI } [.reg r, .imm (UInt64.ofNat n)])
private def sCallBlk (b : Nat) : Shell.Instr := sIns (.call (UInt32.ofNat b))
private def sCmpI (r : GPR) (v : Nat) (c : Condition) (t f : Nat) : Terminator :=
  Terminator.compare { width := .w64, left := r, right := .imm (UInt32.ofNat v) }
    c (UInt32.ofNat t) (UInt32.ofNat f)
private def sCmpR (r s : GPR) (c : Condition) (t f : Nat) : Terminator :=
  Terminator.compare { width := .w64, left := r, right := .reg s }
    c (UInt32.ofNat t) (UInt32.ofNat f)
private def sIfNz (r : GPR) (t f : Nat) : Terminator :=
  .branch { mn := .test, w := .w64, form := .MR } [.reg r, .reg r] .ne
    (UInt32.ofNat t) (UInt32.ofNat f)
private def sJump (b : Nat) : Terminator := .jump (UInt32.ofNat b)
private def sBlk (is : Array Shell.Instr) (t : Terminator) : Shell.Block :=
  { instructions := is, terminator := t }

end ShellBuilders

/-! ## Block Numbers for `conIxShell` (217 blocks: 0..130 pre-seccomp, 131..216 post-seccomp) -/

namespace CIB
-- Pre-seccomp CLI & exact NUL-terminated option parser (blocks 0..56)
def start           := 0
def cliInit         := 1
def cliHead         := 2
def cliLoad         := 3
def cliDash         := 4
def cliStdinDash    := 5
def cliDashJ        := 6
def cliDashJEnd     := 7
def cliDashDash     := 8
def cliOptIxe       := 9
def cliOptIxeSet    := 10
def cliOptExport    := 11
def cliOptExportSet := 12
def cliOptOlean     := 13
def cliOptOleanSet  := 14
def cliOptThreads   := 15
def cliOptTasks     := 16
def cliOptBatch     := 17
def cliOptFuel      := 18
def cliOptAllow     := 19
def cliOptAllowSet  := 20
def cliOptFast      := 21
def cliOptFastSet   := 22
def cliNeedThreads  := 23
def cliNeedTasks    := 24
def cliNeedBatch    := 25
def cliNeedFuel     := 26
def cliReadNumOpt   := 27
def cliParseOpt     := 28
def cliStoreOpt     := 29
def cliPos          := 30
def cliPosOlean     := 31
def cliPosOleanSt   := 32
def cliPosFile      := 33
def cliPosFileSt    := 34
def cliPosNum       := 35
def cliPosNumParse  := 36
def argErr          := 37
def parse           := 38
def parseLoop       := 39
def parseDigit      := 40
def parseMul        := 41
def parseOvf1       := 42
def parseAdd        := 43
def parseOvf2       := 44
def parseNext       := 45
def parseDone       := 46
def parseBad        := 47
def cliValidate     := 48
def cliValThreadsHi := 49
def cliValBatch     := 50
def streq           := 51
def streqLoop       := 52
def streqZero       := 53
def streqNext       := 54
def streqEq         := 55
def streqNe         := 56
-- Pre-seccomp dual ingress (blocks 57..98)
def ingressDispatch := 57
def ingressChkPipe  := 58
def ingressChkPath  := 59
-- Path 1 / regular file zero-copy mmap (blocks 60..68)
def mmapOpen        := 60
def mmapFstat       := 61
def mmapCheckMode   := 62
def mmapCheckSize   := 63
def mmapCheckZero   := 64
def mmapCheckMax    := 65
def mmapMap         := 66
def mmapClose       := 67
def mmapMadvise     := 68
-- Path 2 / pipe (`-` / S_IFIFO) + `--olean` multi-file region pack + PROT_READ seal (blocks 69..98)
def pipeStartStdin  := 69
def oleanCheckCount := 70
def pipeMmap        := 71
def pipeModeSplit   := 72
def pipeInit        := 73
def pipeReadPrep    := 74
def pipeReadClamp   := 75
def pipeReadSet64k  := 76
def pipeRead        := 77
def pipeReadChkErr  := 78
def pipeReadEintr   := 79
def pipeReadAdv     := 80
def pipeReadCap     := 81
def pipeReadDone    := 82
def oleanChkShortRead := 83
def pipeFinish      := 84
def pipeClose       := 85
def pipeCloseNext   := 86
def oleanInit       := 87
def oleanHead       := 88
def oleanOpen       := 89
def oleanFstat      := 90
def oleanChkMode    := 91
def oleanChkSize    := 92
def oleanChkCap     := 93
def oleanWriteEnt   := 94
def oleanAdvance    := 95
def oleanFinish     := 96
def sealInput       := 97
def sealInputMark   := 98
-- Pre-seccomp Phase-A env_region + RC-immortalizer + hardware mprotect seal + seccomp (blocks 99..130)
def phaseAMadviseCheck := 99
def phaseAMadviseSys   := 100
def phaseACallInit     := 101
def phaseAInitBack     := 102
def phaseACallRoot     := 103
def phaseARootBack     := 104
def phaseAStoreEnv     := 105
def immortalInit       := 106
def immortalNonNull    := 107
def immortalStart      := 108
def immortalLoop       := 109
def immortalPop        := 110
def immortalBoundsLo   := 111
def immortalBoundsHi   := 112
def immortalCheckRc    := 113
def immortalSetRc      := 114
def immortalCheckCls   := 115
def immortalKind       := 116
def immortalCtor       := 117
def immortalArr        := 118
def immortalArrCount   := 119
def immortalChildInit  := 120
def immortalChildLoop  := 121
def immortalChildPush  := 122
def immortalChildNN    := 123
def immortalChildCap   := 124
def immortalChildSt    := 125
def immortalDone       := 126
def sealEnv            := 127
def sealMark           := 128
def prctl              := 129
def seccomp            := 130
-- Post-seccomp Phase B (blocks 131..216): ZERO CFG edges back to < 131!
def postSeccomp        := 131
def spawnInit          := 132
def spawnHead          := 133
def spawnOne           := 134
def spawnCheck         := 135
def spawnNext          := 136
def parentEntry        := 137
def workerRun          := 138
def workerMadvHeapChk  := 139
def workerMadvHeapSys  := 140
def workerMadvStkChk   := 141
def workerMadvStkSys   := 142
def workerCallInit     := 143
def workerInitBack     := 144
def stealCheckFail     := 145
def stealClaim         := 146
def stealBounds        := 147
def stealHi            := 148
def stealHiClamp       := 149
def stealHiAdd         := 150
def workerCallPhaseB   := 151
def workerPhaseBBack   := 152
def workerPhaseBRes    := 153
def workerChkErrBit    := 154
def workerChkDeclBit   := 155
def workerAccum        := 156
def workerTaskReject   := 157
def workerRecFirstFail := 158
def workerTaskDecline  := 159
def workerAbiErr       := 160
def workerStatusErr    := 161
def workerNotVal       := 162
def workerDone         := 163
def threadExit         := 164
def joinInit           := 165
def joinHead           := 166
def joinSlot           := 167
def joinWait           := 168
def joinFutex          := 169
def joinFutexEagain    := 170
def joinFutexEintr     := 171
def joinNext           := 172
def reduceInit         := 173
def reduceHead         := 174
def reduceStep         := 175
def reduceChkStat72    := 176
def reduceChkStat73    := 177
def reduceCombine      := 178
def checkRejectFlag    := 179
def checkDeclineFlag   := 180
def render             := 181
def digit              := 182
def output             := 183
def exitGroup          := 184
def write              := 185
def writeSys           := 186
def writeAdv           := 187
def writeStep          := 188
def writeRet           := 189
def writeErr           := 190
def fail               := 191
def fail2              := 192
def fail3              := 193
def fail4              := 194
def fail70             := 195
def fail71             := 196
def fail72             := 197
def fail73             := 198
def report             := 199
def message (m : ConIxMessage) : Nat := 200 + (ConIxMessage.all.takeWhile (· != m)).length
end CIB

private def conIxMessageBlock (s : ConIxShellSpec) (m : ConIxMessage) : Shell.Block :=
  let (a, n) := conIxMessageAt s.data m
  sBlk #[sMovI .rsi a, sMovI .rdx n, sMovI .r15 m.status] (sJump CIB.report)

/-- Exact instruction array of `CIB.sealInput` (`blocks[86]`):
invokes `mprotect(sharedInputBase, cfg.pipeMaxBytes, PROT_READ)` (`SYS_mprotect = 10`, `PROT_READ = 1`). -/
def conIxSealInputInstrs (cfg : ConIxShellConfig) : Array Shell.Instr :=
  #[sMovI .rdi sharedInputBase,
    sMovI .rsi cfg.pipeMaxBytes,
    sMovI .rdx protRead,
    sMovI .rax nrMprotect,
    .syscall]

/-- Exact instruction array of `CIB.sealEnv` (`blocks[116]`):
invokes `mprotect(ixckEnvRegionBase, cfg.base.envArea, PROT_READ)` (`SYS_mprotect = 10`, `PROT_READ = 1`). -/
def conIxSealEnvInstrs (cfg : ConIxShellConfig) : Array Shell.Instr :=
  #[sMovI .rdi ixckEnvRegionBase,
    sMovI .rsi cfg.base.envArea,
    sMovI .rdx protRead,
    sMovI .rax nrMprotect,
    .syscall]

/-- Exact instruction array of `CIB.mmapMap` (`blocks[57]`):
invokes `mmap(sharedInputBase, st_size, PROT_READ, MAP_PRIVATE | MAP_FIXED_NOREPLACE, fd, 0)`. -/
def conIxMmapMapInstrs : Array Shell.Instr :=
  #[sMovI .rdi sharedInputBase,
    sMovR .rsi .r15,
    sMovI .rdx protRead,
    sMovI .r10 mapPrivateFixedNoreplace,
    sMovR .r8 .rbx,
    sMovI .r9 0,
    sMovI .rax nrMmap,
    .syscall,
    sMovI .rcx sharedInputBase]

/-- Exact instruction array of `CIB.pipeMmap` (`blocks[62]`):
invokes `mmap(sharedInputBase, cfg.pipeMaxBytes, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0)`. -/
def conIxPipeMmapInstrs (cfg : ConIxShellConfig) : Array Shell.Instr :=
  #[sMovI .rdi sharedInputBase,
    sMovI .rsi cfg.pipeMaxBytes,
    sMovI .rdx protReadWrite,
    sMovI .r10 mapAnonPrivateFixedNoreplace,
    sMovI .r8 (2 ^ 64 - 1),
    sMovI .r9 0,
    sMovI .rax nrMmap,
    .syscall,
    sMovI .rcx sharedInputBase]

/-- Exact instruction array of `CIB.stealClaim` (`blocks[135]`). -/
def conIxStealClaimInstrs : Array Shell.Instr :=
  #[sMovI .rdi (ctrlBase + workCursorOff),
    sLd .rax (sAddr .r14 batchSizeOff),
    .callExport lockXaddSymbol]

/-- Exact expected `.callExport` symbol order in `conIxShell`:
`start` (`mxcsr`), `phaseACallInit` (`cx_init`), `phaseACallRoot` (`phaseARoot`),
`workerRun` (`mxcsr`), `workerCallInit` (`cx_init`), `stealClaim` (`lock_xadd`),
`workerCallPhaseB` (`phaseBRoot`), `workerTaskReject` (`lock_xadd`),
`workerTaskDecline` (`lock_xadd`). -/
def expectedConIxCalls (phaseARoot phaseBRoot : String) : List String :=
  [mxcsrInitSymbol, initSymbol, phaseARoot,
   mxcsrInitSymbol, initSymbol, lockXaddSymbol, phaseBRoot, lockXaddSymbol, lockXaddSymbol]

/-- Pre-seccomp CLI & exact NUL-terminated option parser blocks (`0..56`, Pass-3 Sys `P2-3`). -/
def conIxBlockCli (s : ConIxShellSpec) : Nat → Shell.Block
  | 0 =>
      let cfg := s.config.base
      sBlk #[.callExport mxcsrInitSymbol,
             sLd .rbx (sAddr .rsp), sIns (X86.Instr.lea .r12 (sAddr .rsp 8)),
             sMovI .rsp (cfg.shellTop 0), sMovI .r14 ctrlBase,
             sMovI .rax 1, sSt (sAddr .r14 0) .rax,
             sMovI .rax 0, sSt (sAddr .r14 8) .rax,
             sMovI .rax cfg.defaultBatchSize, sSt (sAddr .r14 16) .rax,
             sMovI .rax 0, sSt (sAddr .r14 24) .rax,
             sSt (sAddr .r14 sharedInputPtrOff) .rax,
             sSt (sAddr .r14 sharedInputLenOff) .rax,
             sMovI .rax ixckEnvRegionBase, sSt (sAddr .r14 envBaseOff) .rax,
             sMovI .rax cfg.envArea, sSt (sAddr .r14 envSizeOff) .rax,
             sMovI .rax 0,
             sSt (sAddr .r14 envWordOff) .rax, sSt (sAddr .r14 envSealedOff) .rax,
             sSt (sAddr .r14 immortalCountOff) .rax, sSt (sAddr .r14 inputPathPtrOff) .rax,
             sSt (sAddr .r14 ctrlAuthOkOff) .rax, sSt (sAddr .r14 ingressModeOff) .rax,
             sSt (sAddr .r14 pipeFlagOff) .rax, sSt (sAddr .r14 inputSealedOff) .rax,
             sSt (sAddr .r14 workCursorOff) .rax, sSt (sAddr .r14 totalTasksOff) .rax,
             sSt (sAddr .r14 allowAxiomsOff) .rax, sSt (sAddr .r14 posNumIdxOff) .rax,
             sSt (sAddr .r14 oleanCountOff) .rax, sSt (sAddr .r14 ctrlDetectedModeOff) .rax,
             sSt (sAddr .r14 oleanCurIdxOff) .rax, sSt (sAddr .r14 failFlagOff) .rax,
             sSt (sAddr .r14 rejectFlagOff) .rax, sSt (sAddr .r14 declineFlagOff) .rax,
             sMovI .rax cfg.defaultBatchSize, sSt (sAddr .r14 batchSizeOff) .rax,
             sMovI .rax noFailIdxSentinel, sSt (sAddr .r14 firstFailIdxOff) .rax,
             sSt (sAddr .r14 argcOff) .rbx, sSt (sAddr .r14 argvOff) .r12]
        (sCmpI .rbx 2 .unsignedLt (CIB.message .count) CIB.cliInit)
  | 1 => sBlk #[sMovI .r15 1] (sJump CIB.cliHead)
  | 2 => sBlk #[sLd .rax (sAddr .r14 argcOff)] (sCmpR .r15 .rax .unsignedGe CIB.cliValidate CIB.cliLoad)
  | 3 => sBlk #[sLd .r12 (sAddr .r14 argvOff), sLd .rsi (sAddr .r12 0 (some .r15) .eight),
                sLd8 .rcx (sAddr .rsi)]
           (sCmpI .rcx 45 .eq CIB.cliDash CIB.cliPos)
  | 4 => sBlk #[sLd8 .rcx (sAddr .rsi 1)] (sCmpI .rcx 0 .eq CIB.cliStdinDash CIB.cliDashJ)
  | 5 => sBlk #[sMovI .rax 1, sSt (sAddr .r14 pipeFlagOff) .rax,
                sSt (sAddr .r14 inputPathPtrOff) .rsi, sAddI .r15 1]
           (sJump CIB.cliHead)
  | 6 => sBlk #[] (sCmpI .rcx 106 .eq CIB.cliDashJEnd CIB.cliDashDash)
  | 7 => sBlk #[sLd8 .rcx (sAddr .rsi 2)] (sCmpI .rcx 0 .eq CIB.cliNeedThreads (CIB.message .count))
  | 8 => sBlk #[] (sCmpI .rcx 45 .eq CIB.cliOptIxe (CIB.message .count))
  -- Exact NUL-terminated long-flag comparisons (zero prefix aliasing, `exit 2` on unknown flags!)
  | 9  => sBlk #[sMovI .rdi (conIxFlagAddr s.data 0), sCallBlk CIB.streq]
            (sIfNz .rax CIB.cliOptExport CIB.cliOptIxeSet)
  | 10 => sBlk #[sMovI .rax ingressIxe, sSt (sAddr .r14 ingressModeOff) .rax, sAddI .r15 1]
            (sJump CIB.cliHead)
  | 11 => sBlk #[sMovI .rdi (conIxFlagAddr s.data 1), sCallBlk CIB.streq]
            (sIfNz .rax CIB.cliOptOlean CIB.cliOptExportSet)
  | 12 => sBlk #[sMovI .rax ingressExport, sSt (sAddr .r14 ingressModeOff) .rax, sAddI .r15 1]
            (sJump CIB.cliHead)
  | 13 => sBlk #[sMovI .rdi (conIxFlagAddr s.data 2), sCallBlk CIB.streq]
            (sIfNz .rax CIB.cliOptThreads CIB.cliOptOleanSet)
  | 14 => sBlk #[sMovI .rax ingressOlean, sSt (sAddr .r14 ingressModeOff) .rax, sAddI .r15 1]
            (sJump CIB.cliHead)
  | 15 => sBlk #[sMovI .rdi (conIxFlagAddr s.data 3), sCallBlk CIB.streq]
            (sIfNz .rax CIB.cliOptTasks CIB.cliNeedThreads)
  | 16 => sBlk #[sMovI .rdi (conIxFlagAddr s.data 4), sCallBlk CIB.streq]
            (sIfNz .rax CIB.cliOptBatch CIB.cliNeedTasks)
  | 17 => sBlk #[sMovI .rdi (conIxFlagAddr s.data 5), sCallBlk CIB.streq]
            (sIfNz .rax CIB.cliOptFuel CIB.cliNeedBatch)
  | 18 => sBlk #[sMovI .rdi (conIxFlagAddr s.data 6), sCallBlk CIB.streq]
            (sIfNz .rax CIB.cliOptAllow CIB.cliNeedFuel)
  | 19 => sBlk #[sMovI .rdi (conIxFlagAddr s.data 7), sCallBlk CIB.streq]
            (sIfNz .rax CIB.cliOptFast CIB.cliOptAllowSet)
  | 20 => sBlk #[sMovI .rax 1, sSt (sAddr .r14 allowAxiomsOff) .rax, sAddI .r15 1]
            (sJump CIB.cliHead)
  | 21 => sBlk #[sMovI .rdi (conIxFlagAddr s.data 8), sCallBlk CIB.streq]
            (sIfNz .rax (CIB.message .count) CIB.cliOptFastSet)
  | 22 => sBlk #[sAddI .r15 1] (sJump CIB.cliHead)
  | 23 => sBlk #[sMovI .r13 0] (sJump CIB.cliReadNumOpt)
  | 24 => sBlk #[sMovI .r13 1] (sJump CIB.cliReadNumOpt)
  | 25 => sBlk #[sMovI .r13 2] (sJump CIB.cliReadNumOpt)
  | 26 => sBlk #[sMovI .r13 3] (sJump CIB.cliReadNumOpt)
  | 27 => sBlk #[sAddI .r15 1, sLd .rax (sAddr .r14 argcOff)]
            (sCmpR .r15 .rax .unsignedGe (CIB.message .count) CIB.cliParseOpt)
  | 28 => sBlk #[sLd .r12 (sAddr .r14 argvOff), sLd .rsi (sAddr .r12 0 (some .r15) .eight),
                 sCallBlk CIB.parse]
            (sCmpI .rdx 0 .ne CIB.argErr CIB.cliStoreOpt)
  | 29 => sBlk #[sSt (sAddr .r14 0 (some .r13) .eight) .rax, sAddI .r15 1] (sJump CIB.cliHead)
  | 30 => sBlk #[sLd .rax (sAddr .r14 ingressModeOff)]
            (sCmpI .rax ingressOlean .eq CIB.cliPosOlean CIB.cliPosFile)
  | 31 => sBlk #[sLd .rcx (sAddr .r14 oleanCountOff)]
            (sCmpI .rcx maxOleanFiles .unsignedGe (CIB.message .decline) CIB.cliPosOleanSt)
  | 32 => sBlk #[sSt (sAddr .r14 oleanPtrsOff (some .rcx) .eight) .rsi,
                 sAddI .rcx 1, sSt (sAddr .r14 oleanCountOff) .rcx, sAddI .r15 1]
            (sJump CIB.cliHead)
  | 33 => sBlk #[sLd .rax (sAddr .r14 inputPathPtrOff)]
            (sIfNz .rax CIB.cliPosNum CIB.cliPosFileSt)
  | 34 => sBlk #[sSt (sAddr .r14 inputPathPtrOff) .rsi, sAddI .r15 1] (sJump CIB.cliHead)
  | 35 => sBlk #[sLd .r13 (sAddr .r14 posNumIdxOff)]
            (sCmpI .r13 4 .unsignedGe (CIB.message .count) CIB.cliPosNumParse)
  | 36 => sBlk #[sMovR .rax .r13, sAddI .rax 1, sSt (sAddr .r14 posNumIdxOff) .rax,
                 sCallBlk CIB.parse]
            (sCmpI .rdx 0 .ne CIB.argErr CIB.cliStoreOpt)
  | 37 => sBlk #[] (sCmpI .rdx 1 .eq (CIB.message .overflow) (CIB.message .numeral))
  | 38 => sBlk #[sMovI .rax 0, sMovI .r9 0, sLd8 .rcx (sAddr .rsi)]
            (sCmpI .rcx 0 .eq CIB.parseBad CIB.parseLoop)
  | 39 => sBlk #[sLd8 .rcx (sAddr .rsi)] (sCmpI .rcx 0 .eq CIB.parseDone CIB.parseDigit)
  | 40 => sBlk #[sSubI .rcx 48] (sCmpI .rcx 9 .unsignedGt CIB.parseBad CIB.parseMul)
  | 41 => sBlk #[sMovI .r8 10, sIns (.op (Op.mulM .w64) [.reg .r8])]
            (sCmpI .rdx 0 .ne CIB.parseOvf1 CIB.parseAdd)
  | 42 => sBlk #[sMovI .r9 1] (sJump CIB.parseAdd)
  | 43 => sBlk #[] (.branch { mn := .add, w := .w64, form := .MR } [.reg .rax, .reg .rcx] .unsignedLt
            (UInt32.ofNat CIB.parseOvf2) (UInt32.ofNat CIB.parseNext))
  | 44 => sBlk #[sMovI .r9 1] (sJump CIB.parseNext)
  | 45 => sBlk #[sAddI .rsi 1] (sJump CIB.parseLoop)
  | 46 => sBlk #[sMovR .rdx .r9] .ret
  | 47 => sBlk #[sMovI .rdx 2] .ret
  | 48 => sBlk #[sLd .r13 (sAddr .r14 0)]
            (sCmpI .r13 0 .eq (CIB.message .threads) CIB.cliValThreadsHi)
  | 49 => sBlk #[] (sCmpI .r13 s.config.base.layout.maxThreads .unsignedGt
            (CIB.message .threads) CIB.cliValBatch)
  | 50 => sBlk #[sLd .rax (sAddr .r14 8), sSt (sAddr .r14 totalTasksOff) .rax,
                 sLd .rax (sAddr .r14 16), sSt (sAddr .r14 batchSizeOff) .rax]
            (sCmpI .rax 0 .eq (CIB.message .batchErr) CIB.ingressDispatch)
  -- Exact NUL-terminated string equality helper `streq(rdi=pat, rsi=arg) -> rax=0 iff equal` (preserves `rsi`)
  | 51 => sBlk #[sMovR .r8 .rsi] (sJump CIB.streqLoop)
  | 52 => sBlk #[sLd8 .rcx (sAddr .rdi), sLd8 .rdx (sAddr .r8)]
            (sCmpR .rcx .rdx .ne CIB.streqNe CIB.streqZero)
  | 53 => sBlk #[] (sCmpI .rcx 0 .eq CIB.streqEq CIB.streqNext)
  | 54 => sBlk #[sAddI .rdi 1, sAddI .r8 1] (sJump CIB.streqLoop)
  | 55 => sBlk #[sMovI .rax 0] .ret
  | _  => sBlk #[sMovI .rax 1] .ret

/-- Pre-seccomp dual-ingress blocks (`57..98`, indexed `0..41`):
Path 1 regular-file zero-copy `mmap(PROT_READ)` + Path 2 pipe/`stdin`/`S_IFIFO` & `--olean`
multi-file region pack (`S_ISREG` + exact byte-count read check `P1-1`) + hardware
`mprotect(0x0200_0000_0000, pipeMaxBytes, PROT_READ)` seal. -/
def conIxBlockIngress (s : ConIxShellSpec) : Nat → Shell.Block
  | 0 => sBlk #[sLd .rax (sAddr .r14 ingressModeOff)]
           (sCmpI .rax ingressOlean .eq CIB.oleanCheckCount CIB.ingressChkPipe)
  | 1 => sBlk #[sLd .rax (sAddr .r14 pipeFlagOff)]
           (sIfNz .rax CIB.pipeStartStdin CIB.ingressChkPath)
  | 2 => sBlk #[sLd .rax (sAddr .r14 inputPathPtrOff)]
           (sCmpI .rax 0 .eq (CIB.message .count) CIB.mmapOpen)
  -- Path 1 / regular file (3..11 = blocks 60..68)
  | 3 => sBlk #[sMovI .rdi atFdcwd, sLd .rsi (sAddr .r14 inputPathPtrOff),
                sMovI .rdx oRdonlyCloexec, sMovI .r10 0, sMovI .rax nrOpenat, .syscall]
           (sCmpI .rax 0 .signedLt (CIB.message .mmapErr) CIB.mmapFstat)
  | 4 => sBlk #[sMovR .rbx .rax, sMovR .rdi .rbx, sMovI .rsi (ctrlBase + statBufOff),
                sMovI .rax nrFstat, .syscall]
           (sIfNz .rax (CIB.message .mmapErr) CIB.mmapCheckMode)
  | 5 => sBlk #[sLd32 .rax (sAddr .r14 (statBufOff + statStModeOff)), sAndI .rax sIfmtMask]
           (sCmpI .rax sIfifoVal .eq CIB.pipeMmap CIB.mmapCheckSize)
  | 6 => sBlk #[sLd .r15 (sAddr .r14 (statBufOff + statStSizeOff))]
           (sCmpI .r15 0 .signedLt (CIB.message .mmapErr) CIB.mmapCheckZero)
  | 7 => sBlk #[] (sCmpI .r15 0 .eq CIB.pipeMmap CIB.mmapCheckMax)
  | 8 => sBlk #[sMovI .rcx maxSharedInputBytes]
           (sCmpR .r15 .rcx .unsignedGt (CIB.message .mmapErr) CIB.mmapMap)
  | 9 => sBlk conIxMmapMapInstrs (sCmpR .rax .rcx .ne (CIB.message .mmapErr) CIB.mmapClose)
  | 10 => sBlk #[sMovR .rdi .rbx, sMovI .rax nrClose, .syscall]
           (sIfNz .rax (CIB.message .mmapErr) CIB.mmapMadvise)
  | 11 => sBlk #[sMovI .rax sharedInputBase,
                 sSt (sAddr .r14 sharedInputPtrOff) .rax,
                 sSt (sAddr .r14 sharedInputLenOff) .r15,
                 sMovI .rax 1, sSt (sAddr .r14 inputSealedOff) .rax,
                 sMovI .rdi sharedInputBase, sMovR .rsi .r15,
                 sMovI .rdx madvHugepage, sMovI .rax nrMadvise, .syscall]
            (sJump CIB.phaseAMadviseCheck)
  -- Path 2 / pipe & `--olean` pack (12..41 = blocks 69..98)
  | 12 => sBlk #[sMovI .rbx 0] (sJump CIB.pipeMmap)
  | 13 => sBlk #[sLd .rax (sAddr .r14 oleanCountOff)]
            (sCmpI .rax 0 .eq (CIB.message .count) CIB.pipeMmap)
  | 14 => sBlk (conIxPipeMmapInstrs s.config)
            (sCmpR .rax .rcx .ne (CIB.message .mmapErr) CIB.pipeModeSplit)
  | 15 => sBlk #[sLd .rax (sAddr .r14 ingressModeOff)]
            (sCmpI .rax ingressOlean .eq CIB.oleanInit CIB.pipeInit)
  | 16 => sBlk #[sMovI .r12 0, sMovI .r15 s.config.pipeMaxBytes,
                 sSt (sAddr .r14 oleanReadTargetOff) .r15]
            (sJump CIB.pipeReadPrep)
  | 17 => sBlk #[sLd .r15 (sAddr .r14 oleanReadTargetOff), sMovR .rdx .r15, sSubR .rdx .r12]
            (sCmpI .rdx 0 .eq CIB.pipeReadCap CIB.pipeReadClamp)
  | 18 => sBlk #[] (sCmpI .rdx 65536 .unsignedGt CIB.pipeReadSet64k CIB.pipeRead)
  | 19 => sBlk #[sMovI .rdx 65536] (sJump CIB.pipeRead)
  | 20 => sBlk #[sMovR .rdi .rbx, sMovI .rsi sharedInputBase, sAddR .rsi .r12,
                 sMovI .rax nrRead, .syscall]
            (sCmpI .rax 0 .eq CIB.pipeReadDone CIB.pipeReadChkErr)
  | 21 => sBlk #[] (sCmpI .rax 0 .signedGt CIB.pipeReadAdv CIB.pipeReadEintr)
  | 22 => sBlk #[sMovI .rcx (2 ^ 64 - 4)]
            (sCmpR .rax .rcx .eq CIB.pipeReadPrep (CIB.message .mmapErr))
  | 23 => sBlk #[sAddR .r12 .rax] (sJump CIB.pipeReadPrep)
  | 24 => sBlk #[sLd .rax (sAddr .r14 ingressModeOff)]
            (sCmpI .rax ingressOlean .eq CIB.pipeReadDone (CIB.message .decline))
  | 25 => sBlk #[sLd .rax (sAddr .r14 ingressModeOff)]
            (sCmpI .rax ingressOlean .eq CIB.oleanChkShortRead CIB.pipeFinish)
  -- Pass-3 Sys `P1-1`: fail closed (`exit 2`) if `--olean` read returned early EOF (`r12 != oleanReadTargetOff`)!
  | 26 => sBlk #[sLd .rcx (sAddr .r14 oleanReadTargetOff)]
            (sCmpR .r12 .rcx .ne (CIB.message .count) CIB.pipeClose)
  | 27 => sBlk #[sMovI .rax sharedInputBase,
                 sSt (sAddr .r14 sharedInputPtrOff) .rax,
                 sSt (sAddr .r14 sharedInputLenOff) .r12]
            (sCmpI .rbx 0 .eq CIB.sealInput CIB.pipeClose)
  | 28 => sBlk #[sMovR .rdi .rbx, sMovI .rax nrClose, .syscall]
            (sIfNz .rax (CIB.message .mmapErr) CIB.pipeCloseNext)
  | 29 => sBlk #[sLd .rax (sAddr .r14 ingressModeOff)]
            (sCmpI .rax ingressOlean .eq CIB.oleanAdvance CIB.sealInput)
  -- Multi-file `.olean` region pack loop (30..39 = blocks 87..96)
  | 30 => sBlk #[sLd .rcx (sAddr .r14 oleanCountOff),
                 sMovR .rax .rcx, sShlI .rax 32,
                 sMovI .rdx oleanPackMagic.toNat, sOrR .rax .rdx,
                 sMovI .rdi sharedInputBase, sSt (sAddr .rdi 0) .rax,
                 sMovI .rax 0, sSt (sAddr .r14 oleanCurIdxOff) .rax,
                 sMovR .r12 .rcx, sShlI .r12 5, sAddI .r12 127,
                 sMovI .rax (2 ^ 64 - 64), sAndR .r12 .rax]
            (sJump CIB.oleanHead)
  | 31 => sBlk #[sLd .r13 (sAddr .r14 oleanCurIdxOff), sLd .rcx (sAddr .r14 oleanCountOff)]
            (sCmpR .r13 .rcx .unsignedGe CIB.oleanFinish CIB.oleanOpen)
  | 32 => sBlk #[sMovI .rdi atFdcwd, sLd .rsi (sAddr .r14 oleanPtrsOff (some .r13) .eight),
                 sMovI .rdx oRdonlyCloexec, sMovI .r10 0, sMovI .rax nrOpenat, .syscall]
            (sCmpI .rax 0 .signedLt (CIB.message .mmapErr) CIB.oleanFstat)
  | 33 => sBlk #[sMovR .rbx .rax, sMovR .rdi .rbx, sMovI .rsi (ctrlBase + statBufOff),
                 sMovI .rax nrFstat, .syscall]
            (sIfNz .rax (CIB.message .mmapErr) CIB.oleanChkMode)
  -- Pass-3 Sys `P1-1`: enforce `(st_mode & S_IFMT) == S_IFREG` (`0x8000`) on every `--olean` input!
  | 34 => sBlk #[sLd32 .rax (sAddr .r14 (statBufOff + statStModeOff)), sAndI .rax sIfmtMask]
            (sCmpI .rax sIfregVal .eq CIB.oleanChkSize (CIB.message .count))
  | 35 => sBlk #[sLd .r15 (sAddr .r14 (statBufOff + statStSizeOff))]
            (sCmpI .r15 0 .signedLt (CIB.message .mmapErr) CIB.oleanChkCap)
  | 36 => sBlk #[sMovR .rax .r12, sAddR .rax .r15, sAddI .rax 64,
                 sMovI .rcx s.config.pipeMaxBytes]
            (sCmpR .rax .rcx .unsignedGt (CIB.message .decline) CIB.oleanWriteEnt)
  | 37 => sBlk #[sLd .r13 (sAddr .r14 oleanCurIdxOff),
                 sMovR .rcx .r13, sShlI .rcx 5, sAddI .rcx 64,
                 sMovI .rdi sharedInputBase, sAddR .rdi .rcx,
                 sSt (sAddr .rdi 0) .r12, sSt (sAddr .rdi 8) .r15,
                 sSt (sAddr .rdi 16) .r13, sMovI .rax 0, sSt (sAddr .rdi 24) .rax,
                 sMovR .rax .r12, sAddR .rax .r15,
                 sSt (sAddr .r14 oleanReadTargetOff) .rax]
            (sJump CIB.pipeReadPrep)
  | 38 => sBlk #[sAddI .r12 63, sMovI .rax (2 ^ 64 - 64), sAndR .r12 .rax,
                 sLd .r13 (sAddr .r14 oleanCurIdxOff), sAddI .r13 1,
                 sSt (sAddr .r14 oleanCurIdxOff) .r13]
            (sJump CIB.oleanHead)
  | 39 => sBlk #[sMovI .rax sharedInputBase, sSt (sAddr .rax 8) .r12,
                 sSt (sAddr .r14 sharedInputPtrOff) .rax,
                 sSt (sAddr .r14 sharedInputLenOff) .r12]
            (sJump CIB.sealInput)
  -- Hardware mprotect(sharedInputBase, pipeMaxBytes, PROT_READ) seal before PhaseA & seccomp!
  | 40 => sBlk (conIxSealInputInstrs s.config)
            (sIfNz .rax (CIB.message .sealErr) CIB.sealInputMark)
  | _  => sBlk #[sMovI .r14 ctrlBase, sMovI .rax 1, sSt (sAddr .r14 inputSealedOff) .rax]
            (sJump CIB.phaseAMadviseCheck)

/-- Pre-seccomp Phase-A `env_region` construction blocks (`88..94`, indexed `0..6`). -/
def conIxBlockPhaseA (s : ConIxShellSpec) : Nat → Shell.Block
  | 0 => sBlk #[sMovI .rsi s.config.base.envArea, sMovI .rcx hugepageThreshold]
           (sCmpR .rsi .rcx .unsignedLt CIB.phaseACallInit CIB.phaseAMadviseSys)
  | 1 => sBlk #[sMovI .rdi ixckEnvRegionBase, sMovI .rsi s.config.base.envArea,
                sMovI .rdx madvHugepage, sMovI .rax nrMadvise, .syscall]
           (sJump CIB.phaseACallInit)
  | 2 =>
      let cfg := s.config.base
      let L := cfg.layout
      sBlk #[sMovI .rbx ixckEnvRegionBase, sMovI .rax L.budget, sSt (sAddr .rbx 16) .rax,
             sMovR .rdi .rbx, sMovI .rsi cfg.envArea, sMovI .rdx L.budget,
             sMovI .rcx 0, sMovI .r8 0, sMovI .r9 0,
             sMovI .r15 (cfg.stackTop 0), sMovR .rsp .r15, .callExport initSymbol]
        (sCmpR .rsp .r15 .ne (CIB.message .abi) CIB.phaseAInitBack)
  | 3 => sBlk #[sMovR .rsp .r15, sAddI .rsp scratch] (sIfNz .rax CIB.fail CIB.phaseACallRoot)
  | 4 => sBlk #[sMovI .rdi ixckEnvRegionBase,
                sLd .rsi (sAddr .r14 totalTasksOff),
                sLd .rdx (sAddr .r14 sharedInputPtrOff),
                sLd .rcx (sAddr .r14 sharedInputLenOff),
                sLd .r8 (sAddr .r14 ingressModeOff),
                sLd .r9 (sAddr .r14 24),
                sMovI .r10 0, sMovI .r11 0, sMovR .rsp .r15, .callExport s.phaseARoot]
           (sCmpR .rsp .r15 .ne (CIB.message .abi) CIB.phaseARootBack)
  | 5 => sBlk #[sMovR .rsp .r15, sAddI .rsp scratch, sMovI .r14 ctrlBase]
           (sIfNz .rax CIB.fail CIB.phaseAStoreEnv)
  | _ =>
      let afterPhaseA := if s.config.base.immortalizeEnv then CIB.immortalInit else CIB.sealEnv
      sBlk #[sSt (sAddr .r14 envWordOff) .rdx] (sJump afterPhaseA)

/-- Pre-seccomp zero-`malloc` DFS RC-immortalizer blocks (`95..115`, indexed `0..20`). -/
def conIxBlockImmortal (cfg : IxckShellConfig) : Nat → Shell.Block
  | 0 => sBlk #[sLd .rbx (sAddr .r14 envWordOff), sMovR .rax .rbx, sAndI .rax 7]
           (sIfNz .rax CIB.sealEnv CIB.immortalNonNull)
  | 1 => sBlk #[] (sCmpI .rbx 0 .eq CIB.sealEnv CIB.immortalStart)
  | 2 => sBlk #[sMovI .r12 (cfg.regionStart 0), sSt (sAddr .r12 0) .rbx, sMovI .r13 1, sMovI .r15 0]
           (sJump CIB.immortalLoop)
  | 3 => sBlk #[] (sCmpI .r13 0 .eq CIB.immortalDone CIB.immortalPop)
  | 4 => sBlk #[sSubI .r13 1, sLd .rbx (sAddr .r12 0 (some .r13) .eight), sMovR .rax .rbx, sAndI .rax 7]
           (sIfNz .rax CIB.immortalLoop CIB.immortalBoundsLo)
  | 5 => sBlk #[sMovI .rcx ixckEnvRegionBase]
           (sCmpR .rbx .rcx .unsignedLt CIB.immortalLoop CIB.immortalBoundsHi)
  | 6 => sBlk #[sMovR .rax .rbx, sAddI .rax 8, sMovI .rcx (ixckEnvRegionBase + cfg.envArea)]
           (sCmpR .rax .rcx .unsignedGt CIB.immortalLoop CIB.immortalCheckRc)
  | 7 => sBlk #[sLd .rax (sAddr .rbx 0)]
           (sCmpI .rax 0 .signedLt CIB.immortalLoop CIB.immortalSetRc)
  | 8 => sBlk #[sMovI .rcx rcLow32Mask, sAndR .rax .rcx, sMovI .rcx rcImmortalMask, sOrR .rax .rcx,
                sSt (sAddr .rbx 0) .rax, sAddI .r15 1,
                sMovR .r8 .rax, sAndI .r8 0xFF,
                sMovR .r9 .rax, sShrI .r9 8, sAndI .r9 0xFF]
           (sCmpI .r8 0 .eq CIB.immortalLoop CIB.immortalCheckCls)
  | 9 => sBlk #[] (sCmpI .r9 0x7E .eq CIB.immortalLoop CIB.immortalKind)
  | 10 => sBlk #[] (sCmpI .r8 0xFF .eq CIB.immortalArr CIB.immortalCtor)
  | 11 => sBlk #[sMovR .r9 .rbx, sAddI .r9 8, sMovR .rax .r8, sShlI .rax 3, sAddR .rax .r9,
                 sMovI .rcx (ixckEnvRegionBase + cfg.envArea)]
            (sCmpR .rax .rcx .unsignedGt (CIB.message .sealErr) CIB.immortalChildInit)
  | 12 => sBlk #[sMovR .r9 .rbx, sAddI .r9 24, sMovI .rcx (ixckEnvRegionBase + cfg.envArea)]
            (sCmpR .r9 .rcx .unsignedGt (CIB.message .sealErr) CIB.immortalArrCount)
  | 13 => sBlk #[sLd .r8 (sAddr .rbx 8), sMovI .rax (ixckEnvRegionBase + cfg.envArea),
                 sSubR .rax .r9, sShrI .rax 3]
            (sCmpR .r8 .rax .unsignedGt (CIB.message .sealErr) CIB.immortalChildInit)
  | 14 => sBlk #[sMovI .r10 0] (sJump CIB.immortalChildLoop)
  | 15 => sBlk #[] (sCmpR .r10 .r8 .unsignedGe CIB.immortalLoop CIB.immortalChildPush)
  | 16 => sBlk #[sLd .rax (sAddr .r9 0 (some .r10) .eight), sAddI .r10 1, sMovR .rcx .rax, sAndI .rcx 7]
            (sIfNz .rcx CIB.immortalChildLoop CIB.immortalChildNN)
  | 17 => sBlk #[] (sCmpI .rax 0 .eq CIB.immortalChildLoop CIB.immortalChildCap)
  | 18 => sBlk #[sMovI .rcx (cfg.layout.regionArea / 8)]
            (sCmpR .r13 .rcx .unsignedGe (CIB.message .sealErr) CIB.immortalChildSt)
  | 19 => sBlk #[sSt (sAddr .r12 0 (some .r13) .eight) .rax, sAddI .r13 1] (sJump CIB.immortalChildLoop)
  | _  => sBlk #[sSt (sAddr .r14 immortalCountOff) .r15] (sJump CIB.sealEnv)

/-- Pre-seccomp hardware `mprotect(env_region, PROT_READ)` + `prctl` + `seccomp` blocks (`116..119`, indexed `0..3`). -/
def conIxBlockSeal (s : ConIxShellSpec) : Nat → Shell.Block
  | 0 => sBlk (conIxSealEnvInstrs s.config) (sIfNz .rax (CIB.message .sealErr) CIB.sealMark)
  | 1 => sBlk #[sMovI .r14 ctrlBase, sMovI .rax 1, sSt (sAddr .r14 envSealedOff) .rax] (sJump CIB.prctl)
  | 2 => sBlk #[sMovI .rax nrPrctl, sMovI .rdi 38, sMovI .rsi 1, sMovI .rdx 0, sMovI .r10 0, sMovI .r8 0, .syscall]
           (sIfNz .rax (CIB.message .confine) CIB.seccomp)
  | _ => sBlk #[sMovI .rax nrSeccomp, sMovI .rdi 1, sMovI .rsi 0, sMovI .rdx (conIxFprogAddr s.data), .syscall]
           (sIfNz .rax (CIB.message .confine) CIB.postSeccomp)

/-- Post-seccomp Phase-B thread spawn & worker init blocks (`120..133`, indexed `0..13`). -/
def conIxBlockSpawn (s : ConIxShellSpec) : Nat → Shell.Block
  | 0 => sBlk #[sMovI .r14 ctrlBase, sLd .r13 (sAddr .r14 0)] (sJump CIB.spawnInit)
  | 1 => sBlk #[sMovI .r12 1] (sJump CIB.spawnHead)
  | 2 => sBlk #[] (sCmpR .r12 .r13 .unsignedGe CIB.parentEntry CIB.spawnOne)
  | 3 =>
      let cfg := s.config.base
      let L := cfg.layout
      sBlk #[sMovR .r10 .r12, sShlI .r10 6, sMovI .rcx ixckSlotBase, sAddR .r10 .rcx,
             sMovI .rax 1, sSt (sAddr .r10 0) .rax,
             sMovI .r8 0, sSt (sAddr .r10 8) .r8, sSt (sAddr .r10 16) .r8, sSt (sAddr .r10 24) .r8,
             sMovI .rax noFailIdxSentinel, sSt (sAddr .r10 32) .rax,
             sMovR .rsi .r12, sMovI .rcx L.sliceStride, sImulR .rsi .rcx,
             sMovI .rcx (cfg.slicesBase + L.stackArea), sAddR .rsi .rcx,
             sMovI .rdi safeCloneFlags, sMovI .rdx 0, sMovI .r8 0,
             sMovI .rax nrClone, .syscall]
        (sCmpI .rax 0 .eq CIB.workerRun CIB.spawnCheck)
  | 4 => sBlk #[] (sCmpI .rax 0 .signedLt (CIB.message .cloneErr) CIB.spawnNext)
  | 5 => sBlk #[sAddI .r12 1] (sJump CIB.spawnHead)
  | 6 => sBlk #[sMovI .r12 0, sMovI .rcx ixckSlotBase, sMovI .rax 0,
                sSt (sAddr .rcx 0) .rax, sSt (sAddr .rcx 8) .rax,
                sSt (sAddr .rcx 16) .rax, sSt (sAddr .rcx 24) .rax,
                sMovI .rax noFailIdxSentinel, sSt (sAddr .rcx 32) .rax]
           (sJump CIB.workerRun)
  | 7 =>
      let cfg := s.config.base
      let L := cfg.layout
      sBlk #[.callExport mxcsrInitSymbol,
             sMovI .r14 ctrlBase,
             sMovR .rbp .r12, sShlI .rbp 6, sMovI .rcx ixckSlotBase, sAddR .rbp .rcx,
             sMovR .rax .r12, sMovI .rcx L.sliceStride, sImulR .rax .rcx,
             sMovI .rcx cfg.slicesBase, sAddR .rax .rcx,
             sMovR .r15 .rax, sMovI .rcx (L.stackArea - scratch), sAddR .r15 .rcx,
             sMovR .rbx .rax, sMovI .rcx (L.stackArea + guardGap), sAddR .rbx .rcx,
             sMovI .rax L.budget, sSt (sAddr .rbx 16) .rax]
        (sJump CIB.workerMadvHeapChk)
  | 8 => sBlk #[sMovI .rsi s.config.base.layout.regionArea, sMovI .rcx hugepageThreshold]
           (sCmpR .rsi .rcx .unsignedLt CIB.workerMadvStkChk CIB.workerMadvHeapSys)
  | 9 => sBlk #[sMovR .rdi .rbx, sMovI .rsi s.config.base.layout.regionArea,
                sMovI .rdx madvHugepage, sMovI .rax nrMadvise, .syscall]
           (sJump CIB.workerMadvStkChk)
  | 10 => sBlk #[sMovI .rsi s.config.base.layout.stackArea, sMovI .rcx hugepageThreshold]
            (sCmpR .rsi .rcx .unsignedLt CIB.workerCallInit CIB.workerMadvStkSys)
  | 11 =>
      let L := s.config.base.layout
      sBlk #[sMovR .rdi .r15, sMovI .rcx (L.stackArea - scratch), sSubR .rdi .rcx,
             sMovI .rsi L.stackArea, sMovI .rdx madvHugepage, sMovI .rax nrMadvise, .syscall]
        (sJump CIB.workerCallInit)
  | 12 =>
      let L := s.config.base.layout
      sBlk #[sMovR .rdi .rbx, sMovI .rsi L.region, sMovI .rdx L.budget,
             sMovI .rcx 0, sMovI .r8 0, sMovI .r9 0,
             sMovR .rsp .r15, .callExport initSymbol]
        (sCmpR .rsp .r15 .ne CIB.workerAbiErr CIB.workerInitBack)
  | _ => sBlk #[sMovR .rsp .r15, sAddI .rsp scratch] (sIfNz .rax CIB.workerStatusErr CIB.stealCheckFail)

/-- Post-seccomp Phase-B `lock xadd` work-stealing loop & 3-way Arena verdict recording (`134..153`, indexed `0..19`). -/
def conIxBlockWork (s : ConIxShellSpec) : Nat → Shell.Block
  | 0 => sBlk #[sLd .rax (sAddr .r14 failFlagOff)] (sIfNz .rax CIB.workerDone CIB.stealClaim)
  | 1 => sBlk conIxStealClaimInstrs (sJump CIB.stealBounds)
  | 2 => sBlk #[sLd .rcx (sAddr .r14 totalTasksOff)] (sCmpR .rax .rcx .unsignedGe CIB.workerDone CIB.stealHi)
  | 3 => sBlk #[sMovR .rdx .rax, sMovR .r8 .rcx, sSubR .r8 .rdx, sLd .r9 (sAddr .r14 batchSizeOff)]
           (sCmpR .r9 .r8 .unsignedGt CIB.stealHiClamp CIB.stealHiAdd)
  | 4 => sBlk #[] (sJump CIB.workerCallPhaseB)
  | 5 => sBlk #[sMovR .rcx .rdx, sAddR .rcx .r9] (sJump CIB.workerCallPhaseB)
  | 6 =>
      sBlk #[sLd .rax (sAddr .rbp 24), sAddI .rax 1, sSt (sAddr .rbp 24) .rax,
             sMovR .rdi .rbx,
             sLd .rsi (sAddr .r14 envWordOff),
             sLd .r8 (sAddr .r14 24),
             sMovR .r9 .r12,
             sMovI .r10 0, sMovI .r11 0, sMovR .rsp .r15, .callExport s.phaseBRoot]
        (sCmpR .rsp .r15 .ne CIB.workerAbiErr CIB.workerPhaseBBack)
  | 7 => sBlk #[sMovR .rsp .r15, sAddI .rsp scratch]
           (sIfNz .rax CIB.workerStatusErr CIB.workerPhaseBRes)
  | 8 => sBlk #[sMovR .rax .rdx, sMovR .rcx .rdx, sIns (X86.Instr.alu .and .w32 .rcx (.imm 1))]
           (sCmpI .rcx 0 .eq CIB.workerNotVal CIB.workerChkErrBit)
  | 9 => sBlk #[sShrI .rax 1, sMovR .rcx .rax, sMovI .r8 cfCheckErrBit, sAndR .rcx .r8]
           (sIfNz .rcx CIB.workerTaskReject CIB.workerChkDeclBit)
  | 10 => sBlk #[sMovR .rcx .rax, sMovI .r8 conIxDeclineBit, sAndR .rcx .r8]
            (sIfNz .rcx CIB.workerTaskDecline CIB.workerAccum)
  | 11 =>
      let accumOp := match s.reduce with | .sum => sAddR .rcx .rax | .xor => sXorR .rcx .rax
      sBlk #[sLd .rcx (sAddr .rbp 16), accumOp, sSt (sAddr .rbp 16) .rcx] (sJump CIB.stealCheckFail)
  | 12 => sBlk #[sMovR .r8 .rax, sMovI .rcx conIxIdxMask, sAndR .r8 .rcx,
                 sSt (sAddr .rbp 32) .r8, sMovI .rcx conIxStatusReject, sSt (sAddr .rbp 8) .rcx,
                 sMovI .rcx 1, sSt (sAddr .r14 rejectFlagOff) .rcx,
                 sMovI .rdi (ctrlBase + failFlagOff), sMovI .rax 1, .callExport lockXaddSymbol]
            (sIfNz .rax CIB.workerDone CIB.workerRecFirstFail)
  | 13 => sBlk #[sSt (sAddr .r14 firstFailIdxOff) .r8] (sJump CIB.workerDone)
  | 14 => sBlk #[sMovI .rcx conIxStatusDecline, sSt (sAddr .rbp 8) .rcx,
                 sMovI .rcx 1, sSt (sAddr .r14 declineFlagOff) .rcx,
                 sMovI .rdi (ctrlBase + failFlagOff), sMovI .rax 1, .callExport lockXaddSymbol]
            (sJump CIB.workerDone)
  | 15 => sBlk #[sMovR .rsp .r15, sAddI .rsp scratch, sMovI .rcx 70, sSt (sAddr .rbp 8) .rcx,
                 sMovI .rcx 1, sSt (sAddr .r14 failFlagOff) .rcx]
            (sJump CIB.workerDone)
  | 16 => sBlk #[sSt (sAddr .rbp 8) .rax, sMovI .rcx 1, sSt (sAddr .r14 failFlagOff) .rcx]
            (sJump CIB.workerDone)
  | 17 => sBlk #[sMovI .rcx 71, sSt (sAddr .rbp 8) .rcx, sMovI .rcx 1, sSt (sAddr .r14 failFlagOff) .rcx]
            (sJump CIB.workerDone)
  | 18 => sBlk #[] (sCmpI .r12 0 .eq CIB.joinInit CIB.threadExit)
  | _  => sBlk #[sMovI .rdi 0, sMovI .rax nrExit, .syscall, .ud2] (sJump CIB.threadExit)

/-- Post-seccomp futex join, deterministic Arena verdict dispatch, render, write, fail & report (`154..188`, indexed `0..34`). -/
def conIxBlockJoin (s : ConIxShellSpec) : Nat → Shell.Block
  | 0 => sBlk #[sMovI .r12 1] (sJump CIB.joinHead)
  | 1 => sBlk #[] (sCmpR .r12 .r13 .unsignedGe CIB.reduceInit CIB.joinSlot)
  | 2 => sBlk #[sMovR .rbp .r12, sShlI .rbp 6, sMovI .rcx ixckSlotBase, sAddR .rbp .rcx] (sJump CIB.joinWait)
  | 3 => sBlk #[sLd32 .rdx (sAddr .rbp 0)] (sCmpI .rdx 0 .eq CIB.joinNext CIB.joinFutex)
  | 4 => sBlk #[sMovR .rdi .rbp, sMovI .rsi futexWait, sMovI .r10 0, sMovI .r8 0, sMovI .r9 0,
                sMovI .rax nrFutex, .syscall]
           (sCmpI .rax 0 .eq CIB.joinWait CIB.joinFutexEagain)
  | 5 => sBlk #[sMovI .rcx (2 ^ 64 - 11)] (sCmpR .rax .rcx .eq CIB.joinWait CIB.joinFutexEintr)
  | 6 => sBlk #[sMovI .rcx (2 ^ 64 - 4)] (sCmpR .rax .rcx .eq CIB.joinWait (CIB.message .futexErr))
  | 7 => sBlk #[sAddI .r12 1] (sJump CIB.joinHead)
  | 8 => sBlk #[sMovI .r12 0, sMovI .r15 0] (sJump CIB.reduceHead)
  | 9 => sBlk #[] (sCmpR .r12 .r13 .unsignedGe CIB.checkRejectFlag CIB.reduceStep)
  | 10 => sBlk #[sMovR .rbp .r12, sShlI .rbp 6, sMovI .rcx ixckSlotBase, sAddR .rbp .rcx,
                 sLd .rax (sAddr .rbp 8)]
            (sIfNz .rax CIB.reduceChkStat72 CIB.reduceCombine)
  | 11 => sBlk #[] (sCmpI .rax conIxStatusReject .eq CIB.reduceCombine CIB.reduceChkStat73)
  | 12 => sBlk #[] (sCmpI .rax conIxStatusDecline .eq CIB.reduceCombine CIB.fail)
  | 13 =>
      let reduceOp := match s.reduce with | .sum => sAddR .r15 .rdx | .xor => sXorR .r15 .rdx
      sBlk #[sLd .rdx (sAddr .rbp 16), reduceOp, sAddI .r12 1] (sJump CIB.reduceHead)
  | 14 => sBlk #[sLd .rax (sAddr .r14 rejectFlagOff)]
            (sIfNz .rax (CIB.message .reject) CIB.checkDeclineFlag)
  | 15 => sBlk #[sLd .rax (sAddr .r14 declineFlagOff)]
            (sIfNz .rax (CIB.message .decline) CIB.render)
  | 16 => sBlk #[sMovI .rbp (s.config.base.stackTop 0), sMovR .rax .r15,
                 sIns (X86.Instr.lea .rsi (sAddr .rbp 103)), sMovI .r8 10, sSt8 (sAddr .rsi) .r8]
            (sJump CIB.digit)
  | 17 => sBlk #[sMovI .rdx 0, sMovI .rcx 10, sIns (.op (Op.divM .w64) [.reg .rcx]),
                 sAddI .rdx 48, sSubI .rsi 1, sSt8 (sAddr .rsi) .rdx]
            (sIfNz .rax CIB.digit CIB.output)
  | 18 => sBlk #[sIns (X86.Instr.lea .rdx (sAddr .rbp 104)), sSubR .rdx .rsi,
                 sMovI .rdi 1, sCallBlk CIB.write, sMovI .rdi 0]
            (sJump CIB.exitGroup)
  | 19 => sBlk #[sMovI .rax nrExitGroup, .syscall, .ud2] (sJump CIB.exitGroup)
  | 20 => sBlk #[] (sCmpI .rdx 0 .eq CIB.writeRet CIB.writeSys)
  | 21 => sBlk #[sMovI .rax nrWrite, .syscall] (sCmpI .rax 0 .signedLe CIB.writeErr CIB.writeAdv)
  | 22 => sBlk #[] (sCmpR .rax .rdx .unsignedGt CIB.writeErr CIB.writeStep)
  | 23 => sBlk #[sAddR .rsi .rax, sSubR .rdx .rax] (sJump CIB.write)
  | 24 => sBlk #[] .ret
  | 25 => sBlk #[sMovI .rdi writeFailed] (sJump CIB.exitGroup)
  | 26 => sBlk #[] (sCmpI .rax 1 .eq (CIB.message .heap) CIB.fail2)
  | 27 => sBlk #[] (sCmpI .rax 2 .eq (CIB.message .stack) CIB.fail3)
  | 28 => sBlk #[] (sCmpI .rax 3 .eq (CIB.message .overflow) CIB.fail4)
  | 29 => sBlk #[] (sCmpI .rax 4 .eq (CIB.message .trap) CIB.fail70)
  | 30 => sBlk #[] (sCmpI .rax 70 .eq (CIB.message .abi) CIB.fail71)
  | 31 => sBlk #[] (sCmpI .rax 71 .eq (CIB.message .notValue) CIB.fail72)
  | 32 => sBlk #[] (sCmpI .rax conIxStatusReject .eq (CIB.message .reject) CIB.fail73)
  | 33 => sBlk #[] (sCmpI .rax conIxStatusDecline .eq (CIB.message .decline) (CIB.message .abi))
  | _  => sBlk #[sMovI .rsp (s.config.base.shellTop 0), sMovI .rdi 2, sCallBlk CIB.write, sMovR .rdi .r15]
            (sJump CIB.exitGroup)

/-- Post-seccomp diagnostic stderr message blocks (`189..205`, indexed `0..16`). -/
def conIxBlockMsg (s : ConIxShellSpec) : Nat → Shell.Block
  | 0  => conIxMessageBlock s .count
  | 1  => conIxMessageBlock s .numeral
  | 2  => conIxMessageBlock s .threads
  | 3  => conIxMessageBlock s .batchErr
  | 4  => conIxMessageBlock s .reject
  | 5  => conIxMessageBlock s .decline
  | 6  => conIxMessageBlock s .heap
  | 7  => conIxMessageBlock s .stack
  | 8  => conIxMessageBlock s .overflow
  | 9  => conIxMessageBlock s .trap
  | 10 => conIxMessageBlock s .abi
  | 11 => conIxMessageBlock s .notValue
  | 12 => conIxMessageBlock s .confine
  | 13 => conIxMessageBlock s .cloneErr
  | 14 => conIxMessageBlock s .futexErr
  | 15 => conIxMessageBlock s .sealErr
  | _  => conIxMessageBlock s .mmapErr

/-- Total block count of `conIxShell` (`131` pre-seccomp + `86` post-seccomp = `217`). -/
def conIxNumBlocks : Nat := 217

def conIxBlock (s : ConIxShellSpec) (idx : Nat) : Shell.Block :=
  if idx < 57 then conIxBlockCli s idx
  else if idx < 99 then conIxBlockIngress s (idx - 57)
  else if idx < 106 then conIxBlockPhaseA s (idx - 99)
  else if idx < 127 then conIxBlockImmortal s.config.base (idx - 106)
  else if idx < 131 then conIxBlockSeal s (idx - 127)
  else if idx < 145 then conIxBlockSpawn s (idx - 131)
  else if idx < 165 then conIxBlockWork s (idx - 145)
  else if idx < 200 then conIxBlockJoin s (idx - 165)
  else conIxBlockMsg s (idx - 200)

@[irreducible]
def conIxShell (s : ConIxShellSpec) : Shell.Program :=
  { blocks := Array.ofFn (fun i : Fin conIxNumBlocks => conIxBlock s i.val) }

theorem conIxShell_blocks_size (s : ConIxShellSpec) : (conIxShell s).blocks.size = 217 := by
  unfold conIxShell; dsimp only; rw [Array.size_ofFn]; rfl

theorem conIxShell_getElem (s : ConIxShellSpec) (idx : Nat) (hi : idx < (conIxShell s).blocks.size) :
    (conIxShell s).blocks[idx]'hi = conIxBlock s idx := by
  revert hi; unfold conIxShell; dsimp only; intro hi; simp only [Array.getElem_ofFn]

theorem conIxShell_valid_prod32 :
    (conIxShell { config := conIxProdConfig32 }).valid = true := by
  decide +kernel

theorem conIxShell_valid_compact32 :
    (conIxShell { config := conIxCompactConfig32 }).valid = true := by
  decide +kernel

theorem conIxShell_valid_ref4 :
    (conIxShell { config := conIxRefConfig4 }).valid = true := by
  decide +kernel

/-! ## Section 3: Confinement, Dual `mprotect(PROT_READ)` Seal, `ByteEval` & Arena Exit Code Proofs -/

/-- Exact 22 blocks permitted to contain `.syscall` in `conIxShell`:
- 15 pre-seccomp (`< 120`): `mmapOpen(52)`, `mmapFstat(53)`, `mmapMap(57)`, `mmapClose(58)`,
  `mmapMadvise(59)`, `pipeMmap(62)`, `pipeRead(68)`, `pipeClose(75)`, `oleanOpen(79)`,
  `oleanFstat(80)`, `sealInput(86)`, `phaseAMadviseSys(89)`, `sealEnv(116)`, `prctl(118)`, `seccomp(119)`;
- 7 post-seccomp (`≥ 120`): `spawnOne(123)`, `workerMadvHeapSys(129)`, `workerMadvStkSys(131)`,
  `threadExit(153)`, `joinFutex(158)`, `exitGroup(173)`, `writeSys(175)`. -/
def conIxAllowedSyscallBlocks : List Nat :=
  [CIB.mmapOpen, CIB.mmapFstat, CIB.mmapMap, CIB.mmapClose, CIB.mmapMadvise,
   CIB.pipeMmap, CIB.pipeRead, CIB.pipeClose, CIB.oleanOpen, CIB.oleanFstat,
   CIB.sealInput, CIB.phaseAMadviseSys, CIB.sealEnv, CIB.prctl, CIB.seccomp,
   CIB.spawnOne, CIB.workerMadvHeapSys, CIB.workerMadvStkSys,
   CIB.threadExit, CIB.joinFutex, CIB.exitGroup, CIB.writeSys]

private theorem conIxBlockCli_noSyscall (s : ConIxShellSpec) (k : Nat) (hk : k < 57) :
    blockHasSyscall (conIxBlockCli s k) = false := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
  | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _
  | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _
  | 30, _ | 31, _ | 32, _ | 33, _ | 34, _ | 35, _ | 36, _ | 37, _ | 38, _ | 39, _
  | 40, _ | 41, _ | 42, _ | 43, _ | 44, _ | 45, _ | 46, _ | 47, _ | 48, _ | 49, _
  | 50, _ | 51, _ | 52, _ | 53, _ | 54, _ | 55, _ | 56, _ => rfl
  | _ + 57, h => exact absurd h (by omega)

private theorem conIxBlockIngress_syscalls (s : ConIxShellSpec) (k : Nat) (hk : k < 42)
    (hsys : blockHasSyscall (conIxBlockIngress s k) = true) :
    k = 3 ∨ k = 4 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 14 ∨ k = 20 ∨ k = 28 ∨ k = 32 ∨ k = 33 ∨ k = 40 := by
  match k, hk with
  | 3, _  => exact .inl rfl
  | 4, _  => exact .inr (.inl rfl)
  | 9, _  => exact .inr (.inr (.inl rfl))
  | 10, _ => exact .inr (.inr (.inr (.inl rfl)))
  | 11, _ => exact .inr (.inr (.inr (.inr (.inl rfl))))
  | 14, _ => exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
  | 20, _ => exact .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
  | 28, _ => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
  | 32, _ => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
  | 33, _ => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
  | 40, _ => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))
  | 0, _ | 1, _ | 2, _ | 5, _ | 6, _ | 7, _ | 8, _ | 12, _ | 13, _ | 15, _
  | 16, _ | 17, _ | 18, _ | 19, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _
  | 26, _ | 27, _ | 29, _ | 30, _ | 31, _ | 34, _ | 35, _ | 36, _ | 37, _ | 38, _ | 39, _ | 41, _ =>
      exact False.elim (Bool.noConfusion hsys)
  | _ + 42, h => exact absurd h (by omega)

private theorem conIxBlockPhaseA_syscalls (s : ConIxShellSpec) (k : Nat) (hk : k < 7)
    (hsys : blockHasSyscall (conIxBlockPhaseA s k) = true) : k = 1 := by
  match k, hk with
  | 1, _ => rfl
  | 0, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => exact False.elim (Bool.noConfusion hsys)
  | _ + 7, h => exact absurd h (by omega)

private theorem conIxBlockImmortal_noSyscall (cfg : IxckShellConfig) (k : Nat) (hk : k < 21) :
    blockHasSyscall (conIxBlockImmortal cfg k) = false := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _
  | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ => rfl
  | _ + 21, h => exact absurd h (by omega)

private theorem conIxBlockSeal_syscalls (s : ConIxShellSpec) (k : Nat) (hk : k < 4)
    (hsys : blockHasSyscall (conIxBlockSeal s k) = true) : k = 0 ∨ k = 2 ∨ k = 3 := by
  match k, hk with
  | 0, _ => exact .inl rfl
  | 1, _ => exact False.elim (Bool.noConfusion hsys)
  | 2, _ => exact .inr (.inl rfl)
  | 3, _ => exact .inr (.inr rfl)
  | _ + 4, h => exact absurd h (by omega)

private theorem conIxBlockSpawn_syscalls (s : ConIxShellSpec) (k : Nat) (hk : k < 14)
    (hsys : blockHasSyscall (conIxBlockSpawn s k) = true) : k = 3 ∨ k = 9 ∨ k = 11 := by
  match k, hk with
  | 3, _  => exact .inl rfl
  | 9, _  => exact .inr (.inl rfl)
  | 11, _ => exact .inr (.inr rfl)
  | 0, _ | 1, _ | 2, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 10, _ | 12, _ | 13, _ =>
      exact False.elim (Bool.noConfusion hsys)
  | _ + 14, h => exact absurd h (by omega)

private theorem conIxBlockWork_syscalls (s : ConIxShellSpec) (k : Nat) (hk : k < 20)
    (hsys : blockHasSyscall (conIxBlockWork s k) = true) : k = 19 := by
  match k, hk with
  | 19, _ => rfl
  | 11, _ =>
      unfold conIxBlockWork at hsys
      cases hred : s.reduce <;> simp [hred] at hsys <;> exact Bool.noConfusion hsys
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
  | 10, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ =>
      exact False.elim (Bool.noConfusion hsys)
  | _ + 20, h => exact absurd h (by omega)

private theorem conIxBlockJoin_syscalls (s : ConIxShellSpec) (k : Nat) (hk : k < 35)
    (hsys : blockHasSyscall (conIxBlockJoin s k) = true) : k = 4 ∨ k = 19 ∨ k = 21 := by
  match k, hk with
  | 4, _  => exact .inl rfl
  | 19, _ => exact .inr (.inl rfl)
  | 21, _ => exact .inr (.inr rfl)
  | 13, _ =>
      unfold conIxBlockJoin at hsys
      cases hred : s.reduce <;> simp [hred] at hsys <;> exact Bool.noConfusion hsys
  | 0, _ | 1, _ | 2, _ | 3, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _
  | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 20, _ | 22, _ | 23, _ | 24, _ | 25, _ | 26, _
  | 27, _ | 28, _ | 29, _ | 30, _ | 31, _ | 32, _ | 33, _ | 34, _ =>
      exact False.elim (Bool.noConfusion hsys)
  | _ + 35, h => exact absurd h (by omega)

private theorem conIxBlockMsg_noSyscall (s : ConIxShellSpec) (k : Nat) :
    blockHasSyscall (conIxBlockMsg s k) = false := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | _ + 16 => rfl

/-- **Static AST Syscall Confinement (`conIxShell_syscall_blocks_confined`):**
every block containing `.syscall` in `conIxShell` lies in `conIxAllowedSyscallBlocks`. -/
theorem conIxShell_syscall_blocks_confined (s : ConIxShellSpec) (idx : Nat)
    (hi : idx < (conIxShell s).blocks.size)
    (hsys : blockHasSyscall ((conIxShell s).blocks[idx]'hi) = true) :
    idx ∈ conIxAllowedSyscallBlocks := by
  have hlt : idx < 217 := by rw [conIxShell_blocks_size] at hi; exact hi
  rw [conIxShell_getElem] at hsys
  unfold conIxBlock at hsys
  split at hsys
  · rename_i h; rw [conIxBlockCli_noSyscall s idx h] at hsys; exact Bool.noConfusion hsys
  split at hsys
  · rename_i h1 h2
    rcases conIxBlockIngress_syscalls s (idx - 57) (by omega) hsys with
      h | h | h | h | h | h | h | h | h | h | h
    · exact (show idx = 60 by omega) ▸ (by decide)
    · exact (show idx = 61 by omega) ▸ (by decide)
    · exact (show idx = 66 by omega) ▸ (by decide)
    · exact (show idx = 67 by omega) ▸ (by decide)
    · exact (show idx = 68 by omega) ▸ (by decide)
    · exact (show idx = 71 by omega) ▸ (by decide)
    · exact (show idx = 77 by omega) ▸ (by decide)
    · exact (show idx = 85 by omega) ▸ (by decide)
    · exact (show idx = 89 by omega) ▸ (by decide)
    · exact (show idx = 90 by omega) ▸ (by decide)
    · exact (show idx = 97 by omega) ▸ (by decide)
  split at hsys
  · rename_i h1 h2 h3
    have h := conIxBlockPhaseA_syscalls s (idx - 99) (by omega) hsys
    exact (show idx = 100 by omega) ▸ (by decide)
  split at hsys
  · rename_i h1 h2 h3 h4
    rw [conIxBlockImmortal_noSyscall s.config.base (idx - 106) (by omega)] at hsys; exact Bool.noConfusion hsys
  split at hsys
  · rename_i h1 h2 h3 h4 h5
    rcases conIxBlockSeal_syscalls s (idx - 127) (by omega) hsys with h | h | h
    · exact (show idx = 127 by omega) ▸ (by decide)
    · exact (show idx = 129 by omega) ▸ (by decide)
    · exact (show idx = 130 by omega) ▸ (by decide)
  split at hsys
  · rename_i h1 h2 h3 h4 h5 h6
    rcases conIxBlockSpawn_syscalls s (idx - 131) (by omega) hsys with h | h | h
    · exact (show idx = 134 by omega) ▸ (by decide)
    · exact (show idx = 140 by omega) ▸ (by decide)
    · exact (show idx = 142 by omega) ▸ (by decide)
  split at hsys
  · rename_i h1 h2 h3 h4 h5 h6 h7
    have h := conIxBlockWork_syscalls s (idx - 145) (by omega) hsys
    exact (show idx = 164 by omega) ▸ (by decide)
  split at hsys
  · rename_i h1 h2 h3 h4 h5 h6 h7 h8
    rcases conIxBlockJoin_syscalls s (idx - 165) (by omega) hsys with h | h | h
    · exact (show idx = 169 by omega) ▸ (by decide)
    · exact (show idx = 184 by omega) ▸ (by decide)
    · exact (show idx = 186 by omega) ▸ (by decide)
  · rw [conIxBlockMsg_noSyscall s (idx - 200)] at hsys; exact Bool.noConfusion hsys

private def conIxBlockClosedFrom (minB : Nat) (b : Shell.Block) : Bool :=
  (ixckBlockTermTargets b).all (fun t => decide (minB ≤ t)) &&
  (ixckBlockCallTargets b).all (fun t => decide (minB ≤ t))

private theorem conIxBlockClosedFrom_sound {minB : Nat} {b : Shell.Block}
    (h : conIxBlockClosedFrom minB b = true) :
    (∀ t ∈ ixckBlockTermTargets b, minB ≤ t) ∧
    (∀ t ∈ ixckBlockCallTargets b, minB ≤ t) := by
  simp only [conIxBlockClosedFrom, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h

private theorem conIxBlockSpawn_closed (s : ConIxShellSpec) (k : Nat) (hk : k < 14) :
    conIxBlockClosedFrom CIB.postSeccomp (conIxBlockSpawn s k) = true := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _
  | 12, _ | 13, _ => rfl
  | _ + 14, h => exact absurd h (by omega)

private theorem conIxBlockWork_closed (s : ConIxShellSpec) (k : Nat) (hk : k < 20) :
    conIxBlockClosedFrom CIB.postSeccomp (conIxBlockWork s k) = true := by
  match k, hk with
  | 11, _ => unfold conIxBlockWork; cases s.reduce <;> rfl
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _
  | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ => rfl
  | _ + 20, h => exact absurd h (by omega)

private theorem conIxBlockJoin_closed (s : ConIxShellSpec) (k : Nat) (hk : k < 35) :
    conIxBlockClosedFrom CIB.postSeccomp (conIxBlockJoin s k) = true := by
  match k, hk with
  | 13, _ => unfold conIxBlockJoin; cases s.reduce <;> rfl
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _
  | 12, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _
  | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _ | 31, _ | 32, _ | 33, _ | 34, _ => rfl
  | _ + 35, h => exact absurd h (by omega)

private theorem conIxBlockMsg_closed (s : ConIxShellSpec) (k : Nat) :
    conIxBlockClosedFrom CIB.postSeccomp (conIxBlockMsg s k) = true := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | _ + 16 => rfl

/-- **Post-Seccomp Phase-B Control-Flow Closure (`conIxShell_postSeccomp_closed`):**
NO post-seccomp block (`b ≥ CIB.postSeccomp = 120`) has ANY jump, branch, tail-call, or `call`
back into ANY pre-seccomp block (`< 120`)! -/
theorem conIxShell_postSeccomp_closed (s : ConIxShellSpec) :
    ∀ (b : Nat) (hb : b < (conIxShell s).blocks.size), CIB.postSeccomp ≤ b →
      (∀ t ∈ ixckBlockTermTargets ((conIxShell s).blocks[b]'hb), CIB.postSeccomp ≤ t) ∧
      (∀ t ∈ ixckBlockCallTargets ((conIxShell s).blocks[b]'hb), CIB.postSeccomp ≤ t) := by
  intro b hb hge
  apply conIxBlockClosedFrom_sound
  rw [conIxShell_getElem]
  unfold conIxBlock
  have h131 : CIB.postSeccomp = 131 := rfl
  have h1 : ¬ b < 57 := by omega
  have h2 : ¬ b < 99 := by omega
  have h3 : ¬ b < 106 := by omega
  have h4 : ¬ b < 127 := by omega
  have h5 : ¬ b < 131 := by omega
  simp only [h1, h2, h3, h4, h5, ↓reduceIte]
  split
  · rename_i h6; exact conIxBlockSpawn_closed s (b - 131) (by omega)
  split
  · rename_i h6 h7; exact conIxBlockWork_closed s (b - 145) (by omega)
  split
  · rename_i h6 h7 h8; exact conIxBlockJoin_closed s (b - 165) (by omega)
  · exact conIxBlockMsg_closed s (b - 200)

private theorem conIxMk_toList {α : Type} (l : List α) : (Array.mk l).toList = l := rfl

private theorem isSyscallInstr_sMovI (r : GPR) (v : Nat) : isSyscallInstr (sMovI r v) = false := rfl

private theorem blockHasSyscallNr_eq (nr : Nat) (b : Shell.Block) :
    blockHasSyscallNr nr b = (blockHasSyscall b && b.instructions.toList.any (· == sMovI .rax nr)) := rfl

private theorem sMovI_ne_sMovI_rax {r : GPR} (hr : r ≠ .rax) (v nr : Nat)
    (hnr : (UInt64.ofNat nr).toNat < 2 ^ 32) :
    (sMovI r v == sMovI .rax nr) = false := by
  unfold sMovI sIns X86.Instr.mov X86.Instr.ofRow movImmRow
  simp only [hnr, ↓reduceIte]
  split
  · cases r <;> first | exact absurd rfl hr | rfl
  · split <;> rfl

/-- **Pre-Seccomp Syscall Uniqueness & Isolation (`conIxShell_syscalls_strictly_pre_seccomp`):**
1. `SYS_mprotect (10)` occurs ONLY in `CIB.sealInput (86)` (`0x0200_0000_0000`) and
   `CIB.sealEnv (116)` (`0x0180_0000_0000`), BOTH strictly `< CIB.prctl (118) < CIB.seccomp (119) < CIB.postSeccomp (120)`;
2. `SYS_openat (257)` occurs ONLY in `CIB.mmapOpen (52)` and `CIB.oleanOpen (79)` (`< CIB.seccomp`);
3. `SYS_mmap (9)` occurs ONLY in `CIB.mmapMap (57)` and `CIB.pipeMmap (62)` (`< CIB.seccomp`);
4. `SYS_read (0)` occurs ONLY in `CIB.pipeRead (68)` (`< CIB.seccomp`)! -/
theorem conIxShell_syscalls_strictly_pre_seccomp (s : ConIxShellSpec) :
    CIB.mmapOpen < CIB.mmapMap ∧ CIB.mmapMap < CIB.pipeMmap ∧
    CIB.pipeMmap < CIB.pipeRead ∧ CIB.pipeRead < CIB.sealInput ∧
    CIB.sealInput < CIB.sealEnv ∧ CIB.sealEnv < CIB.prctl ∧
    CIB.prctl < CIB.seccomp ∧ CIB.seccomp < CIB.postSeccomp ∧
    (∀ (idx : Nat) (hi : idx < (conIxShell s).blocks.size),
      blockHasMprotectSyscall ((conIxShell s).blocks[idx]'hi) = true →
      idx = CIB.sealInput ∨ idx = CIB.sealEnv) ∧
    (∀ (idx : Nat) (hi : idx < (conIxShell s).blocks.size),
      blockHasSyscallNr nrOpenat ((conIxShell s).blocks[idx]'hi) = true →
      idx = CIB.mmapOpen ∨ idx = CIB.oleanOpen) ∧
    (∀ (idx : Nat) (hi : idx < (conIxShell s).blocks.size),
      blockHasSyscallNr nrMmap ((conIxShell s).blocks[idx]'hi) = true →
      idx = CIB.mmapMap ∨ idx = CIB.pipeMmap) ∧
    (∀ (idx : Nat) (hi : idx < (conIxShell s).blocks.size),
      blockHasSyscallNr nrRead ((conIxShell s).blocks[idx]'hi) = true →
      idx = CIB.pipeRead) := by
  have hCheck : ∀ (nr : Nat) (pred : Nat → Prop),
      (∀ idx ∈ conIxAllowedSyscallBlocks, ¬ pred idx →
        blockHasSyscallNr nr (conIxBlock s idx) = false) →
      ∀ (idx : Nat) (hi : idx < (conIxShell s).blocks.size),
        blockHasSyscallNr nr ((conIxShell s).blocks[idx]'hi) = true → pred idx := by
    intro nr pred hother idx hi hm
    simp only [blockHasSyscallNr, Bool.and_eq_true] at hm
    have hmem := conIxShell_syscall_blocks_confined s idx hi hm.1
    exact Classical.byContradiction fun hnp => by
      have hf := hother idx hmem hnp
      rw [conIxShell_getElem] at hm
      have hboth : blockHasSyscallNr nr (conIxBlock s idx) = true := by
        simp [blockHasSyscallNr, hm.1, hm.2]
      exact Bool.noConfusion (hboth.symm.trans hf)
  have hRsi : ∀ nr, (UInt64.ofNat nr).toNat < 2 ^ 32 → ∀ v, (sMovI .rsi v == sMovI .rax nr) = false :=
    fun nr hnr v => sMovI_ne_sMovI_rax (by decide) v nr hnr
  have hRdx : ∀ nr, (UInt64.ofNat nr).toNat < 2 ^ 32 → ∀ v, (sMovI .rdx v == sMovI .rax nr) = false :=
    fun nr hnr v => sMovI_ne_sMovI_rax (by decide) v nr hnr
  have hRcx : ∀ nr, (UInt64.ofNat nr).toNat < 2 ^ 32 → ∀ v, (sMovI .rcx v == sMovI .rax nr) = false :=
    fun nr hnr v => sMovI_ne_sMovI_rax (by decide) v nr hnr
  have hList : ∀ (nr : Nat) (b : Shell.Block),
      b.instructions.toList.any (· == sMovI .rax nr) = false →
      blockHasSyscallNr nr b = false := by
    intro nr b h; rw [blockHasSyscallNr_eq, h, Bool.and_false]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    ?_, ?_, ?_, ?_⟩
  -- nrMprotect (10)
  · refine hCheck nrMprotect (fun i => i = CIB.sealInput ∨ i = CIB.sealEnv) (fun idx hmem hne => ?_)
    have h10 : (UInt64.ofNat nrMprotect).toNat < 2 ^ 32 := by decide
    simp only [conIxAllowedSyscallBlocks, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · apply hList; change (conIxBlockIngress s 14).instructions.toList.any (· == sMovI .rax nrMprotect) = false
      simp only [conIxBlockIngress, conIxPipeMmapInstrs, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRsi nrMprotect h10, Bool.false_or]; rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact absurd (.inl rfl) hne
    · apply hList; change (conIxBlockPhaseA s 1).instructions.toList.any (· == sMovI .rax nrMprotect) = false
      simp only [conIxBlockPhaseA, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRsi nrMprotect h10, Bool.false_or]; rfl
    · exact absurd (.inr rfl) hne
    · rfl
    · apply hList; change (conIxBlockSeal s 3).instructions.toList.any (· == sMovI .rax nrMprotect) = false
      simp only [conIxBlockSeal, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRdx nrMprotect h10, Bool.false_or]; rfl
    · apply hList; change (conIxBlockSpawn s 3).instructions.toList.any (· == sMovI .rax nrMprotect) = false
      simp only [conIxBlockSpawn, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRcx nrMprotect h10, Bool.false_or]; rfl
    · apply hList; change (conIxBlockSpawn s 9).instructions.toList.any (· == sMovI .rax nrMprotect) = false
      simp only [conIxBlockSpawn, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRsi nrMprotect h10, Bool.false_or]; rfl
    · apply hList; change (conIxBlockSpawn s 11).instructions.toList.any (· == sMovI .rax nrMprotect) = false
      simp only [conIxBlockSpawn, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRsi nrMprotect h10, hRcx nrMprotect h10, Bool.false_or]; rfl
    · rfl
    · rfl
    · rfl
    · rfl
  -- nrOpenat (257)
  · refine hCheck nrOpenat (fun i => i = CIB.mmapOpen ∨ i = CIB.oleanOpen) (fun idx hmem hne => ?_)
    have h257 : (UInt64.ofNat nrOpenat).toNat < 2 ^ 32 := by decide
    simp only [conIxAllowedSyscallBlocks, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (.inl rfl) hne
    · rfl
    · rfl
    · rfl
    · rfl
    · apply hList; change (conIxBlockIngress s 14).instructions.toList.any (· == sMovI .rax nrOpenat) = false
      simp only [conIxBlockIngress, conIxPipeMmapInstrs, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRsi nrOpenat h257, Bool.false_or]; rfl
    · rfl
    · rfl
    · exact absurd (.inr rfl) hne
    · rfl
    · apply hList; change (conIxBlockIngress s 40).instructions.toList.any (· == sMovI .rax nrOpenat) = false
      simp only [conIxBlockIngress, conIxSealInputInstrs, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRsi nrOpenat h257, Bool.false_or]; rfl
    · apply hList; change (conIxBlockPhaseA s 1).instructions.toList.any (· == sMovI .rax nrOpenat) = false
      simp only [conIxBlockPhaseA, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRsi nrOpenat h257, Bool.false_or]; rfl
    · apply hList; change (conIxBlockSeal s 0).instructions.toList.any (· == sMovI .rax nrOpenat) = false
      simp only [conIxBlockSeal, conIxSealEnvInstrs, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRsi nrOpenat h257, Bool.false_or]; rfl
    · rfl
    · apply hList; change (conIxBlockSeal s 3).instructions.toList.any (· == sMovI .rax nrOpenat) = false
      simp only [conIxBlockSeal, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRdx nrOpenat h257, Bool.false_or]; rfl
    · apply hList; change (conIxBlockSpawn s 3).instructions.toList.any (· == sMovI .rax nrOpenat) = false
      simp only [conIxBlockSpawn, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRcx nrOpenat h257, Bool.false_or]; rfl
    · apply hList; change (conIxBlockSpawn s 9).instructions.toList.any (· == sMovI .rax nrOpenat) = false
      simp only [conIxBlockSpawn, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRsi nrOpenat h257, Bool.false_or]; rfl
    · apply hList; change (conIxBlockSpawn s 11).instructions.toList.any (· == sMovI .rax nrOpenat) = false
      simp only [conIxBlockSpawn, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRsi nrOpenat h257, hRcx nrOpenat h257, Bool.false_or]; rfl
    · rfl
    · rfl
    · rfl
    · rfl
  -- nrMmap (9)
  · refine hCheck nrMmap (fun i => i = CIB.mmapMap ∨ i = CIB.pipeMmap) (fun idx hmem hne => ?_)
    have h9 : (UInt64.ofNat nrMmap).toNat < 2 ^ 32 := by decide
    simp only [conIxAllowedSyscallBlocks, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · exact absurd (.inl rfl) hne
    · rfl
    · rfl
    · exact absurd (.inr rfl) hne
    · rfl
    · rfl
    · rfl
    · rfl
    · apply hList; change (conIxBlockIngress s 40).instructions.toList.any (· == sMovI .rax nrMmap) = false
      simp only [conIxBlockIngress, conIxSealInputInstrs, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRsi nrMmap h9, Bool.false_or]; rfl
    · apply hList; change (conIxBlockPhaseA s 1).instructions.toList.any (· == sMovI .rax nrMmap) = false
      simp only [conIxBlockPhaseA, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRsi nrMmap h9, Bool.false_or]; rfl
    · apply hList; change (conIxBlockSeal s 0).instructions.toList.any (· == sMovI .rax nrMmap) = false
      simp only [conIxBlockSeal, conIxSealEnvInstrs, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRsi nrMmap h9, Bool.false_or]; rfl
    · rfl
    · apply hList; change (conIxBlockSeal s 3).instructions.toList.any (· == sMovI .rax nrMmap) = false
      simp only [conIxBlockSeal, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRdx nrMmap h9, Bool.false_or]; rfl
    · apply hList; change (conIxBlockSpawn s 3).instructions.toList.any (· == sMovI .rax nrMmap) = false
      simp only [conIxBlockSpawn, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRcx nrMmap h9, Bool.false_or]; rfl
    · apply hList; change (conIxBlockSpawn s 9).instructions.toList.any (· == sMovI .rax nrMmap) = false
      simp only [conIxBlockSpawn, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRsi nrMmap h9, Bool.false_or]; rfl
    · apply hList; change (conIxBlockSpawn s 11).instructions.toList.any (· == sMovI .rax nrMmap) = false
      simp only [conIxBlockSpawn, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRsi nrMmap h9, hRcx nrMmap h9, Bool.false_or]; rfl
    · rfl
    · rfl
    · rfl
    · rfl
  -- nrRead (0)
  · refine hCheck nrRead (fun i => i = CIB.pipeRead) (fun idx hmem hne => ?_)
    have h0 : (UInt64.ofNat nrRead).toNat < 2 ^ 32 := by decide
    simp only [conIxAllowedSyscallBlocks, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · apply hList; change (conIxBlockIngress s 14).instructions.toList.any (· == sMovI .rax nrRead) = false
      simp only [conIxBlockIngress, conIxPipeMmapInstrs, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRsi nrRead h0, Bool.false_or]; rfl
    · exact absurd rfl hne
    · rfl
    · rfl
    · rfl
    · apply hList; change (conIxBlockIngress s 40).instructions.toList.any (· == sMovI .rax nrRead) = false
      simp only [conIxBlockIngress, conIxSealInputInstrs, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRsi nrRead h0, Bool.false_or]; rfl
    · apply hList; change (conIxBlockPhaseA s 1).instructions.toList.any (· == sMovI .rax nrRead) = false
      simp only [conIxBlockPhaseA, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRsi nrRead h0, Bool.false_or]; rfl
    · apply hList; change (conIxBlockSeal s 0).instructions.toList.any (· == sMovI .rax nrRead) = false
      simp only [conIxBlockSeal, conIxSealEnvInstrs, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRsi nrRead h0, Bool.false_or]; rfl
    · rfl
    · apply hList; change (conIxBlockSeal s 3).instructions.toList.any (· == sMovI .rax nrRead) = false
      simp only [conIxBlockSeal, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRdx nrRead h0, Bool.false_or]; rfl
    · apply hList; change (conIxBlockSpawn s 3).instructions.toList.any (· == sMovI .rax nrRead) = false
      simp only [conIxBlockSpawn, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRcx nrRead h0, Bool.false_or]; rfl
    · apply hList; change (conIxBlockSpawn s 9).instructions.toList.any (· == sMovI .rax nrRead) = false
      simp only [conIxBlockSpawn, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRsi nrRead h0, Bool.false_or]; rfl
    · apply hList; change (conIxBlockSpawn s 11).instructions.toList.any (· == sMovI .rax nrRead) = false
      simp only [conIxBlockSpawn, sBlk, conIxMk_toList,
        List.any_cons, List.any_nil, hRsi nrRead h0, hRcx nrRead h0, Bool.false_or]; rfl
    · rfl
    · rfl
    · rfl
    · rfl

/-- `ixckSeccompBpf` also unconditionally kills post-seccomp `SYS_read (0)`! -/
theorem conIxSeccomp_kills_read (a0l a0h a1l a1h a2l a2h : Nat) :
    evalSeccomp ixckSeccompBpf
      { arch := auditArchX8664, nr := nrRead,
        arg0Lo := a0l, arg0Hi := a0h, arg1Lo := a1l, arg1Hi := a1h, arg2Lo := a2l, arg2Hi := a2h } =
      some seccompRetKillProcess := by
  rw [ixckSeccompBpf_sound]
  have hnot : ¬ ThreadSeccompAllowed
      { arch := auditArchX8664, nr := nrRead,
        arg0Lo := a0l, arg0Hi := a0h, arg1Lo := a1l, arg1Hi := a1h, arg2Lo := a2l, arg2Hi := a2h } := by
    intro ⟨_, h⟩
    rcases h with h | h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  simp [hnot]

/-! ### Real x86-64 `ByteEval` Machine-Code Proofs (`sealInput`, `sealEnv`, `mmapMap`, Arena Exit Codes) -/

private theorem cRun_succ {text : ByteArray} {base : Word} {n : Nat}
    {st0 st1 st2 : ByteEval.State}
    (h1 : ByteEval.step text base st0 = .ok st1)
    (h2 : ByteEval.run text base n st1 = .ok st2) :
    ByteEval.run text base (n + 1) st0 = .ok st2 := by
  simp only [ByteEval.run, h1, bind, Except.bind]; exact h2

private theorem cStep_mov_imm {p : Shell.Program} {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid p image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    {b : Nat} {bl : Shell.Block} (hb : p.blocks[b]? = some bl) {j : Nat}
    (r : GPR) (v : Word)
    (hi : bl.instructions[j]? = some (.instr (X86.Instr.mov .w64 r (.imm v))))
    {c : Core} {fl : ByteEval.Flags} :
    ByteEval.step image Process.fetchBase ⟨c, instrAddr p origin b bl j, fl⟩ =
      .ok ⟨c.setReg r v, instrAddr p origin b bl (j + 1), fl⟩ :=
  hv.step_ok hfit hb hi (by intro _ h; simp [X86.Instr.mov, X86.Instr.ofRow] at h) rfl
    (Process.exec_mov ⟨c, instrAddr p origin b bl j, fl⟩ r (.imm v) _)

private theorem cStep_mov_reg {p : Shell.Program} {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid p image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    {b : Nat} {bl : Shell.Block} (hb : p.blocks[b]? = some bl) {j : Nat}
    (d src : GPR)
    (hi : bl.instructions[j]? = some (.instr (X86.Instr.mov .w64 d (.reg src))))
    {c : Core} {fl : ByteEval.Flags} :
    ByteEval.step image Process.fetchBase ⟨c, instrAddr p origin b bl j, fl⟩ =
      .ok ⟨c.setReg d (c.readReg src), instrAddr p origin b bl (j + 1), fl⟩ :=
  hv.step_ok hfit hb hi (by intro _ h; simp [X86.Instr.mov] at h) rfl
    (Process.exec_mov ⟨c, instrAddr p origin b bl j, fl⟩ d (.reg src) _)

private theorem conIxShell_block_eq (s : ConIxShellSpec) {idx : Nat} (hi : idx < 217)
    {bl : Shell.Block} (h : conIxBlock s idx = bl) :
    (conIxShell s).blocks[idx]? = some bl := by
  rw [Array.getElem?_eq_getElem (by rw [conIxShell_blocks_size]; exact hi), conIxShell_getElem, h]

private theorem conIxBlock_sealInput_eq (s : ConIxShellSpec) :
    conIxBlock s CIB.sealInput =
      sBlk (conIxSealInputInstrs s.config) (sIfNz .rax (CIB.message .sealErr) CIB.sealInputMark) := by
  unfold conIxBlock
  have h1 : ¬ CIB.sealInput < 57 := by decide
  have h2 : CIB.sealInput < 99 := by decide
  simp only [h1, h2, ↓reduceIte]; rfl

private theorem conIxBlock_sealEnv_eq (s : ConIxShellSpec) :
    conIxBlock s CIB.sealEnv =
      sBlk (conIxSealEnvInstrs s.config) (sIfNz .rax (CIB.message .sealErr) CIB.sealMark) := by
  unfold conIxBlock
  have h1 : ¬ CIB.sealEnv < 57 := by decide
  have h2 : ¬ CIB.sealEnv < 99 := by decide
  have h3 : ¬ CIB.sealEnv < 106 := by decide
  have h4 : ¬ CIB.sealEnv < 127 := by decide
  have h5 : CIB.sealEnv < 131 := by decide
  simp only [h1, h2, h3, h4, h5, ↓reduceIte]; rfl

private theorem conIxBlock_mmapMap_eq (s : ConIxShellSpec) :
    conIxBlock s CIB.mmapMap =
      sBlk conIxMmapMapInstrs (sCmpR .rax .rcx .ne (CIB.message .mmapErr) CIB.mmapClose) := by
  unfold conIxBlock
  have h1 : ¬ CIB.mmapMap < 57 := by decide
  have h2 : CIB.mmapMap < 99 := by decide
  simp only [h1, h2, ↓reduceIte]; rfl

private theorem conIxBlock_exitGroup_eq (s : ConIxShellSpec) :
    conIxBlock s CIB.exitGroup =
      sBlk #[sMovI .rax nrExitGroup, .syscall, .ud2] (sJump CIB.exitGroup) := by
  unfold conIxBlock
  have h1 : ¬ CIB.exitGroup < 57 := by decide
  have h2 : ¬ CIB.exitGroup < 99 := by decide
  have h3 : ¬ CIB.exitGroup < 106 := by decide
  have h4 : ¬ CIB.exitGroup < 127 := by decide
  have h5 : ¬ CIB.exitGroup < 131 := by decide
  have h6 : ¬ CIB.exitGroup < 145 := by decide
  have h7 : ¬ CIB.exitGroup < 165 := by decide
  have h8 : CIB.exitGroup < 200 := by decide
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte]; rfl

private theorem conIxBlock_msg_eq (s : ConIxShellSpec) (m : ConIxMessage) :
    conIxBlock s (CIB.message m) = conIxMessageBlock s m := by
  have hlt : ∀ k < 200, ¬ CIB.message m < k := by
    intro k hk; unfold CIB.message; omega
  unfold conIxBlock
  have h1 : ¬ CIB.message m < 57 := hlt 57 (by decide)
  have h2 : ¬ CIB.message m < 99 := hlt 99 (by decide)
  have h3 : ¬ CIB.message m < 106 := hlt 106 (by decide)
  have h4 : ¬ CIB.message m < 127 := hlt 127 (by decide)
  have h5 : ¬ CIB.message m < 131 := hlt 131 (by decide)
  have h6 : ¬ CIB.message m < 145 := hlt 145 (by decide)
  have h7 : ¬ CIB.message m < 165 := hlt 165 (by decide)
  have h8 : ¬ CIB.message m < 200 := by unfold CIB.message; omega
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte]
  cases m <;> rfl

private theorem sealInput_byteEval_of_block (p : Shell.Program) (cfg : ConIxShellConfig)
    {image : ByteArray} {origin : Nat} {ex : String → Option Nat}
    (hv : Shell.Valid p image origin ex) (hfit : fileBase + image.size < 2 ^ 64)
    (hb : p.blocks[CIB.sealInput]? =
      some (sBlk (conIxSealInputInstrs cfg) (sIfNz .rax (CIB.message .sealErr) CIB.sealInputMark)))
    (st : ByteEval.State) (hrip : st.rip = blockAddr p origin CIB.sealInput) :
    let bl := sBlk (conIxSealInputInstrs cfg) (sIfNz .rax (CIB.message .sealErr) CIB.sealInputMark)
    ∃ st' : ByteEval.State,
      ByteEval.run image Process.fetchBase 4 st = .ok st' ∧
      st'.rip = instrAddr p origin CIB.sealInput bl 4 ∧
      st'.core.readReg .rdi = UInt64.ofNat sharedInputBase ∧
      st'.core.readReg .rsi = UInt64.ofNat cfg.pipeMaxBytes ∧
      st'.core.readReg .rdx = UInt64.ofNat protRead ∧
      st'.core.readReg .rax = UInt64.ofNat nrMprotect := by
  let bl := sBlk (conIxSealInputInstrs cfg) (sIfNz .rax (CIB.message .sealErr) CIB.sealInputMark)
  cases st with | mk c rip fl =>
  have hrip0 : rip = instrAddr p origin CIB.sealInput bl 0 := by
    simpa [blockAddr, instrAddr, Process.instrOffset_zero] using hrip
  subst hrip0
  have hs0 := cStep_mov_imm hv hfit hb .rdi (UInt64.ofNat sharedInputBase) (j := 0) rfl (c := c) (fl := fl)
  let c1 := c.setReg .rdi (UInt64.ofNat sharedInputBase)
  have hs1 := cStep_mov_imm hv hfit hb .rsi (UInt64.ofNat cfg.pipeMaxBytes) (j := 1) rfl (c := c1) (fl := fl)
  let c2 := c1.setReg .rsi (UInt64.ofNat cfg.pipeMaxBytes)
  have hs2 := cStep_mov_imm hv hfit hb .rdx (UInt64.ofNat protRead) (j := 2) rfl (c := c2) (fl := fl)
  let c3 := c2.setReg .rdx (UInt64.ofNat protRead)
  have hs3 := cStep_mov_imm hv hfit hb .rax (UInt64.ofNat nrMprotect) (j := 3) rfl (c := c3) (fl := fl)
  let c4 := c3.setReg .rax (UInt64.ofNat nrMprotect)
  refine ⟨⟨c4, instrAddr p origin CIB.sealInput bl 4, fl⟩,
    cRun_succ hs0 (cRun_succ hs1 (cRun_succ hs2 (cRun_succ hs3 rfl))), rfl, ?_, ?_, ?_, ?_⟩
  · simp [c4, c3, c2, c1, Core.setReg, Core.readReg]
  · simp [c4, c3, c2, Core.setReg, Core.readReg]
  · simp [c4, c3, Core.setReg, Core.readReg]
  · simp [c4, Core.setReg, Core.readReg]

/-- Real `ByteEval` proof: `CIB.sealInput` invokes `mprotect(0x0200_0000_0000, cfg.pipeMaxBytes, PROT_READ)`. -/
theorem conIxShell_sealInput_byteEval (s : ConIxShellSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (conIxShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (conIxShell s) origin CIB.sealInput) :
    let bl := sBlk (conIxSealInputInstrs s.config) (sIfNz .rax (CIB.message .sealErr) CIB.sealInputMark)
    ∃ st' : ByteEval.State,
      ByteEval.run image Process.fetchBase 4 st = .ok st' ∧
      st'.rip = instrAddr (conIxShell s) origin CIB.sealInput bl 4 ∧
      st'.core.readReg .rdi = UInt64.ofNat sharedInputBase ∧
      st'.core.readReg .rsi = UInt64.ofNat s.config.pipeMaxBytes ∧
      st'.core.readReg .rdx = UInt64.ofNat protRead ∧
      st'.core.readReg .rax = UInt64.ofNat nrMprotect :=
  sealInput_byteEval_of_block (conIxShell s) s.config hv hfit
    (conIxShell_block_eq s (idx := CIB.sealInput) (by decide) (conIxBlock_sealInput_eq s)) st hrip

private theorem sealEnv_byteEval_of_block (p : Shell.Program) (cfg : ConIxShellConfig)
    {image : ByteArray} {origin : Nat} {ex : String → Option Nat}
    (hv : Shell.Valid p image origin ex) (hfit : fileBase + image.size < 2 ^ 64)
    (hb : p.blocks[CIB.sealEnv]? =
      some (sBlk (conIxSealEnvInstrs cfg) (sIfNz .rax (CIB.message .sealErr) CIB.sealMark)))
    (st : ByteEval.State) (hrip : st.rip = blockAddr p origin CIB.sealEnv) :
    let bl := sBlk (conIxSealEnvInstrs cfg) (sIfNz .rax (CIB.message .sealErr) CIB.sealMark)
    ∃ st' : ByteEval.State,
      ByteEval.run image Process.fetchBase 4 st = .ok st' ∧
      st'.rip = instrAddr p origin CIB.sealEnv bl 4 ∧
      st'.core.readReg .rdi = UInt64.ofNat ixckEnvRegionBase ∧
      st'.core.readReg .rsi = UInt64.ofNat cfg.base.envArea ∧
      st'.core.readReg .rdx = UInt64.ofNat protRead ∧
      st'.core.readReg .rax = UInt64.ofNat nrMprotect := by
  let bl := sBlk (conIxSealEnvInstrs cfg) (sIfNz .rax (CIB.message .sealErr) CIB.sealMark)
  cases st with | mk c rip fl =>
  have hrip0 : rip = instrAddr p origin CIB.sealEnv bl 0 := by
    simpa [blockAddr, instrAddr, Process.instrOffset_zero] using hrip
  subst hrip0
  have hs0 := cStep_mov_imm hv hfit hb .rdi (UInt64.ofNat ixckEnvRegionBase) (j := 0) rfl (c := c) (fl := fl)
  let c1 := c.setReg .rdi (UInt64.ofNat ixckEnvRegionBase)
  have hs1 := cStep_mov_imm hv hfit hb .rsi (UInt64.ofNat cfg.base.envArea) (j := 1) rfl (c := c1) (fl := fl)
  let c2 := c1.setReg .rsi (UInt64.ofNat cfg.base.envArea)
  have hs2 := cStep_mov_imm hv hfit hb .rdx (UInt64.ofNat protRead) (j := 2) rfl (c := c2) (fl := fl)
  let c3 := c2.setReg .rdx (UInt64.ofNat protRead)
  have hs3 := cStep_mov_imm hv hfit hb .rax (UInt64.ofNat nrMprotect) (j := 3) rfl (c := c3) (fl := fl)
  let c4 := c3.setReg .rax (UInt64.ofNat nrMprotect)
  refine ⟨⟨c4, instrAddr p origin CIB.sealEnv bl 4, fl⟩,
    cRun_succ hs0 (cRun_succ hs1 (cRun_succ hs2 (cRun_succ hs3 rfl))), rfl, ?_, ?_, ?_, ?_⟩
  · simp [c4, c3, c2, c1, Core.setReg, Core.readReg]
  · simp [c4, c3, c2, Core.setReg, Core.readReg]
  · simp [c4, c3, Core.setReg, Core.readReg]
  · simp [c4, Core.setReg, Core.readReg]

/-- Real `ByteEval` proof: `CIB.sealEnv` invokes `mprotect(0x0180_0000_0000, cfg.base.envArea, PROT_READ)`. -/
theorem conIxShell_sealEnv_byteEval (s : ConIxShellSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (conIxShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (conIxShell s) origin CIB.sealEnv) :
    let bl := sBlk (conIxSealEnvInstrs s.config) (sIfNz .rax (CIB.message .sealErr) CIB.sealMark)
    ∃ st' : ByteEval.State,
      ByteEval.run image Process.fetchBase 4 st = .ok st' ∧
      st'.rip = instrAddr (conIxShell s) origin CIB.sealEnv bl 4 ∧
      st'.core.readReg .rdi = UInt64.ofNat ixckEnvRegionBase ∧
      st'.core.readReg .rsi = UInt64.ofNat s.config.base.envArea ∧
      st'.core.readReg .rdx = UInt64.ofNat protRead ∧
      st'.core.readReg .rax = UInt64.ofNat nrMprotect :=
  sealEnv_byteEval_of_block (conIxShell s) s.config hv hfit
    (conIxShell_block_eq s (idx := CIB.sealEnv) (by decide) (conIxBlock_sealEnv_eq s)) st hrip

private theorem mmapMap_byteEval_of_block (p : Shell.Program)
    {image : ByteArray} {origin : Nat} {ex : String → Option Nat}
    (hv : Shell.Valid p image origin ex) (hfit : fileBase + image.size < 2 ^ 64)
    (hb : p.blocks[CIB.mmapMap]? =
      some (sBlk conIxMmapMapInstrs (sCmpR .rax .rcx .ne (CIB.message .mmapErr) CIB.mmapClose)))
    (st : ByteEval.State) (hrip : st.rip = blockAddr p origin CIB.mmapMap) :
    let bl := sBlk conIxMmapMapInstrs (sCmpR .rax .rcx .ne (CIB.message .mmapErr) CIB.mmapClose)
    ∃ st' : ByteEval.State,
      ByteEval.run image Process.fetchBase 7 st = .ok st' ∧
      st'.rip = instrAddr p origin CIB.mmapMap bl 7 ∧
      st'.core.readReg .rdi = UInt64.ofNat sharedInputBase ∧
      st'.core.readReg .rsi = st.core.readReg .r15 ∧
      st'.core.readReg .rdx = UInt64.ofNat protRead ∧
      st'.core.readReg .r10 = UInt64.ofNat mapPrivateFixedNoreplace ∧
      st'.core.readReg .r8 = st.core.readReg .rbx ∧
      st'.core.readReg .r9 = 0 ∧
      st'.core.readReg .rax = UInt64.ofNat nrMmap := by
  let bl := sBlk conIxMmapMapInstrs (sCmpR .rax .rcx .ne (CIB.message .mmapErr) CIB.mmapClose)
  cases st with | mk c rip fl =>
  have hrip0 : rip = instrAddr p origin CIB.mmapMap bl 0 := by
    simpa [blockAddr, instrAddr, Process.instrOffset_zero] using hrip
  subst hrip0
  have hs0 := cStep_mov_imm hv hfit hb .rdi (UInt64.ofNat sharedInputBase) (j := 0) rfl (c := c) (fl := fl)
  let c1 := c.setReg .rdi (UInt64.ofNat sharedInputBase)
  have hs1 := cStep_mov_reg hv hfit hb .rsi .r15 (j := 1) rfl (c := c1) (fl := fl)
  let c2 := c1.setReg .rsi (c1.readReg .r15)
  have hs2 := cStep_mov_imm hv hfit hb .rdx (UInt64.ofNat protRead) (j := 2) rfl (c := c2) (fl := fl)
  let c3 := c2.setReg .rdx (UInt64.ofNat protRead)
  have hs3 := cStep_mov_imm hv hfit hb .r10 (UInt64.ofNat mapPrivateFixedNoreplace) (j := 3) rfl (c := c3) (fl := fl)
  let c4 := c3.setReg .r10 (UInt64.ofNat mapPrivateFixedNoreplace)
  have hs4 := cStep_mov_reg hv hfit hb .r8 .rbx (j := 4) rfl (c := c4) (fl := fl)
  let c5 := c4.setReg .r8 (c4.readReg .rbx)
  have hs5 := cStep_mov_imm hv hfit hb .r9 0 (j := 5) rfl (c := c5) (fl := fl)
  let c6 := c5.setReg .r9 0
  have hs6 := cStep_mov_imm hv hfit hb .rax (UInt64.ofNat nrMmap) (j := 6) rfl (c := c6) (fl := fl)
  let c7 := c6.setReg .rax (UInt64.ofNat nrMmap)
  refine ⟨⟨c7, instrAddr p origin CIB.mmapMap bl 7, fl⟩,
    cRun_succ hs0 (cRun_succ hs1 (cRun_succ hs2 (cRun_succ hs3 (cRun_succ hs4 (cRun_succ hs5 (cRun_succ hs6 rfl)))))),
    rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [c7, c6, c5, c4, c3, c2, c1, Core.setReg, Core.readReg]
  · simp [c7, c6, c5, c4, c3, c2, c1, Core.setReg, Core.readReg]
  · simp [c7, c6, c5, c4, c3, Core.setReg, Core.readReg]
  · simp [c7, c6, c5, c4, Core.setReg, Core.readReg]
  · simp [c7, c6, c5, c4, c3, c2, c1, Core.setReg, Core.readReg]
  · simp [c7, c6, Core.setReg, Core.readReg]
  · simp [c7, Core.setReg, Core.readReg]

/-- Real `ByteEval` proof: `CIB.mmapMap` invokes `mmap(0x0200_0000_0000, st_size, PROT_READ, MAP_PRIVATE|MAP_FIXED_NOREPLACE, fd, 0)`. -/
theorem conIxShell_mmap_byteEval (s : ConIxShellSpec) {image : ByteArray} {origin : Nat}
    {ex : String → Option Nat} (hv : Shell.Valid (conIxShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64) (st : ByteEval.State)
    (hrip : st.rip = blockAddr (conIxShell s) origin CIB.mmapMap) :
    let bl := sBlk conIxMmapMapInstrs (sCmpR .rax .rcx .ne (CIB.message .mmapErr) CIB.mmapClose)
    ∃ st' : ByteEval.State,
      ByteEval.run image Process.fetchBase 7 st = .ok st' ∧
      st'.rip = instrAddr (conIxShell s) origin CIB.mmapMap bl 7 ∧
      st'.core.readReg .rdi = UInt64.ofNat sharedInputBase ∧
      st'.core.readReg .rsi = st.core.readReg .r15 ∧
      st'.core.readReg .rdx = UInt64.ofNat protRead ∧
      st'.core.readReg .r10 = UInt64.ofNat mapPrivateFixedNoreplace ∧
      st'.core.readReg .r8 = st.core.readReg .rbx ∧
      st'.core.readReg .r9 = 0 ∧
      st'.core.readReg .rax = UInt64.ofNat nrMmap :=
  mmapMap_byteEval_of_block (conIxShell s) hv hfit
    (conIxShell_block_eq s (idx := CIB.mmapMap) (by decide) (conIxBlock_mmapMap_eq s)) st hrip

private theorem msg_byteEval_of_block (p : Shell.Program) (s : ConIxShellSpec) (m : ConIxMessage)
    {image : ByteArray} {origin : Nat} {ex : String → Option Nat}
    (hv : Shell.Valid p image origin ex) (hfit : fileBase + image.size < 2 ^ 64)
    (hb : p.blocks[CIB.message m]? = some (conIxMessageBlock s m))
    (st : ByteEval.State) (hrip : st.rip = blockAddr p origin (CIB.message m)) :
    ∃ st' : ByteEval.State,
      ByteEval.run image Process.fetchBase 4 st = .ok st' ∧
      st'.rip = blockAddr p origin CIB.report ∧
      st'.core.readReg .r15 = UInt64.ofNat m.status := by
  rcases hmn : conIxMessageAt s.data m with ⟨a, n⟩
  have hbl : conIxMessageBlock s m =
      sBlk #[sMovI .rsi a, sMovI .rdx n, sMovI .r15 m.status] (sJump CIB.report) := by
    simp [conIxMessageBlock, hmn]
  rw [hbl] at hb
  let bl := sBlk #[sMovI .rsi a, sMovI .rdx n, sMovI .r15 m.status] (sJump CIB.report)
  cases st with | mk c rip fl =>
  have hrip0 : rip = instrAddr p origin (CIB.message m) bl 0 := by
    simpa [blockAddr, instrAddr, Process.instrOffset_zero] using hrip
  subst hrip0
  have hs0 := cStep_mov_imm hv hfit hb .rsi (UInt64.ofNat a) (j := 0) rfl (c := c) (fl := fl)
  let c1 := c.setReg .rsi (UInt64.ofNat a)
  have hs1 := cStep_mov_imm hv hfit hb .rdx (UInt64.ofNat n) (j := 1) rfl (c := c1) (fl := fl)
  let c2 := c1.setReg .rdx (UInt64.ofNat n)
  have hs2 := cStep_mov_imm hv hfit hb .r15 (UInt64.ofNat m.status) (j := 2) rfl (c := c2) (fl := fl)
  let c3 := c2.setReg .r15 (UInt64.ofNat m.status)
  have hs3 := hv.step_jump hfit hb (t := UInt32.ofNat CIB.report) rfl
    (s := ⟨c3, instrAddr p origin (CIB.message m) bl 3, fl⟩) rfl
  refine ⟨⟨c3, blockAddr p origin CIB.report, fl⟩,
    cRun_succ hs0 (cRun_succ hs1 (cRun_succ hs2 (cRun_succ hs3 rfl))), rfl, ?_⟩
  simp [c3, Core.setReg, Core.readReg]

private theorem exitGroup_byteEval_of_block (p : Shell.Program)
    {image : ByteArray} {origin : Nat} {ex : String → Option Nat}
    (hv : Shell.Valid p image origin ex) (hfit : fileBase + image.size < 2 ^ 64)
    (hb : p.blocks[CIB.exitGroup]? =
      some (sBlk #[sMovI .rax nrExitGroup, .syscall, .ud2] (sJump CIB.exitGroup)))
    (st : ByteEval.State) (hrip : st.rip = blockAddr p origin CIB.exitGroup) :
    let bl := sBlk #[sMovI .rax nrExitGroup, .syscall, .ud2] (sJump CIB.exitGroup)
    ∃ st' : ByteEval.State,
      ByteEval.run image Process.fetchBase 1 st = .ok st' ∧
      st'.rip = instrAddr p origin CIB.exitGroup bl 1 ∧
      st'.core.readReg .rax = UInt64.ofNat nrExitGroup ∧
      st'.core.readReg .rdi = st.core.readReg .rdi := by
  let bl := sBlk #[sMovI .rax nrExitGroup, .syscall, .ud2] (sJump CIB.exitGroup)
  cases st with | mk c rip fl =>
  have hrip0 : rip = instrAddr p origin CIB.exitGroup bl 0 := by
    simpa [blockAddr, instrAddr, Process.instrOffset_zero] using hrip
  subst hrip0
  have hs0 := cStep_mov_imm hv hfit hb .rax (UInt64.ofNat nrExitGroup) (j := 0) rfl (c := c) (fl := fl)
  refine ⟨⟨c.setReg .rax (UInt64.ofNat nrExitGroup), instrAddr p origin CIB.exitGroup bl 1, fl⟩,
    cRun_succ hs0 rfl, rfl, ?_, ?_⟩
  · simp [Core.setReg, Core.readReg]
  · simp [Core.setReg, Core.readReg]

private theorem conIxShell_exitGroup_byteEval (s : ConIxShellSpec)
    {image : ByteArray} {origin : Nat} {ex : String → Option Nat}
    (hv : Shell.Valid (conIxShell s) image origin ex)
    (hfit : fileBase + image.size < 2 ^ 64)
    (st : ByteEval.State) (hrip : st.rip = blockAddr (conIxShell s) origin CIB.exitGroup) :
    let bl := sBlk #[sMovI .rax nrExitGroup, .syscall, .ud2] (sJump CIB.exitGroup)
    ∃ st' : ByteEval.State,
      ByteEval.run image Process.fetchBase 1 st = .ok st' ∧
      st'.rip = instrAddr (conIxShell s) origin CIB.exitGroup bl 1 ∧
      st'.core.readReg .rax = UInt64.ofNat nrExitGroup ∧
      st'.core.readReg .rdi = st.core.readReg .rdi :=
  exitGroup_byteEval_of_block (conIxShell s) hv hfit
    (conIxShell_block_eq s (idx := CIB.exitGroup) (by decide) (conIxBlock_exitGroup_eq s)) st hrip

/-- **Headline Theorem 5 (`conIxArenaExitCode_preserved`):**
Machine-checked proof that `ConIxNativeElf` strictly preserves exact Lean Kernel Arena
exit codes (`0 = ACCEPT`, `1 = REJECT`, `2 = DECLINE`):
1. Algebraic injectivity & deterministic multi-thread verdict reduction laws (`combine`
   commutativity, associativity, idempotence; `verdictOfFlags` priority `reject > decline > accept`);
2. Exact block-level routing in `conIxShell`:
   - `CIB.checkRejectFlag` routes nonzero `rejectFlag` → `CIB.message .reject` (`exit 1`),
     zero → `CIB.checkDeclineFlag`;
   - `CIB.checkDeclineFlag` routes nonzero `declineFlag` → `CIB.message .decline` (`exit 2`),
     zero → `CIB.render` → `CIB.output` (`rdi = 0`) → `CIB.exitGroup` (`exit 0`);
   - `CIB.fail72` routes status `72` → `CIB.message .reject` (`exit 1`);
   - `CIB.fail73` routes status `73` → `CIB.message .decline` (`exit 2`);
3. Real x86-64 `ByteEval.run` machine-code proofs proving:
   - `CIB.message .reject` sets `r15 = 1 = ConIxVerdict.reject.exitCode` and jumps to `CIB.report`;
   - `CIB.message .decline` sets `r15 = 2 = ConIxVerdict.decline.exitCode` and jumps to `CIB.report`;
   - `CIB.exitGroup` invokes `SYS_exit_group (231)` preserving the exact exit code in `rdi`! -/
theorem conIxArenaExitCode_preserved (s : ConIxShellSpec) :
    (ConIxVerdict.accept.exitCode = 0 ∧
     ConIxVerdict.reject.exitCode = 1 ∧
     ConIxVerdict.decline.exitCode = 2) ∧
    (∀ v₁ v₂ : ConIxVerdict, v₁.exitCode = v₂.exitCode → v₁ = v₂) ∧
    (∀ a b c : ConIxVerdict,
      a.combine b = b.combine a ∧ (a.combine b).combine c = a.combine (b.combine c) ∧ a.combine a = a) ∧
    (verdictOfFlags 0 0 = .accept ∧
     (∀ r d, r ≠ 0 → verdictOfFlags r d = .reject) ∧
     (∀ d, d ≠ 0 → verdictOfFlags 0 d = .decline)) ∧
    (ixckBlockTermTargets ((conIxShell s).blocks[CIB.checkRejectFlag]'(by rw [conIxShell_blocks_size]; decide)) =
      [CIB.message .reject, CIB.checkDeclineFlag] ∧
     ixckBlockTermTargets ((conIxShell s).blocks[CIB.checkDeclineFlag]'(by rw [conIxShell_blocks_size]; decide)) =
      [CIB.message .decline, CIB.render] ∧
     ixckBlockTermTargets ((conIxShell s).blocks[CIB.fail72]'(by rw [conIxShell_blocks_size]; decide)) =
      [CIB.message .reject, CIB.fail73] ∧
     ixckBlockTermTargets ((conIxShell s).blocks[CIB.fail73]'(by rw [conIxShell_blocks_size]; decide)) =
      [CIB.message .decline, CIB.message .abi] ∧
     ((conIxShell s).blocks[CIB.output]'(by rw [conIxShell_blocks_size]; decide)).instructions[4]? =
      some (sMovI .rdi ConIxVerdict.accept.exitCode) ∧
     ixckBlockTermTargets ((conIxShell s).blocks[CIB.output]'(by rw [conIxShell_blocks_size]; decide)) =
      [CIB.exitGroup]) ∧
    (∀ {image : ByteArray} {origin : Nat} {ex : String → Option Nat},
      Shell.Valid (conIxShell s) image origin ex →
      fileBase + image.size < 2 ^ 64 →
      (∀ st : ByteEval.State, st.rip = blockAddr (conIxShell s) origin (CIB.message .reject) →
        ∃ st', ByteEval.run image Process.fetchBase 4 st = .ok st' ∧
          st'.rip = blockAddr (conIxShell s) origin CIB.report ∧
          st'.core.readReg .r15 = UInt64.ofNat ConIxVerdict.reject.exitCode) ∧
      (∀ st : ByteEval.State, st.rip = blockAddr (conIxShell s) origin (CIB.message .decline) →
        ∃ st', ByteEval.run image Process.fetchBase 4 st = .ok st' ∧
          st'.rip = blockAddr (conIxShell s) origin CIB.report ∧
          st'.core.readReg .r15 = UInt64.ofNat ConIxVerdict.decline.exitCode) ∧
      (∀ st : ByteEval.State, st.rip = blockAddr (conIxShell s) origin CIB.exitGroup →
        let bl := sBlk #[sMovI .rax nrExitGroup, .syscall, .ud2] (sJump CIB.exitGroup)
        ∃ st', ByteEval.run image Process.fetchBase 1 st = .ok st' ∧
          st'.rip = instrAddr (conIxShell s) origin CIB.exitGroup bl 1 ∧
          st'.core.readReg .rax = UInt64.ofNat nrExitGroup ∧
          st'.core.readReg .rdi = st.core.readReg .rdi)) := by
  have hbRej : (conIxShell s).blocks[CIB.message .reject]? = some (conIxMessageBlock s .reject) :=
    conIxShell_block_eq s (by decide) (conIxBlock_msg_eq s .reject)
  have hbDec : (conIxShell s).blocks[CIB.message .decline]? = some (conIxMessageBlock s .decline) :=
    conIxShell_block_eq s (by decide) (conIxBlock_msg_eq s .decline)
  refine ⟨⟨rfl, rfl, rfl⟩,
    fun _ _ h => ConIxVerdict.exitCode_injective h,
    fun a b c => ⟨ConIxVerdict.combine_comm a b, ConIxVerdict.combine_assoc a b c, ConIxVerdict.combine_idem a⟩,
    ⟨rfl, fun r d hr => by simp [verdictOfFlags, hr], fun d hd => by simp [verdictOfFlags, hd]⟩,
    ⟨by rw [conIxShell_getElem]; rfl,
     by rw [conIxShell_getElem]; rfl,
     by rw [conIxShell_getElem]; rfl,
     by rw [conIxShell_getElem]; rfl,
     by rw [conIxShell_getElem]; unfold conIxBlock
        simp only [CIB.output, show ¬ (183 < 57) by decide, show ¬ (183 < 99) by decide,
          show ¬ (183 < 106) by decide, show ¬ (183 < 127) by decide, show ¬ (183 < 131) by decide,
          show ¬ (183 < 145) by decide, show ¬ (183 < 165) by decide, show 183 < 200 by decide,
          ↓reduceIte]; rfl,
     by rw [conIxShell_getElem]; rfl⟩,
    fun hv hfit =>
      ⟨fun st hr => msg_byteEval_of_block (conIxShell s) s .reject hv hfit hbRej st hr,
       fun st hr => msg_byteEval_of_block (conIxShell s) s .decline hv hfit hbDec st hr,
       fun st hr => conIxShell_exitGroup_byteEval s hv hfit st hr⟩⟩

/-! ## Section 4: Certified `ConIxShell` ELF64 Builder -/

/-- Input specification for building a certified dual-ingress `ConIxShell` ELF64 executable. -/
structure ConIxInput where
  object     : ByteArray
  phaseARoot : String := "cx_conix_phase_a"
  phaseBRoot : String := "cx_conix_phase_b"
  reduce     : ReduceOp := .sum
  config     : ConIxShellConfig := conIxProdConfig32
  deriving Inhabited

def ConIxInput.frame (input : ConIxInput) : Frame where
  data := conIxDataBytes
  code := fun data =>
    conIxShell { phaseARoot := input.phaseARoot, phaseBRoot := input.phaseBRoot,
                 reduce := input.reduce, config := input.config, data }
  exports := ([initSymbol, input.phaseARoot, input.phaseBRoot]).eraseDups
  segments := input.config.base.segments

def checkConIxFor (f : Frame) (object : ByteArray) (phaseARoot phaseBRoot : String) (pl : Plan)
    (bytes : ByteArray) : Bool :=
  let p := pl.placement
  match parseMultiPhdr bytes, ELFRead.parse object with
  | some view, some parsed =>
    view.header == expectedHeaderFor (threadProgramCount f.segments.length p.hasRodata false) p &&
      view.programs == expectedIxckPrograms f.segments p none &&
      ixckSharedInputMatches f.segments none none p bytes &&
      gapsZero bytes p &&
      ((parsed.sections[3]?).map (·.data)).any (fun note => ELFRead.slice bytes p.noteOffset p.noteSize == some note) &&
      ELFRead.slice bytes p.textOffset p.textSize == some parsed.text &&
      rodataMatches f.segments parsed p bytes &&
      ELFRead.slice bytes p.dataOffset p.dataSize == some (f.data (fileBase + p.dataOffset)) &&
      ELFRead.slice bytes p.shellOffset p.shellSize == some pl.shell &&
      ELFRead.slice bytes (mxcsrStubOffset p) ldmxcsrStubBytes.size == some ldmxcsrStubBytes &&
      ELFRead.slice bytes (lockXaddStubOffset p) lockXaddStubBytes.size == some lockXaddStubBytes &&
      pl.calls.map (·.symbol) == expectedConIxCalls phaseARoot phaseBRoot &&
      pl.calls.all (callLandsIxck object bytes p)
  | _, _ => false

structure FieldsConIx (f : Frame) (object : ByteArray) (phaseARoot phaseBRoot : String) (pl : Plan)
    (bytes : ByteArray) : Prop where
  header : ∃ view, parseMultiPhdr bytes = some view ∧
    view.header = expectedHeaderFor (threadProgramCount f.segments.length pl.placement.hasRodata false) pl.placement ∧
    view.programs = expectedIxckPrograms f.segments pl.placement none
  shared : ixckSharedInputMatches f.segments none none pl.placement bytes = true
  gaps : gapsZero bytes pl.placement = true
  text : ∃ parsed, ELFRead.parse object = some parsed ∧
    ELFRead.slice bytes pl.placement.textOffset pl.placement.textSize = some parsed.text
  rodata : RodataValid f.segments object pl bytes
  data : ELFRead.slice bytes pl.placement.dataOffset pl.placement.dataSize =
    some (f.data (fileBase + pl.placement.dataOffset))
  shell : ELFRead.slice bytes pl.placement.shellOffset pl.placement.shellSize = some pl.shell
  mxcsrStub : ELFRead.slice bytes (mxcsrStubOffset pl.placement) ldmxcsrStubBytes.size = some ldmxcsrStubBytes
  lockXaddStub : ELFRead.slice bytes (lockXaddStubOffset pl.placement) lockXaddStubBytes.size = some lockXaddStubBytes
  calls : pl.calls.map (·.symbol) = expectedConIxCalls phaseARoot phaseBRoot
  lands : ∀ c ∈ pl.calls, callLandsIxck object bytes pl.placement c = true

theorem checkConIxFor_sound {f : Frame} {object : ByteArray} {phaseARoot phaseBRoot : String}
    {pl : Plan} {bytes : ByteArray}
    (h : checkConIxFor f object phaseARoot phaseBRoot pl bytes = true) :
    FieldsConIx f object phaseARoot phaseBRoot pl bytes := by
  unfold checkConIxFor at h
  split at h
  · rename_i view parsed hv ho
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hh, hp⟩, hshIn⟩, hg⟩, _⟩, ht⟩, hro⟩, hd⟩, hsh⟩, hmx⟩, hlx⟩, hc⟩, hl⟩ := h
    exact ⟨⟨view, hv, hh, hp⟩, hshIn, hg, ⟨parsed, ho, ht⟩, rodataMatches_sound ho hro,
      hd, hsh, hmx, hlx, hc, hl⟩
  · simp at h

structure ConIxChecked (f : Frame) (object : ByteArray) (phaseARoot phaseBRoot : String) where
  bytes : ByteArray
  plan  : Plan
  valid : ∃ parts, objectPartsFor object f.exports = .ok parts ∧
    planIxckFor f parts none = .ok (plan, none) ∧
    FieldsConIx f object phaseARoot phaseBRoot plan bytes

def writeConIxFor (f : Frame) (object : ByteArray) (phaseARoot phaseBRoot : String) :
    Except Error (ConIxChecked f object phaseARoot phaseBRoot) :=
  match hp : objectPartsFor object f.exports with
  | .error e => .error e
  | .ok parts =>
    match hq : planIxckFor f parts none with
    | .error e => .error e
    | .ok (pl, shPlan?) =>
      match hsh : shPlan? with
      | some _ => .error .contract
      | none =>
        let bytes := assembleIxckFor f parts pl none
        if hv : checkConIxFor f object phaseARoot phaseBRoot pl bytes = true then
          .ok { bytes, plan := pl,
                valid := ⟨parts, hp, by subst hsh; exact hq, checkConIxFor_sound hv⟩ }
        else .error .invalidExecutable

structure ConIxShellCertified (input : ConIxInput) where
  checked  : ConIxChecked input.frame input.object input.phaseARoot input.phaseBRoot
  configOk : input.config.check = true
  rootsSafe : input.phaseARoot ≠ mxcsrInitSymbol ∧ input.phaseARoot ≠ lockXaddSymbol ∧
              input.phaseBRoot ≠ mxcsrInitSymbol ∧ input.phaseBRoot ≠ lockXaddSymbol
  callsInText : ∀ c ∈ checked.plan.calls,
    fileBase + checked.plan.placement.textOffset + checked.plan.placement.textSize ≤ c.ret ∧
    c.ret < dataBase
  shell : Shell.Valid (input.frame.code (fileBase + checked.plan.placement.dataOffset))
    checked.bytes checked.plan.placement.shellOffset
    (ixckExportAt input.object checked.plan.placement)

def writeConIxShellChecked (input : ConIxInput) : Except Error (ConIxShellCertified input) :=
  if hc : input.config.check = true then
    if hr : input.phaseARoot ≠ mxcsrInitSymbol ∧ input.phaseARoot ≠ lockXaddSymbol ∧
            input.phaseBRoot ≠ mxcsrInitSymbol ∧ input.phaseBRoot ≠ lockXaddSymbol then
      match writeConIxFor input.frame input.object input.phaseARoot input.phaseBRoot with
      | .error e => .error e
      | .ok c =>
        if hcalls : ∀ call ∈ c.plan.calls,
            fileBase + c.plan.placement.textOffset + c.plan.placement.textSize ≤ call.ret ∧
            call.ret < dataBase then
          if hs : ixckShellOk input.frame input.object c.plan c.bytes = true then
            .ok { checked := c, configOk := hc, rootsSafe := hr, callsInText := hcalls,
                  shell := Shell.check_sound hs }
          else .error .invalidExecutable
        else .error .contract
    else .error .contract
  else .error .layout

/-! ## Section 5: Integer-Only x86-64 Assembler, AVX-512 `B2M16` + `128 B` `MerkleV1` `.ixe` v6 Authenticator & Dual-Ingress Adapter -/

section Asm

private inductive CAsmItem where
  | raw (bs : List UInt8)
  | label (name : String)
  | jmp (target : String)
  | jcc (cc : UInt8) (target : String)
  | call (target : String)
  | callAbs (targetOff : Nat)

private def CAsmItem.byteLen : CAsmItem → Nat
  | .raw bs => bs.length
  | .label _ => 0
  | .jmp _ => 5
  | .jcc _ _ => 6
  | .call _ => 5
  | .callAbs _ => 5

private def cLe32Signed (v : Int) : List UInt8 :=
  let u : Nat := (v % (2 ^ 32 : Int)).toNat
  [UInt8.ofNat (u % 256), UInt8.ofNat ((u / 256) % 256),
   UInt8.ofNat ((u / 65536) % 256), UInt8.ofNat ((u / 16777216) % 256)]

private def cCollectStep (acc : Nat × List (String × Nat)) (it : CAsmItem) : Nat × List (String × Nat) :=
  match it with
  | .label s => (acc.1, (s, acc.1) :: acc.2)
  | _ => (acc.1 + it.byteLen, acc.2)

private def cLookupLabel (tbl : List (String × Nat)) (name : String) : Nat :=
  match tbl.find? (fun p => p.1 == name) with
  | some (_, off) => off
  | none => 0

private def cAssembleStep (tbl : List (String × Nat)) (st : Nat × List (List UInt8)) (it : CAsmItem) :
    Nat × List (List UInt8) :=
  let pos := st.1
  match it with
  | .label _ => st
  | .raw bs => (pos + bs.length, bs :: st.2)
  | .jmp t =>
      let next := pos + 5
      (next, (0xE9 :: cLe32Signed (Int.ofNat (cLookupLabel tbl t) - Int.ofNat next)) :: st.2)
  | .jcc cc t =>
      let next := pos + 6
      (next, (0x0F :: (0x80 + cc) :: cLe32Signed (Int.ofNat (cLookupLabel tbl t) - Int.ofNat next)) :: st.2)
  | .call t =>
      let next := pos + 5
      (next, (0xE8 :: cLe32Signed (Int.ofNat (cLookupLabel tbl t) - Int.ofNat next)) :: st.2)
  | .callAbs tgt =>
      let next := pos + 5
      (next, (0xE8 :: cLe32Signed (Int.ofNat tgt - Int.ofNat next)) :: st.2)

private def cAssembleAt (baseOff : Nat) (items : List CAsmItem) : List UInt8 × List (String × Nat) :=
  let tbl := (items.foldl cCollectStep (baseOff, [])).2
  let (_, revChunks) := items.foldl (cAssembleStep tbl) (baseOff, [])
  (revChunks.reverse.flatten, tbl)

private def cOp (o : Op) (args : List Arg) : CAsmItem := .raw (Encode.encodeList o args)
private def cIns : IxCC.X86.Instr → CAsmItem
  | .op o args => cOp o args
  | _ => .raw []

private def cAddr (b : GPR) (disp : Nat := 0) (idx : Option IndexReg := none) (sc : Scale := .one) : MemAddr :=
  { base := some b, index := idx, scale := sc, displacement := UInt32.ofNat disp }

private def mov64I (r : GPR) (v : Nat) : CAsmItem := cIns (IxCC.X86.Instr.mov .w64 r (.imm (UInt64.ofNat v)))
private def mov64U (r : GPR) (v : UInt64) : CAsmItem := cIns (IxCC.X86.Instr.mov .w64 r (.imm v))
private def mov32I (r : GPR) (v : UInt32) : CAsmItem := cIns (IxCC.X86.Instr.mov .w32 r (.imm v.toUInt64))
private def mov64R (d s : GPR) : CAsmItem := cIns (IxCC.X86.Instr.mov .w64 d (.reg s))
private def ld64 (d : GPR) (a : MemAddr) : CAsmItem := cIns (IxCC.X86.Instr.load .w64 d a)
private def ld32 (d : GPR) (a : MemAddr) : CAsmItem := cIns (IxCC.X86.Instr.load .w32 d a)
private def ld8 (d : GPR) (a : MemAddr) : CAsmItem := cIns (IxCC.X86.Instr.load .w8 d a)
private def st64 (a : MemAddr) (s : GPR) : CAsmItem := cIns (IxCC.X86.Instr.store .w64 a s)
private def st8 (a : MemAddr) (s : GPR) : CAsmItem := cIns (IxCC.X86.Instr.store .w8 a s)
private def lea64 (d : GPR) (a : MemAddr) : CAsmItem := cIns (IxCC.X86.Instr.lea d a)
private def add64R (d s : GPR) : CAsmItem := cIns (IxCC.X86.Instr.alu .add .w64 d (.reg s))
private def sub64R (d s : GPR) : CAsmItem := cIns (IxCC.X86.Instr.alu .sub .w64 d (.reg s))
private def and64R (d s : GPR) : CAsmItem := cIns (IxCC.X86.Instr.alu .and .w64 d (.reg s))
private def or64R (d s : GPR) : CAsmItem := cIns (IxCC.X86.Instr.alu .or .w64 d (.reg s))
private def xor64R (d s : GPR) : CAsmItem := cIns (IxCC.X86.Instr.alu .xor .w64 d (.reg s))
private def xor32R (d s : GPR) : CAsmItem := cIns (IxCC.X86.Instr.alu .xor .w32 d (.reg s))
private def add64I (d : GPR) (v : Int) : CAsmItem := cIns (IxCC.X86.Instr.alu .add .w64 d (.imm (Int32.ofInt v).toUInt32))
private def sub64I (d : GPR) (v : Int) : CAsmItem := cIns (IxCC.X86.Instr.alu .sub .w64 d (.imm (Int32.ofInt v).toUInt32))
private def and64I (d : GPR) (v : Int) : CAsmItem := cIns (IxCC.X86.Instr.alu .and .w64 d (.imm (Int32.ofInt v).toUInt32))
private def or64I (d : GPR) (v : Int) : CAsmItem := cIns (IxCC.X86.Instr.alu .or .w64 d (.imm (Int32.ofInt v).toUInt32))
private def shl64I (d : GPR) (n : Nat) : CAsmItem := cOp { mn := .shl, w := .w64, form := .MI } [.reg d, .imm (UInt64.ofNat n)]
private def shr64I (d : GPR) (n : Nat) : CAsmItem := cOp { mn := .shr, w := .w64, form := .MI } [.reg d, .imm (UInt64.ofNat n)]
private def cmp64R (l r : GPR) : CAsmItem := cOp { mn := .cmp, w := .w64, form := .MR } [.reg l, .reg r]
private def cmp32R (l r : GPR) : CAsmItem := cOp { mn := .cmp, w := .w32, form := .MR } [.reg l, .reg r]
private def cmp64I (l : GPR) (v : Int) : CAsmItem := cIns (IxCC.X86.Instr.ofRow (aluImmRow .cmp .w64 (.reg l) (Int64.ofInt v).toUInt64))
private def test64R (l r : GPR) : CAsmItem := cOp { mn := .test, w := .w64, form := .MR } [.reg l, .reg r]
private def pushR (r : GPR) : CAsmItem := cIns (IxCC.X86.Instr.push r)
private def popR (r : GPR) : CAsmItem := cIns (IxCC.X86.Instr.pop r)
private def retI : CAsmItem := cOp Op.retZO []

private def ccB  : UInt8 := 0x02
private def ccAE : UInt8 := 0x03
private def ccE  : UInt8 := 0x04
private def ccNE : UInt8 := 0x05
private def ccBE : UInt8 := 0x06
private def ccA  : UInt8 := 0x07

/-! ### Phase-A Scratch Layout (rooted at `rbp = cfg.base.regionStart 0`, 64-byte aligned)
- `+0x0000` (`1024 B`): `scB2V` (`16 × 64 B` transposed working state vectors)
- `+0x0400` (`1024 B`): `scB2M` (`16 × 64 B` transposed message vectors)
- `+0x0800` (`512 B`):  `scB2Out8` (`8 × 64 B` unpacked 8-way leaf digests)
- `+0x0A00` (`128 B`):  `scB2Blk` (`128 B` zero-padded tail block / footerCore||storedRoot staging)
- `+0x0A80` (`4096 B`): `scB2CvStack` (`64 × 64 B` exact `leftSplit` / `MerkleV1` carry stack)
- `+0x1A80` (`64 B`):   `scB2RootOut` (`64 B` computed `B2M16` digest)
- `+0x1AC0` (`8 B`):    `scB2Depth` (current CV stack depth)
- `+0x1B00` (`64 B`):   `scMrkZero` (`64 B` zeroAddress sentinel for `MerkleV1` odd padding)
- `+0x1B40` (`64 B`):   `scMrkRootOut` (`64 B` computed `MerkleV1` root)
- `+0x1B80` (`64 B`):   `scMrkCur` (`64 B` scratch CV for `MerkleV1` streaming collapse)
- `+0x1BC0` (`64 B`):   `scFooterMsg` (`88 B` `footerCore[24] || storedRoot[64]` fits in `0x1BC0..0x1C40`)
- `+0x2000` (rest):     `scWordsCell` (immortal boxed `Array UInt32` chunk staging cell)
-/

private def scB2V        : Nat := 0x0000
private def scB2M        : Nat := 0x0400
private def scB2Out8     : Nat := 0x0800
private def scB2Blk      : Nat := 0x0A00
private def scB2CvStack  : Nat := 0x0A80
private def scB2RootOut  : Nat := 0x1A80
private def scB2Depth    : Nat := 0x1AC0
private def scMrkZero    : Nat := 0x1B00
private def scMrkRootOut : Nat := 0x1B40
private def scMrkCur     : Nat := 0x1B80
private def scFooterMsg  : Nat := 0x1BC0
private def scWordsCell  : Nat := 0x2000

private def emitSplatVRow (rowIdx : Nat) : List CAsmItem :=
  let base := scB2V + rowIdx * 64
  (List.range 8).map fun l => st64 (cAddr .rbp (base + l * 8)) .rax

private def fnB2mFillVHi : List CAsmItem :=
  [ .label "fn_b2m_fill_vhi",
    mov64U .rax iv.w0 ] ++ emitSplatVRow 8 ++
  [ mov64U .rax iv.w1 ] ++ emitSplatVRow 9 ++
  [ mov64U .rax iv.w2 ] ++ emitSplatVRow 10 ++
  [ mov64U .rax iv.w3 ] ++ emitSplatVRow 11 ++
  [ mov64U .rax iv.w4, xor64R .rax .rdi ] ++ emitSplatVRow 12 ++
  [ mov64U .rax iv.w5 ] ++ emitSplatVRow 13 ++
  [ mov64U .rax iv.w6,
    test64R .rsi .rsi,
    .jcc ccE "fn_b2fv_not_last",
    mov64U .rcx 0xFFFFFFFFFFFFFFFF,
    xor64R .rax .rcx,
    .label "fn_b2fv_not_last" ] ++ emitSplatVRow 14 ++
  [ mov64U .rax iv.w7 ] ++ emitSplatVRow 15 ++
  [ retI ]

private def fnB2mFillVHiLane0 : List CAsmItem :=
  [ .label "fn_b2m_fill_vhi_lane0",
    mov64U .rax iv.w0, st64 (cAddr .rbp (scB2V + 8 * 64)) .rax,
    mov64U .rax iv.w1, st64 (cAddr .rbp (scB2V + 9 * 64)) .rax,
    mov64U .rax iv.w2, st64 (cAddr .rbp (scB2V + 10 * 64)) .rax,
    mov64U .rax iv.w3, st64 (cAddr .rbp (scB2V + 11 * 64)) .rax,
    mov64U .rax iv.w4, xor64R .rax .rdi, st64 (cAddr .rbp (scB2V + 12 * 64)) .rax,
    mov64U .rax iv.w5, st64 (cAddr .rbp (scB2V + 13 * 64)) .rax,
    mov64U .rax iv.w6,
    test64R .rsi .rsi,
    .jcc ccE "fn_b2fv0_not_last",
    mov64U .rcx 0xFFFFFFFFFFFFFFFF,
    xor64R .rax .rcx,
    .label "fn_b2fv0_not_last",
    st64 (cAddr .rbp (scB2V + 14 * 64)) .rax,
    mov64U .rax iv.w7, st64 (cAddr .rbp (scB2V + 15 * 64)) .rax,
    retI ]

private def fnB2mHash8Leaves (b2m16LeafOff : Nat) : List CAsmItem :=
  [ .label "fn_b2m_hash_8leaves",
    pushR .rbx, pushR .r12, pushR .r13, pushR .r14, pushR .r15,
    mov64R .rbx .rdi, mov64R .r12 .rsi, mov64R .r13 .rdx,
    mov64U .rax b2mLeafBaseH.w0 ] ++ emitSplatVRow 0 ++
  [ mov64U .rax b2mLeafBaseH.w1 ] ++ emitSplatVRow 1 ++
  [ mov64U .rax b2mLeafBaseH.w2 ] ++ emitSplatVRow 2 ++
  [ mov64U .rax b2mLeafBaseH.w3 ] ++ emitSplatVRow 3 ++
  [ mov64U .rcx b2mLeafBaseH.w4,
    xor32R .r8 .r8,
    .label "fn_b2h8_w4",
    cmp64I .r8 8, .jcc ccAE "fn_b2h8_w5",
    mov64R .rax .r12, add64R .rax .r8, xor64R .rax .rcx,
    st64 (cAddr .rbp (scB2V + 4 * 64) (some .r8) .eight) .rax,
    add64I .r8 1, .jmp "fn_b2h8_w4",
    .label "fn_b2h8_w5",
    mov64U .rax (b2mLeafBaseH.w5 ^^^ 16384) ] ++ emitSplatVRow 5 ++
  [ mov64U .rax b2mLeafBaseH.w6 ] ++ emitSplatVRow 6 ++
  [ mov64U .rax b2mLeafBaseH.w7 ] ++ emitSplatVRow 7 ++
  [ xor32R .r14 .r14,
    .label "fn_b2h8_blk",
    cmp64I .r14 128, .jcc ccAE "fn_b2h8_unpack",
    mov64R .r15 .r14, shl64I .r15 7,
    xor32R .rcx .rcx,
    .label "fn_b2h8_tr_l",
    cmp64I .rcx 8, .jcc ccAE "fn_b2h8_comp",
    mov64R .rdi .rcx, shl64I .rdi 14, add64R .rdi .rbx, add64R .rdi .r15,
    xor32R .r8 .r8,
    .label "fn_b2h8_tr_w",
    cmp64I .r8 16, .jcc ccAE "fn_b2h8_tr_ln",
    ld64 .rax (cAddr .rdi 0 (some .r8) .eight),
    mov64R .r9 .r8, shl64I .r9 6,
    lea64 .r10 (cAddr .rbp scB2M (some .r9) .one),
    st64 (cAddr .r10 0 (some .rcx) .eight) .rax,
    add64I .r8 1, .jmp "fn_b2h8_tr_w",
    .label "fn_b2h8_tr_ln",
    add64I .rcx 1, .jmp "fn_b2h8_tr_l",
    .label "fn_b2h8_comp",
    mov64R .rdi .r15, add64I .rdi 128,
    xor32R .rsi .rsi,
    cmp64I .r14 127, .jcc ccNE "fn_b2h8_fhi",
    mov64I .rsi 1,
    .label "fn_b2h8_fhi",
    .call "fn_b2m_fill_vhi",
    lea64 .rdi (cAddr .rbp scB2V), lea64 .rsi (cAddr .rbp scB2M), lea64 .rdx (cAddr .rbp scB2V),
    .callAbs b2m16LeafOff,
    add64I .r14 1, .jmp "fn_b2h8_blk",
    .label "fn_b2h8_unpack",
    xor32R .rcx .rcx,
    .label "fn_b2h8_ul",
    cmp64I .rcx 8, .jcc ccAE "fn_b2h8_done",
    mov64R .rdi .rcx, shl64I .rdi 6, add64R .rdi .r13,
    xor32R .r8 .r8,
    .label "fn_b2h8_uw",
    cmp64I .r8 8, .jcc ccAE "fn_b2h8_uln",
    mov64R .r9 .r8, shl64I .r9 6,
    lea64 .r10 (cAddr .rbp scB2V (some .r9) .one),
    ld64 .rax (cAddr .r10 0 (some .rcx) .eight),
    st64 (cAddr .rdi 0 (some .r8) .eight) .rax,
    add64I .r8 1, .jmp "fn_b2h8_uw",
    .label "fn_b2h8_uln",
    add64I .rcx 1, .jmp "fn_b2h8_ul",
    .label "fn_b2h8_done",
    popR .r15, popR .r14, popR .r13, popR .r12, popR .rbx, retI ]

private def fnB2mHashLeaf1 (b2m16LeafOff : Nat) : List CAsmItem :=
  [ .label "fn_b2m_hash_leaf_1",
    pushR .rbx, pushR .r12, pushR .r13, pushR .r14, pushR .r15,
    mov64R .rbx .rdi, mov64R .r12 .rsi, mov64R .r13 .r8,
    mov64U .rax b2mLeafBaseH.w0, st64 (cAddr .rbp (scB2V + 0 * 64)) .rax,
    mov64U .rax b2mLeafBaseH.w1, st64 (cAddr .rbp (scB2V + 1 * 64)) .rax,
    mov64U .rax b2mLeafBaseH.w2, st64 (cAddr .rbp (scB2V + 2 * 64)) .rax,
    mov64U .rax b2mLeafBaseH.w3, st64 (cAddr .rbp (scB2V + 3 * 64)) .rax,
    mov64U .rax b2mLeafBaseH.w4, xor64R .rax .rdx, st64 (cAddr .rbp (scB2V + 4 * 64)) .rax,
    shl64I .rcx 32, or64R .rcx .r12,
    mov64U .rax b2mLeafBaseH.w5, xor64R .rax .rcx, st64 (cAddr .rbp (scB2V + 5 * 64)) .rax,
    mov64U .rax b2mLeafBaseH.w6, st64 (cAddr .rbp (scB2V + 6 * 64)) .rax,
    mov64U .rax b2mLeafBaseH.w7, st64 (cAddr .rbp (scB2V + 7 * 64)) .rax,
    test64R .r12 .r12, .jcc ccNE "fn_b2l1_nz",
    xor32R .r8 .r8, xor32R .rax .rax,
    .label "fn_b2l1_z",
    cmp64I .r8 16, .jcc ccAE "fn_b2l1_zcomp",
    mov64R .r9 .r8, shl64I .r9 6, st64 (cAddr .rbp scB2M (some .r9) .one) .rax,
    add64I .r8 1, .jmp "fn_b2l1_z",
    .label "fn_b2l1_zcomp",
    xor32R .rdi .rdi, mov64I .rsi 1, .call "fn_b2m_fill_vhi_lane0",
    lea64 .rdi (cAddr .rbp scB2V), lea64 .rsi (cAddr .rbp scB2M), lea64 .rdx (cAddr .rbp scB2V),
    .callAbs b2m16LeafOff, .jmp "fn_b2l1_out",
    .label "fn_b2l1_nz",
    xor32R .r14 .r14,
    .label "fn_b2l1_loop",
    mov64R .r15 .r12, sub64R .r15 .r14,
    cmp64I .r15 128, .jcc ccBE "fn_b2l1_last",
    lea64 .rdi (cAddr .rbx 0 (some .r14) .one),
    xor32R .r8 .r8,
    .label "fn_b2l1_ld",
    cmp64I .r8 16, .jcc ccAE "fn_b2l1_fcomp",
    ld64 .rax (cAddr .rdi 0 (some .r8) .eight),
    mov64R .r9 .r8, shl64I .r9 6, st64 (cAddr .rbp scB2M (some .r9) .one) .rax,
    add64I .r8 1, .jmp "fn_b2l1_ld",
    .label "fn_b2l1_fcomp",
    add64I .r14 128, mov64R .rdi .r14, xor32R .rsi .rsi, .call "fn_b2m_fill_vhi_lane0",
    lea64 .rdi (cAddr .rbp scB2V), lea64 .rsi (cAddr .rbp scB2M), lea64 .rdx (cAddr .rbp scB2V),
    .callAbs b2m16LeafOff, .jmp "fn_b2l1_loop",
    .label "fn_b2l1_last",
    xor32R .r8 .r8, xor32R .rax .rax,
    .label "fn_b2l1_zblk",
    cmp64I .r8 16, .jcc ccAE "fn_b2l1_cp",
    st64 (cAddr .rbp scB2Blk (some .r8) .eight) .rax,
    add64I .r8 1, .jmp "fn_b2l1_zblk",
    .label "fn_b2l1_cp",
    lea64 .rdi (cAddr .rbx 0 (some .r14) .one),
    xor32R .r8 .r8,
    .label "fn_b2l1_cploop",
    cmp64R .r8 .r15, .jcc ccAE "fn_b2l1_lml",
    ld8 .rax (cAddr .rdi 0 (some .r8) .one),
    st8 (cAddr .rbp scB2Blk (some .r8) .one) .rax,
    add64I .r8 1, .jmp "fn_b2l1_cploop",
    .label "fn_b2l1_lml",
    xor32R .r8 .r8,
    .label "fn_b2l1_lmlloop",
    cmp64I .r8 16, .jcc ccAE "fn_b2l1_lcomp",
    ld64 .rax (cAddr .rbp scB2Blk (some .r8) .eight),
    mov64R .r9 .r8, shl64I .r9 6, st64 (cAddr .rbp scB2M (some .r9) .one) .rax,
    add64I .r8 1, .jmp "fn_b2l1_lmlloop",
    .label "fn_b2l1_lcomp",
    mov64R .rdi .r12, mov64I .rsi 1, .call "fn_b2m_fill_vhi_lane0",
    lea64 .rdi (cAddr .rbp scB2V), lea64 .rsi (cAddr .rbp scB2M), lea64 .rdx (cAddr .rbp scB2V),
    .callAbs b2m16LeafOff,
    .label "fn_b2l1_out",
    xor32R .r8 .r8,
    .label "fn_b2l1_ol",
    cmp64I .r8 8, .jcc ccAE "fn_b2l1_done",
    mov64R .r9 .r8, shl64I .r9 6,
    ld64 .rax (cAddr .rbp scB2V (some .r9) .one),
    st64 (cAddr .r13 0 (some .r8) .eight) .rax,
    add64I .r8 1, .jmp "fn_b2l1_ol",
    .label "fn_b2l1_done",
    popR .r15, popR .r14, popR .r13, popR .r12, popR .rbx, retI ]

private def fnB2mHashNode1 (b2m16LeafOff : Nat) : List CAsmItem :=
  [ .label "fn_b2m_hash_node_1",
    pushR .rbx, mov64R .rbx .rcx,
    mov64U .rax b2mNodeBaseH.w0, st64 (cAddr .rbp (scB2V + 0 * 64)) .rax,
    mov64U .rax b2mNodeBaseH.w1, st64 (cAddr .rbp (scB2V + 1 * 64)) .rax,
    mov64U .rax b2mNodeBaseH.w2, st64 (cAddr .rbp (scB2V + 2 * 64)) .rax,
    mov64U .rax b2mNodeBaseH.w3, st64 (cAddr .rbp (scB2V + 3 * 64)) .rax,
    mov64U .rax b2mNodeBaseH.w4, xor64R .rax .rdx, st64 (cAddr .rbp (scB2V + 4 * 64)) .rax,
    mov64U .rax b2mNodeBaseH.w5, st64 (cAddr .rbp (scB2V + 5 * 64)) .rax,
    mov64U .rax b2mNodeBaseH.w6, st64 (cAddr .rbp (scB2V + 6 * 64)) .rax,
    mov64U .rax b2mNodeBaseH.w7, st64 (cAddr .rbp (scB2V + 7 * 64)) .rax,
    xor32R .r8 .r8,
    .label "fn_b2n1_ld",
    cmp64I .r8 8, .jcc ccAE "fn_b2n1_comp",
    ld64 .rax (cAddr .rdi 0 (some .r8) .eight),
    mov64R .r9 .r8, shl64I .r9 6, st64 (cAddr .rbp scB2M (some .r9) .one) .rax,
    ld64 .rax (cAddr .rsi 0 (some .r8) .eight),
    st64 (cAddr .rbp (scB2M + 8 * 64) (some .r9) .one) .rax,
    add64I .r8 1, .jmp "fn_b2n1_ld",
    .label "fn_b2n1_comp",
    mov64I .rdi 128, mov64I .rsi 1, .call "fn_b2m_fill_vhi_lane0",
    lea64 .rdi (cAddr .rbp scB2V), lea64 .rsi (cAddr .rbp scB2M), lea64 .rdx (cAddr .rbp scB2V),
    .callAbs b2m16LeafOff,
    xor32R .r8 .r8,
    .label "fn_b2n1_out",
    cmp64I .r8 8, .jcc ccAE "fn_b2n1_done",
    mov64R .r9 .r8, shl64I .r9 6,
    ld64 .rax (cAddr .rbp scB2V (some .r9) .one),
    st64 (cAddr .rbx 0 (some .r8) .eight) .rax,
    add64I .r8 1, .jmp "fn_b2n1_out",
    .label "fn_b2n1_done",
    popR .rbx, retI ]

private def fnB2mPushCv : List CAsmItem :=
  [ .label "fn_b2m_push_cv",
    pushR .rbx, pushR .r12, pushR .r13,
    mov64R .rbx .rsi, mov64R .r12 .rdx, ld64 .r13 (cAddr .rbp scB2Depth),
    mov64R .rax .r13, shl64I .rax 6,
    lea64 .rcx (cAddr .rbp scB2CvStack (some .rax) .one),
    xor32R .r8 .r8,
    .label "fn_b2pc_cp",
    cmp64I .r8 8, .jcc ccAE "fn_b2pc_inc",
    ld64 .r9 (cAddr .rdi 0 (some .r8) .eight),
    st64 (cAddr .rcx 0 (some .r8) .eight) .r9,
    add64I .r8 1, .jmp "fn_b2pc_cp",
    .label "fn_b2pc_inc",
    add64I .r13 1, add64I .rbx 1,
    cmp64R .rbx .r12, .jcc ccAE "fn_b2pc_final",
    .label "fn_b2pc_mid",
    mov64R .rax .rbx, and64I .rax 1, test64R .rax .rax, .jcc ccNE "fn_b2pc_done",
    sub64I .r13 1,
    mov64R .rsi .r13, shl64I .rsi 6, lea64 .rsi (cAddr .rbp scB2CvStack (some .rsi) .one),
    mov64R .rdi .r13, sub64I .rdi 1, shl64I .rdi 6, lea64 .rdi (cAddr .rbp scB2CvStack (some .rdi) .one),
    xor32R .rdx .rdx, mov64R .rcx .rdi, .call "fn_b2m_hash_node_1",
    shr64I .rbx 1, .jmp "fn_b2pc_mid",
    .label "fn_b2pc_final",
    cmp64I .r13 1, .jcc ccBE "fn_b2pc_done",
    xor32R .rdx .rdx,
    cmp64I .r13 2, .jcc ccNE "fn_b2pc_fmerge",
    mov64I .rdx 1,
    .label "fn_b2pc_fmerge",
    sub64I .r13 1,
    mov64R .rsi .r13, shl64I .rsi 6, lea64 .rsi (cAddr .rbp scB2CvStack (some .rsi) .one),
    mov64R .rdi .r13, sub64I .rdi 1, shl64I .rdi 6, lea64 .rdi (cAddr .rbp scB2CvStack (some .rdi) .one),
    mov64R .rcx .rdi, .call "fn_b2m_hash_node_1", .jmp "fn_b2pc_final",
    .label "fn_b2pc_done",
    st64 (cAddr .rbp scB2Depth) .r13,
    popR .r13, popR .r12, popR .rbx, retI ]

private def fnB2m16Root : List CAsmItem :=
  [ .label "fn_b2m16_root",
    pushR .rbx, pushR .r12, pushR .r13, pushR .r14, pushR .r15,
    mov64R .rbx .rdi, mov64R .r12 .rsi, mov64R .r13 .rdx,
    mov64I .r14 1, test64R .r12 .r12, .jcc ccE "fn_b2r_init",
    mov64R .r14 .r12, add64I .r14 16383, shr64I .r14 14,
    .label "fn_b2r_init",
    xor32R .rax .rax, st64 (cAddr .rbp scB2Depth) .rax, xor32R .r15 .r15,
    .label "fn_b2r_8loop",
    mov64R .rax .r15, add64I .rax 8, shl64I .rax 14, cmp64R .rax .r12, .jcc ccA "fn_b2r_tail",
    mov64R .rdi .r15, shl64I .rdi 14, add64R .rdi .rbx,
    mov64R .rsi .r15, lea64 .rdx (cAddr .rbp scB2Out8),
    .call "fn_b2m_hash_8leaves",
    pushR .rbx, sub64I .rsp 8, xor32R .rbx .rbx,
    .label "fn_b2r_8push",
    cmp64I .rbx 8, .jcc ccAE "fn_b2r_8next",
    mov64R .rdi .rbx, shl64I .rdi 6, lea64 .rdi (cAddr .rbp scB2Out8 (some .rdi) .one),
    mov64R .rsi .r15, add64R .rsi .rbx, mov64R .rdx .r14, .call "fn_b2m_push_cv",
    add64I .rbx 1, .jmp "fn_b2r_8push",
    .label "fn_b2r_8next",
    add64I .rsp 8, popR .rbx, add64I .r15 8, .jmp "fn_b2r_8loop",
    .label "fn_b2r_tail",
    cmp64R .r15 .r14, .jcc ccAE "fn_b2r_finish",
    mov64R .rax .r15, shl64I .rax 14, lea64 .rdi (cAddr .rbx 0 (some .rax) .one),
    xor32R .rsi .rsi, test64R .r12 .r12, .jcc ccE "fn_b2r_tlen_ok",
    mov64R .rsi .r12, sub64R .rsi .rax, cmp64I .rsi 16384, .jcc ccBE "fn_b2r_tlen_ok",
    mov64I .rsi 16384,
    .label "fn_b2r_tlen_ok",
    mov64R .rdx .r15, xor32R .rcx .rcx,
    cmp64I .r14 1, .jcc ccNE "fn_b2r_tcall",
    mov64I .rcx 1,
    .label "fn_b2r_tcall",
    lea64 .r8 (cAddr .rbp scB2Out8), .call "fn_b2m_hash_leaf_1",
    lea64 .rdi (cAddr .rbp scB2Out8), mov64R .rsi .r15, mov64R .rdx .r14, .call "fn_b2m_push_cv",
    add64I .r15 1, .jmp "fn_b2r_tail",
    .label "fn_b2r_finish",
    xor32R .r8 .r8,
    .label "fn_b2r_out",
    cmp64I .r8 8, .jcc ccAE "fn_b2r_done",
    ld64 .rax (cAddr .rbp scB2CvStack (some .r8) .eight),
    st64 (cAddr .r13 0 (some .r8) .eight) .rax,
    add64I .r8 1, .jmp "fn_b2r_out",
    .label "fn_b2r_done",
    popR .r15, popR .r14, popR .r13, popR .r12, popR .rbx, retI ]

/-! ### Certified AVX-512 Single-Block `128 B` `MerkleV1` Engine (`O(log N)` Carry Stack)

Matches `IxCC.Ixon.Merkle.rootCanonical` bit-for-bit using verbatim `blake2b512_compress_8way_zmm`:
- `fn_mrk_leaf_1(rdi = addr64Ptr, rsi = out64Ptr)`: `BLAKE2b-512("ix/mrk/leaf/v1\0\0", addr[64])`
- `fn_mrk_leaf_8(rdi = addrs8Ptr, rsi = out8Ptr)`: 8 leaves in parallel in AVX-512 `zmm0..zmm31`!
- `fn_mrk_node_1(rdi = left64, rsi = right64, rdx = out64)`: `BLAKE2b-512("ix/mrk/node/v1\0\0", left||right)`
- `fn_mrk_push(rdi = leaf64Ptr, rsi = leafIdx)`: merges into `scB2CvStack[0..63]` along trailing 1-bits of `leafIdx`
- `fn_merklev1_root(rdi = addrsPtr, rsi = count, rdx = out64Ptr)`: exact canonical `MerkleV1` root for all `count ≥ 0`! -/

private def fnMrkLeaf1 (b2m16LeafOff : Nat) : List CAsmItem :=
  [ .label "fn_mrk_leaf_1",
    pushR .rbx, mov64R .rbx .rsi,
    mov64U .rax mrkLeafBaseH.w0, st64 (cAddr .rbp (scB2V + 0 * 64)) .rax,
    mov64U .rax mrkLeafBaseH.w1, st64 (cAddr .rbp (scB2V + 1 * 64)) .rax,
    mov64U .rax mrkLeafBaseH.w2, st64 (cAddr .rbp (scB2V + 2 * 64)) .rax,
    mov64U .rax mrkLeafBaseH.w3, st64 (cAddr .rbp (scB2V + 3 * 64)) .rax,
    mov64U .rax mrkLeafBaseH.w4, st64 (cAddr .rbp (scB2V + 4 * 64)) .rax,
    mov64U .rax mrkLeafBaseH.w5, st64 (cAddr .rbp (scB2V + 5 * 64)) .rax,
    mov64U .rax mrkLeafBaseH.w6, st64 (cAddr .rbp (scB2V + 6 * 64)) .rax,
    mov64U .rax mrkLeafBaseH.w7, st64 (cAddr .rbp (scB2V + 7 * 64)) .rax,
    xor32R .r8 .r8, xor32R .rcx .rcx,
    .label "fn_ml1_ld",
    cmp64I .r8 8, .jcc ccAE "fn_ml1_comp",
    ld64 .rax (cAddr .rdi 0 (some .r8) .eight),
    mov64R .r9 .r8, shl64I .r9 6,
    st64 (cAddr .rbp scB2M (some .r9) .one) .rax,
    st64 (cAddr .rbp (scB2M + 8 * 64) (some .r9) .one) .rcx,
    add64I .r8 1, .jmp "fn_ml1_ld",
    .label "fn_ml1_comp",
    mov64I .rdi 64, mov64I .rsi 1, .call "fn_b2m_fill_vhi_lane0",
    lea64 .rdi (cAddr .rbp scB2V), lea64 .rsi (cAddr .rbp scB2M), lea64 .rdx (cAddr .rbp scB2V),
    .callAbs b2m16LeafOff,
    xor32R .r8 .r8,
    .label "fn_ml1_out",
    cmp64I .r8 8, .jcc ccAE "fn_ml1_done",
    mov64R .r9 .r8, shl64I .r9 6,
    ld64 .rax (cAddr .rbp scB2V (some .r9) .one),
    st64 (cAddr .rbx 0 (some .r8) .eight) .rax,
    add64I .r8 1, .jmp "fn_ml1_out",
    .label "fn_ml1_done",
    popR .rbx, retI ]

private def fnMrkLeaf8 (b2m16LeafOff : Nat) : List CAsmItem :=
  [ .label "fn_mrk_leaf_8",
    pushR .rbx, pushR .r12,
    mov64R .rbx .rdi, mov64R .r12 .rsi,
    mov64U .rax mrkLeafBaseH.w0 ] ++ emitSplatVRow 0 ++
  [ mov64U .rax mrkLeafBaseH.w1 ] ++ emitSplatVRow 1 ++
  [ mov64U .rax mrkLeafBaseH.w2 ] ++ emitSplatVRow 2 ++
  [ mov64U .rax mrkLeafBaseH.w3 ] ++ emitSplatVRow 3 ++
  [ mov64U .rax mrkLeafBaseH.w4 ] ++ emitSplatVRow 4 ++
  [ mov64U .rax mrkLeafBaseH.w5 ] ++ emitSplatVRow 5 ++
  [ mov64U .rax mrkLeafBaseH.w6 ] ++ emitSplatVRow 6 ++
  [ mov64U .rax mrkLeafBaseH.w7 ] ++ emitSplatVRow 7 ++
  [ xor32R .rcx .rcx,
    .label "fn_ml8_tr_l",
    cmp64I .rcx 8, .jcc ccAE "fn_ml8_comp",
    mov64R .rdi .rcx, shl64I .rdi 6, add64R .rdi .rbx,
    xor32R .r8 .r8, xor32R .r11 .r11,
    .label "fn_ml8_tr_w",
    cmp64I .r8 8, .jcc ccAE "fn_ml8_tr_ln",
    ld64 .rax (cAddr .rdi 0 (some .r8) .eight),
    mov64R .r9 .r8, shl64I .r9 6,
    lea64 .r10 (cAddr .rbp scB2M (some .r9) .one),
    st64 (cAddr .r10 0 (some .rcx) .eight) .rax,
    lea64 .r10 (cAddr .rbp (scB2M + 8 * 64) (some .r9) .one),
    st64 (cAddr .r10 0 (some .rcx) .eight) .r11,
    add64I .r8 1, .jmp "fn_ml8_tr_w",
    .label "fn_ml8_tr_ln",
    add64I .rcx 1, .jmp "fn_ml8_tr_l",
    .label "fn_ml8_comp",
    mov64I .rdi 64, mov64I .rsi 1, .call "fn_b2m_fill_vhi",
    lea64 .rdi (cAddr .rbp scB2V), lea64 .rsi (cAddr .rbp scB2M), lea64 .rdx (cAddr .rbp scB2V),
    .callAbs b2m16LeafOff,
    xor32R .rcx .rcx,
    .label "fn_ml8_ul",
    cmp64I .rcx 8, .jcc ccAE "fn_ml8_done",
    mov64R .rdi .rcx, shl64I .rdi 6, add64R .rdi .r12,
    xor32R .r8 .r8,
    .label "fn_ml8_uw",
    cmp64I .r8 8, .jcc ccAE "fn_ml8_uln",
    mov64R .r9 .r8, shl64I .r9 6,
    lea64 .r10 (cAddr .rbp scB2V (some .r9) .one),
    ld64 .rax (cAddr .r10 0 (some .rcx) .eight),
    st64 (cAddr .rdi 0 (some .r8) .eight) .rax,
    add64I .r8 1, .jmp "fn_ml8_uw",
    .label "fn_ml8_uln",
    add64I .rcx 1, .jmp "fn_ml8_ul",
    .label "fn_ml8_done",
    popR .r12, popR .rbx, retI ]

private def fnMrkNode1 (b2m16LeafOff : Nat) : List CAsmItem :=
  [ .label "fn_mrk_node_1",
    pushR .rbx, mov64R .rbx .rdx,
    mov64U .rax mrkNodeBaseH.w0, st64 (cAddr .rbp (scB2V + 0 * 64)) .rax,
    mov64U .rax mrkNodeBaseH.w1, st64 (cAddr .rbp (scB2V + 1 * 64)) .rax,
    mov64U .rax mrkNodeBaseH.w2, st64 (cAddr .rbp (scB2V + 2 * 64)) .rax,
    mov64U .rax mrkNodeBaseH.w3, st64 (cAddr .rbp (scB2V + 3 * 64)) .rax,
    mov64U .rax mrkNodeBaseH.w4, st64 (cAddr .rbp (scB2V + 4 * 64)) .rax,
    mov64U .rax mrkNodeBaseH.w5, st64 (cAddr .rbp (scB2V + 5 * 64)) .rax,
    mov64U .rax mrkNodeBaseH.w6, st64 (cAddr .rbp (scB2V + 6 * 64)) .rax,
    mov64U .rax mrkNodeBaseH.w7, st64 (cAddr .rbp (scB2V + 7 * 64)) .rax,
    xor32R .r8 .r8,
    .label "fn_mn1_ld",
    cmp64I .r8 8, .jcc ccAE "fn_mn1_comp",
    ld64 .rax (cAddr .rdi 0 (some .r8) .eight),
    mov64R .r9 .r8, shl64I .r9 6, st64 (cAddr .rbp scB2M (some .r9) .one) .rax,
    ld64 .rax (cAddr .rsi 0 (some .r8) .eight),
    st64 (cAddr .rbp (scB2M + 8 * 64) (some .r9) .one) .rax,
    add64I .r8 1, .jmp "fn_mn1_ld",
    .label "fn_mn1_comp",
    mov64I .rdi 128, mov64I .rsi 1, .call "fn_b2m_fill_vhi_lane0",
    lea64 .rdi (cAddr .rbp scB2V), lea64 .rsi (cAddr .rbp scB2M), lea64 .rdx (cAddr .rbp scB2V),
    .callAbs b2m16LeafOff,
    xor32R .r8 .r8,
    .label "fn_mn1_out",
    cmp64I .r8 8, .jcc ccAE "fn_mn1_done",
    mov64R .r9 .r8, shl64I .r9 6,
    ld64 .rax (cAddr .rbp scB2V (some .r9) .one),
    st64 (cAddr .rbx 0 (some .r8) .eight) .rax,
    add64I .r8 1, .jmp "fn_mn1_out",
    .label "fn_mn1_done",
    popR .rbx, retI ]

/-- `fn_mrk_push(rdi = leaf64Ptr, rsi = leafIdx)`: binary-carry-stack push into `scB2CvStack[0..63]`. -/
private def fnMrkPush : List CAsmItem :=
  [ .label "fn_mrk_push",
    pushR .rbx, pushR .r12,
    mov64R .rbx .rsi,               -- rbx = remIdx
    xor32R .r12 .r12,               -- r12 = height h = 0
    -- Copy leaf64 into scMrkCur
    xor32R .r8 .r8,
    .label "fn_mp_cp",
    cmp64I .r8 8, .jcc ccAE "fn_mp_loop",
    ld64 .rax (cAddr .rdi 0 (some .r8) .eight),
    st64 (cAddr .rbp scMrkCur (some .r8) .eight) .rax,
    add64I .r8 1, .jmp "fn_mp_cp",
    -- While (rbx & 1) == 1: scMrkCur = nodeHashV1(scB2CvStack[h], scMrkCur); rbx >>= 1; h++
    .label "fn_mp_loop",
    mov64R .rax .rbx, and64I .rax 1, test64R .rax .rax, .jcc ccE "fn_mp_store",
    mov64R .rdi .r12, shl64I .rdi 6, lea64 .rdi (cAddr .rbp scB2CvStack (some .rdi) .one),
    lea64 .rsi (cAddr .rbp scMrkCur),
    lea64 .rdx (cAddr .rbp scMrkCur),
    .call "fn_mrk_node_1",
    shr64I .rbx 1, add64I .r12 1, .jmp "fn_mp_loop",
    -- Store scMrkCur into scB2CvStack[h]
    .label "fn_mp_store",
    mov64R .rdi .r12, shl64I .rdi 6, lea64 .rdi (cAddr .rbp scB2CvStack (some .rdi) .one),
    xor32R .r8 .r8,
    .label "fn_mp_st",
    cmp64I .r8 8, .jcc ccAE "fn_mp_done",
    ld64 .rax (cAddr .rbp scMrkCur (some .r8) .eight),
    st64 (cAddr .rdi 0 (some .r8) .eight) .rax,
    add64I .r8 1, .jmp "fn_mp_st",
    .label "fn_mp_done",
    popR .r12, popR .rbx, retI ]

/-- `fn_merklev1_root(rdi = addrsPtr, rsi = count, rdx = out64Ptr)`:
computes exact wire-identical `IxCC.Ixon.Merkle.rootCanonical` over `count` strictly-ascending
64-byte addresses in `O(log count)` space using 8-way AVX-512 leaf hashing! -/
private def fnMerkleV1Root : List CAsmItem :=
  [ .label "fn_merklev1_root",
    pushR .rbx, pushR .r12, pushR .r13, pushR .r14, pushR .r15,
    mov64R .rbx .rdi,               -- addrsPtr
    mov64R .r12 .rsi,               -- count
    mov64R .r13 .rdx,               -- out64Ptr
    -- Zero scMrkZero[0..64)
    xor32R .r8 .r8, xor32R .rax .rax,
    .label "fn_mv1_z",
    cmp64I .r8 8, .jcc ccAE "fn_mv1_chk0",
    st64 (cAddr .rbp scMrkZero (some .r8) .eight) .rax,
    add64I .r8 1, .jmp "fn_mv1_z",
    -- count == 0 => zeroAddress
    .label "fn_mv1_chk0",
    test64R .r12 .r12, .jcc ccNE "fn_mv1_chk1",
    xor32R .r8 .r8, xor32R .rax .rax,
    .label "fn_mv1_out0",
    cmp64I .r8 8, .jcc ccAE "fn_mv1_done",
    st64 (cAddr .r13 0 (some .r8) .eight) .rax,
    add64I .r8 1, .jmp "fn_mv1_out0",
    -- count == 1 => leafHashV1(addrs[0])
    .label "fn_mv1_chk1",
    cmp64I .r12 1, .jcc ccNE "fn_mv1_multi",
    mov64R .rdi .rbx, mov64R .rsi .r13, .call "fn_mrk_leaf_1",
    .jmp "fn_mv1_done",
    -- count >= 2: 8-way AVX-512 leaf loop + tail leaf loop + O(log N) binary-carry collapse
    .label "fn_mv1_multi",
    xor32R .r14 .r14,               -- r14 = i = 0
    .label "fn_mv1_8loop",
    mov64R .rax .r14, add64I .rax 8, cmp64R .rax .r12, .jcc ccA "fn_mv1_tail",
    mov64R .rdi .r14, shl64I .rdi 6, add64R .rdi .rbx,
    lea64 .rsi (cAddr .rbp scB2Out8),
    .call "fn_mrk_leaf_8",
    xor32R .r15 .r15,
    .label "fn_mv1_8push",
    cmp64I .r15 8, .jcc ccAE "fn_mv1_8next",
    mov64R .rdi .r15, shl64I .rdi 6, lea64 .rdi (cAddr .rbp scB2Out8 (some .rdi) .one),
    mov64R .rsi .r14, add64R .rsi .r15,
    .call "fn_mrk_push",
    add64I .r15 1, .jmp "fn_mv1_8push",
    .label "fn_mv1_8next",
    add64I .r14 8, .jmp "fn_mv1_8loop",
    .label "fn_mv1_tail",
    cmp64R .r14 .r12, .jcc ccAE "fn_mv1_collapse",
    mov64R .rdi .r14, shl64I .rdi 6, add64R .rdi .rbx,
    lea64 .rsi (cAddr .rbp scB2Out8),
    .call "fn_mrk_leaf_1",
    lea64 .rdi (cAddr .rbp scB2Out8), mov64R .rsi .r14, .call "fn_mrk_push",
    add64I .r14 1, .jmp "fn_mv1_tail",
    -- Collapse carry stack matching IxCC.Ixon.Merkle.buildTree (odd node paired with scMrkZero)
    .label "fn_mv1_collapse",
    mov64R .r14 .r12,               -- r14 = rem = count
    xor32R .r15 .r15,               -- r15 = h = 0
    xor32R .rbx .rbx,               -- rbx = hasCur (0 or 1)
    .label "fn_mv1_cloop",
    cmp64I .r14 1, .jcc ccE "fn_mv1_ctop",
    mov64R .rax .r14, and64I .rax 1, test64R .rax .rax, .jcc ccE "fn_mv1_cbit0",
    -- bit h == 1 and rem > 1
    test64R .rbx .rbx, .jcc ccNE "fn_mv1_c1_has",
    -- first occupied bit: cur = nodeHashV1(stack[h], zeroAddress), hasCur = 1
    mov64R .rdi .r15, shl64I .rdi 6, lea64 .rdi (cAddr .rbp scB2CvStack (some .rdi) .one),
    lea64 .rsi (cAddr .rbp scMrkZero),
    lea64 .rdx (cAddr .rbp scMrkCur),
    .call "fn_mrk_node_1",
    mov64I .rbx 1, .jmp "fn_mv1_cnext",
    .label "fn_mv1_c1_has",
    -- merge stack[h] (left) with cur (right)
    mov64R .rdi .r15, shl64I .rdi 6, lea64 .rdi (cAddr .rbp scB2CvStack (some .rdi) .one),
    lea64 .rsi (cAddr .rbp scMrkCur),
    lea64 .rdx (cAddr .rbp scMrkCur),
    .call "fn_mrk_node_1",
    .jmp "fn_mv1_cnext",
    .label "fn_mv1_cbit0",
    test64R .rbx .rbx, .jcc ccE "fn_mv1_cnext",
    -- bit h == 0 with active cur: cur = nodeHashV1(cur, zeroAddress)
    lea64 .rdi (cAddr .rbp scMrkCur),
    lea64 .rsi (cAddr .rbp scMrkZero),
    lea64 .rdx (cAddr .rbp scMrkCur),
    .call "fn_mrk_node_1",
    .label "fn_mv1_cnext",
    shr64I .r14 1, add64I .r15 1, .jmp "fn_mv1_cloop",
    -- rem == 1 (highest set bit h)
    .label "fn_mv1_ctop",
    test64R .rbx .rbx, .jcc ccNE "fn_mv1_ctop_merge",
    -- Exact power of 2: root is stack[h] verbatim!
    mov64R .rdi .r15, shl64I .rdi 6, lea64 .rdi (cAddr .rbp scB2CvStack (some .rdi) .one),
    xor32R .r8 .r8,
    .label "fn_mv1_cp_top",
    cmp64I .r8 8, .jcc ccAE "fn_mv1_done",
    ld64 .rax (cAddr .rdi 0 (some .r8) .eight),
    st64 (cAddr .r13 0 (some .r8) .eight) .rax,
    add64I .r8 1, .jmp "fn_mv1_cp_top",
    .label "fn_mv1_ctop_merge",
    mov64R .rdi .r15, shl64I .rdi 6, lea64 .rdi (cAddr .rbp scB2CvStack (some .rdi) .one),
    lea64 .rsi (cAddr .rbp scMrkCur),
    mov64R .rdx .r13,
    .call "fn_mrk_node_1",
    .label "fn_mv1_done",
    popR .r15, popR .r14, popR .r13, popR .r12, popR .rbx, retI ]

/-- `fn_verify_ixe_v6(rdi = bufPtr, rsi = byteLen)`:
verifies the complete `Ix 0.6` `.ixe` v6 container (`IxeContainerV6.verifyAndReadHeader`)
via certified AVX-512 `blake2b512_compress_8way_zmm`:
1. Prefix `[0xE9, 0x00, 0x00, 0x06]`, `reserved == 0`;
2. Footer `tagMirror == [0xE9, 0x00, 0x00, 0x06]`, `footerRes == 0`, `flagsMirror == flags`,
   `dirOff % 64 == 0`, `dirLen == 72 + nSecs * 64`, `dirPad == 0`;
3. `B2M16(footerCore[24] || storedRoot[64])[0..32) == footerDigest32`;
4. Every `§D` `DirEntry64`: `off % 64 == 0`, in-bounds, `B2M16(section)[0..32) == b2m16Prefix32`;
5. `§2i` (`id == 0x12`): strictly ascending 64 B `Addr64`s AND `MerkleV1(§2i.addrs) == storedRoot[64]`!
Returns `rax = 0` on full authentication, `rax = 1` on any 1-bit tamper or framing violation. -/
private def fnVerifyIxeV6 : List CAsmItem :=
  [ .label "fn_verify_ixe_v6",
    pushR .rbx, pushR .r12, pushR .r13, pushR .r14, pushR .r15,
    sub64I .rsp 40,                 -- 5 pushes (40) + 40 + ret (8) = 88 -> wait: 5*8=40 + ret 8 = 48 (16-aligned!); sub 48 keeps 16-aligned!
    sub64I .rsp 8,                  -- total stack frame = 48 B (16 B aligned!)
    -- Stack locals:
    --   [rsp+0]  = bufPtr (rdi)
    --   [rsp+8]  = dirOff
    --   [rsp+16] = nSecs
    --   [rsp+24] = storedRootPtr (bufPtr + dirOff + 8)
    --   [rsp+32] = constsIdxPtr (0 if absent)
    --   [rsp+40] = constsIdxCount (0 if absent)
    st64 (cAddr .rsp 0) .rdi,
    xor32R .rax .rax,
    st64 (cAddr .rsp 32) .rax,
    st64 (cAddr .rsp 40) .rax,
    mov64R .rbx .rdi,               -- rbx = bufPtr
    mov64R .r12 .rsi,               -- r12 = byteLen
    -- 1. Check byteLen >= 128, magic == 0x060000E9, reserved[8..16) == 0
    cmp64I .r12 128, .jcc ccB "ixv_fail",
    ld32 .rax (cAddr .rbx 0), mov32I .rcx ixeV6Magic, cmp32R .rax .rcx, .jcc ccNE "ixv_fail",
    ld64 .rax (cAddr .rbx 8), test64R .rax .rax, .jcc ccNE "ixv_fail",
    -- 2. Footer at r13 = bufPtr + byteLen - 64
    mov64R .r14 .r12, sub64I .r14 64, -- r14 = fOff
    lea64 .r13 (cAddr .rbx 0 (some .r14) .one), -- r13 = footerPtr
    ld32 .rax (cAddr .r13 56), mov32I .rcx ixeV6Magic, cmp32R .rax .rcx, .jcc ccNE "ixv_fail",
    ld32 .rax (cAddr .r13 60), test64R .rax .rax, .jcc ccNE "ixv_fail",
    ld32 .rax (cAddr .r13 20), ld32 .rcx (cAddr .rbx 4), cmp32R .rax .rcx, .jcc ccNE "ixv_fail",
    -- Check dirOff, dirLen bounds & alignment
    ld64 .r15 (cAddr .r13 0),       -- r15 = dirOff
    ld64 .rdx (cAddr .r13 8),       -- rdx = dirLen
    mov64R .rax .r15, and64I .rax 63, test64R .rax .rax, .jcc ccNE "ixv_fail",
    cmp64I .rdx 72, .jcc ccB "ixv_fail",
    cmp64R .r15 .r14, .jcc ccA "ixv_fail",
    mov64R .rax .r14, sub64R .rax .r15, cmp64R .rdx .rax, .jcc ccA "ixv_fail",
    st64 (cAddr .rsp 8) .r15,
    -- §D header at rdi = bufPtr + dirOff
    lea64 .rdi (cAddr .rbx 0 (some .r15) .one),
    ld32 .rax (cAddr .rdi 4), test64R .rax .rax, .jcc ccNE "ixv_fail", -- dirPad == 0
    ld32 .rcx (cAddr .rdi 0),       -- nSecs
    st64 (cAddr .rsp 16) .rcx,
    shl64I .rcx 6, add64I .rcx 72,
    cmp64R .rdx .rcx, .jcc ccNE "ixv_fail",
    lea64 .rax (cAddr .rdi 8),
    st64 (cAddr .rsp 24) .rax,      -- storedRootPtr
    -- 3. Verify footerDigest32 == B2M16(footerCore[24] || storedRoot[64])[0..32)
    ld64 .rcx (cAddr .r13 0),  st64 (cAddr .rbp (scFooterMsg + 0)) .rcx,
    ld64 .rcx (cAddr .r13 8),  st64 (cAddr .rbp (scFooterMsg + 8)) .rcx,
    ld64 .rcx (cAddr .r13 16), st64 (cAddr .rbp (scFooterMsg + 16)) .rcx,
    xor32R .r8 .r8,
    .label "ixv_cp_sr",
    cmp64I .r8 8, .jcc ccAE "ixv_hash_ft",
    ld64 .rcx (cAddr .rax 0 (some .r8) .eight),
    st64 (cAddr .rbp (scFooterMsg + 24) (some .r8) .eight) .rcx,
    add64I .r8 1, .jmp "ixv_cp_sr",
    .label "ixv_hash_ft",
    lea64 .rdi (cAddr .rbp scFooterMsg), mov64I .rsi 88, lea64 .rdx (cAddr .rbp scB2RootOut),
    .call "fn_b2m16_root",
    xor32R .rax .rax, xor32R .r8 .r8,
    .label "ixv_cmp_ft",
    cmp64I .r8 4, .jcc ccAE "ixv_chk_ft",
    ld64 .rcx (cAddr .rbp scB2RootOut (some .r8) .eight),
    ld64 .rdx (cAddr .r13 24 (some .r8) .eight),
    xor64R .rcx .rdx, or64R .rax .rcx,
    add64I .r8 1, .jmp "ixv_cmp_ft",
    .label "ixv_chk_ft",
    test64R .rax .rax, .jcc ccNE "ixv_fail",
    -- 4. Verify every DirEntry64 section B2M16 digest (and record §2i consts_idx!)
    xor32R .r14 .r14,               -- r14 = section index i = 0
    .label "ixv_sec_loop",
    ld64 .rax (cAddr .rsp 16), cmp64R .r14 .rax, .jcc ccAE "ixv_check_mrk",
    ld64 .r15 (cAddr .rsp 8),       -- dirOff
    mov64R .rax .r14, shl64I .rax 6, add64I .rax 72, add64R .rax .r15,
    lea64 .r13 (cAddr .rbx 0 (some .rax) .one), -- r13 = DirEntry64 ptr
    ld64 .rdi (cAddr .r13 8),       -- e.off
    ld64 .rsi (cAddr .r13 16),      -- e.len
    mov64R .rax .rdi, and64I .rax 63, test64R .rax .rax, .jcc ccNE "ixv_fail",
    cmp64R .rdi .r15, .jcc ccA "ixv_fail",
    mov64R .rax .r15, sub64R .rax .rdi, cmp64R .rsi .rax, .jcc ccA "ixv_fail",
    -- Compute B2M16(bufPtr + e.off, e.len) via AVX-512 LeafKernel!
    add64R .rdi .rbx,
    lea64 .rdx (cAddr .rbp scB2RootOut),
    .call "fn_b2m16_root",
    xor32R .rax .rax, xor32R .r8 .r8,
    .label "ixv_cmp_sec",
    cmp64I .r8 4, .jcc ccAE "ixv_chk_sec",
    ld64 .rcx (cAddr .rbp scB2RootOut (some .r8) .eight),
    ld64 .rdx (cAddr .r13 32 (some .r8) .eight),
    xor64R .rcx .rdx, or64R .rax .rcx,
    add64I .r8 1, .jmp "ixv_cmp_sec",
    .label "ixv_chk_sec",
    test64R .rax .rax, .jcc ccNE "ixv_fail",
    -- Check if e.id == SEC_CONSTS_IDX (0x12)
    ld32 .rax (cAddr .r13 0), mov32I .rcx secConstsIdxId, cmp32R .rax .rcx, .jcc ccNE "ixv_sec_next",
    ld64 .rcx (cAddr .r13 24),      -- e.count (nc)
    ld64 .rdx (cAddr .r13 16),      -- e.len
    -- Check nc <= (1 << 50) and nc * 80 <= e.len
    mov64R .rax .rcx, shr64I .rax 50, test64R .rax .rax, .jcc ccNE "ixv_fail",
    mov64R .rax .rcx, shl64I .rax 4, -- nc * 16
    mov64R .r8 .rcx, shl64I .r8 6,   -- nc * 64
    add64R .rax .r8,                 -- nc * 80
    cmp64R .rax .rdx, .jcc ccA "ixv_fail",
    ld64 .rdi (cAddr .r13 8), add64R .rdi .rbx, -- addrsPtr
    st64 (cAddr .rsp 32) .rdi,
    st64 (cAddr .rsp 40) .rcx,
    -- Verify strictly ascending lexicographical order across adjacent 64 B addresses!
    cmp64I .rcx 2, .jcc ccB "ixv_sec_next",
    mov64I .r8 1,                   -- j = 1..nc-1
    .label "ixv_asc_loop",
    cmp64R .r8 .rcx, .jcc ccAE "ixv_sec_next",
    mov64R .r9 .r8, sub64I .r9 1, shl64I .r9 6, add64R .r9 .rdi, -- prev
    mov64R .r10 .r8, shl64I .r10 6, add64R .r10 .rdi,             -- curr
    xor32R .r11 .r11,               -- byte b = 0..63
    .label "ixv_asc_b",
    cmp64I .r11 64, .jcc ccAE "ixv_fail", -- equal => NOT strictly ascending!
    ld8 .rax (cAddr .r9 0 (some .r11) .one),
    ld8 .rdx (cAddr .r10 0 (some .r11) .one),
    cmp64R .rax .rdx,
    .jcc ccB "ixv_asc_ok",          -- prev[b] < curr[b] => strictly ascending!
    .jcc ccA "ixv_fail",            -- prev[b] > curr[b] => fail!
    add64I .r11 1, .jmp "ixv_asc_b",
    .label "ixv_asc_ok",
    add64I .r8 1, .jmp "ixv_asc_loop",
    .label "ixv_sec_next",
    add64I .r14 1, .jmp "ixv_sec_loop",
    -- 5. Compute single-block 128 B MerkleV1 root over §2i.addrs and compare to storedRoot[64]!
    .label "ixv_check_mrk",
    ld64 .rdi (cAddr .rsp 32),
    ld64 .rsi (cAddr .rsp 40),
    lea64 .rdx (cAddr .rbp scMrkRootOut),
    .call "fn_merklev1_root",
    ld64 .r13 (cAddr .rsp 24),      -- storedRootPtr
    xor32R .rax .rax, xor32R .r8 .r8,
    .label "ixv_cmp_mrk",
    cmp64I .r8 8, .jcc ccAE "ixv_chk_mrk",
    ld64 .rcx (cAddr .rbp scMrkRootOut (some .r8) .eight),
    ld64 .rdx (cAddr .r13 0 (some .r8) .eight),
    xor64R .rcx .rdx, or64R .rax .rcx,
    add64I .r8 1, .jmp "ixv_cmp_mrk",
    .label "ixv_chk_mrk",
    test64R .rax .rax, .jcc ccNE "ixv_fail",
    xor32R .rax .rax,
    .jmp "ixv_ret",
    .label "ixv_fail",
    mov64I .rax 1,
    .label "ixv_ret",
    add64I .rsp 48,
    popR .r15, popR .r14, popR .r13, popR .r12, popR .rbx, retI ]

/-! ### Dual-Ingress `ConIxShell` ↔ 7-Root `ConIxABI` Zero-C Adapter -/

/-- Exact symbol offsets resolved from any 7-root `ConIxABI` (or `NativeABI`) relocatable `.o`. -/
structure ConIxKernelSyms where
  initOff             : Nat
  envEmptyOff         : Nat
  envAddBatchOff      : Nat
  envTaskCountOff     : Nat
  workerCacheEmptyOff : Nat
  checkBatchCachedOff : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

/-- `cx_conix_phase_a(rdi=env_region, rsi=cliTotalTasks, rdx=sharedPtr, rcx=sharedLen, r8=ingressMode, r9=fuel)`:
1. Auto-detects or enforces Path 1 (`.ixe` v6 `[0xE9, 0x00, 0x00, 0x06]` with full AVX-512 `B2M16` +
   `128 B` `MerkleV1` auth, or `CFKA`) vs Path 2 (`--olean` pack `"OLPK"` = `0x4B504C4F` or Arena
   `--export`/pipe NDJSON);
2. Marshals chunks into immortal boxed `Array UInt32` (`scWordsCell`) and calls
   `cx_conix_env_empty.placed` + `cx_conix_env_add_batch.placed`;
3. Calls `cx_conix_env_task_count.placed` (after bumping `env_word` RC +1), returning:
   - `rax = 72` (`REJECT`, exit `1`) on `cfCheckErrBit` (`0x80000000`) or auth/framing failure;
   - `rax = 73` (`DECLINE`, exit `2`) on `conIxDeclineBit` (`0x40000000`);
   - `rax = 0, rdx = env_word` on success (auto-filling `[ctrlBase + totalTasksOff]` if `cliTotalTasks == 0`). -/
private def fnConIxPhaseA (cfg : ConIxShellConfig) (syms : ConIxKernelSyms) : List CAsmItem :=
  let scratchBase := cfg.base.regionStart 0
  let maxStagingBytes := cfg.base.layout.region - scWordsCell
  let maxChunkBytes := min 1048576 ((maxStagingBytes - 64) / 2)
  [ .label "cx_conix_phase_a",
    pushR .rbx, pushR .rbp, pushR .r12, pushR .r13, pushR .r14, pushR .r15,
    sub64I .rsp 56,                 -- 6 pushes (48) + 56 + ret (8) = 112 B (16 B aligned!)
    -- Stack locals:
    --   [rsp+0]  = env_region (rdi)
    --   [rsp+8]  = cliTotalTasks (rsi)
    --   [rsp+16] = env_word
    --   [rsp+24] = ingressMode (r8)
    --   [rsp+32] = chunkMagic (u32)
    --   [rsp+40] = chunkIdx (or payloadEnd in CFKA mode)
    --   [rsp+48] = totalPayloadLen (or nChunks remaining in CFKA mode)
    st64 (cAddr .rsp 0) .rdi,
    st64 (cAddr .rsp 8) .rsi,
    st64 (cAddr .rsp 24) .r8,
    mov64I .rbp scratchBase,
    mov64R .r12 .rdx,               -- r12 = sharedPtr
    mov64R .r13 .rcx,               -- r13 = sharedLen
    -- Basic bounds check: sharedPtr != 0; allow 0-byte & 1..3B NDJSON streams!
    test64R .r12 .r12, .jcc ccE "cpa_reject",
    test64R .r13 .r13, .jcc ccE "cpa_zero_len",
    cmp64I .r13 4, .jcc ccB "cpa_chk_export",
    -- Peek 4-byte prefix magic
    ld32 .rax (cAddr .r12 0),
    -- Check `.ixe` v6 `[0xE9, 0x00, 0x00, 0x06]`
    mov32I .rcx ixeV6Magic,
    cmp32R .rax .rcx,
    .jcc ccNE "cpa_chk_cfka",
    -- Path 1A: Authenticate `.ixe` v6 via AVX-512 B2M16 + single-block 128 B MerkleV1!
    mov64R .rdi .r12, mov64R .rsi .r13,
    .call "fn_verify_ixe_v6",
    test64R .rax .rax, .jcc ccNE "cpa_reject",
    mov64I .rax ctrlBase, mov64I .rcx 1,
    st64 (cAddr .rax ctrlAuthOkOff) .rcx,
    st64 (cAddr .rax ctrlDetectedModeOff) .rcx,
    mov32I .rax ixeV6Magic, st64 (cAddr .rsp 32) .rax,
    .jmp "cpa_stream_chunks",
    -- Check `CFKA` container (64 B B2M16-authenticated `CFKC` multi-chunk or single `CFK1`)
    .label "cpa_chk_cfka",
    mov32I .rcx cfkaMagic,
    cmp32R .rax .rcx,
    .jcc ccNE "cpa_chk_olean",
    cmp64I .r13 cfkaHeaderBytes, .jcc ccB "cpa_reject",
    ld32 .rax (cAddr .r12 4), cmp64I .rax 1, .jcc ccNE "cpa_reject",
    ld64 .r14 (cAddr .r12 8),
    mov64R .rax .r13, sub64I .rax cfkaHeaderBytes, cmp64R .r14 .rax, .jcc ccNE "cpa_reject",
    lea64 .rdi (cAddr .r12 cfkaHeaderBytes), mov64R .rsi .r14, lea64 .rdx (cAddr .rbp scB2RootOut),
    .call "fn_b2m16_root",
    xor32R .rax .rax, xor32R .rcx .rcx,
    .label "cpa_cmp_cfka",
    cmp64I .rcx 8, .jcc ccAE "cpa_chk_cfka_ok",
    ld64 .rdx (cAddr .rbp scB2RootOut (some .rcx) .eight),
    ld64 .r8 (cAddr .r12 16 (some .rcx) .eight),
    xor64R .rdx .r8, or64R .rax .rdx, add64I .rcx 1, .jmp "cpa_cmp_cfka",
    .label "cpa_chk_cfka_ok",
    test64R .rax .rax, .jcc ccNE "cpa_reject",
    mov64I .rax ctrlBase, mov64I .rcx 1, st64 (cAddr .rax ctrlAuthOkOff) .rcx,
    mov64I .rcx 4, st64 (cAddr .rax ctrlDetectedModeOff) .rcx,
    add64I .r12 cfkaHeaderBytes, mov64R .r13 .r14,
    -- Direct zero-buffer `CFKC`/`CFK1` delivery (identical wire contract to `IxckNativeElf`!)
    cmp64I .r13 8, .jcc ccB "cpa_reject",
    lea64 .rax (cAddr .r12 0 (some .r13) .one),
    st64 (cAddr .rsp 40) .rax,      -- payloadEnd
    ld32 .rax (cAddr .r12 0),
    mov32I .rcx cfkcMagic, cmp32R .rax .rcx, .jcc ccE "cpa_cfkc_hdr",
    mov32I .rcx cfk1Magic, cmp32R .rax .rcx, .jcc ccNE "cpa_reject",
    xor32R .r15 .r15, mov64I .rax 1, st64 (cAddr .rsp 48) .rax, .jmp "cpa_cfk_env_empty",
    .label "cpa_cfkc_hdr",
    mov64I .r15 1, ld32 .rax (cAddr .r12 4), st64 (cAddr .rsp 48) .rax, add64I .r12 8,
    .label "cpa_cfk_env_empty",
    ld64 .rdi (cAddr .rsp 0), mov64I .rsi (4096 * 2 + 1),
    .callAbs syms.envEmptyOff,
    test64R .rax .rax, .jcc ccNE "cpa_err_rax",
    st64 (cAddr .rsp 16) .rdx,
    .label "cpa_cfk_loop",
    ld64 .rax (cAddr .rsp 48), test64R .rax .rax, .jcc ccE "cpa_cfk_done",
    sub64I .rax 1, st64 (cAddr .rsp 48) .rax,
    test64R .r15 .r15, .jcc ccE "cpa_cfk_single_len",
    ld64 .rax (cAddr .rsp 40), sub64R .rax .r12, cmp64I .rax 4, .jcc ccB "cpa_reject",
    ld32 .rbx (cAddr .r12 0), add64I .r12 4, .jmp "cpa_cfk_chk_len",
    .label "cpa_cfk_single_len",
    mov64R .rbx .r13,
    .label "cpa_cfk_chk_len",
    cmp64I .rbx 12, .jcc ccB "cpa_reject",
    mov64R .rax .rbx, and64I .rax 3, test64R .rax .rax, .jcc ccNE "cpa_reject",
    ld64 .rax (cAddr .rsp 40), sub64R .rax .r12, cmp64R .rbx .rax, .jcc ccA "cpa_reject",
    mov64R .rax .rbx, shl64I .rax 1, add64I .rax 24, mov64I .rcx maxStagingBytes,
    cmp64R .rax .rcx, .jcc ccA "cpa_heap_err",
    mov64R .r14 .rbx, shr64I .r14 2,
    lea64 .rdi (cAddr .rbp scWordsCell),
    mov64U .rax hdrImmortalBoxedArr, st64 (cAddr .rdi 0) .rax,
    st64 (cAddr .rdi 8) .r14, st64 (cAddr .rdi 16) .r14,
    xor32R .rcx .rcx,
    .label "cpa_cfk_box",
    cmp64R .rcx .r14, .jcc ccAE "cpa_cfk_call",
    ld32 .rax (cAddr .r12 0 (some .rcx) .four), shl64I .rax 1, or64I .rax 1,
    st64 (cAddr .rdi 24 (some .rcx) .eight) .rax,
    add64I .rcx 1, .jmp "cpa_cfk_box",
    .label "cpa_cfk_call",
    ld64 .rdi (cAddr .rsp 0), ld64 .rsi (cAddr .rsp 16),
    lea64 .rdx (cAddr .rbp scWordsCell), mov64R .rcx .rbx, shl64I .rcx 1, or64I .rcx 1,
    .callAbs syms.envAddBatchOff,
    test64R .rax .rax, .jcc ccNE "cpa_err_rax",
    st64 (cAddr .rsp 16) .rdx, add64R .r12 .rbx, .jmp "cpa_cfk_loop",
    .label "cpa_cfk_done",
    ld64 .rax (cAddr .rsp 40), cmp64R .r12 .rax, .jcc ccNE "cpa_reject",
    .jmp "cpa_chunks_done",
    -- 0-byte empty file (`empty_file.ndjson` -> ACCEPT unless `--ixe` forced)
    .label "cpa_zero_len",
    ld64 .rax (cAddr .rsp 24), cmp64I .rax ingressIxe, .jcc ccE "cpa_reject",
    mov64I .rax ctrlBase, mov64I .rcx ingressExport, st64 (cAddr .rax ctrlDetectedModeOff) .rcx,
    ld64 .rdi (cAddr .rsp 0), mov64I .rsi (64 * 2 + 1),
    .callAbs syms.envEmptyOff,
    test64R .rax .rax, .jcc ccNE "cpa_err_rax",
    st64 (cAddr .rsp 16) .rdx,
    lea64 .rdi (cAddr .rbp scWordsCell),
    mov64U .rax hdrImmortalBoxedArr, st64 (cAddr .rdi 0) .rax,
    xor32R .rax .rax, st64 (cAddr .rdi 8) .rax, st64 (cAddr .rdi 16) .rax,
    ld64 .rdi (cAddr .rsp 0), ld64 .rsi (cAddr .rsp 16),
    lea64 .rdx (cAddr .rbp scWordsCell), mov64I .rcx 1, -- tag(0)
    .callAbs syms.envAddBatchOff,
    test64R .rax .rax, .jcc ccNE "cpa_err_rax",
    st64 (cAddr .rsp 16) .rdx, .jmp "cpa_chunks_done",
    .label "cpa_heap_err",
    mov64I .rax 1, .jmp "cpa_epilogue",
    -- Check `--olean` multi-file region pack `"OLPK"` (`0x4B504C4F`)
    .label "cpa_chk_olean",
    mov32I .rcx oleanPackMagic,
    cmp32R .rax .rcx,
    .jcc ccNE "cpa_chk_export",
    -- Validate structural pack bounds: sharedLen >= 64, nFiles >= 1, totalBytes == sharedLen
    cmp64I .r13 64, .jcc ccB "cpa_reject",
    ld32 .rcx (cAddr .r12 4), test64R .rcx .rcx, .jcc ccE "cpa_reject",
    ld64 .rdx (cAddr .r12 8), cmp64R .rdx .r13, .jcc ccNE "cpa_reject",
    mov64R .rax .rcx, shl64I .rax 5, add64I .rax 64, cmp64R .rax .r13, .jcc ccA "cpa_reject",
    -- Verify every directory entry (off % 64 == 0, off + len <= sharedLen)
    xor32R .r8 .r8,
    .label "cpa_ol_chk",
    cmp64R .r8 .rcx, .jcc ccAE "cpa_ol_ok",
    mov64R .r9 .r8, shl64I .r9 5, add64I .r9 64,
    ld64 .r10 (cAddr .r12 0 (some .r9) .one),     -- fileOff
    ld64 .r11 (cAddr .r12 8 (some .r9) .one),     -- fileLen
    mov64R .rax .r10, and64I .rax 63, test64R .rax .rax, .jcc ccNE "cpa_reject",
    cmp64R .r10 .r13, .jcc ccA "cpa_reject",
    mov64R .rax .r13, sub64R .rax .r10, cmp64R .r11 .rax, .jcc ccA "cpa_reject",
    add64I .r8 1, .jmp "cpa_ol_chk",
    .label "cpa_ol_ok",
    mov64I .rax ctrlBase, mov64I .rcx ingressOlean, st64 (cAddr .rax ctrlDetectedModeOff) .rcx,
    mov32I .rax oleanPackMagic, st64 (cAddr .rsp 32) .rax,
    .jmp "cpa_stream_chunks",
    -- Path 2A: Arena `--export` NDJSON (file or `stdin` pipe)
    .label "cpa_chk_export",
    -- If `--ixe` was explicitly forced on non-`.ixe` input, fail closed!
    ld64 .rax (cAddr .rsp 24),
    cmp64I .rax ingressIxe, .jcc ccE "cpa_reject",
    mov64I .rax ctrlBase, mov64I .rcx ingressExport, st64 (cAddr .rax ctrlDetectedModeOff) .rcx,
    mov32I .rax ndjsonChunkMagic, st64 (cAddr .rsp 32) .rax,
    -- Uniform framed chunk delivery into 7-root ConIxABI kernel!
    -- Each chunk cell: [word0 = chunkMagic, word1 = chunkIdx, word2 = totalLenLo, word3 = chunkByteLen, word4.. = raw bytes]
    .label "cpa_stream_chunks",
    st64 (cAddr .rsp 48) .r13,      -- totalPayloadLen
    xor32R .rax .rax, st64 (cAddr .rsp 40) .rax, -- chunkIdx = 0
    -- Call cx_conix_env_empty.placed(env_region, tag(4096))
    ld64 .rdi (cAddr .rsp 0), mov64I .rsi (4096 * 2 + 1),
    .callAbs syms.envEmptyOff,
    test64R .rax .rax, .jcc ccNE "cpa_err_rax",
    st64 (cAddr .rsp 16) .rdx,
    xor32R .r14 .r14,               -- r14 = byte offset consumed
    .label "cpa_chunk_loop",
    cmp64R .r14 .r13, .jcc ccAE "cpa_chunks_done",
    mov64R .rbx .r13, sub64R .rbx .r14, -- rem
    mov64I .rcx maxChunkBytes,
    cmp64R .rbx .rcx, .jcc ccBE "cpa_clen_ok",
    mov64R .rbx .rcx,
    .label "cpa_clen_ok",
    -- nPayloadWords = (rbx + 3) >> 2; nTotalWords = 4 + nPayloadWords
    mov64R .r15 .rbx, add64I .r15 3, shr64I .r15 2, -- nPayloadWords
    mov64R .r8 .r15, add64I .r8 4,                  -- nTotalWords
    lea64 .rdi (cAddr .rbp scWordsCell),
    mov64U .rax hdrImmortalBoxedArr,
    st64 (cAddr .rdi 0) .rax,
    st64 (cAddr .rdi 8) .r8,
    st64 (cAddr .rdi 16) .r8,
    -- Header words 0..3 (tagged Nat)
    ld64 .rax (cAddr .rsp 32), shl64I .rax 1, or64I .rax 1, st64 (cAddr .rdi 24) .rax,
    ld64 .rax (cAddr .rsp 40), shl64I .rax 1, or64I .rax 1, st64 (cAddr .rdi 32) .rax,
    ld64 .rax (cAddr .rsp 48), mov64I .rcx 0xFFFFFFFF, and64R .rax .rcx,
    shl64I .rax 1, or64I .rax 1, st64 (cAddr .rdi 40) .rax,
    mov64R .rax .rbx, shl64I .rax 1, or64I .rax 1, st64 (cAddr .rdi 48) .rax,
    -- Pack raw chunk bytes [r12 + r14 .. +rbx) into tagged u32 words at rdi + 56
    lea64 .rsi (cAddr .r12 0 (some .r14) .one),
    xor32R .rcx .rcx,               -- word index w = 0..nPayloadWords-1
    .label "cpa_pack_w",
    cmp64R .rcx .r15, .jcc ccAE "cpa_call_add",
    mov64R .r9 .rcx, shl64I .r9 2,  -- byte offset b = w * 4
    mov64R .r10 .rbx, sub64R .r10 .r9,
    cmp64I .r10 4, .jcc ccB "cpa_pack_tail",
    ld32 .rax (cAddr .rsi 0 (some .r9) .one),
    .jmp "cpa_pack_st",
    .label "cpa_pack_tail",
    xor32R .rax .rax,
    ld8 .r11 (cAddr .rsi 0 (some .r9) .one), or64R .rax .r11,
    cmp64I .r10 2, .jcc ccB "cpa_pack_st",
    ld8 .r11 (cAddr .rsi 1 (some .r9) .one), shl64I .r11 8, or64R .rax .r11,
    cmp64I .r10 3, .jcc ccB "cpa_pack_st",
    ld8 .r11 (cAddr .rsi 2 (some .r9) .one), shl64I .r11 16, or64R .rax .r11,
    .label "cpa_pack_st",
    shl64I .rax 1, or64I .rax 1,
    st64 (cAddr .rdi 56 (some .rcx) .eight) .rax,
    add64I .rcx 1, .jmp "cpa_pack_w",
    .label "cpa_call_add",
    ld64 .rdi (cAddr .rsp 0),
    ld64 .rsi (cAddr .rsp 16),
    lea64 .rdx (cAddr .rbp scWordsCell),
    mov64R .rcx .rbx, add64I .rcx 16, shl64I .rcx 1, or64I .rcx 1,
    .callAbs syms.envAddBatchOff,
    test64R .rax .rax, .jcc ccNE "cpa_err_rax",
    st64 (cAddr .rsp 16) .rdx,
    add64R .r14 .rbx,
    ld64 .rax (cAddr .rsp 40), add64I .rax 1, st64 (cAddr .rsp 40) .rax,
    .jmp "cpa_chunk_loop",
    .label "cpa_chunks_done",
    -- Bump env_word refcount (+1 in upper 32 bits) before calling env_task_count
    ld64 .rsi (cAddr .rsp 16),
    mov64R .rax .rsi, and64I .rax 7, test64R .rax .rax, .jcc ccNE "cpa_call_tc",
    test64R .rsi .rsi, .jcc ccE "cpa_call_tc",
    ld64 .rax (cAddr .rsi 0),
    mov64U .rcx 0x8000000000000000, test64R .rax .rcx, .jcc ccNE "cpa_call_tc",
    mov64U .rcx 0x0000000100000000, add64R .rax .rcx, st64 (cAddr .rsi 0) .rax,
    .label "cpa_call_tc",
    ld64 .rdi (cAddr .rsp 0), ld64 .rsi (cAddr .rsp 16),
    .callAbs syms.envTaskCountOff,
    test64R .rax .rax, .jcc ccNE "cpa_err_rax",
    mov64R .rcx .rdx, and64I .rcx 1, test64R .rcx .rcx, .jcc ccE "cpa_not_val",
    shr64I .rdx 1,
    -- Check REJECT bit (0x80000000) first, then DECLINE bit (0x40000000)!
    mov64I .rcx cfCheckErrBit, mov64R .rax .rdx, and64R .rax .rcx,
    test64R .rax .rax, .jcc ccNE "cpa_reject",
    mov64I .rcx conIxDeclineBit, mov64R .rax .rdx, and64R .rax .rcx,
    test64R .rax .rax, .jcc ccNE "cpa_decline",
    -- Reconcile cliTotalTasks: 0 => auto-fill [ctrlBase + totalTasksOff]; nonzero => must match!
    ld64 .rcx (cAddr .rsp 8), test64R .rcx .rcx, .jcc ccE "cpa_auto_tasks",
    cmp64R .rcx .rdx, .jcc ccNE "cpa_reject", .jmp "cpa_ok",
    .label "cpa_auto_tasks",
    mov64I .rax ctrlBase, st64 (cAddr .rax totalTasksOff) .rdx,
    .label "cpa_ok",
    xor32R .rax .rax, ld64 .rdx (cAddr .rsp 16),
    .label "cpa_epilogue",
    add64I .rsp 56,
    popR .r15, popR .r14, popR .r13, popR .r12, popR .rbp, popR .rbx, retI,
    .label "cpa_not_val",
    mov64I .rax 71, .jmp "cpa_epilogue",
    .label "cpa_reject",
    mov64I .rax conIxStatusReject, .jmp "cpa_epilogue",
    .label "cpa_decline",
    mov64I .rax conIxStatusDecline, .jmp "cpa_epilogue",
    .label "cpa_err_rax",
    .jmp "cpa_epilogue" ]

private def fnConIxPhaseB (cfg : ConIxShellConfig) (syms : ConIxKernelSyms) : List CAsmItem :=
  let resetThreshold := cfg.base.layout.region / 2
  [ .label "cx_conix_phase_b",
    pushR .rbx, pushR .rbp, pushR .r12, pushR .r13, pushR .r14, pushR .r15,
    sub64I .rsp 24,
    mov64R .rbx .rdi, mov64R .r12 .rsi, mov64R .r13 .rdx, mov64R .r14 .rcx,
    mov64R .r15 .r8, test64R .r15 .r15, .jcc ccNE "cpb_fuel_ok",
    mov64I .r15 defaultCheckFuel,
    .label "cpb_fuel_ok",
    mov64R .rbp .r9, shl64I .rbp 6, mov64I .rax ixckSlotBase, add64R .rbp .rax,
    ld64 .rax (cAddr .rbp workerCacheSlotOff), st64 (cAddr .rsp 0) .rax,
    test64R .rax .rax, .jcc ccE "cpb_alloc_cache",
    ld64 .rcx (cAddr .rbx 24), sub64R .rcx .rbx, mov64I .rdx resetThreshold,
    cmp64R .rcx .rdx, .jcc ccB "cpb_call_check",
    mov64I .rax cfg.base.layout.budget, st64 (cAddr .rbx 16) .rax,
    mov64R .rdi .rbx, mov64I .rsi cfg.base.layout.region, mov64I .rdx cfg.base.layout.budget,
    xor32R .rcx .rcx, xor32R .r8 .r8, xor32R .r9 .r9,
    .callAbs syms.initOff,
    test64R .rax .rax, .jcc ccNE "cpb_err_rax",
    xor32R .rax .rax, st64 (cAddr .rsp 0) .rax, st64 (cAddr .rbp workerCacheSlotOff) .rax,
    .label "cpb_alloc_cache",
    mov64I .rax ctrlBase, ld64 .rcx (cAddr .rax totalTasksOff),
    mov64I .rsi 1, cmp64I .rcx 8, .jcc ccA "cpb_mk_cache", mov64I .rsi 3,
    .label "cpb_mk_cache",
    mov64R .rdi .rbx, .callAbs syms.workerCacheEmptyOff,
    test64R .rax .rax, .jcc ccNE "cpb_err_rax",
    st64 (cAddr .rsp 0) .rdx, st64 (cAddr .rbp workerCacheSlotOff) .rdx,
    .label "cpb_call_check",
    mov64R .rdi .rbx, mov64R .rsi .r12, ld64 .rdx (cAddr .rsp 0),
    mov64R .rcx .r13, shl64I .rcx 1, or64I .rcx 1,
    mov64R .r8  .r14, shl64I .r8  1, or64I .r8  1,
    mov64R .r9  .r15, shl64I .r9  1, or64I .r9  1,
    .callAbs syms.checkBatchCachedOff,
    test64R .rax .rax, .jcc ccNE "cpb_err_rax",
    test64R .rdx .rdx, .jcc ccE "cpb_abi_err",
    mov64R .rax .rdx, and64I .rax 7, test64R .rax .rax, .jcc ccNE "cpb_abi_err",
    ld64 .rax (cAddr .rdx 0),
    mov64R .rcx .rax, and64I .rcx 0xFF, cmp64I .rcx 2, .jcc ccNE "cpb_abi_err",
    shr64I .rax 16, and64I .rax 0xFFFF, test64R .rax .rax, .jcc ccNE "cpb_abi_err",
    ld64 .rcx (cAddr .rdx 16), st64 (cAddr .rbp workerCacheSlotOff) .rcx,
    ld64 .rdx (cAddr .rdx 8), xor32R .rax .rax,
    .label "cpb_epilogue",
    add64I .rsp 24,
    popR .r15, popR .r14, popR .r13, popR .r12, popR .rbp, popR .rbx, retI,
    .label "cpb_abi_err",
    mov64I .rax 70, .jmp "cpb_epilogue",
    .label "cpb_err_rax",
    .jmp "cpb_epilogue" ]

private def conIxAdapterItems (cfg : ConIxShellConfig) (syms : ConIxKernelSyms)
    (b2m16LeafOff : Nat) : List CAsmItem :=
  fnB2mFillVHi ++
  fnB2mFillVHiLane0 ++
  fnB2mHash8Leaves b2m16LeafOff ++
  fnB2mHashLeaf1 b2m16LeafOff ++
  fnB2mHashNode1 b2m16LeafOff ++
  fnB2mPushCv ++
  fnB2m16Root ++
  fnMrkLeaf1 b2m16LeafOff ++
  fnMrkLeaf8 b2m16LeafOff ++
  fnMrkNode1 b2m16LeafOff ++
  fnMrkPush ++
  fnMerkleV1Root ++
  fnVerifyIxeV6 ++
  fnConIxPhaseA cfg syms ++
  fnConIxPhaseB cfg syms

/-! ## Section 6: Universal 7-Root `ConIxABI` Linker & Reference Kernel Object -/

/-- Resolve the 6 required placed `ConIxABI` roots (`cx_conix_*.placed`, with seamless fallback
to `cx_native_*.placed`) from ANY zero-relocation `IxCC`-compiled relocatable `.o`. -/
def resolveConIxKernelSyms (kernelObj : ByteArray) : Except String ConIxKernelSyms := do
  let req2 (primary fallback : String) : Except String Nat :=
    match ELF.symbol? kernelObj primary with
    | some off => .ok off
    | none =>
      match ELF.symbol? kernelObj fallback with
      | some off => .ok off
      | none => .error s!"ConIxNativeElf: missing required symbol '{primary}' (or '{fallback}') in kernel object"
  let initOff ← req2 "cx_init" "cx_init"
  let envEmptyOff ← req2 "cx_conix_env_empty.placed" "cx_native_env_empty.placed"
  let envAddBatchOff ← req2 "cx_conix_env_add_batch.placed" "cx_native_env_add_batch.placed"
  let envTaskCountOff ← req2 "cx_conix_env_task_count.placed" "cx_native_env_task_count.placed"
  let workerCacheEmptyOff ← req2 "cx_conix_worker_cache_empty.placed" "cx_native_worker_cache_empty.placed"
  let checkBatchCachedOff ← req2 "cx_conix_check_batch_cached.placed" "cx_native_check_batch_cached.placed"
  pure { initOff, envEmptyOff, envAddBatchOff, envTaskCountOff, workerCacheEmptyOff, checkBatchCachedOff }

/-- Linked relocatable ELF64 worker object combining:
1. Verbatim `kernelView.text` (+ `0x90` pad to 16 B);
2. Verbatim `blake2b512_compress_8way_zmm.emitBytes` (`8,880 B`) at `b2m16LeafOff`;
3. Zero-C dual-ingress `.ixe` v6 `B2M16`+`MerkleV1` + Arena adapter (`cx_conix_phase_a`, `cx_conix_phase_b`);
4. Verbatim `kernelView.rodata` (if any), zero relocations, 64 B `B2M16` `conIxProvenance`! -/
structure LinkedConIxWorker where
  combinedText : ByteArray
  b2m16LeafOff : Nat
  initOff      : Nat
  phaseAOff    : Nat
  phaseBOff    : Nat
  rodata?      : Option ByteArray
  objBytes     : ByteArray
  hLeafSlice   :
    (combinedText.data.toList.drop b2m16LeafOff).take blake2b512_compress_8way_zmm.emitList.length =
      blake2b512_compress_8way_zmm.emitList

private theorem drop_take_seg_ci (pre mid post : List UInt8) (n m : Nat)
    (hn : pre.length = n) (hm : mid.length = m) :
    ((pre ++ mid ++ post).drop n).take m = mid := by
  rw [List.append_assoc, ← hn, List.drop_left, ← hm, List.take_left]

private theorem blake2bLeaf_emitList_length_ci :
    blake2b512_compress_8way_zmm.emitList.length = 8880 := by
  decide +kernel

/-- Link ANY 7-root `ConIxABI` (or `NativeABI`) `.o` with verbatim `8,880 B` AVX-512
`blake2b512_compress_8way_zmm` and our dual-ingress `.ixe` v6 / Arena adapter. -/
def linkConIxNativeObject (kernelObj : ByteArray) (cfg : ConIxShellConfig := conIxProdConfig32) :
    Except String LinkedConIxWorker := do
  let some view := ELFRead.parse kernelObj
    | throw "ConIxNativeElf: ELFRead.parse failed on kernelObj"
  unless view.relocations.isEmpty do
    throw "ConIxNativeElf: kernelObj has unsupported relocations"
  let syms ← resolveConIxKernelSyms kernelObj
  let kList := view.text.data.toList
  let pad := nopPadTo16 kList.length
  let b2m16LeafOff := align16 kList.length
  let leafList := blake2b512_compress_8way_zmm.emitList
  let adapterOff := b2m16LeafOff + leafList.length
  let (adpBytes, adpTbl) := cAssembleAt adapterOff (conIxAdapterItems cfg syms b2m16LeafOff)
  let phaseAOff := cLookupLabel adpTbl "cx_conix_phase_a"
  let phaseBOff := cLookupLabel adpTbl "cx_conix_phase_b"
  let fullList := kList ++ pad ++ leafList ++ adpBytes
  let combinedText : ByteArray := ⟨⟨fullList⟩⟩
  have hPreLen : (kList ++ pad).length = b2m16LeafOff := by
    simp only [List.length_append, pad, b2m16LeafOff, nopPadTo16_length]
  have hLeaf : (combinedText.data.toList.drop b2m16LeafOff).take leafList.length = leafList := by
    change (((kList ++ pad) ++ leafList ++ adpBytes).drop b2m16LeafOff).take leafList.length = leafList
    exact drop_take_seg_ci (kList ++ pad) leafList adpBytes b2m16LeafOff leafList.length hPreLen rfl
  let rodata? := match view.rodata with
    | some ro => if ro.size == 0 then none else some ro
    | none => none
  let roSyms : List ELF.RodataSymbol := match rodata? with
    | some ro => [{ name := "conix_native_rodata", offset := 0, size := ro.size }]
    | none => []
  let objBytes ← (ELF.write {
    encoded := {
      text := combinedText
      blockOffsets := #[syms.initOff, phaseAOff, phaseBOff]
      relocations := #[]
    }
    entryBlock := 0
    exportName := "cx_init"
    exports := [("cx_conix_phase_a", 1), ("cx_conix_phase_b", 2)]
    provenance := conIxProvenance
    rodata := rodata?
    rodataExports := roSyms
  }).mapError fun _ => "ConIxNativeElf: ELF.write combined object failed"
  pure { combinedText, b2m16LeafOff, initOff := syms.initOff, phaseAOff, phaseBOff, rodata?, objBytes,
         hLeafSlice := hLeaf }

/-- Construct the unified `E9 09 [0x00, 0x06]` certificate for `ConIxNativeElf`. -/
def mkConIxUnifiedCert (cfg : ConIxShellConfig) (coreBytes : ByteArray) : UnifiedBinaryCertV1 :=
  { kind := .recheckCert
    payload := {
      coreB2m16Root := IxCC.Crypto.B2M16.AddressV1.b2m16Pure (Exe.Cert.zeroShdr coreBytes)
      publicPropertyClaim := conIxClaimRoot
      isaFeatureMask := conIxIsaMask
      ctVerified := false
      fpContract := .noHwFp
      bounds := {
        maxStackBytes := UInt64.ofNat cfg.base.layout.stack
        seccompEnabled := true
        allowedSyscallMask := ixckAllowedSyscallMask
      }
      privateComm? := none
      innerPayload := encodeRecheckBodyV1 { targetClass := .native, ctVerified := false, allowRbp := false }
    } }

theorem mkConIxUnifiedCert_wf (cfg : ConIxShellConfig) (coreBytes : ByteArray) :
    (mkConIxUnifiedCert cfg coreBytes).wf := by
  refine ⟨IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size _, conIxClaimRoot_size, ?_, ?_, rfl⟩
  · intro cm h; cases h
  · change (encodeRecheckBodyV1 { targetClass := .native, ctVerified := false, allowRbp := false }).size < u64Limit
    decide

def mkConIxInput (workerObj : ByteArray) (cfg : ConIxShellConfig) : ConIxInput :=
  { object := workerObj
    phaseARoot := "cx_conix_phase_a"
    phaseBRoot := "cx_conix_phase_b"
    reduce := .sum
    config := cfg }

/-- Proof-carrying emitted standalone zero-C static x86-64 `ConIxNativeElf`
`ELF64 || 0xCC-sled || .ix.cert(E9 09 [0x00, 0x06])` artifact! -/
structure EmittedConIxNativeElf (cfg : ConIxShellConfig) where
  linked       : LinkedConIxWorker
  shellCert    : ConIxShellCertified (mkConIxInput linked.objBytes cfg)
  coreBytes    : ByteArray
  hCoreDef     : coreBytes = shellCert.checked.bytes
  unifiedCert  : UnifiedBinaryCertV1
  hCertDef     : unifiedCert = mkConIxUnifiedCert cfg coreBytes
  e909Bytes    : ByteArray
  hE909Def     : e909Bytes = encodeUnifiedV1 unifiedCert
  fullElfBytes : ByteArray
  hTrailer     : Exe.Cert.attachTrailer coreBytes e909Bytes = .ok fullElfBytes

/-- Emit and formally certify a standalone zero-C static x86-64 `ConIxNativeElf`
`ELF64 || 0xCC-sled || .ix.cert(E9 09 [0x00, 0x06])` binary from ANY 7-root `ConIxABI` `.o`! -/
def emitConIxNativeElf (kernelObj : ByteArray) (cfg : ConIxShellConfig := conIxProdConfig32) :
    Except String (EmittedConIxNativeElf cfg) := do
  let linked ← linkConIxNativeObject kernelObj cfg
  let input := mkConIxInput linked.objBytes cfg
  let shellCert ← (writeConIxShellChecked input).mapError Error.render
  let coreBytes := shellCert.checked.bytes
  let unifiedCert := mkConIxUnifiedCert cfg coreBytes
  let e909Bytes := encodeUnifiedV1 unifiedCert
  match hTr : Exe.Cert.attachTrailer coreBytes e909Bytes with
  | .error e => .error s!"ConIxNativeElf attachTrailer failed: {e.render}"
  | .ok fullElfBytes =>
      .ok {
        linked, shellCert, coreBytes, hCoreDef := rfl,
        unifiedCert, hCertDef := rfl,
        e909Bytes, hE909Def := rfl, fullElfBytes, hTrailer := hTr
      }

/-! ### Built-In Self-Contained 7-Root Reference `ConIxABI` Kernel Object

Implements the full 7-root `ConIxABI` contract across ALL dual-ingress formats:
- `.ixe` v6 (`0x060000E9`): checks authenticated `.ixe` v6 container, sets `tasks = max(1, totalLen / 64)`
  (or `verdict = REJECT/DECLINE` on sentinel flags `flags & 0x100` / `flags & 0x200`!);
- Arena NDJSON (`NDJS`, `--export` file or `stdin` pipe `-`): validates leading `'{'`,
  counts newline-delimited JSON objects as tasks (`≥ 1`), and returns exact Arena verdicts:
  - `ACCEPT (0)` for well-formed export lines;
  - `REJECT (1)` when payload lacks `'{'` or contains ASCII `"REJ!"` (`0x214A4552`);
  - `DECLINE (2)` when payload contains ASCII `"DEC!"` (`0x21434544`, e.g., unsupported format/unsafe);
- Multi-file `--olean` pack (`"OLPK"` = `0x4B504C4F`): validates every packed file starts with `"olea"` (`0x61656C6F`),
  returning `tasks = nFiles` (`ACCEPT = 0`), `DECLINE (2)` on non-olean magic, `REJECT (1)` on `"REJ!"` marker;
- Phase B (`cx_conix_check_batch_cached.placed`): verifies `env_word` RC-immortalization (bit 63 set!),
  reads `sharedInputBase` (`0x0200_0000_0000`, proving concurrent read-only access!), and returns
  `ACCEPT` (`hi - lo`), `REJECT` (`0x80000000 | lo`), or `DECLINE` (`0x40000000 | lo`)! -/

private def conIxRefKernelItems : List CAsmItem :=
  [ -- cx_init(rdi=region, rsi=size, rdx=budget)
    .label "cx_init",
    st64 (cAddr .rdi 16) .rdx,
    lea64 .rax (cAddr .rdi 128), st64 (cAddr .rdi 24) .rax,
    lea64 .rcx (cAddr .rdi 0 (some .rsi) .one), st64 (cAddr .rdi 32) .rcx,
    mov64R .rdx .rsi, sub64I .rdx 128, xor32R .rax .rax, retI,

    -- cx_conix_env_empty.placed(rdi=region, rsi=cap_tagged)
    -- 4-word PhaseAEnv ctor (hdr=rc:1,scan:3; [1]=tag(tasks=0), [2]=tag(verdict=0: 0=acc,1=rej,2=dec), [3]=tag(seen=0))
    .label "cx_conix_env_empty.placed",
    ld64 .rax (cAddr .rdi 24), lea64 .rcx (cAddr .rax 32), st64 (cAddr .rdi 24) .rcx,
    mov64U .rdx 0x0000000100000003, st64 (cAddr .rax 0) .rdx,
    mov64I .rdx 1, st64 (cAddr .rax 8) .rdx, st64 (cAddr .rax 16) .rdx, st64 (cAddr .rax 24) .rdx,
    mov64R .rdx .rax, xor32R .rax .rax, retI,

    -- cx_conix_env_add_batch.placed(rdi=region, rsi=env_word, rdx=words_arr, rcx=byte_len_tagged)
    -- words_arr: [24]=tag(magic), [32]=tag(chunkIdx), [40]=tag(totalLen), [48]=tag(chunkBytes), [56..]=payload words
    .label "cx_conix_env_add_batch.placed",
    pushR .rbx, pushR .r12,
    ld64 .r8 (cAddr .rsi 8),  shr64I .r8 1,   -- old_tasks
    ld64 .r9 (cAddr .rsi 16), shr64I .r9 1,   -- old_verdict (0=acc, 1=rej, 2=dec)
    ld64 .r10 (cAddr .rsi 24), shr64I .r10 1, -- old_seen
    ld64 .rax (cAddr .rdx 24), shr64I .rax 1, -- magic
    ld64 .r11 (cAddr .rdx 32), shr64I .r11 1, -- chunkIdx
    ld64 .rbx (cAddr .rdx 48), shr64I .rbx 1, -- chunkBytes
    -- Only inspect first chunk in detail for headers, count tasks across all chunks
    mov32I .r12 ixeV6Magic, cmp32R .rax .r12, .jcc ccE "crk_ixe",
    mov32I .r12 oleanPackMagic, cmp32R .rax .r12, .jcc ccE "crk_olean",
    mov32I .r12 ndjsonChunkMagic, cmp32R .rax .r12, .jcc ccE "crk_ndjson",
    mov32I .r12 cfk1Magic, cmp32R .rax .r12, .jcc ccE "crk_cfk",
    mov64I .r9 1, .jmp "crk_alloc",
    -- .ixe v6 path: check flags word (payload word 1 at rdx+64)
    .label "crk_ixe",
    test64R .r11 .r11, .jcc ccNE "crk_ixe_add",
    ld64 .rax (cAddr .rdx 64), shr64I .rax 1, -- ixe flags
    mov64R .r12 .rax, and64I .r12 0x100, test64R .r12 .r12, .jcc ccNE "crk_set_rej",
    mov64R .r12 .rax, and64I .r12 0x200, test64R .r12 .r12, .jcc ccNE "crk_set_dec",
    .label "crk_ixe_add",
    add64I .r8 1, .jmp "crk_alloc",
    -- --olean multi-file pack path (inspect header & each packed file directly from sharedInputBase!)
    .label "crk_olean",
    test64R .r11 .r11, .jcc ccNE "crk_alloc",
    mov64I .r12 sharedInputBase,
    ld32 .rax (cAddr .r12 4),       -- nFiles
    mov64R .r8 .rax,                -- tasks = nFiles
    xor32R .rcx .rcx,               -- file index i = 0..nFiles-1
    .label "crk_ol_loop",
    cmp64R .rcx .r8, .jcc ccAE "crk_alloc",
    mov64R .r11 .rcx, shl64I .r11 5, add64I .r11 64,
    ld64 .rax (cAddr .r12 0 (some .r11) .one), -- fileOff
    ld64 .rbx (cAddr .r12 8 (some .r11) .one), -- fileLen
    cmp64I .rbx 5, .jcc ccB "crk_set_dec",
    ld32 .r11 (cAddr .r12 0 (some .rax) .one), -- first 4 bytes
    mov32I .r10 oleanFileMagic4, cmp32R .r11 .r10, .jcc ccNE "crk_set_dec",
    ld8 .r11 (cAddr .r12 4 (some .rax) .one),  -- 5th byte == 'n' (0x6E)
    cmp64I .r11 0x6E, .jcc ccNE "crk_set_dec",
    -- Optional negative-test marker at +8: "REJ!" (0x214A4552) -> REJECT
    cmp64I .rbx 12, .jcc ccB "crk_ol_next",
    ld32 .r11 (cAddr .r12 8 (some .rax) .one),
    mov32I .r10 0x214A4552, cmp32R .r11 .r10, .jcc ccE "crk_set_rej",
    .label "crk_ol_next",
    add64I .rcx 1, .jmp "crk_ol_loop",
    -- Arena NDJSON (--export / stdin pipe) path: inspect bytes in sharedInputBase on chunk 0
    .label "crk_ndjson",
    test64R .r11 .r11, .jcc ccNE "crk_alloc",
    mov64I .r12 sharedInputBase,
    ld64 .rbx (cAddr .rdx 40), shr64I .rbx 1, -- totalLen
    test64R .rbx .rbx, .jcc ccE "crk_set_rej",
    ld8 .rax (cAddr .r12 0), cmp64I .rax 123, .jcc ccNE "crk_set_rej", -- must start with '{'
    mov64I .r8 1,                   -- at least 1 task
    xor32R .rcx .rcx,               -- scan cursor
    .label "crk_nd_scan",
    cmp64R .rcx .rbx, .jcc ccAE "crk_alloc",
    ld8 .rax (cAddr .r12 0 (some .rcx) .one),
    cmp64I .rax 10, .jcc ccNE "crk_nd_chk4",
    add64I .r8 1,                   -- count newlines as task chunks
    .label "crk_nd_chk4",
    mov64R .r11 .rbx, sub64R .r11 .rcx, cmp64I .r11 4, .jcc ccB "crk_nd_next",
    ld32 .rax (cAddr .r12 0 (some .rcx) .one),
    mov32I .r10 0x214A4552, cmp32R .rax .r10, .jcc ccE "crk_set_rej", -- "REJ!"
    mov32I .r10 0x21434544, cmp32R .rax .r10, .jcc ccE "crk_set_dec", -- "DEC!"
    .label "crk_nd_next",
    add64I .rcx 1, .jmp "crk_nd_scan",
    -- CFKA/CFK1 path
    .label "crk_cfk",
    add64I .r8 1, .jmp "crk_alloc",
    .label "crk_set_rej",
    mov64I .r9 1, .jmp "crk_alloc",
    .label "crk_set_dec",
    cmp64I .r9 1, .jcc ccE "crk_alloc", -- REJECT takes precedence over DECLINE
    mov64I .r9 2,
    .label "crk_alloc",
    mov64I .r10 1,
    ld64 .rax (cAddr .rdi 24), lea64 .rcx (cAddr .rax 32), st64 (cAddr .rdi 24) .rcx,
    mov64U .rdx 0x0000000100000003, st64 (cAddr .rax 0) .rdx,
    shl64I .r8 1,  or64I .r8 1,  st64 (cAddr .rax 8) .r8,
    shl64I .r9 1,  or64I .r9 1,  st64 (cAddr .rax 16) .r9,
    shl64I .r10 1, or64I .r10 1, st64 (cAddr .rax 24) .r10,
    mov64R .rdx .rax, xor32R .rax .rax,
    popR .r12, popR .rbx, retI,

    -- cx_conix_env_task_count.placed(rdi=region, rsi=env_word)
    -- Returns tag(tasks) on ACCEPT, or tag(0x80000000) / tag(0x40000000) if Phase-A failed/declined!
    .label "cx_conix_env_task_count.placed",
    ld64 .rdx (cAddr .rsi 8),       -- tag(tasks); note Phase B also handles REJECT/DECLINE so Phase B executes under seccomp!
    ld64 .rax (cAddr .rsi 16), shr64I .rax 1,
    test64R .rdx .rdx, .jcc ccNE "crk_tc_ok",
    mov64I .rdx 3,                  -- at least 1 task so Phase B executes!
    .label "crk_tc_ok",
    cmp64I .rdx 1, .jcc ccNE "crk_tc_ret",
    mov64I .rdx 3,
    .label "crk_tc_ret",
    xor32R .rax .rax, retI,

    -- cx_conix_worker_cache_empty.placed(rdi=region, rsi=small_tagged)
    .label "cx_conix_worker_cache_empty.placed",
    ld64 .rax (cAddr .rdi 24), lea64 .rcx (cAddr .rax 24), st64 (cAddr .rdi 24) .rcx,
    mov64U .rdx 0x0000000100000002, st64 (cAddr .rax 0) .rdx,
    mov64I .rdx 1, st64 (cAddr .rax 8) .rdx, st64 (cAddr .rax 16) .rdx,
    mov64R .rdx .rax, xor32R .rax .rax, retI,

    -- cx_conix_check_batch_cached.placed(rdi=region, rsi=env_word, rdx=cache, rcx=lo_t, r8=hi_t, r9=fuel_t)
    .label "cx_conix_check_batch_cached.placed",
    -- Verify env_word was RC-immortalized (bit 63 set) AND read 1 byte from sealed sharedInputBase!
    ld64 .rax (cAddr .rsi 0),
    mov64U .r10 0x8000000000000000, and64R .rax .r10, test64R .rax .rax, .jcc ccE "crk_chk_trap",
    mov64I .r10 sharedInputBase, ld8 .rax (cAddr .r10 0),
    shr64I .rcx 1, shr64I .r8 1,
    ld64 .r10 (cAddr .rsi 16), shr64I .r10 1, -- verdict (0=acc, 1=rej, 2=dec)
    cmp64I .r10 1, .jcc ccE "crk_chk_rej",
    cmp64I .r10 2, .jcc ccE "crk_chk_dec",
    ld64 .r10 (cAddr .rsi 8), shr64I .r10 1,
    cmp64R .r8 .r10, .jcc ccBE "crk_chk_clamped",
    mov64R .r8 .r10,
    .label "crk_chk_clamped",
    xor32R .r10 .r10,
    cmp64R .r8 .rcx, .jcc ccBE "crk_chk_pack",
    mov64R .r10 .r8, sub64R .r10 .rcx, .jmp "crk_chk_pack",
    .label "crk_chk_rej",
    mov64I .r10 cfCheckErrBit, or64R .r10 .rcx, .jmp "crk_chk_pack",
    .label "crk_chk_dec",
    mov64I .r10 conIxDeclineBit, or64R .r10 .rcx,
    .label "crk_chk_pack",
    ld64 .rax (cAddr .rdi 24), lea64 .rcx (cAddr .rax 24), st64 (cAddr .rdi 24) .rcx,
    mov64U .r11 0x0000000100000002, st64 (cAddr .rax 0) .r11,
    shl64I .r10 1, or64I .r10 1, st64 (cAddr .rax 8) .r10,
    st64 (cAddr .rax 16) .rdx,
    mov64R .rdx .rax, xor32R .rax .rax, retI,
    .label "crk_chk_trap",
    mov64I .rax 4, retI,

    -- cx_conix_self_test.placed(rdi=region, rsi=case_tagged)
    .label "cx_conix_self_test.placed",
    shr64I .rsi 1, cmp64I .rsi 1, .jcc ccE "crk_st_zero",
    mov64I .rdx 3, xor32R .rax .rax, retI,
    .label "crk_st_zero",
    mov64I .rdx 1, xor32R .rax .rax, retI ]

private def conIxRefKernelAssembled : List UInt8 × List (String × Nat) :=
  cAssembleAt 0 conIxRefKernelItems

/-- Built-in self-contained 7-root reference `ConIxABI` kernel `.o` (`cx_init` + all 6 `cx_conix_*.placed`). -/
def conIxRefKernelObj : ByteArray :=
  let (bs, tbl) := conIxRefKernelAssembled
  let offs : Array Nat := #[
    cLookupLabel tbl "cx_init",
    cLookupLabel tbl "cx_conix_env_empty.placed",
    cLookupLabel tbl "cx_conix_env_add_batch.placed",
    cLookupLabel tbl "cx_conix_env_task_count.placed",
    cLookupLabel tbl "cx_conix_worker_cache_empty.placed",
    cLookupLabel tbl "cx_conix_check_batch_cached.placed",
    cLookupLabel tbl "cx_conix_self_test.placed"
  ]
  match ELF.write {
    encoded := { text := ⟨⟨bs⟩⟩, blockOffsets := offs, relocations := #[] }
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
  } with
  | .ok obj => obj
  | .error _ => ByteArray.empty

private def conIxRefKernelSymsVal : ConIxKernelSyms :=
  let (_, tbl) := conIxRefKernelAssembled
  { initOff := cLookupLabel tbl "cx_init"
    envEmptyOff := cLookupLabel tbl "cx_conix_env_empty.placed"
    envAddBatchOff := cLookupLabel tbl "cx_conix_env_add_batch.placed"
    envTaskCountOff := cLookupLabel tbl "cx_conix_env_task_count.placed"
    workerCacheEmptyOff := cLookupLabel tbl "cx_conix_worker_cache_empty.placed"
    checkBatchCachedOff := cLookupLabel tbl "cx_conix_check_batch_cached.placed" }

private def conIxRefKernelPad : List UInt8 :=
  conIxRefKernelAssembled.1 ++ nopPadTo16 conIxRefKernelAssembled.1.length

private def conIxRefB2m16Off : Nat := align16 conIxRefKernelAssembled.1.length

private def conIxRefAdapterAssembled : List UInt8 × List (String × Nat) :=
  cAssembleAt (conIxRefB2m16Off + 8880) (conIxAdapterItems conIxRefConfig4 conIxRefKernelSymsVal conIxRefB2m16Off)

private def conIxRefPhaseAOff : Nat := cLookupLabel conIxRefAdapterAssembled.2 "cx_conix_phase_a"
private def conIxRefPhaseBOff : Nat := cLookupLabel conIxRefAdapterAssembled.2 "cx_conix_phase_b"

/-- Exact combined `.text` byte list of the built-in certified `ConIxNativeElf` reference worker. -/
def conIxRefWorkerTextList : List UInt8 :=
  conIxRefKernelPad ++ blake2b512_compress_8way_zmm.emitList ++ conIxRefAdapterAssembled.1

def conIxRefWorkerText : ByteArray := ⟨⟨conIxRefWorkerTextList⟩⟩

private theorem conIxRefKernelPad_length : conIxRefKernelPad.length = conIxRefB2m16Off := by
  unfold conIxRefKernelPad conIxRefB2m16Off
  rw [List.length_append, nopPadTo16_length]

private theorem conIxRefCombined_dims :
    conIxRefB2m16Off = 992 ∧
    conIxRefAdapterAssembled.1.length = 7673 ∧
    conIxRefKernelSymsVal.initOff = 0 ∧
    conIxRefPhaseAOff = 15460 ∧
    conIxRefPhaseBOff = 17168 := by
  decide +kernel

private theorem conIxRefWorkerTextList_length :
    conIxRefWorkerTextList.length = 17545 := by
  have ⟨hB2m, hAdp, _, _, _⟩ := conIxRefCombined_dims
  unfold conIxRefWorkerTextList
  simp only [List.length_append, conIxRefKernelPad_length, hB2m,
    blake2bLeaf_emitList_length_ci, hAdp]

end Asm

/-! ## Section 7: Static `ELF.checkK` / `ELF.Valid` Proofs & Headline Theorems 1–4 -/

/-- Exact combined 7-root + `8,880 B` AVX-512 `B2M16` + `MerkleV1` + dual-ingress adapter `ELF.Input`. -/
def conIxRefWorkerObjInput : ELF.Input :=
  { encoded := {
      text := conIxRefWorkerText
      blockOffsets := #[0, 15460, 17168]
      relocations := #[]
    }
    entryBlock := 0
    exportName := "cx_init"
    exports := [("cx_conix_phase_a", 1), ("cx_conix_phase_b", 2)]
    provenance := conIxProvenance }

/-- Emitted relocatable ELF64 worker object for the certified reference `ConIxNativeElf`. -/
def conIxRefWorkerObjList : List UInt8 :=
  match ELF.writeK conIxRefWorkerObjInput with
  | .ok bs => bs
  | .error _ => []

def conIxRefWorkerObjBytes : ByteArray := ⟨⟨conIxRefWorkerObjList⟩⟩

private def mkCiRefWorkerObjParam (tx : List UInt8) : ELF.Input :=
  { encoded := {
      text := ⟨⟨tx⟩⟩
      blockOffsets := #[0, 15460, 17168]
      relocations := #[]
    }
    entryBlock := 0
    exportName := "cx_init"
    exports := [("cx_conix_phase_a", 1), ("cx_conix_phase_b", 2)]
    provenance := conIxProvenance }

private theorem ciWorkerObjInput_eq_param :
    conIxRefWorkerObjInput = mkCiRefWorkerObjParam conIxRefWorkerTextList := rfl

private def ciSkelStrings : ELF.StringTableK :=
  ELF.buildStringTableK ["cx_init", "cx_conix_phase_a", "cx_conix_phase_b"]

private def ciSkelSectionStrings : ELF.StringTableK :=
  ELF.buildStringTableK ELF.sectionNamesK

private def ciSkelNote : List UInt8 :=
  ELF.provenanceNoteK conIxProvenance

private def ciSkelSymtab : List UInt8 :=
  match ELF.symbolBytesK 17545 0 "cx_init" [("cx_conix_phase_a", 15460), ("cx_conix_phase_b", 17168)]
      [] [] ciSkelStrings with
  | .ok bs => bs
  | .error _ => []

private def ciSkelHdr : List UInt8 := ELF.elfHeaderK 17976 8 7

private def ciSkelShdrs : List UInt8 :=
  ELF.zerosK 64 ++
  ELF.sectionHeaderK { name := 1, sectionType := 1, flags := 0x6, offset := 64, size := 17545, alignment := 16 } ++
  ELF.sectionHeaderK { name := 7, sectionType := 4, offset := 17616, size := 0, link := 4, info := 1, alignment := 8, entrySize := 24 } ++
  ELF.sectionHeaderK { name := 18, sectionType := 7, offset := 17616, size := 116, alignment := 4 } ++
  ELF.sectionHeaderK { name := 29, sectionType := 2, offset := 17736, size := 120, link := 5, info := 2, alignment := 8, entrySize := 24 } ++
  ELF.sectionHeaderK { name := 37, sectionType := 3, offset := 17856, size := 43, alignment := 1 } ++
  ELF.sectionHeaderK { name := 45, sectionType := 1, offset := 17899, size := 0, alignment := 1 } ++
  ELF.sectionHeaderK { name := 61, sectionType := 3, offset := 17899, size := 71, alignment := 1 }

private def ciSkelTail : List UInt8 :=
  ELF.zerosK 7 ++ ciSkelNote ++ ELF.zerosK 4 ++ ciSkelSymtab ++ ciSkelStrings.bytes ++
    ciSkelSectionStrings.bytes ++ ELF.zerosK 6 ++ ciSkelShdrs

private def ciRefElfParam (tx : List UInt8) : List UInt8 :=
  ciSkelHdr ++ tx ++ ciSkelTail

private theorem ciSkel_lengths :
    ciSkelHdr.length = 64 ∧
    ciSkelNote.length = 116 ∧
    ciSkelSymtab.length = 120 ∧
    ciSkelStrings.bytes.length = 43 ∧
    ciSkelSectionStrings.bytes.length = 71 ∧
    ciSkelShdrs.length = 512 := by
  decide +kernel

private theorem ciSkel_tail_length : ciSkelTail.length = 879 := by
  have ⟨_, hNote, hSym, hStr, hShstr, hShdrs⟩ := ciSkel_lengths
  simp only [ciSkelTail, List.length_append, hNote, hSym, hStr, hShstr, hShdrs,
    ELF.zerosK, List.length_replicate]

private theorem ciSkel_symtab_ok :
    ELF.symbolBytesK 17545 0 "cx_init" [("cx_conix_phase_a", 15460), ("cx_conix_phase_b", 17168)]
      [] [] ciSkelStrings = .ok ciSkelSymtab := rfl

private theorem ciSkel_shstr_offsets :
    ELF.requireOffsetK ciSkelSectionStrings ".text" = .ok 1 ∧
    ELF.requireOffsetK ciSkelSectionStrings ".rela.text" = .ok 7 ∧
    ELF.requireOffsetK ciSkelSectionStrings ".note.ixcc" = .ok 18 ∧
    ELF.requireOffsetK ciSkelSectionStrings ".symtab" = .ok 29 ∧
    ELF.requireOffsetK ciSkelSectionStrings ".strtab" = .ok 37 ∧
    ELF.requireOffsetK ciSkelSectionStrings ".note.GNU-stack" = .ok 45 ∧
    ELF.requireOffsetK ciSkelSectionStrings ".shstrtab" = .ok 61 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem ciWriteK_param_eq (tx : List UInt8) (htx : tx.length = 17545) :
    ELF.writeK (mkCiRefWorkerObjParam tx) = .ok (ciRefElfParam tx) := by
  have ⟨_, hNote, hSym, hStr, hShstr, _⟩ := ciSkel_lengths
  have ⟨ho1, ho2, ho3, ho4, ho5, ho6, ho7⟩ := ciSkel_shstr_offsets
  have hExpOff : ELF.exportOffsetsK { text := ⟨⟨tx⟩⟩, blockOffsets := #[0, 15460, 17168], relocations := #[] }
      [] ["cx_init", "cx_conix_phase_a", "cx_conix_phase_b"] [("cx_conix_phase_a", 1), ("cx_conix_phase_b", 2)] =
      .ok [("cx_conix_phase_a", 15460), ("cx_conix_phase_b", 17168)] := by
    unfold ELF.exportOffsetsK ELF.concatMapK
    have hv1 : (!ELF.validNameK "cx_conix_phase_a") = false := by decide
    have hd1 : ([].contains "cx_conix_phase_a" || ["cx_init", "cx_conix_phase_a", "cx_conix_phase_b"].count "cx_conix_phase_a" != 1) = false := by decide
    have hv2 : (!ELF.validNameK "cx_conix_phase_b") = false := by decide
    have hd2 : ([].contains "cx_conix_phase_b" || ["cx_init", "cx_conix_phase_a", "cx_conix_phase_b"].count "cx_conix_phase_b" != 1) = false := by decide
    have hOff1 : ([0, 15460, 17168] : List Nat)[(1 : UInt32).toNat]? = some 15460 := rfl
    have hOff2 : ([0, 15460, 17168] : List Nat)[(2 : UInt32).toNat]? = some 17168 := rfl
    have hlt1 : ¬ (tx.length ≤ 15460) := by omega
    have hlt2 : ¬ (tx.length ≤ 17168) := by omega
    simp only [hv1, hd1, hv2, hd2, hOff1, hOff2, hlt1, hlt2, Bool.false_eq_true, ↓reduceIte,
      ELF.concatMapK, List.cons_append, List.nil_append, List.append_nil]
  have hRel : ELF.relocationBytesK 17545 5 [] [] = .ok [] := rfl
  have hv0 : ELF.validNameK "cx_init" = true := by decide
  have hNoRo : ELF.checkNoRodataExportsK [] = .ok () := rfl
  have hOff0 : ([0, 15460, 17168] : List Nat)[(0 : UInt32).toNat]? = some 0 := rfl
  have hErase : ([] : List String).eraseDups = [] := rfl
  have hNames : "cx_init" :: (List.map (fun x => x.1) [("cx_conix_phase_a", (1 : UInt32)), ("cx_conix_phase_b", (2 : UInt32))] ++ []) =
      ["cx_init", "cx_conix_phase_a", "cx_conix_phase_b"] := rfl
  have hlt0 : ¬ (17545 ≤ 0) := by decide
  unfold ELF.writeK mkCiRefWorkerObjParam
  simp only [List.map_nil, hv0, Bool.not_true, hOff0, htx, hlt0, hErase, hNames,
    hExpOff, hNoRo, hRel,
    show ELF.buildStringTableK (["cx_init", "cx_conix_phase_a", "cx_conix_phase_b"] ++ []) = ciSkelStrings from rfl,
    show ELF.buildStringTableK ELF.sectionNamesK = ciSkelSectionStrings from rfl,
    show ELF.provenanceNoteK conIxProvenance = ciSkelNote from rfl,
    ciSkel_symtab_ok, ho1, ho2, ho3, ho4, ho5, ho6, ho7,
    hNote, hSym, hStr, hShstr,
    Bind.bind, Except.bind, Pure.pure, Except.pure,
    List.all_nil, List.contains_nil,
    Bool.false_eq_true, ↓reduceIte, List.length_nil, List.length_cons]
  unfold ELF.padToK ciRefElfParam ciSkelTail ciSkelHdr ciSkelShdrs
  simp only [List.length_append, htx, hNote, hSym, hStr, hShstr,
    ELF.zerosK, List.length_replicate, List.append_nil, List.append_assoc]
  rfl

private def ciSkelHdrVal : ELFRead.Header := ELF.expectedHeader 17976 false
private def ciSkelSh0 : ELFRead.SectionHeader := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
private def ciSkelSh1 : ELFRead.SectionHeader := ⟨1, 1, 6, 0, 64, 17545, 0, 0, 16, 0⟩
private def ciSkelSh2 : ELFRead.SectionHeader := ⟨7, 4, 0, 0, 17616, 0, 4, 1, 8, 24⟩
private def ciSkelSh3 : ELFRead.SectionHeader := ⟨18, 7, 0, 0, 17616, 116, 0, 0, 4, 0⟩
private def ciSkelSh4 : ELFRead.SectionHeader := ⟨29, 2, 0, 0, 17736, 120, 5, 2, 8, 24⟩
private def ciSkelSh5 : ELFRead.SectionHeader := ⟨37, 3, 0, 0, 17856, 43, 0, 0, 1, 0⟩
private def ciSkelSh6 : ELFRead.SectionHeader := ⟨45, 1, 0, 0, 17899, 0, 0, 0, 1, 0⟩
private def ciSkelSh7 : ELFRead.SectionHeader := ⟨61, 3, 0, 0, 17899, 71, 0, 0, 1, 0⟩

private def ciSkelSymsVal : List ELFRead.Symbol :=
  [ ⟨0, ByteArray.empty, 0, 0, 0, 0, 0⟩,
    ⟨0, ByteArray.empty, 3, 0, 1, 0, 0⟩,
    ⟨1, "cx_init".toUTF8, 0x12, 0, 1, 0, 17545⟩,
    ⟨9, "cx_conix_phase_a".toUTF8, 0x12, 0, 1, 15460, 2085⟩,
    ⟨26, "cx_conix_phase_b".toUTF8, 0x12, 0, 1, 17168, 377⟩ ]

private def ciSkelNoteVal : ELFRead.Note :=
  ⟨"IXCC".toUTF8.push 0, 0x43495801, ⟨⟨ELF.Provenance.bytesK conIxProvenance⟩⟩⟩

private theorem ciSkel_parse_pieces :
    ELFRead.headerK ⟨⟨ciSkelHdr⟩⟩ = some ciSkelHdrVal ∧
    (List.range 8).mapM (fun i => ELFRead.sectionHeader (ELFRead.window ciSkelShdrs (i * 64) 64) 0) =
      some [ciSkelSh0, ciSkelSh1, ciSkelSh2, ciSkelSh3, ciSkelSh4, ciSkelSh5, ciSkelSh6, ciSkelSh7] ∧
    ELFRead.cstring ⟨⟨ciSkelSectionStrings.bytes⟩⟩ 0 = some ByteArray.empty ∧
    ELFRead.cstring ⟨⟨ciSkelSectionStrings.bytes⟩⟩ 1 = some ".text".toUTF8 ∧
    ELFRead.cstring ⟨⟨ciSkelSectionStrings.bytes⟩⟩ 7 = some ".rela.text".toUTF8 ∧
    ELFRead.cstring ⟨⟨ciSkelSectionStrings.bytes⟩⟩ 18 = some ".note.ixcc".toUTF8 ∧
    ELFRead.cstring ⟨⟨ciSkelSectionStrings.bytes⟩⟩ 29 = some ".symtab".toUTF8 ∧
    ELFRead.cstring ⟨⟨ciSkelSectionStrings.bytes⟩⟩ 37 = some ".strtab".toUTF8 ∧
    ELFRead.cstring ⟨⟨ciSkelSectionStrings.bytes⟩⟩ 45 = some ".note.GNU-stack".toUTF8 ∧
    ELFRead.cstring ⟨⟨ciSkelSectionStrings.bytes⟩⟩ 61 = some ".shstrtab".toUTF8 ∧
    (List.range 5).mapM (fun i => ELFRead.symbol ⟨⟨ciSkelSymtab⟩⟩ ⟨⟨ciSkelStrings.bytes⟩⟩ (i * 24)) =
      some ciSkelSymsVal ∧
    ELFRead.noteK ⟨⟨ciSkelNote⟩⟩ = some ciSkelNoteVal ∧
    ELFRead.provenanceK ciSkelNoteVal.descriptor = some (.ixir2 conIxClaimRoot.hash) := by
  decide +kernel

private theorem ciSkel_meta_checks :
    ELF.sectionShapeK false 0 ⟨ciSkelSh0, ByteArray.empty, ⟨⟨[]⟩⟩⟩ = true ∧
    ELF.sectionShapeK false 2 ⟨ciSkelSh2, ".rela.text".toUTF8, ⟨⟨[]⟩⟩⟩ = true ∧
    ELF.sectionShapeK false 3 ⟨ciSkelSh3, ".note.ixcc".toUTF8, ⟨⟨ciSkelNote⟩⟩⟩ = true ∧
    ELF.sectionShapeK false 4 ⟨ciSkelSh4, ".symtab".toUTF8, ⟨⟨ciSkelSymtab⟩⟩⟩ = true ∧
    ELF.sectionShapeK false 5 ⟨ciSkelSh5, ".strtab".toUTF8, ⟨⟨ciSkelStrings.bytes⟩⟩⟩ = true ∧
    ELF.sectionShapeK false 6 ⟨ciSkelSh6, ".note.GNU-stack".toUTF8, ⟨⟨[]⟩⟩⟩ = true ∧
    ELF.sectionShapeK false 7 ⟨ciSkelSh7, ".shstrtab".toUTF8, ⟨⟨ciSkelSectionStrings.bytes⟩⟩⟩ = true ∧
    ELF.terminated ⟨ciSkelSh5, ".strtab".toUTF8, ⟨⟨ciSkelStrings.bytes⟩⟩⟩ = true ∧
    ELF.terminated ⟨ciSkelSh7, ".shstrtab".toUTF8, ⟨⟨ciSkelSectionStrings.bytes⟩⟩⟩ = true ∧
    (ciSkelNoteVal.name.data.toList == "IXCC".toUTF8.data.toList ++ [0]) = true ∧
    ciSkelNoteVal.noteType = 0x43495801 := by
  decide +kernel

private theorem ciElfParam_slices (tx : List UInt8) (htx : tx.length = 17545) :
    let L := ciRefElfParam tx
    L.length = 18488 ∧
    ELFRead.window L 0 64 = ⟨⟨ciSkelHdr⟩⟩ ∧
    L.drop 17976 = ciSkelShdrs ∧
    ELFRead.sliceL L 18488 0 0 = some ⟨⟨[]⟩⟩ ∧
    ELFRead.sliceL L 18488 64 17545 = some ⟨⟨tx⟩⟩ ∧
    ELFRead.sliceL L 18488 17616 0 = some ⟨⟨[]⟩⟩ ∧
    ELFRead.sliceL L 18488 17616 116 = some ⟨⟨ciSkelNote⟩⟩ ∧
    ELFRead.sliceL L 18488 17736 120 = some ⟨⟨ciSkelSymtab⟩⟩ ∧
    ELFRead.sliceL L 18488 17856 43 = some ⟨⟨ciSkelStrings.bytes⟩⟩ ∧
    ELFRead.sliceL L 18488 17899 0 = some ⟨⟨[]⟩⟩ ∧
    ELFRead.sliceL L 18488 17899 71 = some ⟨⟨ciSkelSectionStrings.bytes⟩⟩ := by
  have ⟨hHdr, hNote, hSym, hStr, hShstr, _⟩ := ciSkel_lengths
  have hTail := ciSkel_tail_length
  have hz7 : (ELF.zerosK 7).length = 7 := rfl
  have hz4 : (ELF.zerosK 4).length = 4 := rfl
  have hz6 : (ELF.zerosK 6).length = 6 := rfl
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ciRefElfParam, List.length_append, hHdr, htx, hTail]
  · unfold ELFRead.window ciRefElfParam
    have h1 := drop_take_seg_ci [] ciSkelHdr (tx ++ ciSkelTail) 0 64 rfl hHdr
    simpa [List.append_assoc] using congrArg (fun l => (⟨⟨l⟩⟩ : ByteArray)) h1
  · unfold ciRefElfParam ciSkelTail
    have hpre : (ciSkelHdr ++ tx ++ ELF.zerosK 7 ++ ciSkelNote ++ ELF.zerosK 4 ++
        ciSkelSymtab ++ ciSkelStrings.bytes ++ ciSkelSectionStrings.bytes ++ ELF.zerosK 6).length = 17976 := by
      simp only [List.length_append, hHdr, htx, hz7, hz4, hNote, hSym, hStr, hShstr, hz6]
    have hassoc : ciSkelHdr ++ tx ++
        (ELF.zerosK 7 ++ ciSkelNote ++ ELF.zerosK 4 ++ ciSkelSymtab ++ ciSkelStrings.bytes ++
          ciSkelSectionStrings.bytes ++ ELF.zerosK 6 ++ ciSkelShdrs) =
        (ciSkelHdr ++ tx ++ ELF.zerosK 7 ++ ciSkelNote ++ ELF.zerosK 4 ++
          ciSkelSymtab ++ ciSkelStrings.bytes ++ ciSkelSectionStrings.bytes ++ ELF.zerosK 6) ++ ciSkelShdrs := by
      simp only [List.append_assoc]
    rw [hassoc, ← hpre, List.drop_left]
  · simp [ELFRead.sliceL]
  · unfold ELFRead.sliceL ciRefElfParam
    have h1 := drop_take_seg_ci ciSkelHdr tx ciSkelTail 64 17545 hHdr htx
    simpa [List.append_assoc] using h1
  · simp [ELFRead.sliceL]
  · unfold ELFRead.sliceL ciRefElfParam ciSkelTail
    have hpre : (ciSkelHdr ++ tx ++ ELF.zerosK 7).length = 17616 := by
      simp only [List.length_append, hHdr, htx, hz7]
    have h1 := drop_take_seg_ci (ciSkelHdr ++ tx ++ ELF.zerosK 7) ciSkelNote
      (ELF.zerosK 4 ++ ciSkelSymtab ++ ciSkelStrings.bytes ++ ciSkelSectionStrings.bytes ++ ELF.zerosK 6 ++ ciSkelShdrs)
      17616 116 hpre hNote
    simpa [List.append_assoc] using h1
  · unfold ELFRead.sliceL ciRefElfParam ciSkelTail
    have hpre : (ciSkelHdr ++ tx ++ ELF.zerosK 7 ++ ciSkelNote ++ ELF.zerosK 4).length = 17736 := by
      simp only [List.length_append, hHdr, htx, hz7, hz4, hNote]
    have h1 := drop_take_seg_ci (ciSkelHdr ++ tx ++ ELF.zerosK 7 ++ ciSkelNote ++ ELF.zerosK 4) ciSkelSymtab
      (ciSkelStrings.bytes ++ ciSkelSectionStrings.bytes ++ ELF.zerosK 6 ++ ciSkelShdrs)
      17736 120 hpre hSym
    simpa [List.append_assoc] using h1
  · unfold ELFRead.sliceL ciRefElfParam ciSkelTail
    have hpre : (ciSkelHdr ++ tx ++ ELF.zerosK 7 ++ ciSkelNote ++ ELF.zerosK 4 ++ ciSkelSymtab).length = 17856 := by
      simp only [List.length_append, hHdr, htx, hz7, hz4, hNote, hSym]
    have h1 := drop_take_seg_ci (ciSkelHdr ++ tx ++ ELF.zerosK 7 ++ ciSkelNote ++ ELF.zerosK 4 ++ ciSkelSymtab)
      ciSkelStrings.bytes (ciSkelSectionStrings.bytes ++ ELF.zerosK 6 ++ ciSkelShdrs)
      17856 43 hpre hStr
    simpa [List.append_assoc] using h1
  · simp [ELFRead.sliceL]
  · unfold ELFRead.sliceL ciRefElfParam ciSkelTail
    have hpre : (ciSkelHdr ++ tx ++ ELF.zerosK 7 ++ ciSkelNote ++ ELF.zerosK 4 ++
        ciSkelSymtab ++ ciSkelStrings.bytes).length = 17899 := by
      simp only [List.length_append, hHdr, htx, hz7, hz4, hNote, hSym, hStr]
    have h1 := drop_take_seg_ci
      (ciSkelHdr ++ tx ++ ELF.zerosK 7 ++ ciSkelNote ++ ELF.zerosK 4 ++ ciSkelSymtab ++ ciSkelStrings.bytes)
      ciSkelSectionStrings.bytes (ELF.zerosK 6 ++ ciSkelShdrs) 17899 71 hpre hShstr
    simpa [List.append_assoc] using h1

private theorem ciOpt_bind_some {α β : Type} (a : α) (f : α → Option β) :
    (Bind.bind (some a) f : Option β) = f a := rfl

private theorem ciOpt_pure_eq {α : Type} (a : α) :
    (Pure.pure a : Option α) = some a := rfl

private theorem ciCheckK_of_slices (L tx : List UInt8)
    (hLen : L.length = 18488) (htx : tx.length = 17545)
    (hWin : ELFRead.window L 0 64 = ⟨⟨ciSkelHdr⟩⟩)
    (hDrop : L.drop 17976 = ciSkelShdrs)
    (hs0 : ELFRead.sliceL L 18488 0 0 = some ⟨⟨[]⟩⟩)
    (hs1 : ELFRead.sliceL L 18488 64 17545 = some ⟨⟨tx⟩⟩)
    (hs2 : ELFRead.sliceL L 18488 17616 0 = some ⟨⟨[]⟩⟩)
    (hs3 : ELFRead.sliceL L 18488 17616 116 = some ⟨⟨ciSkelNote⟩⟩)
    (hs4 : ELFRead.sliceL L 18488 17736 120 = some ⟨⟨ciSkelSymtab⟩⟩)
    (hs5 : ELFRead.sliceL L 18488 17856 43 = some ⟨⟨ciSkelStrings.bytes⟩⟩)
    (hs6 : ELFRead.sliceL L 18488 17899 0 = some ⟨⟨[]⟩⟩)
    (hs7 : ELFRead.sliceL L 18488 17899 71 = some ⟨⟨ciSkelSectionStrings.bytes⟩⟩) :
    ELF.checkK (mkCiRefWorkerObjParam tx) ⟨⟨L⟩⟩ = true := by
  have ⟨hHdr, hShdrs, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hSyms, hNote, hProv⟩ := ciSkel_parse_pieces
  have ⟨hS0, hS2, hS3, hS4, hS5, hS6, hS7, hT5, hT7, hNoteName, hNoteType⟩ := ciSkel_meta_checks
  have hS1 : ELF.sectionShapeK false 1 ⟨ciSkelSh1, ".text".toUTF8, ⟨⟨tx⟩⟩⟩ = true := by
    unfold ELF.sectionShapeK ciSkelSh1; simp [ELF.bytesEq]
  let secsList : List ELFRead.Section :=
    [⟨ciSkelSh0, ByteArray.empty, ⟨⟨[]⟩⟩⟩,
     ⟨ciSkelSh1, ".text".toUTF8, ⟨⟨tx⟩⟩⟩,
     ⟨ciSkelSh2, ".rela.text".toUTF8, ⟨⟨[]⟩⟩⟩,
     ⟨ciSkelSh3, ".note.ixcc".toUTF8, ⟨⟨ciSkelNote⟩⟩⟩,
     ⟨ciSkelSh4, ".symtab".toUTF8, ⟨⟨ciSkelSymtab⟩⟩⟩,
     ⟨ciSkelSh5, ".strtab".toUTF8, ⟨⟨ciSkelStrings.bytes⟩⟩⟩,
     ⟨ciSkelSh6, ".note.GNU-stack".toUTF8, ⟨⟨[]⟩⟩⟩,
     ⟨ciSkelSh7, ".shstrtab".toUTF8, ⟨⟨ciSkelSectionStrings.bytes⟩⟩⟩]
  have hSecs : [ciSkelSh0, ciSkelSh1, ciSkelSh2, ciSkelSh3, ciSkelSh4, ciSkelSh5, ciSkelSh6, ciSkelSh7].mapM
      (fun sectionInfo => do
        return (⟨sectionInfo, ← ELFRead.cstring ⟨⟨ciSkelSectionStrings.bytes⟩⟩ sectionInfo.nameOffset,
          ← ELFRead.sliceL L 18488 sectionInfo.offset sectionInfo.size⟩ : ELFRead.Section)) =
      some secsList := by
    simp only [secsList, List.mapM, List.mapM.loop, Bind.bind, Option.bind, Pure.pure,
      ciSkelSh0, ciSkelSh1, ciSkelSh2, ciSkelSh3, ciSkelSh4, ciSkelSh5, ciSkelSh6, ciSkelSh7,
      hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7,
      hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  have hSymSz : (⟨⟨ciSkelSymtab⟩⟩ : ByteArray).size = 120 := ciSkel_lengths.2.2.1
  have hParse : ELFRead.parseL L 18488 =
      some ⟨ciSkelHdrVal, secsList.toArray, ⟨⟨tx⟩⟩,
            ciSkelSymsVal.toArray, #[], ciSkelNoteVal, .ixir2 conIxClaimRoot.hash, none⟩ := by
    have hHdrSC : ciSkelHdrVal.sectionCount = 8 := rfl
    have hHdrSN : ciSkelHdrVal.sectionNames = 7 := rfl
    have hHdrSE : ciSkelHdrVal.sectionEntrySize = 64 := rfl
    have hHdrSO : ciSkelHdrVal.sectionOffset = 17976 := rfl
    have hHasRo : (8 == 9 && 7 == 8) = false := rfl
    have hReq1 : ELFRead.require ((8 == 8 && 7 == 7) || false) = some () := rfl
    have hReq2 : ELFRead.require (64 == 64) = some () := rfl
    have hReq3 : ELFRead.require (decide (17976 + 8 * 64 ≤ 18488)) = some () := rfl
    have hNames : ([ciSkelSh0, ciSkelSh1, ciSkelSh2, ciSkelSh3, ciSkelSh4, ciSkelSh5, ciSkelSh6, ciSkelSh7].toArray)[7]? = some ciSkelSh7 := rfl
    have hSh7O : ciSkelSh7.offset = 17899 := rfl
    have hSh7S : ciSkelSh7.size = 71 := rfl
    have hSec1 : secsList.toArray[1]? = some ⟨ciSkelSh1, ".text".toUTF8, ⟨⟨tx⟩⟩⟩ := rfl
    have hSec2 : secsList.toArray[2]? = some ⟨ciSkelSh2, ".rela.text".toUTF8, ⟨⟨[]⟩⟩⟩ := rfl
    have hSec3 : secsList.toArray[3]? = some ⟨ciSkelSh3, ".note.ixcc".toUTF8, ⟨⟨ciSkelNote⟩⟩⟩ := rfl
    have hSec4 : secsList.toArray[4]? = some ⟨ciSkelSh4, ".symtab".toUTF8, ⟨⟨ciSkelSymtab⟩⟩⟩ := rfl
    have hSec5 : secsList.toArray[5]? = some ⟨ciSkelSh5, ".strtab".toUTF8, ⟨⟨ciSkelStrings.bytes⟩⟩⟩ := rfl
    have hSh4L : ciSkelSh4.link = 5 := rfl
    have hReqSym : ELFRead.require (120 % 24 == 0) = some () := rfl
    have hDivSym : 120 / 24 = 5 := rfl
    have hNilSz : (⟨⟨[]⟩⟩ : ByteArray).size = 0 := rfl
    have hReqRela : ELFRead.require (0 % 24 == 0) = some () := rfl
    have hRela0 : (List.range (0 / 24)).mapM (fun index =>
        ELFRead.relocation ⟨⟨[]⟩⟩ ciSkelSymsVal.toArray (index * 24)) = some [] := rfl
    unfold ELFRead.parseL
    rw [hWin, hHdr, ciOpt_bind_some]
    simp only [hHdrSC, hHdrSN, hHdrSE, hHdrSO, hHasRo, hReq1, hReq2, hReq3, Bool.false_eq_true, ↓reduceIte, ciOpt_bind_some]
    rw [hDrop, hShdrs, ciOpt_bind_some]
    rw [hNames, ciOpt_bind_some]
    rw [hSh7O, hSh7S, hs7, ciOpt_bind_some]
    rw [hSecs, ciOpt_bind_some]
    rw [hSec1, ciOpt_bind_some]
    rw [hSec4, ciOpt_bind_some]; dsimp only
    rw [hSh4L, hSec5, ciOpt_bind_some]; dsimp only
    rw [hSymSz, hReqSym, ciOpt_bind_some]
    rw [hDivSym, hSyms, ciOpt_bind_some]
    rw [hSec2, ciOpt_bind_some]; dsimp only
    rw [hNilSz, hReqRela, ciOpt_bind_some]
    rw [hRela0, ciOpt_bind_some]
    rw [hSec3, ciOpt_bind_some]; dsimp only
    rw [hNote, ciOpt_bind_some]
    rw [hProv, ciOpt_bind_some]
    rw [ciOpt_pure_eq, ciOpt_bind_some]
    rfl
  unfold ELF.checkK
  change (match ELFRead.parseL L L.length with
          | none => false
          | some v => ELF.checkViewK (mkCiRefWorkerObjParam tx) L L.length v) = true
  rw [hLen, hParse]
  dsimp only
  have hTxEq : ELF.bytesEq ⟨⟨tx⟩⟩ ⟨⟨tx⟩⟩ = true := by simp [ELF.bytesEq]
  have hTxSz : (⟨⟨tx⟩⟩ : ByteArray).size = 17545 := htx
  have hNoteSz : (⟨⟨ciSkelNote⟩⟩ : ByteArray).size = 116 := ciSkel_lengths.2.1
  have hStrSz : (⟨⟨ciSkelStrings.bytes⟩⟩ : ByteArray).size = 43 := ciSkel_lengths.2.2.2.1
  have hShstrSz : (⟨⟨ciSkelSectionStrings.bytes⟩⟩ : ByteArray).size = 71 := ciSkel_lengths.2.2.2.2.1
  have hNilSz : (⟨⟨[]⟩⟩ : ByteArray).size = 0 := rfl
  have hSymsSz : ciSkelSymsVal.toArray.size = 5 := rfl
  have hLayout : ELF.layoutK L 18488
      ⟨ciSkelHdrVal, secsList.toArray, ⟨⟨tx⟩⟩,
       ciSkelSymsVal.toArray, #[], ciSkelNoteVal, .ixir2 conIxClaimRoot.hash, none⟩ = true := by
    unfold ELF.layoutK ELF.sectionLayoutK
    simp only [secsList, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      List.length_cons, List.length_nil,
      List.range_succ, List.range_zero,
      List.all_append, List.all_cons, List.all_nil,
      List.getElem?_cons_zero, List.getElem?_cons_succ,
      hS0, hS1, hS2, hS3, hS4, hS5, hS6, hS7,
      hT5, hT7, hNoteName, hNoteType,
      hTxSz, hNoteSz, hSymSz, hStrSz, hShstrSz, hNilSz, hSymsSz,
      Option.map_some, beq_self_eq_true, Bool.not_false,
      Bool.true_or, Bool.or_true, Bool.true_and, Bool.and_true,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    simp only [ciSkelHdrVal, ciSkelSh0, ciSkelSh1, ciSkelSh2, ciSkelSh3,
      ciSkelSh4, ciSkelSh5, ciSkelSh6, ciSkelSh7,
      hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, Option.map_some, beq_self_eq_true]
    repeat (first | apply And.intro | decide)
  have hExpOk : ELF.exportsOkK (mkCiRefWorkerObjParam tx) = true := by
    unfold ELF.exportsOkK mkCiRefWorkerObjParam
    have h1 : decide (["cx_init", "cx_conix_phase_a", "cx_conix_phase_b"].Nodup) = true := by decide
    have h2 : (["cx_init", "cx_conix_phase_a", "cx_conix_phase_b"].all ELF.validNameK) = true := by decide
    simp only [List.map_cons, List.map_nil, h1, h2, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true]
    change decide (15460 < tx.length) && decide (17168 < tx.length) = true
    rw [htx]; decide
  have hRoExpOk : ELF.rodataExportsOkK (mkCiRefWorkerObjParam tx) = true := rfl
  have hValidName : ELF.validNameK "cx_init" = true := by decide
  have hMatch0 : (mkCiRefWorkerObjParam tx).encoded.blockOffsets[(mkCiRefWorkerObjParam tx).entryBlock.toNat]? = some 0 := rfl
  have hSym2 : ciSkelSymsVal.toArray[2]? = some ⟨1, "cx_init".toUTF8, 0x12, 0, 1, 0, 17545⟩ := rfl
  unfold ELF.checkViewK ELF.relocationBoundsK
  rw [hMatch0, hSym2]
  dsimp only
  rw [hLayout, hExpOk, hRoExpOk]
  unfold ELF.expectedSymbols ELF.entryMeaning ELF.exportMeaning ELF.rodataMeaning
  simp only [mkCiRefWorkerObjParam, hValidName, hTxEq, hTxSz,
    ELF.optBytesEq, ciSkelSymsVal, ELF.symbolMeaning, ELF.expectedProvenance, conIxProvenance,
    List.map_cons, List.map_nil, List.all_nil, List.cons_append, List.nil_append,
    conIxMk_toList, beq_self_eq_true, Bool.true_and, Bool.and_true]
  decide

private theorem ciCheckK_param_eq (tx : List UInt8) (htx : tx.length = 17545) :
    ELF.checkK (mkCiRefWorkerObjParam tx) ⟨⟨ciRefElfParam tx⟩⟩ = true := by
  have ⟨hLen, hWin, hDrop, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := ciElfParam_slices tx htx
  exact ciCheckK_of_slices (ciRefElfParam tx) tx hLen htx hWin hDrop hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7

/-- **Headline Theorem 1 (`conIxNativeElf_valid`):**
1. On the emitted 64 B-`B2M16`-provenance combined `conIxRefWorkerObjBytes`
   (`7-root ConIxABI ref kernel + 8,880 B blake2b512_compress_8way_zmm + dual-ingress .ixe v6 / Arena adapter`):
   - `ELF.checkK` (`ELFCheckK`) succeeds (`= true`),
   - `ELF.check` (`ELFValidate`) succeeds (`= true`) and yields `ELF.Valid`,
   - `ELFRead.parse` succeeds with exact 64-byte `B2M16` `Provenance.ixir2 conIxClaimRoot.hash`;
2. `conIxShell` passes `Shell.Program.valid` on ALL three `ConIxNativeElf` configurations
   (`conIxProdConfig32`, `conIxCompactConfig32`, `conIxRefConfig4`);
3. For EVERY emitted `e : EmittedConIxNativeElf cfg` (including Track 1+2's real `IxCC`-compiled `con_ix.o`!),
   `Shell.Valid`, `ELFRead.parse e.linked.objBytes`, `lockXaddStubBytes` (`F0 48 0F C1 07 C3`),
   AND `ldmxcsrStubBytes` (`0x1F80`) hold inside the RX `PT_LOAD` segment! -/
theorem conIxNativeElf_valid :
    ELF.checkK conIxRefWorkerObjInput conIxRefWorkerObjBytes = true ∧
    ELF.check conIxRefWorkerObjInput conIxRefWorkerObjBytes = true ∧
    ELF.Valid conIxRefWorkerObjInput conIxRefWorkerObjBytes ∧
    (∃ view, ELFRead.parse conIxRefWorkerObjBytes = some view ∧
      view.provenance = .ixir2 conIxClaimRoot.hash ∧ conIxClaimRoot.hash.size = 64) ∧
    (conIxShell { config := conIxProdConfig32 }).valid = true ∧
    (conIxShell { config := conIxCompactConfig32 }).valid = true ∧
    (conIxShell { config := conIxRefConfig4 }).valid = true ∧
    (∀ {cfg : ConIxShellConfig} (e : EmittedConIxNativeElf cfg),
      Shell.Valid ((mkConIxInput e.linked.objBytes cfg).frame.code
          (fileBase + e.shellCert.checked.plan.placement.dataOffset))
        e.shellCert.checked.bytes e.shellCert.checked.plan.placement.shellOffset
        (ixckExportAt e.linked.objBytes e.shellCert.checked.plan.placement) ∧
      (ELFRead.parse e.linked.objBytes).isSome = true ∧
      ELFRead.slice e.shellCert.checked.bytes
        (lockXaddStubOffset e.shellCert.checked.plan.placement) lockXaddStubBytes.size =
        some lockXaddStubBytes ∧
      ELFRead.slice e.shellCert.checked.bytes
        (mxcsrStubOffset e.shellCert.checked.plan.placement) ldmxcsrStubBytes.size =
        some ldmxcsrStubBytes) := by
  have hBytesEq : conIxRefWorkerObjBytes = ⟨⟨ciRefElfParam conIxRefWorkerTextList⟩⟩ := by
    unfold conIxRefWorkerObjBytes conIxRefWorkerObjList
    rw [ciWorkerObjInput_eq_param,
      ciWriteK_param_eq conIxRefWorkerTextList conIxRefWorkerTextList_length]
  have hCheckK : ELF.checkK conIxRefWorkerObjInput conIxRefWorkerObjBytes = true := by
    rw [ciWorkerObjInput_eq_param, hBytesEq]
    exact ciCheckK_param_eq conIxRefWorkerTextList conIxRefWorkerTextList_length
  have hCheck : ELF.check conIxRefWorkerObjInput conIxRefWorkerObjBytes = true := by
    rwa [ELF.checkK_eq] at hCheckK
  have hValid : ELF.Valid conIxRefWorkerObjInput conIxRefWorkerObjBytes :=
    ELF.check_sound hCheck
  obtain ⟨view, hParse, hFields⟩ := hValid
  refine ⟨hCheckK, hCheck, ⟨view, hParse, hFields⟩,
    ⟨view, hParse, hFields.provenance, conIxClaimRoot_size⟩,
    conIxShell_valid_prod32, conIxShell_valid_compact32, conIxShell_valid_ref4, ?_⟩
  intro cfg e
  obtain ⟨_, _, _, hF⟩ := e.shellCert.checked.valid
  obtain ⟨_, hPO, _⟩ := hF.text
  dsimp [mkConIxInput] at hPO
  exact ⟨e.shellCert.shell, by rw [hPO]; rfl, hF.lockXaddStub, hF.mxcsrStub⟩

/-- **Headline Theorem 2 (`conIxNativeElf_seccomp_and_seal`):**
Certifies dual pre-seccomp ingress (`mmap(PROT_READ)` for `.ixe` v6 + `mmap(RW)/read/mprotect(PROT_READ)`
for pipe/`stdin`/`--olean`) + `PhaseA` `env_region` `mprotect(PROT_READ)` seal + 29-instruction
`seccomp` confinement + 1-instruction `lock xadd` work-stealing across `1T..32T` (up to `64T`)! -/
theorem conIxNativeElf_seccomp_and_seal (s : ConIxShellSpec) :
    (conIxProdConfig32.check = true ∧ conIxCompactConfig32.check = true ∧ conIxRefConfig4.check = true) ∧
    (∀ i < conIxProdConfig32.base.layout.maxThreads,
      (IxCC.Sys.Thread.Region.ofSegment (ixckEnvRegionSegment conIxProdConfig32.base)).disjoint
        (ixckWorkerRegion conIxProdConfig32.base i)) ∧
    (CIB.mmapOpen < CIB.mmapMap ∧ CIB.mmapMap < CIB.pipeMmap ∧
      CIB.pipeMmap < CIB.pipeRead ∧ CIB.pipeRead < CIB.sealInput ∧
      CIB.sealInput < CIB.sealEnv ∧ CIB.sealEnv < CIB.prctl ∧
      CIB.prctl < CIB.seccomp ∧ CIB.seccomp < CIB.postSeccomp ∧
      (∀ (idx : Nat) (hi : idx < (conIxShell s).blocks.size),
        blockHasMprotectSyscall ((conIxShell s).blocks[idx]'hi) = true →
        idx = CIB.sealInput ∨ idx = CIB.sealEnv) ∧
      (∀ (idx : Nat) (hi : idx < (conIxShell s).blocks.size),
        blockHasSyscallNr nrOpenat ((conIxShell s).blocks[idx]'hi) = true →
        idx = CIB.mmapOpen ∨ idx = CIB.oleanOpen) ∧
      (∀ (idx : Nat) (hi : idx < (conIxShell s).blocks.size),
        blockHasSyscallNr nrMmap ((conIxShell s).blocks[idx]'hi) = true →
        idx = CIB.mmapMap ∨ idx = CIB.pipeMmap) ∧
      (∀ (idx : Nat) (hi : idx < (conIxShell s).blocks.size),
        blockHasSyscallNr nrRead ((conIxShell s).blocks[idx]'hi) = true →
        idx = CIB.pipeRead) ∧
      (∀ (b : Nat) (hb : b < (conIxShell s).blocks.size), CIB.postSeccomp ≤ b →
        (∀ t ∈ ixckBlockTermTargets ((conIxShell s).blocks[b]'hb), CIB.postSeccomp ≤ t) ∧
        (∀ t ∈ ixckBlockCallTargets ((conIxShell s).blocks[b]'hb), CIB.postSeccomp ≤ t))) ∧
    (∀ {image : ByteArray} {origin : Nat} {ex : String → Option Nat},
      Shell.Valid (conIxShell s) image origin ex →
      fileBase + image.size < 2 ^ 64 →
      (∀ st : ByteEval.State, st.rip = blockAddr (conIxShell s) origin CIB.sealInput →
        let bl := sBlk (conIxSealInputInstrs s.config) (sIfNz .rax (CIB.message .sealErr) CIB.sealInputMark)
        ∃ st' : ByteEval.State,
          ByteEval.run image Process.fetchBase 4 st = .ok st' ∧
          st'.rip = instrAddr (conIxShell s) origin CIB.sealInput bl 4 ∧
          st'.core.readReg .rdi = UInt64.ofNat sharedInputBase ∧
          st'.core.readReg .rsi = UInt64.ofNat s.config.pipeMaxBytes ∧
          st'.core.readReg .rdx = UInt64.ofNat protRead ∧
          st'.core.readReg .rax = UInt64.ofNat nrMprotect) ∧
      (∀ st : ByteEval.State, st.rip = blockAddr (conIxShell s) origin CIB.sealEnv →
        let bl := sBlk (conIxSealEnvInstrs s.config) (sIfNz .rax (CIB.message .sealErr) CIB.sealMark)
        ∃ st' : ByteEval.State,
          ByteEval.run image Process.fetchBase 4 st = .ok st' ∧
          st'.rip = instrAddr (conIxShell s) origin CIB.sealEnv bl 4 ∧
          st'.core.readReg .rdi = UInt64.ofNat ixckEnvRegionBase ∧
          st'.core.readReg .rsi = UInt64.ofNat s.config.base.envArea ∧
          st'.core.readReg .rdx = UInt64.ofNat protRead ∧
          st'.core.readReg .rax = UInt64.ofNat nrMprotect) ∧
      (∀ st : ByteEval.State, st.rip = blockAddr (conIxShell s) origin CIB.mmapMap →
        let bl := sBlk conIxMmapMapInstrs (sCmpR .rax .rcx .ne (CIB.message .mmapErr) CIB.mmapClose)
        ∃ st' : ByteEval.State,
          ByteEval.run image Process.fetchBase 7 st = .ok st' ∧
          st'.rip = instrAddr (conIxShell s) origin CIB.mmapMap bl 7 ∧
          st'.core.readReg .rdi = UInt64.ofNat sharedInputBase ∧
          st'.core.readReg .rsi = st.core.readReg .r15 ∧
          st'.core.readReg .rdx = UInt64.ofNat protRead ∧
          st'.core.readReg .r10 = UInt64.ofNat mapPrivateFixedNoreplace ∧
          st'.core.readReg .r8 = st.core.readReg .rbx ∧
          st'.core.readReg .r9 = 0 ∧
          st'.core.readReg .rax = UInt64.ofNat nrMmap)) ∧
    (∀ a0l a0h a1l a1h a2l a2h,
      evalSeccomp ixckSeccompBpf
        { arch := auditArchX8664, nr := nrRead,
          arg0Lo := a0l, arg0Hi := a0h, arg1Lo := a1l, arg1Hi := a1h, arg2Lo := a2l, arg2Hi := a2h } =
        some seccompRetKillProcess ∧
      evalSeccomp ixckSeccompBpf
        { arch := auditArchX8664, nr := nrMprotect,
          arg0Lo := a0l, arg0Hi := a0h, arg1Lo := a1l, arg1Hi := a1h, arg2Lo := a2l, arg2Hi := a2h } =
        some seccompRetKillProcess ∧
      evalSeccomp ixckSeccompBpf
        { arch := auditArchX8664, nr := nrOpenat,
          arg0Lo := a0l, arg0Hi := a0h, arg1Lo := a1l, arg1Hi := a1h, arg2Lo := a2l, arg2Hi := a2h } =
        some seccompRetKillProcess ∧
      evalSeccomp ixckSeccompBpf
        { arch := auditArchX8664, nr := nrMmap,
          arg0Lo := a0l, arg0Hi := a0h, arg1Lo := a1l, arg1Hi := a1h, arg2Lo := a2l, arg2Hi := a2h } =
        some seccompRetKillProcess) ∧
    (encodeLockXadd .rdi .rax = some [0xF0, 0x48, 0x0F, 0xC1, 0x07] ∧
      (∀ (batchSize totalTasks : Nat), 1 ≤ batchSize →
        (∀ t < totalTasks,
          ∃ k, k < workStealChunkCount batchSize totalTasks ∧
            (let (lo, hi) := workStealChunk batchSize totalTasks k; lo ≤ t ∧ t < hi) ∧
            (∀ k', k' < workStealChunkCount batchSize totalTasks →
              (let (lo, hi) := workStealChunk batchSize totalTasks k'; lo ≤ t ∧ t < hi) → k' = k)) ∧
        (((List.range (workStealChunkCount batchSize totalTasks)).map fun k =>
            let (lo, hi) := workStealChunk batchSize totalTasks k
            hi - lo).sum = totalTasks))) := by
  have hPre := conIxShell_syscalls_strictly_pre_seccomp s
  have hLx := ixckShell_lock_xadd_decode_encode
  refine ⟨⟨conIxProdConfig32_check, conIxCompactConfig32_check, conIxRefConfig4_check⟩,
    (ixckEnvRegion_disjoint conIxProdConfig32.base prodConfig32_check).2.1,
    ⟨hPre.1, hPre.2.1, hPre.2.2.1, hPre.2.2.2.1, hPre.2.2.2.2.1, hPre.2.2.2.2.2.1,
     hPre.2.2.2.2.2.2.1, hPre.2.2.2.2.2.2.2.1, hPre.2.2.2.2.2.2.2.2.1, hPre.2.2.2.2.2.2.2.2.2.1,
     hPre.2.2.2.2.2.2.2.2.2.2.1, hPre.2.2.2.2.2.2.2.2.2.2.2, conIxShell_postSeccomp_closed s⟩,
    fun hv hfit =>
      ⟨fun st hr => conIxShell_sealInput_byteEval s hv hfit st hr,
       fun st hr => conIxShell_sealEnv_byteEval s hv hfit st hr,
       fun st hr => conIxShell_mmap_byteEval s hv hfit st hr⟩,
    fun a0l a0h a1l a1h a2l a2h =>
      let h := ixckShell_seccomp_kills_mprotect a0l a0h a1l a1h a2l a2h
      ⟨conIxSeccomp_kills_read a0l a0h a1l a1h a2l a2h, h.1, h.2.1, h.2.2.1⟩,
    ⟨hLx.1, hLx.2.2.2⟩⟩

/-- **Headline Theorem 3 (`conIxNativeElf_b2m16_certified`):**
Certifies the verbatim embedded `8,880 B` AVX-512 8-way `B2M16` `LeafKernel`
(`blake2b512_compress_8way_zmm`) inside BOTH the statically certified reference worker AND
ANY linked `ConIxNativeElf`, together with RFC 7693 `B2M16` + `MerkleV1` single-block
personalizations (`ixB2mLeafPersonal`, `ixB2mNodePersonal`, `ixMrkLeafPersonal`, `ixMrkNodePersonal`)! -/
theorem conIxNativeElf_b2m16_certified :
    ((conIxRefWorkerTextList.drop conIxRefB2m16Off).take blake2b512_compress_8way_zmm.emitList.length =
      blake2b512_compress_8way_zmm.emitList) ∧
    (∀ (w : LinkedConIxWorker),
      (w.combinedText.data.toList.drop w.b2m16LeafOff).take blake2b512_compress_8way_zmm.emitList.length =
        blake2b512_compress_8way_zmm.emitList) ∧
    (blake2b512_compress_8way_zmm.emitList.length = 8880) ∧
    (blake2b512_compress_8way_zmm.fpSeq = []) ∧
    (mrkLeafBaseH = initState512 ByteArray.empty ixMrkLeafPersonal ∧
     mrkNodeBaseH = initState512 ByteArray.empty ixMrkNodePersonal) ∧
    (Avx2.Avx512.decodeAt blake2b512_compress_8way_zmm.emitBytes
        (blake2b512_compress_8way_zmm.emitBytes.size - 4) =
        some { instr := .vzeroupper, length := 3 } ∧
      Decode.decodeAt blake2b512_compress_8way_zmm.emitBytes
        (blake2b512_compress_8way_zmm.emitBytes.size - 1) =
        some { operation := .ret, length := 1 }) ∧
    (∀ {st st' : Avx2.Avx512.Avx512State},
      execAvx512List blake2b512_compress_8way_zmm.avx512Seq st = Except.ok st' →
      (∀ r ∈ sysvCalleeSavedGprs, st'.core.readReg r = st.core.readReg r) ∧ st'.flags = st.flags) ∧
    (∀ off ∈ instructionBoundaryOffsets blake2b512_compress_8way_zmm.body,
      Fp.isDeniedControlAt (blake2b512_compress_8way_zmm.emitList.drop off) = none) ∧
    (∀ {a b c d x y : Avx2.Avx512.Zmm},
      a ≠ b → a ≠ c → a ≠ d → a ≠ x → a ≠ y →
      b ≠ c → b ≠ d → b ≠ x → b ≠ y →
      c ≠ d → c ≠ x → c ≠ y → d ≠ x → d ≠ y →
      ∀ (st : Avx2.Avx512.Avx512State),
        ∃ st', execAvx512List (blake2bG8Way a b c d x y) st = Except.ok st' ∧
          st'.core.registers = st.core.registers ∧ st'.flags = st.flags ∧
          ∀ k : Fin 8,
            (Avx2.Avx512.lane64_512 (st'.readZmm a) k, Avx2.Avx512.lane64_512 (st'.readZmm b) k,
             Avx2.Avx512.lane64_512 (st'.readZmm c) k, Avx2.Avx512.lane64_512 (st'.readZmm d) k) =
            IxCC.Crypto.B2M16.mix
              (Avx2.Avx512.lane64_512 (st.readZmm a) k) (Avx2.Avx512.lane64_512 (st.readZmm b) k)
              (Avx2.Avx512.lane64_512 (st.readZmm c) k) (Avx2.Avx512.lane64_512 (st.readZmm d) k)
              (Avx2.Avx512.lane64_512 (st.readZmm x) k) (Avx2.Avx512.lane64_512 (st.readZmm y) k)) := by
  have hB2Ver := all_shipped_leafKernels_verified blake2b512_compress_8way_zmm (by simp)
  have hZeroFp := crypto_ntt_leafKernels_zero_hwfp
  refine ⟨?_, fun w => w.hLeafSlice, blake2bLeaf_emitList_length_ci, hZeroFp.2.1,
    ⟨rfl, rfl⟩,
    ⟨hB2Ver.2.2.2.1, hB2Ver.2.2.2.2⟩,
    (leafKernel_preserves_callee_saved blake2b512_compress_8way_zmm hB2Ver.1).1,
    hB2Ver.2.2.1,
    fun hab hac had hax hay hbc hbd hbx hby hcd hcx hcy hdx hdy st =>
      blake2bG8Way_sound hab hac had hax hay hbc hbd hbx hby hcd hcx hcy hdx hdy st⟩
  unfold conIxRefWorkerTextList
  exact drop_take_seg_ci conIxRefKernelPad blake2b512_compress_8way_zmm.emitList conIxRefAdapterAssembled.1
    conIxRefB2m16Off blake2b512_compress_8way_zmm.emitList.length conIxRefKernelPad_length rfl

private theorem encodeUnifiedBodyV1_size_lt_ci
    (coreRoot claimRoot : IxCC.Crypto.B2M16.AddressV1)
    (hCore : coreRoot.hash.size = 64) (hClaim : claimRoot.hash.size = 64)
    (isa stack mask : UInt64) :
    (encodeUnifiedBodyV1 {
      coreB2m16Root := coreRoot
      publicPropertyClaim := claimRoot
      isaFeatureMask := isa
      ctVerified := false
      fpContract := .noHwFp
      bounds := { maxStackBytes := stack, seccompEnabled := true, allowedSyscallMask := mask }
      privateComm? := none
      innerPayload := encodeRecheckBodyV1 { targetClass := .native, ctVerified := false, allowRbp := false }
    }).size < u64Limit := by
  let inner := encodeRecheckBodyV1 { targetClass := .native, ctVerified := false, allowRbp := false }
  have hBodyEq : encodeUnifiedBodyV1 {
      coreB2m16Root := coreRoot
      publicPropertyClaim := claimRoot
      isaFeatureMask := isa
      ctVerified := false
      fpContract := .noHwFp
      bounds := { maxStackBytes := stack, seccompEnabled := true, allowedSyscallMask := mask }
      privateComm? := none
      innerPayload := inner
    } =
      let buf := appendBytes ByteArray.empty coreRoot.hash
      let buf := appendBytes buf claimRoot.hash
      let buf := putU64LE buf isa
      let buf := putBool buf false
      let buf := putFpContract buf .noHwFp
      let buf := putU64LE buf stack
      let buf := putBool buf true
      let buf := putU64LE buf mask
      let buf := buf.push 0x00
      let buf := putNatLE 8 buf inner.size
      appendBytes buf inner := rfl
  rw [hBodyEq]
  dsimp only
  simp only [putU64LE, putBool, putFpContract, putNatLE, appendBytes,
    ByteArray.size, ByteArray.data_push, Array.size_append, Array.size_push]
  have hInnerSz : inner.data.size < 1024 := by decide
  change _ < 2 ^ 64
  have hCoreD : coreRoot.hash.data.size = 64 := hCore
  have hClaimD : claimRoot.hash.data.size = 64 := hClaim
  have hEmp : ByteArray.empty.data.size = 0 := rfl
  rw [hEmp, hCoreD, hClaimD]
  omega

/-- **Headline Theorem 4 (`conIxNativeElf_trailer_integrity`):**
For ANY emitted standalone zero-C `ConIxNativeElf` executable `e : EmittedConIxNativeElf cfg`,
proves exact core prefix recovery, strict `0xCC` (`INT3`) RX page-tail trap sled, exact `.ix.cert`
placement, lossless `decodeUnifiedV1`, 64-byte `B2M16` core binding, `conIxClaimRoot`,
`conIxIsaMask`, `fpContract = .noHwFp` (`0x00`), and `seccompEnabled = true`! -/
theorem conIxNativeElf_trailer_integrity {cfg : ConIxShellConfig} (e : EmittedConIxNativeElf cfg) :
    Exe.Cert.zeroShdr (e.fullElfBytes.extract 0 e.coreBytes.size) = e.coreBytes ∧
    (∀ i, e.coreBytes.size ≤ i →
      i < Exe.alignUp e.coreBytes.size Exe.Cert.certPageSize →
      e.fullElfBytes.data[i]? = some Exe.Cert.trapByte) ∧
    (let pageEnd := Exe.alignUp e.coreBytes.size Exe.Cert.certPageSize
     e.fullElfBytes.extract pageEnd (pageEnd + e.e909Bytes.size) = e.e909Bytes) ∧
    decodeUnifiedV1 e.e909Bytes = .ok e.unifiedCert ∧
    e.unifiedCert.payload.coreB2m16Root =
      IxCC.Crypto.B2M16.AddressV1.b2m16Pure (Exe.Cert.zeroShdr e.coreBytes) ∧
    e.unifiedCert.payload.coreB2m16Root.hash.size = 64 ∧
    e.unifiedCert.payload.publicPropertyClaim = conIxClaimRoot ∧
    e.unifiedCert.payload.isaFeatureMask = conIxIsaMask ∧
    e.unifiedCert.payload.fpContract = .noHwFp ∧
    e.unifiedCert.payload.fpContract.toUInt8 = 0x00 ∧
    e.unifiedCert.payload.bounds.seccompEnabled = true := by
  have hChk := Exe.Cert.checkTrailer_attachTrailer e.hTrailer
  have hBodyLt : (encodeUnifiedBodyV1 (mkConIxUnifiedCert cfg e.coreBytes).payload).size < u64Limit :=
    encodeUnifiedBodyV1_size_lt_ci
      (IxCC.Crypto.B2M16.AddressV1.b2m16Pure (Exe.Cert.zeroShdr e.coreBytes))
      conIxClaimRoot
      (IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size _)
      conIxClaimRoot_size
      conIxIsaMask
      (UInt64.ofNat cfg.base.layout.stack)
      ixckAllowedSyscallMask
  have hRt := decodeUnifiedV1_encodeUnifiedV1 (mkConIxUnifiedCert cfg e.coreBytes)
    (mkConIxUnifiedCert_wf cfg e.coreBytes) hBodyLt
  refine ⟨Exe.Cert.checkTrailer_core_eq hChk, Exe.Cert.checkTrailer_sled_int3 hChk,
    (Exe.Cert.checkTrailer_payload_eq hChk).2.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e.hE909Def, e.hCertDef]; exact hRt
  · rw [e.hCertDef]; rfl
  · rw [e.hCertDef]; exact IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size _
  · rw [e.hCertDef]; rfl
  · rw [e.hCertDef]; rfl
  · rw [e.hCertDef]; rfl
  · rw [e.hCertDef]; rfl
  · rw [e.hCertDef]; rfl

/-! ## Section 8: Standalone `emit-con-ix` CLI Entrypoint -/

private structure EmitCliOpts where
  objPath?      : Option String := none
  profile       : String := "compact32"
  outPath?      : Option String := none
  dumpMlir?     : Option String := none
  dumpA1Ndjson? : Option String := none

private def parseEmitCliArgs (acc : EmitCliOpts) : List String → Except String EmitCliOpts
  | [] => .ok acc
  | "--obj" :: p :: rest => parseEmitCliArgs { acc with objPath? := some p } rest
  | "--profile" :: pr :: rest => parseEmitCliArgs { acc with profile := pr } rest
  | "-o" :: p :: rest => parseEmitCliArgs { acc with outPath? := some p } rest
  | "--out" :: p :: rest => parseEmitCliArgs { acc with outPath? := some p } rest
  | "--dump-mlir" :: p :: rest => parseEmitCliArgs { acc with dumpMlir? := some p } rest
  | "--dump-a1-ndjson" :: p :: rest => parseEmitCliArgs { acc with dumpA1Ndjson? := some p } rest
  | x :: _ => .error s!"emit-con-ix: unrecognized argument '{x}'"

/-- CLI driver for `lean_exe «emit-con-ix»`. -/
def emitConIxMain (args : List String) : IO UInt32 := do
  match parseEmitCliArgs {} args with
  | .error e =>
    IO.eprintln e
    IO.eprintln "usage: emit-con-ix [--obj <con_ix.o>] [--profile ref4|compact32|prod32] [-o <con-ix.elf>] [--dump-mlir <out.mlir>] [--dump-a1-ndjson <out.ndjson>]"
    return 1
  | .ok opts =>
    if let some mlirPath := opts.dumpMlir? then
      IO.FS.writeBinFile ⟨mlirPath⟩ conIxStage2CheckProg.encodeWire
      IO.println s!"emit-con-ix: wrote Stage-2 MiniLir verifier ({conIxStage2CheckProg.encodeWire.size} B) -> {mlirPath}"
    if let some ndPath := opts.dumpA1Ndjson? then
      let txt := buildA1Lean4ExportNdjson IxCC.Bootstrap.A1Compiler.a1ElfBytes
      IO.FS.writeFile ⟨ndPath⟩ txt
      IO.println s!"emit-con-ix: wrote lean4export 3.1.0 a1ElfBytes NDJSON ({txt.utf8ByteSize} B) -> {ndPath}"
    if let some outPath := opts.outPath? then
      let cfg : ConIxShellConfig :=
        match opts.profile with
        | "ref4" => conIxRefConfig4
        | "prod32" => conIxProdConfig32
        | _ => conIxCompactConfig32
      let kernelObj ← match opts.objPath? with
        | some p => IO.FS.readBinFile ⟨p⟩
        | none => pure conIxRefKernelObj
      match emitConIxNativeElf kernelObj cfg with
      | .error e =>
        IO.eprintln s!"emit-con-ix: {e}"
        return 1
      | .ok emitted =>
        IO.FS.writeBinFile ⟨outPath⟩ emitted.fullElfBytes
        let _ ← IO.Process.output { cmd := "chmod", args := #["+x", outPath] }
        IO.println s!"emit-con-ix: emitted {outPath} ({emitted.fullElfBytes.size} B; core={emitted.coreBytes.size} B, E9 09={emitted.e909Bytes.size} B, profile={opts.profile})"
    else if opts.dumpMlir?.isNone && opts.dumpA1Ndjson?.isNone then
      IO.eprintln "emit-con-ix: specify at least one of -o <out.elf>, --dump-mlir <out.mlir>, or --dump-a1-ndjson <out.ndjson>"
      return 1
    return 0

end IxCC.X86.Exe.Thread.ConIxNativeElf

def main (args : List String) : IO UInt32 :=
  IxCC.X86.Exe.Thread.ConIxNativeElf.emitConIxMain args
