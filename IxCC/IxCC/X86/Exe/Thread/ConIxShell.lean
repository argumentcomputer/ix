/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import IxCC.Crypto.B2M16
import IxCC.Recheck.BinaryCert
import IxCC.Verifiers.ConIxVerify
import IxCC.X86.ELFWriteK
import IxCC.X86.Exe.Cert
import IxCC.X86.Exe.Thread.IxckShellDefs
import IxCC.X86.Exe.Thread.IxckNativeDefs

/-!
# `IxCC.X86.Exe.Thread.ConIxShell`: Dual-Ingress `ConIxShell` Program & ELF64 Builder

Sections 1, 2, and 4 factored out of `ConIxNativeElf` (keeping the exact
`IxCC.X86.Exe.Thread.ConIxNativeElf` namespace) so `ConIxShellProof` and `ConIxAsm`
build in parallel without waiting for `LeafKernel` or `IxckNativeElf`.
-/

set_option autoImplicit false
set_option compiler.extract_closed false

namespace IxCC.X86.Exe.Thread.ConIxNativeElf

open IxCC.Crypto.B2M16
open IxCC.Recheck.BinaryCert
open IxCC.Sys.Thread.Syscall
open IxCC.Verifiers.ConIxVerify
open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.CallSpec
open IxCC.X86.Exe.ThreadShell
open IxCC.X86.Exe.Thread.Proof
open IxCC.X86.Exe.Thread.IxckShell
open IxCC.X86.Exe.Thread.IxckNativeElf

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

/-- Production `32T` base `IxckShellConfig` for `ConIx` (`128 MiB` stack, `512 MiB` worker heap,
`32 GiB` demand-paged hardware-sealed `PROT_READ` `env_region` for full `Mathlib` without OOM). -/
def conIxProdBase32 : IxckShellConfig :=
  { prodConfig32 with envRegionBytes := 32 * 2 ^ 30 }

theorem conIxProdBase32_check : conIxProdBase32.check = true := by decide

/-- Production `32T` `ConIx` configuration (`128 MiB` stack, `512 MiB` worker heap,
`32 GiB` `env_region`, `1 GiB` pipe/`--olean` virtual cap). -/
def conIxProdConfig32 : ConIxShellConfig :=
  { base := conIxProdBase32, pipeMaxBytes := 1 * 2 ^ 30 }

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

def sIns (i : X86.Instr) : Shell.Instr := .instr i
def sMovI (r : GPR) (v : Nat) : Shell.Instr :=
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
def sCmpR (r s : GPR) (c : Condition) (t f : Nat) : Terminator :=
  Terminator.compare { width := .w64, left := r, right := .reg s }
    c (UInt32.ofNat t) (UInt32.ofNat f)
def sIfNz (r : GPR) (t f : Nat) : Terminator :=
  .branch { mn := .test, w := .w64, form := .MR } [.reg r, .reg r] .ne
    (UInt32.ofNat t) (UInt32.ofNat f)
def sJump (b : Nat) : Terminator := .jump (UInt32.ofNat b)
def sBlk (is : Array Shell.Instr) (t : Terminator) : Shell.Block :=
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

def conIxMessageBlock (s : ConIxShellSpec) (m : ConIxMessage) : Shell.Block :=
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


end IxCC.X86.Exe.Thread.ConIxNativeElf
