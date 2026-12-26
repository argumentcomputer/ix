import IxCC.X86.Exe.Validate
import IxCC.X86.Exe.Process.Syscall
import IxCC.X86.Exe.Process.Step

/-!
# Streaming `ByteArray` I/O Standalone Executable Shell (`IxCC.X86.Exe.StreamShell`)

A standalone Linux x86-64 shell for pure-IxCC programs that consume arbitrary raw byte streams
from standard input (`fd = 0`) as a genuine DR3 `ByteArray` cell (`scan = 0`, `tag = 0x7F02`,
immortal `rc = 0x80000000`) and emit either:
- a returned DR3 `ByteArray` streamed out to standard output (`fd = 1`) via chunked `write(1)`, or
- a tagged `Nat` exit code (`< 256`, e.g. `0 = valid`, `1 = invalid` for standalone verifiers).

Built over the exact same `Shell.Program`, `Write.Frame`, `Validate.writeFor`, and `Shell.check`
infrastructure as `X86.Exe.Code` and `X86.Exe.Machine`, so `.rodata` objects (compiled-in VK
digests, SRS anchors, static `ByteArray`/`String`/`BigNat` cells mapped strictly `PF_R` at
`rodataBase = 0x08000000`) work seamlessly with zero relocations.

## Confinement & Fail-Closed Properties
- Installs `prctl(PR_SET_NO_NEW_PRIVS, 1)` + a 17-instruction classic-BPF seccomp filter
  (`streamFilter`) allowing ONLY `read(0)`, `write(1 | 2)`, and `exit(60)` on x86-64.
- Three zero-filled RW `PT_LOAD` segments separated by unmapped 4 KiB guard pages:
  stack + 256B scratch, heap region, and dedicated input `ByteArray` buffer (`24 + maxInput`).
- Fail-closed streaming `read(0)` loop: handles arbitrary short reads, rejects kernel overrun
  (`rax > rdx`) and `-errno` (exit 73), and probes 1 extra byte when full so inputs exceeding
  `maxInput` fail closed with exit 72 instead of silently truncating.
- Fail-closed streaming `write(fd)` loop: handles arbitrary short writes, rejects kernel
  overrun (`rax > rdx`) and `rax ≤ 0` (exit 74).
- Validates returned DR3 `ByteArray` header (`8`-byte aligned, nonzero, in-bounds of heap
  region or `ioStart`, `scan = 0`, `tag = 0x7F02`, `len ≤ cap`, `ptr + 24 + len ≤ segEnd`)
  before writing (exit 71 on mismatch).
- **Root ABI contract:** The shell passes `ioStart` as a raw 8-aligned DR3 `ByteArray` cell
  pointer in `rsi` (never a tagged `Nat`), so compiled roots must use `ArgRep.word` on the
  input parameter (never `ArgRep.nat`).
-/

set_option autoImplicit false

namespace IxCC.X86.Exe.StreamShell

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Process

/-! ## Layout & Memory Segments -/

/-- Immortal DR3 `ByteArray` header word: `scan = 0`, `tag = 0x7F02`, `rc = 0x80000000`.
Matches `IxCC.Rt.Readback.readbackByteArray` (`scan = 0`, `(h >>> 16) &&& 0xFFFF = 0x7F02`)
and saturating immortal RC (`rc = 0x80000000`). -/
def immortalByteArrayHeader : Nat := (0x80000000 <<< 32) ||| (0x7F02 <<< 16)

/-- Byte offset of the payload in a DR3 `ByteArray` cell (`[header, len, cap, payload...]`). -/
def byteArrayPayloadOffset : Nat := 24

/-- Memory layout of a streaming `ByteArray` executable: stack, heap region, and
dedicated input `ByteArray` buffer separated by unmapped 4 KiB guard pages. -/
structure StreamLayout where
  stack : Nat := 8 * 2 ^ 20
  region : Nat := 64 * 2 ^ 20
  maxInput : Nat := 16 * 2 ^ 20
  deriving BEq, Repr, Inhabited

namespace StreamLayout

def stackArea (L : StreamLayout) : Nat := pageAlign (L.stack + scratch)
def regionArea (L : StreamLayout) : Nat := pageAlign L.region
def ioArea (L : StreamLayout) : Nat := pageAlign (byteArrayPayloadOffset + L.maxInput)

def stackTop (L : StreamLayout) : Nat := dataBase + L.stackArea - scratch
def shellTop (L : StreamLayout) : Nat := dataBase + L.stackArea
def regionStart (L : StreamLayout) : Nat := dataBase + L.stackArea + guardGap
def ioStart (L : StreamLayout) : Nat := L.regionStart + L.regionArea + guardGap
def budget (L : StreamLayout) : Nat := L.stack - stackReserve

/-- The three zero-filled RW segments, each separated by a 4 KiB unmapped guard page. -/
def segments (L : StreamLayout) : List (Nat × Nat) :=
  [(dataBase, L.stackArea), (L.regionStart, L.regionArea), (L.ioStart, L.ioArea)]

/-- Accepted streaming layouts: stack multiple of 16 and ≥ 8 KiB, region ≥ 4 KiB,
`maxInput ≥ 1`, and all three segments + guard pages ≤ `maxDataBytes`. -/
def check (L : StreamLayout) : Bool :=
  L.stack % 16 == 0 && decide (8192 ≤ L.stack) && decide (4096 ≤ L.region) &&
    decide (1 ≤ L.maxInput) &&
    decide (L.stackArea + guardGap + L.regionArea + guardGap + L.ioArea ≤ maxDataBytes)

/-- The `X86.Driver` contract the streaming shell establishes for each call into the object. -/
def driverAt (L : StreamLayout) (textOffset ret : Nat) (init : Word → UInt8)
    (flags : ByteEval.Flags) (other : GPR → Word) : Driver :=
  { base := UInt64.ofNat (fileBase + textOffset)
    region := UInt64.ofNat L.regionStart
    size := UInt64.ofNat L.region
    budget := UInt64.ofNat L.budget
    sp := UInt64.ofNat (L.stackTop - 8)
    ret := UInt64.ofNat ret
    init
    flags
    other }

private theorem toNat_small {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n :=
  UInt64.toNat_ofNat_of_lt' (by show n < 18446744073709551616; omega)

/-- Every accepted `StreamLayout` satisfies `segmentsOk`. -/
theorem segmentsOk_of_check (L : StreamLayout) (hL : L.check = true) :
    segmentsOk L.segments = true := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hL
  obtain ⟨⟨⟨⟨_, hs⟩, hr⟩, hmi⟩, hmax⟩ := hL
  have hd : dataBase = 268435456 := rfl
  have hg : guardGap = 4096 := rfl
  have hmd : maxDataBytes = 2 ^ 40 := rfl
  have hsa_pos : 0 < L.stackArea := by simp only [stackArea, pageAlign, scratch]; omega
  have hra_pos : 0 < L.regionArea := by simp only [regionArea, pageAlign]; omega
  have hia_pos : 0 < L.ioArea := by simp only [ioArea, pageAlign, byteArrayPayloadOffset]; omega
  have hsa_mod : L.stackArea % 0x1000 = 0 := by simp only [stackArea, pageAlign]; omega
  have hra_mod : L.regionArea % 0x1000 = 0 := by simp only [regionArea, pageAlign]; omega
  simp only [segments, segmentsOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    regionStart, ioStart]
  refine ⟨⟨⟨by omega, hsa_pos⟩, by omega⟩, ⟨⟨by omega, hra_pos⟩, by omega⟩,
    ⟨by omega, hia_pos⟩, by omega⟩

/-- Every accepted `StreamLayout` satisfies `Driver.CanonicalOk` at any return address
after `.text` and below `dataBase`. -/
theorem driverAt_canonicalOk (L : StreamLayout) (hL : L.check = true) {textOffset textSize ret : Nat}
    (hText : fileBase + textOffset + textSize ≤ ret) (hRet : ret < dataBase)
    (init : Word → UInt8) (flags : ByteEval.Flags) (other : GPR → Word) :
    (L.driverAt textOffset ret init flags other).CanonicalOk textSize := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hL
  obtain ⟨⟨⟨⟨h16, hs⟩, hr⟩, _⟩, hmax⟩ := hL
  have hd : dataBase = 268435456 := rfl
  have hf : fileBase = 4194304 := rfl
  have hg : guardGap = 4096 := rfl
  have hsc : scratch = 256 := rfl
  have hmd : maxDataBytes = 2 ^ 40 := rfl
  have hsa_lo : L.stack + scratch ≤ L.stackArea := by simp only [stackArea, pageAlign]; omega
  have hsa_hi : L.stackArea < L.stack + scratch + 4096 := by simp only [stackArea, pageAlign]; omega
  have hsa_16 : L.stackArea % 16 = 0 := by simp only [stackArea, pageAlign]; omega
  have hra_lo : L.region ≤ L.regionArea := by simp only [regionArea, pageAlign]; omega
  have hbase : (UInt64.ofNat (fileBase + textOffset)).toNat = fileBase + textOffset :=
    toNat_small (by omega)
  have hreg : (UInt64.ofNat L.regionStart).toNat = L.regionStart :=
    toNat_small (by simp only [regionStart]; omega)
  have hsize : (UInt64.ofNat L.region).toNat = L.region := toNat_small (by omega)
  have hbud : (UInt64.ofNat L.budget).toNat = L.budget :=
    toNat_small (by simp only [budget, stackReserve]; omega)
  have hsp : (UInt64.ofNat (L.stackTop - 8)).toNat = L.stackTop - 8 :=
    toNat_small (by simp only [stackTop]; omega)
  have hret : (UInt64.ofNat ret).toNat = ret := toNat_small (by omega)
  have hsub : (UInt64.ofNat ret - UInt64.ofNat (fileBase + textOffset)).toNat =
      ret - (fileBase + textOffset) := by
    rw [UInt64.toNat_sub_of_le]
    · rw [hret, hbase]
    · rw [UInt64.le_iff_toNat_le, hret, hbase]; omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩ <;>
    simp only [driverAt, hbase, hreg, hsize, hbud, hsp, hret, hsub] <;>
    (try simp only [regionStart, stackTop, budget, stackReserve]) <;>
    omega

/-- The input `ByteArray` buffer lies strictly above the heap region and strictly below `2^47`. -/
theorem ioBuffer_bounds (L : StreamLayout) (hL : L.check = true) :
    L.regionStart + L.regionArea + guardGap = L.ioStart ∧
    L.ioStart + byteArrayPayloadOffset + L.maxInput < 2 ^ 47 ∧
    L.ioStart % 8 = 0 := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hL
  obtain ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hmax⟩ := hL
  have hd : dataBase = 268435456 := rfl
  have hg : guardGap = 4096 := rfl
  have hmd : maxDataBytes = 2 ^ 40 := rfl
  have hsa_mod : L.stackArea % 8 = 0 := by simp only [stackArea, pageAlign]; omega
  have hra_mod : L.regionArea % 8 = 0 := by simp only [regionArea, pageAlign]; omega
  have hia_lo : byteArrayPayloadOffset + L.maxInput ≤ L.ioArea := by
    simp only [ioArea, pageAlign]; omega
  refine ⟨rfl, ?_, ?_⟩
  · simp only [ioStart, regionStart]; omega
  · simp only [ioStart, regionStart]; omega

theorem default_check : ({} : StreamLayout).check = true := by decide

end StreamLayout

/-! ## Seccomp Filter & Read-Only Shell Data -/

/-- What the streaming root returns. -/
inductive StreamResult where
  /-- A DR3 `ByteArray` cell pointer whose payload is streamed to stdout (`fd = 1`), exiting 0. -/
  | byteArray
  /-- A tagged `Nat` word `2c + 1` (`c < 256`) used directly as the process exit status. -/
  | exitCode
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Failure messages written to stderr by the streaming shell. -/
inductive StreamMessage where
  | heap | stack | natOverflow | trap | abi | notValue | inputTooLarge | readFailed | confine
  deriving BEq, DecidableEq, Repr, Inhabited

def StreamMessage.all : List StreamMessage :=
  [.heap, .stack, .natOverflow, .trap, .abi, .notValue, .inputTooLarge, .readFailed, .confine]

def StreamMessage.text : StreamMessage → String
  | .heap => "ixcc-stream: heap exhausted\n"
  | .stack => "ixcc-stream: stack exhausted\n"
  | .natOverflow => "ixcc-stream: natOverflow\n"
  | .trap => "ixcc-stream: trap\n"
  | .abi => "ixcc-stream: calling convention breach\n"
  | .notValue => "ixcc-stream: invalid result value\n"
  | .inputTooLarge => "ixcc-stream: stdin exceeds maxInput\n"
  | .readFailed => "ixcc-stream: stdin read failed\n"
  | .confine => "ixcc-stream: seccomp confinement failed\n"

def StreamMessage.status : StreamMessage → Nat
  | .heap => 65
  | .stack => 66
  | .natOverflow => 67
  | .trap => 68
  | .abi => 70
  | .notValue => 71
  | .inputTooLarge => 72
  | .readFailed => 73
  | .confine => 75

/-- 17-instruction classic-BPF seccomp filter allowing ONLY:
- `exit` (60),
- `read` (0) from `fd == 0`,
- `write` (1) to `fd == 1` or `fd == 2`,
on x86-64 (`0xC000003E`); killing the process on any other call or architecture. -/
def streamFilter : List UInt8 :=
  bpf 0x20 0 0 4 ++                 -- 0: A := arch
  bpf 0x15 0 13 0xC000003E ++       -- 1: x86-64 -> 2, else -> 15 (KILL)
  bpf 0x20 0 0 0 ++                 -- 2: A := nr
  bpf 0x15 12 0 60 ++               -- 3: exit -> 16 (ALLOW), else -> 4
  bpf 0x15 0 4 0 ++                 -- 4: read -> 5, else -> 9
  bpf 0x20 0 0 20 ++                -- 5: A := hi32(fd)
  bpf 0x15 0 8 0 ++                 -- 6: zero -> 7, else -> 15 (KILL)
  bpf 0x20 0 0 16 ++                -- 7: A := lo32(fd)
  bpf 0x15 7 6 0 ++                 -- 8: fd == 0 -> 16 (ALLOW), else -> 15 (KILL)
  bpf 0x15 0 5 1 ++                 -- 9: write -> 10, else -> 15 (KILL)
  bpf 0x20 0 0 20 ++                -- 10: A := hi32(fd)
  bpf 0x15 0 3 0 ++                 -- 11: zero -> 12, else -> 15 (KILL)
  bpf 0x20 0 0 16 ++                -- 12: A := lo32(fd)
  bpf 0x15 2 0 1 ++                 -- 13: fd == 1 -> 16 (ALLOW), else -> 14
  bpf 0x15 1 0 2 ++                 -- 14: fd == 2 -> 16 (ALLOW), else -> 15 (KILL)
  bpf 0x06 0 0 0x80000000 ++        -- 15: SECCOMP_RET_KILL_PROCESS
  bpf 0x06 0 0 0x7fff0000           -- 16: SECCOMP_RET_ALLOW

def streamFilterLength : Nat := 17

/-- Read-only shell data at `addr` (8-aligned): `streamFilter`, `struct sock_fprog`, messages. -/
def streamDataBytes (addr : Nat) : ByteArray :=
  ⟨(streamFilter ++ le16 streamFilterLength ++ List.replicate 6 (0 : UInt8) ++ le64 addr ++
    (StreamMessage.all.flatMap fun (m : StreamMessage) => m.text.toUTF8.toList)).toArray⟩

def streamFprogAddr (addr : Nat) : Nat := addr + 8 * streamFilterLength

def streamMessageAt (addr : Nat) (m : StreamMessage) : Nat × Nat :=
  let before := StreamMessage.all.takeWhile (· != m)
  (streamFprogAddr addr + 16 + (before.map fun (m' : StreamMessage) => m'.text.utf8ByteSize).sum,
   m.text.utf8ByteSize)

/-! ## Shell Code -/

structure StreamSpec where
  result : StreamResult
  root : String
  layout : StreamLayout
  data : Nat
  deriving Inhabited

section Builders

private def ins (i : X86.Instr) : Shell.Instr := .instr i
private def movI (r : GPR) (v : Nat) : Shell.Instr := ins (X86.Instr.mov .w64 r (.imm (UInt64.ofNat v)))
private def movR (d s : GPR) : Shell.Instr := ins (X86.Instr.mov .w64 d (.reg s))
private def addr (b : GPR) (disp : Nat := 0) : MemAddr :=
  { base := some b, index := none, scale := .one, displacement := UInt32.ofNat disp }
private def ld (d : GPR) (a : MemAddr) : Shell.Instr := ins (X86.Instr.load .w64 d a)
private def st (a : MemAddr) (s : GPR) : Shell.Instr := ins (X86.Instr.store .w64 a s)
private def addR (d s : GPR) : Shell.Instr := ins (X86.Instr.alu .add .w64 d (.reg s))
private def subR (d s : GPR) : Shell.Instr := ins (X86.Instr.alu .sub .w64 d (.reg s))
private def andI (r : GPR) (v : Nat) : Shell.Instr := ins (X86.Instr.alu .and .w64 r (.imm (UInt32.ofNat v)))
private def shrI (r : GPR) (n : Nat) : Shell.Instr :=
  ins (.op { mn := .shr, w := .w64, form := .MI } [.reg r, .imm (UInt64.ofNat n)])
private def call (b : Nat) : Shell.Instr := ins (.call (UInt32.ofNat b))
private def cmpI (r : GPR) (v : Nat) (c : Condition) (t f : Nat) : Terminator :=
  Terminator.compare { width := .w64, left := r, right := .imm (UInt32.ofNat v) } c (UInt32.ofNat t) (UInt32.ofNat f)
private def cmpR (r s : GPR) (c : Condition) (t f : Nat) : Terminator :=
  Terminator.compare { width := .w64, left := r, right := .reg s } c (UInt32.ofNat t) (UInt32.ofNat f)
private def ifNonzero (r : GPR) (t f : Nat) : Terminator :=
  .branch { mn := .test, w := .w64, form := .MR } [.reg r, .reg r] .ne (UInt32.ofNat t) (UInt32.ofNat f)
private def jump (b : Nat) : Terminator := .jump (UInt32.ofNat b)

end Builders

namespace SB
def start := 0
def seccomp := 1
def initIo := 2
def readLoop := 3
def readSys := 4
def readEof := 5
def readCheck := 6
def readStep := 7
def readFull := 8
def readFullCheck := 9
def callInit := 10
def initBack := 11
def callRoot := 12
def rootBack := 13
def resCheck := 14
def resCheck1 := 15
def resCheck2 := 16
def resCheckIo := 17
def resSetIo := 18
def resCheckLo := 19
def resCheckHi := 20
def resCheckHdrFit := 21
def resCheck3 := 22
def resCheck4 := 23
def resCheck5 := 24
def resCheckLenFit := 25
def resEmit := 26
def exit := 27
def write := 28
def writeSys := 29
def writeAdv := 30
def writeRet := 31
def writeErr := 32
def writeStep := 33
def fail1 := 34
def fail2 := 35
def fail3 := 36
def fail4 := 37
def report := 38
def message (m : StreamMessage) : Nat := 39 + (StreamMessage.all.takeWhile (· != m)).length
end SB

private def messageBlock (s : StreamSpec) (m : StreamMessage) : Shell.Block :=
  let (a, n) := streamMessageAt s.data m
  { instructions := #[movI .rsi a, movI .rdx n, movI .r15 m.status]
    terminator := jump SB.report }

/-- The streaming `ByteArray` I/O shell program (48 blocks). -/
def shell (s : StreamSpec) : Shell.Program :=
  let L := s.layout
  let blk (is : Array Shell.Instr) (t : Terminator) : Shell.Block := { instructions := is, terminator := t }
  let resBlocks : Array Shell.Block := match s.result with
    | .exitCode => #[
        -- resCheck (14): odd word (tagged Nat)
        blk #[movR .rax .rdx, movR .rcx .rdx, andI .rcx 1]
          (cmpI .rcx 0 .eq (SB.message .notValue) SB.resCheck1),
        -- resCheck1 (15): shift right 1, require < 256
        blk #[shrI .rax 1] (cmpI .rax 256 .unsignedGe (SB.message .notValue) SB.resEmit),
        -- resCheck2..resCheckLenFit (16..25): unused in exitCode mode
        blk #[] (jump SB.resEmit),
        blk #[] (jump SB.resEmit),
        blk #[] (jump SB.resEmit),
        blk #[] (jump SB.resEmit),
        blk #[] (jump SB.resEmit),
        blk #[] (jump SB.resEmit),
        blk #[] (jump SB.resEmit),
        blk #[] (jump SB.resEmit),
        blk #[] (jump SB.resEmit),
        blk #[] (jump SB.resEmit),
        -- resEmit (26): exit with status rax
        blk #[movR .rdi .rax] (jump SB.exit)
      ]
    | .byteArray => #[
        -- resCheck (14): empty ByteArray immediate `1` exits 0 writing 0 bytes
        blk #[movR .r12 .rdx, movI .rdi 0] (cmpI .r12 1 .eq SB.exit SB.resCheck1),
        -- resCheck1 (15): nonzero pointer
        blk #[] (cmpI .r12 0 .eq (SB.message .notValue) SB.resCheck2),
        -- resCheck2 (16): 8-byte aligned pointer (`(r12 & 7) == 0`, P2-1)
        blk #[movR .rcx .r12, andI .rcx 7] (cmpI .rcx 0 .ne (SB.message .notValue) SB.resCheckIo),
        -- resCheckIo (17): permit returning the immortal input ByteArray cell at `L.ioStart`
        blk #[movI .rcx L.ioStart] (cmpR .r12 .rcx .eq SB.resSetIo SB.resCheckLo),
        -- resSetIo (18): segment end = `L.ioStart + L.ioArea`
        blk #[movI .r13 (L.ioStart + L.ioArea)] (jump SB.resCheckHdrFit),
        -- resCheckLo (19): otherwise require heap pointer `r12 ≥ L.regionStart` (P2-1)
        blk #[movI .rcx L.regionStart] (cmpR .r12 .rcx .unsignedLt (SB.message .notValue) SB.resCheckHi),
        -- resCheckHi (20): require `r12 < L.regionStart + L.regionArea` (P2-1)
        blk #[movI .r13 (L.regionStart + L.regionArea)]
          (cmpR .r12 .r13 .unsignedGe (SB.message .notValue) SB.resCheckHdrFit),
        -- resCheckHdrFit (21): require 24-byte header fits before segment end (`r13 - r12 ≥ 24`)
        blk #[movR .rcx .r13, subR .rcx .r12]
          (cmpI .rcx byteArrayPayloadOffset .unsignedLt (SB.message .notValue) SB.resCheck3),
        -- resCheck3 (22): scan == 0
        blk #[ld .rax (addr .r12 0), movR .rcx .rax, andI .rcx 0xFF]
          (cmpI .rcx 0 .ne (SB.message .notValue) SB.resCheck4),
        -- resCheck4 (23): tag == 0x7F02
        blk #[shrI .rax 16, andI .rax 0xFFFF]
          (cmpI .rax 0x7F02 .ne (SB.message .notValue) SB.resCheck5),
        -- resCheck5 (24): len <= cap
        blk #[ld .rdx (addr .r12 8), ld .rcx (addr .r12 16)]
          (cmpR .rdx .rcx .unsignedGt (SB.message .notValue) SB.resCheckLenFit),
        -- resCheckLenFit (25): overflow-free `r12 + 24 + len ≤ segEnd` (`len ≤ (r13 - r12) - 24`, P2-1)
        blk #[movR .rcx .r13, subR .rcx .r12, movI .r8 byteArrayPayloadOffset, subR .rcx .r8]
          (cmpR .rdx .rcx .unsignedGt (SB.message .notValue) SB.resEmit),
        -- resEmit (26): write(1, r12 + 24, len) and exit 0
        blk #[ins (X86.Instr.lea .rsi (addr .r12 byteArrayPayloadOffset)), movI .rdi 1,
              call SB.write, movI .rdi 0]
          (jump SB.exit)
      ]
  let body : Array Shell.Block := #[
    -- 0 start: prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0)
    blk #[movI .rax 157, movI .rdi 38, movI .rsi 1, movI .rdx 0, movI .r10 0, movI .r8 0, .syscall]
      (ifNonzero .rax (SB.message .confine) SB.seccomp),
    -- 1 seccomp: seccomp(SECCOMP_SET_MODE_FILTER, 0, &fprog)
    blk #[movI .rax 317, movI .rdi 1, movI .rsi 0, movI .rdx (streamFprogAddr s.data), .syscall]
      (ifNonzero .rax (SB.message .confine) SB.initIo),
    -- 2 initIo: switch to dedicated shell stack, write immortal DR3 ByteArray header at ioStart
    blk #[movI .rsp L.shellTop, movI .rbp L.ioStart,
        movI .rax immortalByteArrayHeader, st (addr .rbp 0) .rax,
        movI .rax 0, st (addr .rbp 8) .rax,
        movI .rax L.maxInput, st (addr .rbp 16) .rax,
        movI .r12 (L.ioStart + byteArrayPayloadOffset),
        movI .r13 L.maxInput,
        movI .r14 L.regionStart,
        movI .r15 0]
      (jump SB.readLoop),
    -- 3 readLoop: while r13 > 0 read(0, r12, r13)
    blk #[] (cmpI .r13 0 .eq SB.readFull SB.readSys),
    -- 4 readSys: read(0, r12, r13)
    blk #[movI .rax 0, movI .rdi 0, movR .rsi .r12, movR .rdx .r13, .syscall]
      (cmpI .rax 0 .signedLt (SB.message .readFailed) SB.readEof),
    -- 5 readEof: rax == 0 -> EOF
    blk #[] (cmpI .rax 0 .eq SB.callInit SB.readCheck),
    -- 6 readCheck: refuse kernel overrun rax > r13
    blk #[] (cmpR .rax .r13 .unsignedGt (SB.message .readFailed) SB.readStep),
    -- 7 readStep: advance cursor, remaining cap, and total length
    blk #[addR .r12 .rax, subR .r13 .rax, addR .r15 .rax] (jump SB.readLoop),
    -- 8 readFull: buffer full; probe 1 byte into stackTop to distinguish exact EOF from overflow
    blk #[movI .rax 0, movI .rdi 0, movI .rsi L.stackTop, movI .rdx 1, .syscall]
      (cmpI .rax 0 .signedLt (SB.message .readFailed) SB.readFullCheck),
    -- 9 readFullCheck: 0 -> exact EOF, >0 -> inputTooLarge
    blk #[] (cmpI .rax 0 .eq SB.callInit (SB.message .inputTooLarge)),
    -- 10 callInit: store len := r15, budget at region + 16, call cx_init(region, size, budget)
    blk #[st (addr .rbp 8) .r15, movI .rax L.budget, st (addr .r14 16) .rax,
        movR .rdi .r14, movI .rsi L.region, movI .rdx L.budget,
        movI .rcx 0, movI .r8 0, movI .r9 0,
        movI .r13 L.stackTop, movR .rsp .r13, .callExport initSymbol]
      (cmpR .rsp .r13 .ne (SB.message .abi) SB.initBack),
    -- 11 initBack
    blk #[movI .rsp L.shellTop] (ifNonzero .rax SB.fail1 SB.callRoot),
    -- 12 callRoot: root(region, ioStart, 0, 0, 0, 0)
    blk #[movR .rdi .r14, movR .rsi .rbp, movI .rdx 0, movI .rcx 0, movI .r8 0, movI .r9 0,
        movI .r10 0, movI .r11 0, movR .rsp .r13, .callExport s.root]
      (cmpR .rsp .r13 .ne (SB.message .abi) SB.rootBack),
    -- 13 rootBack
    blk #[movI .rsp L.shellTop] (ifNonzero .rax SB.fail1 SB.resCheck)
  ] ++ resBlocks ++ #[
    -- 20 exit(rdi); ud2 fallback
    blk #[movI .rax 60, .syscall, .ud2] (jump SB.exit),
    -- 21 write(rdi, rsi, rdx) until done
    blk #[] (cmpI .rdx 0 .eq SB.writeRet SB.writeSys),
    -- 22 writeSys
    blk #[movI .rax 1, .syscall] (cmpI .rax 0 .signedLe SB.writeErr SB.writeAdv),
    -- 23 writeAdv: refuse short-write overrun rax > rdx (`BE-2`)
    blk #[] (cmpR .rax .rdx .unsignedGt SB.writeErr SB.writeStep),
    -- 24 writeRet
    blk #[] .ret,
    -- 25 writeErr
    blk #[movI .rdi writeFailed] (jump SB.exit),
    -- 26 writeStep
    blk #[addR .rsi .rax, subR .rdx .rax] (jump SB.write),
    -- 27..30 fail1..fail4
    blk #[] (cmpI .rax 1 .eq (SB.message .heap) SB.fail2),
    blk #[] (cmpI .rax 2 .eq (SB.message .stack) SB.fail3),
    blk #[] (cmpI .rax 3 .eq (SB.message .natOverflow) SB.fail4),
    blk #[] (cmpI .rax 4 .eq (SB.message .trap) (SB.message .abi)),
    -- 31 report: stderr message, exit r15
    blk #[movI .rsp L.shellTop, movI .rdi 2, call SB.write, movR .rdi .r15] (jump SB.exit)
  ] ++ (StreamMessage.all.map (messageBlock s)).toArray
  { blocks := body }

/-- Structural AST validity of `StreamShell.shell` in both `.byteArray` and `.exitCode` modes. -/
theorem streamShell_valid_byteArray :
    (shell { result := .byteArray, root := "cx_root", layout := {}, data := fileBase }).valid = true := by
  decide +kernel

theorem streamShell_valid_exitCode :
    (shell { result := .exitCode, root := "cx_root", layout := {}, data := fileBase }).valid = true := by
  decide +kernel

/-- The `Write.Frame` for a streaming `ByteArray` executable. -/
def frame (L : StreamLayout) (result : StreamResult) (root : String) : Frame where
  data := streamDataBytes
  code := fun data => shell { result, root, layout := L, data }
  exports := [initSymbol, root]
  segments := L.segments

/-- A certified streaming executable of frame `f` over layout `L`: structural ELF validation
(including `.rodata` placement at `rodataBase`), layout check, `Driver.CanonicalOk` at every
call site, and independent byte-decoder verification `Shell.Valid`. (Stated for any frame so
the structure declaration does not unfold the shell.) -/
structure CertifiedFor (f : Frame) (L : StreamLayout) (object : ByteArray) where
  checked : Checked f object
  layoutOk : L.check = true
  contract : ∀ c ∈ checked.plan.calls, ∀ init flags other,
    (L.driverAt checked.plan.placement.textOffset c.ret init flags other).CanonicalOk
      checked.plan.placement.textSize
  shell : Shell.Valid (f.code (fileBase + checked.plan.placement.dataOffset))
    checked.bytes checked.plan.placement.shellOffset (exportAt object checked.plan.placement)

abbrev Certified (L : StreamLayout) (result : StreamResult) (root : String) (object : ByteArray) :=
  CertifiedFor (frame L result root) L object

/-- Build and certify a streaming `ByteArray` standalone executable of frame `f`. -/
def writeCheckedFor (f : Frame) (L : StreamLayout) (object : ByteArray) :
    Except Error (CertifiedFor f L object) :=
  if hL : L.check = true then
    match writeFor f object with
    | .error e => .error e
    | .ok c =>
      if hc : ∀ x ∈ c.plan.calls, fileBase + c.plan.placement.textOffset + c.plan.placement.textSize ≤ x.ret ∧
          x.ret < dataBase then
        if hs : shellOk f object c.plan c.bytes = true then
          .ok (CertifiedFor.mk c hL
            (fun x hm init flags other => L.driverAt_canonicalOk hL (hc x hm).1 (hc x hm).2 init flags other)
            (Shell.check_sound hs))
        else .error .invalidExecutable
      else .error .contract
  else .error .layout

/-- Build and certify a streaming `ByteArray` standalone executable (supporting `.rodata`
objects mapped `PF_R` at `rodataBase`). -/
def writeChecked (L : StreamLayout) (result : StreamResult) (root : String) (object : ByteArray) :
    Except Error (Certified L result root object) :=
  writeCheckedFor (frame L result root) L object

/-! ## Proved Streaming `IoSyscall` Trace Semantics (`ReadStream`, `WriteStream`) -/

/-- Exact relational specification of the streaming `read(0)` loop: starting with remaining
capacity `rem`, produces an `IoSys` trace `σ` accumulating the exact concatenated byte list
`acc` (with `acc.length ≤ rem`), terminating on EOF (`done`), error (`failed`, exit 73), or
overflow (`tooLarge`, exit 72) while never making any undocumented syscall (`IoSys.other`). -/
inductive ReadStream : Nat → List UInt8 → Bool → List IoSys → Prop
  | eof {rem : Nat} (hpos : 0 < rem) :
      ReadStream rem [] true [.read 0 (UInt64.ofNat rem) [] 0]
  | eofFull :
      ReadStream 0 [] true [.read 0 1 [] 0]
  | chunk {rem : Nat} {bs rest : List UInt8} {r : Word} {ok : Bool} {σ : List IoSys}
      (hpos : 0 < rem) (hchunk : 0 < r.toNat ∧ r.toNat ≤ rem) (hlen : bs.length = r.toNat)
      (htail : ReadStream (rem - r.toNat) rest ok σ) :
      ReadStream rem (bs ++ rest) ok (.read 0 (UInt64.ofNat rem) bs r :: σ)
  | readErr {rem : Nat} {r : Word} (hpos : 0 < rem) (herr : 2 ^ 63 ≤ r.toNat) :
      ReadStream rem [] false [.read 0 (UInt64.ofNat rem) [] r]
  | fullErr {r : Word} (herr : 2 ^ 63 ≤ r.toNat) :
      ReadStream 0 [] false [.read 0 1 [] r]
  | overflow {b : UInt8} :
      ReadStream 0 [] false [.read 0 1 [b] 1]

/-- Exact relational specification of the streaming `write(fd)` loop: drains `bs` to `fd` in
non-empty chunks `≤ remaining`, or stops cleanly on error (`r ≤ 0` or `r > remaining`). -/
inductive WriteStream (fd : Word) : List UInt8 → Bool → List IoSys → Prop
  | done : WriteStream fd [] true []
  | chunk {bs : List UInt8} {r : Word} {ok : Bool} {σ : List IoSys}
      (hne : bs ≠ []) (hr : 0 < r.toNat ∧ r.toNat ≤ bs.length)
      (htail : WriteStream fd (bs.drop r.toNat) ok σ) :
      WriteStream fd bs ok (.write fd bs r :: σ)
  | err {bs : List UInt8} {r : Word} (hne : bs ≠ [])
      (hr : r.toNat = 0 ∨ 2 ^ 63 ≤ r.toNat) :
      WriteStream fd bs false [.write fd bs r]

/-- Every `ReadStream` trace obeys the capacity bound `acc.length ≤ rem`. -/
theorem ReadStream.length_le {rem : Nat} {acc : List UInt8} {ok : Bool} {σ : List IoSys}
    (h : ReadStream rem acc ok σ) : acc.length ≤ rem := by
  induction h with
  | eof => simp
  | eofFull => simp
  | chunk _ hchunk hlen _ ih =>
    rw [List.length_append, hlen]
    omega
  | readErr => simp
  | fullErr => simp
  | overflow => simp

/-- Every `ReadStream` trace makes no `IoSys.other` system call. -/
theorem ReadStream.not_other {rem : Nat} {acc : List UInt8} {ok : Bool} {σ : List IoSys}
    (h : ReadStream rem acc ok σ) (n : Word) : IoSys.other n ∉ σ := by
  induction h with
  | eof => simp
  | eofFull => simp
  | chunk _ _ _ _ ih => simpa using ih
  | readErr => simp
  | fullErr => simp
  | overflow => simp

/-- Every `WriteStream` trace makes no `IoSys.other` system call. -/
theorem WriteStream.not_other {fd : Word} {bs : List UInt8} {ok : Bool} {σ : List IoSys}
    (h : WriteStream fd bs ok σ) (n : Word) : IoSys.other n ∉ σ := by
  induction h with
  | done => simp
  | chunk _ _ _ ih => simpa using ih
  | err => simp

/-- Applying each `read(0)` chunk from a successful `ReadStream` sequentially to memory
at `buf` writes the exact concatenated byte list `acc` into `[buf, buf + acc.length)` and
leaves all bytes outside `[buf, buf + rem)` untouched. -/
def applyReadChunks (m : Memory) (buf : Word) : List IoSys → Memory
  | [] => m
  | .read _ _ bs _ :: rest => applyReadChunks (writeBytes m buf bs) (buf + UInt64.ofNat bs.length) rest
  | _ :: rest => applyReadChunks m buf rest

theorem writeBytes_append (m : Memory) (a : Word) (bs₁ bs₂ : List UInt8) :
    writeBytes (writeBytes m a bs₁) (a + UInt64.ofNat bs₁.length) bs₂ = writeBytes m a (bs₁ ++ bs₂) := by
  induction bs₁ generalizing m a with
  | nil =>
    simp [writeBytes, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]
  | cons b rest ih =>
    simp only [List.cons_append, List.length_cons, writeBytes]
    have haddr : a + UInt64.ofNat (rest.length + 1) = (a + 1) + UInt64.ofNat rest.length := by
      rw [Nat.add_comm rest.length 1, UInt64.ofNat_add, ← UInt64.add_assoc]
      rfl
    rw [haddr, ih]

/-- **Streaming `read(0)` memory equivalence:** for any successful `ReadStream rem acc true σ`,
applying the chunked `IoSyscall.read` memory updates produces the exact same memory as a
single `writeBytes m buf acc`, so `slice (applyReadChunks m buf σ) buf acc.length = acc`. -/
theorem ReadStream.apply_eq_writeBytes {rem : Nat} {acc : List UInt8} {σ : List IoSys}
    (h : ReadStream rem acc true σ) (m : Memory) (buf : Word) :
    applyReadChunks m buf σ = writeBytes m buf acc := by
  generalize hok : true = ok at h
  induction h generalizing m buf with
  | eof =>
    simp [applyReadChunks, writeBytes]
  | eofFull =>
    simp [applyReadChunks, writeBytes]
  | chunk _ _ _ _ ih =>
    simp only [applyReadChunks]
    rw [ih _ _ hok]
    exact writeBytes_append m buf _ _
  | readErr => cases hok
  | fullErr => cases hok
  | overflow => cases hok

theorem ReadStream.slice_eq {rem : Nat} {acc : List UInt8} {σ : List IoSys}
    (h : ReadStream rem acc true σ) (m : Memory) (buf : Word)
    (hfit : buf.toNat + rem < 2 ^ 64) :
    slice (applyReadChunks m buf σ) buf acc.length = acc := by
  rw [h.apply_eq_writeBytes m buf]
  have hle := h.length_le
  exact slice_writeBytes m buf acc (by omega)

end IxCC.X86.Exe.StreamShell
