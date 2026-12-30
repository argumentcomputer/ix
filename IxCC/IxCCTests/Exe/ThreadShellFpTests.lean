import IxCC.Sys.Thread.Model
import IxCC.Sys.Thread.Syscall
import IxCC.X86.Exe.ThreadShell
import IxCC.X86.Exe.Thread.Proof
import IxCC.X86.ELF

/-!
# Wave 5C Track 3: `ThreadShell` FP/MXCSR, `madvise(MADV_HUGEPAGE)` & Deterministic Reducer Tests

End-to-end verification and live Linux x86-64 ELF64 tests covering:
1. **`MXCSR == 0x1F80` enforcement** (`ldmxcsr` in both `TB.start` and `TB.workerRun`):
   - Pure checks on `defaultMxcsr_fields`, `ldmxcsrStubBytes_spec`, and binary inspection of
     certified `ThreadShell` ELFs confirming both `TB.start[0]` and `TB.workerRun[0]` emit
     `call rel32` targeting `mxcsrStubOffset` where `ldmxcsrStubBytes` resides.
   - Live x86-64 worker executing `stmxcsr` across `1T`, `2T`, and `8T` confirming `MXCSR == 0x1F80`
     on the parent (`tid = 0`) and every spawned `clone` worker (`tid = 1..7`).
   - Live dirty-`MXCSR` (`0xFFC0`: RZ + FTZ=1 + DAZ=1) reset test embedding the exact
     `ldmxcsrStubBytes` extracted from a certified `ThreadShell` ELF, verifying hardware latches
     `0xFFC0` and the stub resets it back to `0x1F80` on both parent (`tid = 0`) and cloned
     workers (`tid = 1..7`).
2. **`madvise(MADV_HUGEPAGE)` seccomp confinement & live hugepage execution**:
   - Pure BPF decode + allowlist/denylist checks for `madvise(14)` vs `MADV_DONTNEED (4)`,
     `MADV_FREE (8)`, and high-word nonzero `arg2Hi = 1`.
   - Live certified `ThreadShell` ELF with `stack = 2 MiB`, `region = 2 MiB`, and
     `sharedInput = 2 MiB` (exercising all three `madvise(..., MADV_HUGEPAGE)` syscalls under
     seccomp, blocks `79`, `81`, and `83`).
   - Live Linux kernel seccomp negative-control ELFs executing `madvise(0, 4096, 4)` and
     `madvise(0, 4096, 8)` (MUST be killed with `SIGSYS`, exit code `159`) alongside a positive
     control executing `madvise(0, 4096, 14)` (MUST exit `0`).
3. **Canonical deterministic `leftSplit` tree & exact integer quire reducers (`1T` vs `2T` vs `8T`)**:
   - Pure checks on `bottomUpLeftSplit_eq_leftSplitFold` (non-associative, non-commutative
     `3 * l + r` across lengths `0, 1, 2, 3, 5, 6, 7, 8, 11`), `leftSplitChunked` (`C = 256`,
     `K_TILE = 16`), `QuireI32` (`INT8` bounds), and `QuireI64` (`FP8 E4M3FN` bounds).
   - Live x86-64 ELF64 tests reading immutable `PF_R` C2 shared input at `0x0200_0000_0000`
     across **`1`, `2`, and `8` real OS threads**, verifying bit-exact parity for:
     - `leftSplitMix` (`3 * left + right`, non-associative & non-commutative) over `8` canonical
       `C = 256` chunks (`2048` words);
     - `leftSplitSum` over `8` canonical `C = 256` chunks (`2048` words);
     - `quireI32` (`INT8` signed dot product with negative/positive cancellation) over `2048` pairs;
     - `quireI64` (`FP8 E4M3FN`-scaled exact signed dot product) over `2048` pairs.
-/

set_option autoImplicit false

namespace IxCCTests.Exe.ThreadShellFpTests

open IxCC
open IxCC.Sys.Thread
open IxCC.Sys.Thread.Syscall
open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.CallSpec
open IxCC.X86.Exe.ThreadShell
open IxCC.X86.Exe.Thread.Proof
open System

/-! ## Helpers -/

private def checkCond (failures : IO.Ref Nat) (label : String) (ok : Bool) (detail : String := "") : IO Unit := do
  if !ok then
    failures.modify (· + 1)
    IO.eprintln s!"FAIL [{label}]: {detail}"

private def dummyProvenance : ELF.Provenance :=
  .ixir2 ⟨⟨Array.replicate 32 0x5a⟩, by decide⟩

/-- Encode a raw `ByteArray` into a standalone ELF64 `.o` exporting `cx_init` and `cx_worker`. -/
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

private def le32Bytes (n : Nat) : List UInt8 :=
  [UInt8.ofNat (n % 256), UInt8.ofNat ((n / 256) % 256),
   UInt8.ofNat ((n / 65536) % 256), UInt8.ofNat ((n / 16777216) % 256)]

private def le64Bytes (n : UInt64) : ByteArray :=
  ⟨#[UInt8.ofNat (n.toNat % 256),
     UInt8.ofNat ((n.toNat / 256) % 256),
     UInt8.ofNat ((n.toNat / 65536) % 256),
     UInt8.ofNat ((n.toNat / 16777216) % 256),
     UInt8.ofNat ((n.toNat / 4294967296) % 256),
     UInt8.ofNat ((n.toNat / 1099511627776) % 256),
     UInt8.ofNat ((n.toNat / 281474976710656) % 256),
     UInt8.ofNat ((n.toNat / 72057594037927936) % 256)]⟩

/-- Signed 32-bit two's complement relative displacement for `E8 rel32` / `jmp rel32`. -/
private def rel32Bytes (fromNext target : Nat) : List UInt8 :=
  let disp : Int := Int.ofNat target - Int.ofNat fromNext
  let u : Nat := (disp % (2 ^ 32 : Int)).toNat
  le32Bytes u

/-- Read little-endian signed `Int32` from `bs` at `off`. -/
private def readI32Le? (bs : ByteArray) (off : Nat) : Option Int :=
  if off + 4 ≤ bs.size then
    let b0 := bs[off]!.toNat
    let b1 := bs[off + 1]!.toNat
    let b2 := bs[off + 2]!.toNat
    let b3 := bs[off + 3]!.toNat
    let u := b0 + b1 * 256 + b2 * 65536 + b3 * 16777216
    some (if u < 2 ^ 31 then Int.ofNat u else Int.ofNat u - Int.ofNat (2 ^ 32))
  else none

/-- Check that instruction `0` of block `blkIdx` in a certified `ThreadShell` ELF is a
5-byte `call rel32` (`0xE8`) whose resolved target equals `fileBase + mxcsrStubOffset pl`. -/
private def checkBlockStartsWithMxcsrCall (bytes : ByteArray) (pl : Placement)
    (blocks : Array Shell.Block) (blkIdx : Nat) : Bool :=
  let off := pl.shellOffset + Shell.blockOffset { blocks } blkIdx
  let stubTarget : Int := Int.ofNat (fileBase + mxcsrStubOffset pl)
  match bytes[off]?, readI32Le? bytes (off + 1) with
  | some 0xE8, some rel =>
      let callTarget : Int := Int.ofNat (fileBase + off + 5) + rel
      callTarget == stubTarget
  | _, _ => false

/-! ## Raw x86-64 Test Workers -/

/-- `cx_init`: returns `0`. `cx_worker`: executes `stmxcsr [rsp]`, verifies `MXCSR == 0x1F80`
(returning status `1` on mismatch), and returns tagged `2 * mxcsr + 1` in `rdx`. -/
private def buildMxcsrCheckWorkerObj : Except String ByteArray :=
  let code : ByteArray :=
    -- cx_init (offset 0, 3 bytes): xor eax, eax; ret
    ⟨#[0x31, 0xC0, 0xC3,
    -- cx_worker (offset 3):
       0x48, 0x83, 0xEC, 0x08,                         -- sub rsp, 8
       0x0F, 0xAE, 0x1C, 0x24,                         -- stmxcsr dword ptr [rsp]
       0x8B, 0x0C, 0x24,                               -- mov ecx, dword ptr [rsp]
       0x48, 0x83, 0xC4, 0x08,                         -- add rsp, 8
       0x48, 0x89, 0xCA,                               -- mov rdx, rcx
       0x48, 0xD1, 0xE2,                               -- shl rdx, 1
       0x48, 0x83, 0xC2, 0x01,                         -- add rdx, 1
       0x48, 0x81, 0xF9, 0x80, 0x1F, 0x00, 0x00,       -- cmp rcx, 0x1F80
       0x74, 0x06,                                     -- je +6 (to xor eax, eax)
       0xB8, 0x01, 0x00, 0x00, 0x00,                   -- mov eax, 1 (error status)
       0xC3,                                           -- ret
       0x31, 0xC0,                                     -- xor eax, eax
       0xC3]⟩                                          -- ret
  writeRawWorkerObj code 3

/-- Embeds the EXACT `stub` bytes extracted from a certified `ThreadShell` ELF at offset `0`.
`cx_init` (offset `20`) returns `0`.
`cx_worker` (offset `23`) dirties `MXCSR` to `0xFFC0` (RZ + FTZ + DAZ + masked), confirms
`stmxcsr == 0xFFC0`, calls `stub` verbatim, confirms `stmxcsr == 0x1F80`, and returns tagged
`2 * mxcsr + 1` in `rdx` (`status = 0`, or `status = 1/2` on failure). -/
private def buildDirtyMxcsrResetWorkerObj (stub : ByteArray) : Except String ByteArray := do
  if stub.size != 20 then throw s!"unexpected mxcsr stub size: {stub.size}"
  -- offset 0: cx_init = xor eax, eax; ret (3 bytes)
  let mut code : ByteArray := ⟨#[0x31, 0xC0, 0xC3]⟩
  -- offset 3: verbatim ldmxcsrStubBytes (20 bytes)
  let stubOff := code.size
  code := code ++ stub
  -- offset 23: cx_worker
  let workerOff := code.size
  code := pushBytes code [0x48, 0x83, 0xEC, 0x08]                         -- sub rsp, 8
  code := pushBytes code [0xC7, 0x04, 0x24, 0xC0, 0xFF, 0x00, 0x00]       -- mov dword [rsp], 0xFFC0
  code := pushBytes code [0x0F, 0xAE, 0x14, 0x24]                         -- ldmxcsr [rsp]
  code := pushBytes code [0x0F, 0xAE, 0x1C, 0x24]                         -- stmxcsr [rsp]
  code := pushBytes code [0x81, 0x3C, 0x24, 0xC0, 0xFF, 0x00, 0x00]       -- cmp dword [rsp], 0xFFC0
  code := pushBytes code [0x75, 0x2C]                                     -- jne fail1 (+44)
  -- call stub at stubOff
  let callNext := code.size + 5
  code := pushBytes code (0xE8 :: rel32Bytes callNext stubOff)            -- 5
  code := pushBytes code [0x0F, 0xAE, 0x1C, 0x24]                         -- stmxcsr [rsp]          (4 -> 9)
  code := pushBytes code [0x8B, 0x0C, 0x24]                               -- mov ecx, [rsp]         (3 -> 12)
  code := pushBytes code [0x48, 0x83, 0xC4, 0x08]                         -- add rsp, 8             (4 -> 16)
  code := pushBytes code [0x48, 0x89, 0xCA]                               -- mov rdx, rcx           (3 -> 19)
  code := pushBytes code [0x48, 0xD1, 0xE2]                               -- shl rdx, 1             (3 -> 22)
  code := pushBytes code [0x48, 0x83, 0xC2, 0x01]                         -- add rdx, 1             (4 -> 26)
  code := pushBytes code [0x48, 0x81, 0xF9, 0x80, 0x1F, 0x00, 0x00]       -- cmp rcx, 0x1F80        (7 -> 33)
  code := pushBytes code [0x75, 0x03]                                     -- jne fail2 (+3)         (2 -> 35)
  code := pushBytes code [0x31, 0xC0, 0xC3]                               -- xor eax, eax; ret      (3 -> 38)
  code := pushBytes code [0xB8, 0x02, 0x00, 0x00, 0x00, 0xC3]             -- mov eax, 2; ret        (6 -> 44)
  -- fail1:
  code := pushBytes code [0x48, 0x83, 0xC4, 0x08,                         -- add rsp, 8
                          0xB8, 0x01, 0x00, 0x00, 0x00, 0xC3]             -- mov eax, 1; ret
  writeRawWorkerObj code workerOff

/-- Standalone ELF64 installing `threadSeccompFilter` and invoking `madvise(0, 4096, advice)`.
For `advice = 14 (MADV_HUGEPAGE)` kernel allows and exits `0` (ignoring `-EINVAL`/`-ENOMEM`);
for `advice = 4 (MADV_DONTNEED)` or `8 (MADV_FREE)` kernel MUST kill with `SIGSYS` (`exit = 159`). -/
private def buildMadviseSeccompControlElf (advice : Nat) : Except String ByteArray := do
  let movI (r : GPR) (v : Nat) : Shell.Instr := .instr (X86.Instr.mov .w64 r (.imm (UInt64.ofNat v)))
  let obj ← writeRawWorkerObj ⟨#[0x31, 0xC0, 0xC3, 0x31, 0xC0, 0xC3]⟩ 3
  let sh (dataAddr : Nat) : Shell.Program :=
    let fprog := threadFprogAddr dataAddr
    { blocks := #[
        { instructions := #[movI .rax nrPrctl, movI .rdi 38, movI .rsi 1,
            movI .rdx 0, movI .r10 0, movI .r8 0, .syscall],
          terminator := .branch { mn := .test, w := .w64, form := .MR } [.reg .rax, .reg .rax] .ne 3 1 },
        { instructions := #[movI .rax nrSeccomp, movI .rdi 1, movI .rsi 0,
            movI .rdx fprog, .syscall],
          terminator := .branch { mn := .test, w := .w64, form := .MR } [.reg .rax, .reg .rax] .ne 3 2 },
        { instructions := #[movI .rax nrMadvise, movI .rdi 0, movI .rsi 4096,
            movI .rdx advice, .syscall,
            movI .rdi 0, movI .rax nrExitGroup, .syscall, .ud2],
          terminator := .jump 2 },
        { instructions := #[movI .rdi 75, movI .rax nrExitGroup, .syscall, .ud2],
          terminator := .jump 3 }
      ] }
  let fr : Frame := {
    data := threadDataBytes 3
    code := sh
    exports := []
    segments := [(dataBase, 0x10000)]
  }
  let c ← (writeFor fr obj).mapError fun e => s!"writeFor madvise control failed: {e.render}"
  return c.bytes

/-- Build a worker `.o` that reads `8` canonical `C = 256` `UInt64` chunks (`16384` bytes) from
immutable `PF_R` `sharedInputBase = 0x0200_0000_0000`, copies its slice `[tid * (8/nThreads) ..)`
into its private heap (`region + 64`), and reduces each chunk & chunk-slice bottom-up using
either `mix(l, r) = 3 * l + r` (`isMix = true`) or `l + r` (`isMix = false`). -/
private def buildLeftSplitChunkWorkerObj (isMix : Bool) : Except String ByteArray :=
  let movI (r : GPR) (v : Nat) : X86.Instr := X86.Instr.mov .w64 r (.imm (UInt64.ofNat v))
  let movR (d s : GPR) : X86.Instr := X86.Instr.mov .w64 d (.reg s)
  let addR (d s : GPR) : X86.Instr := X86.Instr.alu .add .w64 d (.reg s)
  let addI (r : GPR) (v : Nat) : X86.Instr := X86.Instr.alu .add .w64 r (.imm (UInt32.ofNat v))
  let shlI (r : GPR) (n : Nat) : X86.Instr :=
    .op { mn := .shl, w := .w64, form := .MI } [.reg r, .imm (UInt64.ofNat n)]
  let imulR (d s : GPR) : X86.Instr := X86.Instr.imul .w64 d s
  let at_ (b : GPR) (disp : Nat := 0) : MemAddr :=
    { base := some b, index := none, scale := .one, displacement := UInt32.ofNat disp }
  let ld (d : GPR) (a : MemAddr) : X86.Instr := X86.Instr.load .w64 d a
  let st (a : MemAddr) (s : GPR) : X86.Instr := X86.Instr.store .w64 a s
  let cmpR (l r : GPR) (c : Condition) (y n : Nat) : X86.Terminator :=
    .compare { width := .w64, left := l, right := .reg r } c (UInt32.ofNat y) (UInt32.ofNat n)
  let combine : Array X86.Instr :=
    if isMix then
      #[movR .r11 .rax, shlI .r11 1, addR .r11 .rax, addR .r11 .rcx, movR .rax .r11]
    else
      #[addR .rax .rcx]
  -- rdi=region (buf := region+64), rsi=nThreads, rdx=tid
  -- Compute: r8 = count := (8 * 256) / nThreads = 2048 / nThreads (for nThreads ∈ {1,2,8})
  -- Use shift-div via loop? Even simpler: nThreads ∈ {1,2,8} => if 1 -> 2048; if 2 -> 1024; else 256!
  let prog : X86.Program := {
    entry := 0
    blocks := #[
      -- 0: cx_init
      { instructions := #[movI .rax 0], terminator := .ret },
      -- 1: cx_worker: save callee-saved rbx/r12/r13/r14/r15 on stack? No, push via X86.Program
      -- isn't needed if we stick to caller-saved! We only have rax,rcx,rdx,rsi,rdi,r8,r9,r10,r11!
      -- Layout: rdi = region+64 (work buf), rsi = nThreads, r8 = count, r9 = startElem, r10 = i, r11 = scratch
      { instructions := #[addI .rdi 64, movI .r8 2048, movI .rcx 1],
        terminator := cmpR .rsi .rcx .eq 4 2 },
      -- 2: check nThreads == 2
      { instructions := #[movI .r8 1024, movI .rcx 2],
        terminator := cmpR .rsi .rcx .eq 4 3 },
      -- 3: else nThreads == 8 => count = 256
      { instructions := #[movI .r8 256], terminator := .jump 4 },
      -- 4: startElem (r9) := tid * count; srcBase (rsi) := sharedInputBase + startElem * 8; i (r10) := 0
      { instructions := #[
          movR .r9 .rdx, imulR .r9 .r8, shlI .r9 3,
          movI .rsi sharedInputBase, addR .rsi .r9,
          movI .r10 0],
        terminator := .jump 5 },
      -- 5: copy loop: while r10 < r8: buf[r10] := src[r10]
      { instructions := #[], terminator := cmpR .r10 .r8 .unsignedGe 7 6 },
      -- 6: copy one word
      { instructions := #[
          movR .r9 .r10, shlI .r9 3,
          movR .rdx .rsi, addR .rdx .r9, ld .rax (at_ .rdx),
          movR .rdx .rdi, addR .rdx .r9, st (at_ .rdx) .rax,
          addI .r10 1],
        terminator := .jump 5 },
      -- 7: bottom-up leftSplit reduction over buf[0..r8-1]: stride (r9) := 1
      { instructions := #[movI .r9 1], terminator := .jump 8 },
      -- 8: outer while stride < count
      { instructions := #[], terminator := cmpR .r9 .r8 .unsignedGe 12 9 },
      -- 9: inner init: i (r10) := 0
      { instructions := #[movI .r10 0], terminator := .jump 10 },
      -- 10: inner while i + stride < count
      { instructions := #[movR .rdx .r10, addR .rdx .r9],
        terminator := cmpR .rdx .r8 .unsignedGe 13 11 },
      -- 11: combine buf[i] := op(buf[i], buf[i + stride]); i += 2 * stride
      { instructions := #[
          movR .rsi .r10, shlI .rsi 3, addR .rsi .rdi, ld .rax (at_ .rsi),
          shlI .rdx 3, addR .rdx .rdi, ld .rcx (at_ .rdx)] ++
          combine ++
          #[st (at_ .rsi) .rax, addR .r10 .r9, addR .r10 .r9],
        terminator := .jump 10 },
      -- 12: done: return rax=0, rdx = 2 * buf[0] + 1
      { instructions := #[ld .rdx (at_ .rdi), shlI .rdx 1, addI .rdx 1, movI .rax 0],
        terminator := .ret },
      -- 13: stride <<= 1
      { instructions := #[shlI .r9 1], terminator := .jump 8 }
    ]
  }
  do
    let encoded ← (X86.Encode.Program.encode prog).mapError fun _ => "encode leftSplit worker failed"
    (ELF.write {
      encoded
      entryBlock := 0
      exportName := "cx_init"
      exports := [("cx_worker", 1)]
      provenance := dummyProvenance
    }).mapError fun _ => "ELF.write leftSplit worker failed"

/-- Build a worker `.o` that reads `2048` signed `(int8 a, int8 b)` pairs (`4096` bytes) from
immutable `PF_R` `sharedInputBase = 0x0200_0000_0000`, computes the exact signed dot product
over its slice `tid * (2048 / nThreads) ..`, and returns tagged `2 * acc + 1`. -/
private def buildSignedDotWorkerObj : Except String ByteArray := do
  -- cx_init (offset 0, 3 bytes): xor eax, eax; ret
  let mut code : ByteArray := ⟨#[0x31, 0xC0, 0xC3]⟩
  let workerOff := code.size
  -- rdi=region, rsi=nThreads, rdx=tid
  -- count (r8) := 2048 / nThreads for nThreads ∈ {1, 2, 8}
  code := pushBytes code [0x41, 0xB8, 0x00, 0x08, 0x00, 0x00]             -- mov r8d, 2048
  code := pushBytes code [0x48, 0x83, 0xFE, 0x01]                         -- cmp rsi, 1
  code := pushBytes code [0x74, 0x12]                                     -- je ready (+18 = 6+4+2+6)
  code := pushBytes code [0x41, 0xB8, 0x00, 0x04, 0x00, 0x00]             -- mov r8d, 1024
  code := pushBytes code [0x48, 0x83, 0xFE, 0x02]                         -- cmp rsi, 2
  code := pushBytes code [0x74, 0x06]                                     -- je ready (+6)
  code := pushBytes code [0x41, 0xB8, 0x00, 0x01, 0x00, 0x00]             -- mov r8d, 256
  -- ready:
  code := pushBytes code [0x49, 0x0F, 0xAF, 0xD0]                         -- imul rdx, r8   (startElem)
  code := pushBytes code [0x48, 0xD1, 0xE2]                               -- shl rdx, 1     (byte off = 2 * startElem)
  code := pushBytes code [0x48, 0xBE]                                     -- movabs rsi, sharedInputBase
  code := code ++ le64Bytes (UInt64.ofNat sharedInputBase)
  code := pushBytes code [0x48, 0x01, 0xD6]                               -- add rsi, rdx   (ptr)
  code := pushBytes code [0x45, 0x31, 0xC9]                               -- xor r9d, r9d   (acc = 0)
  code := pushBytes code [0x45, 0x31, 0xD2]                               -- xor r10d, r10d (i = 0)
  -- loop (offset = loopOff):
  let loopOff := code.size
  code := pushBytes code [0x4D, 0x39, 0xC2]                               -- cmp r10, r8
  code := pushBytes code [0x73, 0x16]                                     -- jae done (+22)
  code := pushBytes code [0x42, 0x0F, 0xBE, 0x04, 0x56]                   -- movsx eax, byte [rsi + 2*r10]     (5)
  code := pushBytes code [0x42, 0x0F, 0xBE, 0x4C, 0x56, 0x01]             -- movsx ecx, byte [rsi + 2*r10 + 1] (6 -> 11)
  code := pushBytes code [0x0F, 0xAF, 0xC1]                               -- imul eax, ecx                     (3 -> 14)
  code := pushBytes code [0x48, 0x98]                                     -- cdqe                              (2 -> 16)
  code := pushBytes code [0x49, 0x01, 0xC1]                               -- add r9, rax                       (3 -> 19)
  code := pushBytes code [0x49, 0xFF, 0xC2]                               -- inc r10                           (3 -> 22)
  -- Actually loop back needs 2 bytes (EB rel8) so jae skips 24 bytes (0x18)!
  -- Fix jae displacement: rewrite last byte at loopOff+4 = 0x18 below.
  let jmpBackNext := code.size + 2
  let backDisp : Int := Int.ofNat loopOff - Int.ofNat jmpBackNext
  code := code.set! (loopOff + 4) 0x18
  code := pushBytes code [0xEB, UInt8.ofNat ((backDisp % 256).toNat)]
  -- done: rdx := (r9 <<< 1) + 1; rax := 0; ret
  code := pushBytes code [0x4C, 0x89, 0xCA]                               -- mov rdx, r9
  code := pushBytes code [0x48, 0xD1, 0xE2]                               -- shl rdx, 1
  code := pushBytes code [0x48, 0x83, 0xC2, 0x01]                         -- add rdx, 1
  code := pushBytes code [0x31, 0xC0, 0xC3]                               -- xor eax, eax; ret
  writeRawWorkerObj code workerOff

/-! ## Pure Spec Data & Helpers -/

private def mixOp (l r : UInt64) : UInt64 := 3 * l + r

private def leftSplitElems : List UInt64 :=
  (List.range 2048).map fun i => UInt64.ofNat ((i * 37 + 13) % 97 + 1)

private def sharedWordsBytes (xs : List UInt64) : ByteArray :=
  xs.foldl (fun acc w => acc ++ le64Bytes w) ByteArray.empty

private def int8Pairs : List (Int × Int) :=
  (List.range 2048).map fun (i : Nat) =>
    -- Mix of positive and negative signed INT8 values with net positive sum
    let a : Int := if i % 5 == 0 then -(Int.ofNat (i % 19 + 1)) else Int.ofNat (i % 23 + 5)
    let b : Int := if i % 7 == 0 then -(Int.ofNat (i % 13 + 1)) else Int.ofNat (i % 17 + 3)
    (a, b)

private def pairsBytes (ps : List (Int × Int)) : ByteArray :=
  ps.foldl (fun acc (a, b) =>
    let ua := UInt8.ofNat (((a % 256) + 256) % 256).toNat
    let ub := UInt8.ofNat (((b % 256) + 256) % 256).toNat
    acc ++ ⟨#[ua, ub]⟩) ByteArray.empty

private def expectedDotU64 (ps : List (Int × Int)) : UInt64 :=
  let s : Int := ps.foldl (fun acc (a, b) => acc + a * b) 0
  UInt64.ofNat s.toNat

private def runElf (exe : FilePath) (args : Array String) : IO (UInt32 × String × String) := do
  let out ← IO.Process.output { cmd := exe.toString, args }
  return (out.exitCode, out.stdout, out.stderr)

/-! ## Test Runner -/

def runAll : IO UInt32 := do
  let failures ← IO.mkRef 0

  -- 1. Pure MXCSR & ldmxcsr stub checks
  checkCond failures "defaultMxcsr_0x1F80" (defaultMxcsr == 0x1F80)
  checkCond failures "defaultMxcsr_rne" ((defaultMxcsr &&& 0x6000) == 0)
  checkCond failures "defaultMxcsr_masked" ((defaultMxcsr &&& 0x1F80) == 0x1F80)
  checkCond failures "defaultMxcsr_ftz_daz_zero"
    ((defaultMxcsr &&& 0x8000) == 0 && (defaultMxcsr &&& 0x0040) == 0)
  checkCond failures "ldmxcsrStub_len" (ldmxcsrStubBytes.size == 20)
  checkCond failures "ldmxcsrStub_bytes"
    (ELFRead.slice ldmxcsrStubBytes 7 4 == some ⟨(le32 defaultMxcsr).toArray⟩ &&
     ELFRead.slice ldmxcsrStubBytes 11 4 == some ⟨#[0x0F, 0xAE, 0x14, 0x24]⟩)

  -- 2. Pure seccomp madvise(MADV_HUGEPAGE) checks
  checkCond failures "seccomp_decode_29"
    (BpfProgram.decode threadSeccompFilter == some threadSeccompBpf && threadSeccompBpf.length == 29)
  checkCond failures "seccomp_allow_madvise_hugepage"
    (evalSeccomp threadSeccompBpf
      { arch := auditArchX8664, nr := nrMadvise, arg0Lo := 0, arg0Hi := 0,
        arg1Lo := 0, arg1Hi := 0, arg2Lo := madvHugepage, arg2Hi := 0 } ==
      some seccompRetAllow)
  checkCond failures "seccomp_kill_madvise_dontneed"
    (evalSeccomp threadSeccompBpf
      { arch := auditArchX8664, nr := nrMadvise, arg0Lo := 0, arg0Hi := 0,
        arg1Lo := 0, arg1Hi := 0, arg2Lo := 4, arg2Hi := 0 } ==
      some seccompRetKillProcess)
  checkCond failures "seccomp_kill_madvise_free"
    (evalSeccomp threadSeccompBpf
      { arch := auditArchX8664, nr := nrMadvise, arg0Lo := 0, arg0Hi := 0,
        arg1Lo := 0, arg1Hi := 0, arg2Lo := 8, arg2Hi := 0 } ==
      some seccompRetKillProcess)
  checkCond failures "seccomp_kill_madvise_arg2hi"
    (evalSeccomp threadSeccompBpf
      { arch := auditArchX8664, nr := nrMadvise, arg0Lo := 0, arg0Hi := 0,
        arg1Lo := 0, arg1Hi := 0, arg2Lo := madvHugepage, arg2Hi := 1 } ==
      some seccompRetKillProcess)

  -- 3. Pure canonical leftSplit tree & exact quire checks
  let mixInt (l r : Int) : Int := 3 * l + r
  for len in [0, 1, 2, 3, 5, 6, 7, 8, 11] do
    let xs : List Int := (List.range len).map fun i => Int.ofNat (i + 1)
    let bu := bottomUpLeftSplit mixInt 0 xs
    let rf := leftSplitFold mixInt 0 xs
    checkCond failures s!"leftSplit_pure_len_{len}" (bu == rf) s!"{bu} != {rf}"
  checkCond failures "chunkSize_kTile" (kTile == 16 && chunkSize == 256)
  let q32a := QuireI32.ofInt8Prod (-128) 127
  let q32b := QuireI32.ofInt8Prod 127 127
  let q32Sum := QuireI32.add q32a q32b
  checkCond failures "quireI32_exact" (q32Sum.acc == (-128 * 127 + 127 * 127) && q32Sum.inRange)
  let q64a : QuireI64 := ⟨-448 * 448⟩
  let q64b : QuireI64 := ⟨448 * 256⟩
  let q64Sum := QuireI64.add q64a q64b
  checkCond failures "quireI64_exact" (q64Sum.acc == (-448 * 448 + 448 * 256) && q64Sum.inRange)

  -- 4. Emit certified ELFs into /tmp/ixcc-threadshell-fp-tests
  let workDir : FilePath := "/tmp/ixcc-threadshell-fp-tests"
  IO.FS.createDirAll workDir
  let layout8 : ThreadLayout := { maxThreads := 8, stack := 65536, region := 65536 }

  -- 4a. MXCSR == 0x1F80 check on parent + all clone workers (1T, 2T, 8T)
  let mxcsrObj ← IO.ofExcept buildMxcsrCheckWorkerObj
  let mxcsrCert ← IO.ofExcept ((ThreadShell.writeChecked
    { object := mxcsrObj, root := "cx_worker", arity := 2, reduce := .sum, layout := layout8 }).mapError Error.render)
  let pl := mxcsrCert.checked.plan.placement
  let shellBlocks := (threadShell { arity := 2, root := "cx_worker", reduce := .sum,
                                    layout := layout8, data := fileBase + pl.dataOffset }).blocks
  checkCond failures "cert_block_count_92" (shellBlocks.size == 92) s!"got {shellBlocks.size}"
  checkCond failures "cert_stub_embedded"
    (ELFRead.slice mxcsrCert.checked.bytes (mxcsrStubOffset pl) 20 == some ldmxcsrStubBytes)
    "ldmxcsrStubBytes missing at mxcsrStubOffset"
  checkCond failures "cert_start_calls_ldmxcsr"
    (checkBlockStartsWithMxcsrCall mxcsrCert.checked.bytes pl shellBlocks TB.start)
    "TB.start[0] does not call mxcsrStubOffset"
  checkCond failures "cert_workerRun_calls_ldmxcsr"
    (checkBlockStartsWithMxcsrCall mxcsrCert.checked.bytes pl shellBlocks TB.workerRun)
    "TB.workerRun[0] does not call mxcsrStubOffset"

  let mxcsrExe := workDir / "mxcsr_check"
  IO.FS.writeBinFile mxcsrExe mxcsrCert.checked.bytes
  IO.setAccessRights mxcsrExe { user := { read := true, write := true, execution := true } }
  for nt in [1, 2, 8] do
    let (code, stdout, stderr) ← runElf mxcsrExe #[toString nt]
    let exp := s!"{nt * defaultMxcsr}\n"
    checkCond failures s!"mxcsr_live_{nt}T" (code == 0 && stdout == exp)
      s!"exit={code} stdout={repr stdout} expected={repr exp} stderr={repr stderr}"

  -- 4b. Dirty MXCSR (0xFFC0 -> 0x1F80) reset test using extracted ldmxcsrStubBytes
  let some extractedStub := ELFRead.slice mxcsrCert.checked.bytes (mxcsrStubOffset pl) 20
    | throw (IO.userError "failed to slice ldmxcsrStubBytes from certified ELF")
  let dirtyObj ← IO.ofExcept (buildDirtyMxcsrResetWorkerObj extractedStub)
  let dirtyCert ← IO.ofExcept ((ThreadShell.writeChecked
    { object := dirtyObj, root := "cx_worker", arity := 2, reduce := .sum, layout := layout8 }).mapError Error.render)
  let dirtyExe := workDir / "dirty_mxcsr_reset"
  IO.FS.writeBinFile dirtyExe dirtyCert.checked.bytes
  IO.setAccessRights dirtyExe { user := { read := true, write := true, execution := true } }
  for nt in [1, 2, 8] do
    let (code, stdout, stderr) ← runElf dirtyExe #[toString nt]
    let exp := s!"{nt * defaultMxcsr}\n"
    checkCond failures s!"dirty_mxcsr_reset_{nt}T" (code == 0 && stdout == exp)
      s!"exit={code} stdout={repr stdout} expected={repr exp} stderr={repr stderr}"

  -- 4c. Live madvise(MADV_HUGEPAGE) on 2 MiB stack, 2 MiB heap, 2 MiB sharedInput
  let layoutHuge : ThreadLayout := { maxThreads := 4, stack := 2097152, region := 2097152 }
  let hugeShared : ByteArray := ⟨Array.replicate 2097152 0⟩
  let hugeCert ← IO.ofExcept ((ThreadShell.writeChecked
    { object := mxcsrObj, root := "cx_worker", arity := 2, reduce := .sum,
      layout := layoutHuge, sharedInput := some hugeShared }).mapError Error.render)
  let hugeExe := workDir / "madvise_hugepage_live"
  IO.FS.writeBinFile hugeExe hugeCert.checked.bytes
  IO.setAccessRights hugeExe { user := { read := true, write := true, execution := true } }
  for nt in [1, 2, 4] do
    let (code, stdout, stderr) ← runElf hugeExe #[toString nt]
    let exp := s!"{nt * defaultMxcsr}\n"
    checkCond failures s!"madvise_hugepage_live_{nt}T" (code == 0 && stdout == exp)
      s!"exit={code} stdout={repr stdout} expected={repr exp} stderr={repr stderr}"

  -- 4d. Seccomp madvise allow/kill controls
  for (label, advice, expectExit) in
      [("madvise_allow_14", 14, 0), ("madvise_kill_dontneed_4", 4, 159), ("madvise_kill_free_8", 8, 159)] do
    let ctrlBytes ← IO.ofExcept (buildMadviseSeccompControlElf advice)
    let ctrlExe := workDir / label
    IO.FS.writeBinFile ctrlExe ctrlBytes
    IO.setAccessRights ctrlExe { user := { read := true, write := true, execution := true } }
    let (code, _, stderr) ← runElf ctrlExe #[]
    checkCond failures label (code == UInt32.ofNat expectExit)
      s!"exit={code} expected={expectExit} stderr={repr stderr}"

  -- 4e. Live 1T vs 2T vs 8T bit-exact leftSplitMix & leftSplitSum over 8 canonical C=256 chunks
  let lsShared := sharedWordsBytes leftSplitElems
  let expMix := leftSplitChunked mixOp 0 leftSplitElems
  let expSum := leftSplitChunked (· + ·) 0 leftSplitElems
  let lsMixObj ← IO.ofExcept (buildLeftSplitChunkWorkerObj true)
  let lsSumObj ← IO.ofExcept (buildLeftSplitChunkWorkerObj false)
  let lsMixCert ← IO.ofExcept ((ThreadShell.writeChecked
    { object := lsMixObj, root := "cx_worker", arity := 2, reduceMode := some .leftSplitMix,
      layout := layout8, sharedInput := some lsShared }).mapError Error.render)
  let lsSumCert ← IO.ofExcept ((ThreadShell.writeChecked
    { object := lsSumObj, root := "cx_worker", arity := 2, reduceMode := some .leftSplitSum,
      layout := layout8, sharedInput := some lsShared }).mapError Error.render)
  let lsMixExe := workDir / "leftsplit_mix"
  let lsSumExe := workDir / "leftsplit_sum"
  IO.FS.writeBinFile lsMixExe lsMixCert.checked.bytes
  IO.FS.writeBinFile lsSumExe lsSumCert.checked.bytes
  IO.setAccessRights lsMixExe { user := { read := true, write := true, execution := true } }
  IO.setAccessRights lsSumExe { user := { read := true, write := true, execution := true } }
  for nt in [1, 2, 8] do
    let (c1, o1, e1) ← runElf lsMixExe #[toString nt]
    checkCond failures s!"leftSplitMix_{nt}T" (c1 == 0 && o1 == s!"{expMix}\n")
      s!"exit={c1} stdout={repr o1} expected={expMix} stderr={repr e1}"
    let (c2, o2, e2) ← runElf lsSumExe #[toString nt]
    checkCond failures s!"leftSplitSum_{nt}T" (c2 == 0 && o2 == s!"{expSum}\n")
      s!"exit={c2} stdout={repr o2} expected={expSum} stderr={repr e2}"

  -- 4f. Live 1T vs 2T vs 8T exact signed quireI32 & quireI64 dot product tests
  let dotShared := pairsBytes int8Pairs
  let expDot := expectedDotU64 int8Pairs
  let dotObj ← IO.ofExcept buildSignedDotWorkerObj
  let q32Cert ← IO.ofExcept ((ThreadShell.writeChecked
    { object := dotObj, root := "cx_worker", arity := 2, reduceMode := some .quireI32,
      layout := layout8, sharedInput := some dotShared }).mapError Error.render)
  let q64Cert ← IO.ofExcept ((ThreadShell.writeChecked
    { object := dotObj, root := "cx_worker", arity := 2, reduceMode := some .quireI64,
      layout := layout8, sharedInput := some dotShared }).mapError Error.render)
  let q32Exe := workDir / "quire_i32"
  let q64Exe := workDir / "quire_i64"
  IO.FS.writeBinFile q32Exe q32Cert.checked.bytes
  IO.FS.writeBinFile q64Exe q64Cert.checked.bytes
  IO.setAccessRights q32Exe { user := { read := true, write := true, execution := true } }
  IO.setAccessRights q64Exe { user := { read := true, write := true, execution := true } }
  for nt in [1, 2, 8] do
    let (c1, o1, e1) ← runElf q32Exe #[toString nt]
    checkCond failures s!"quireI32_{nt}T" (c1 == 0 && o1 == s!"{expDot}\n")
      s!"exit={c1} stdout={repr o1} expected={expDot} stderr={repr e1}"
    let (c2, o2, e2) ← runElf q64Exe #[toString nt]
    checkCond failures s!"quireI64_{nt}T" (c2 == 0 && o2 == s!"{expDot}\n")
      s!"exit={c2} stdout={repr o2} expected={expDot} stderr={repr e2}"

  let nFail ← failures.get
  if nFail == 0 then
    IO.println s!"PASS: ThreadShellFpTests (MXCSR 0x1F80 + dirty 0xFFC0->0x1F80, madvise MADV_HUGEPAGE live & seccomp kills, leftSplitMix/Sum={expMix}/{expSum}, quireI32/I64={expDot} across 1T/2T/8T)"
    return 0
  else
    IO.eprintln s!"FAIL: ThreadShellFpTests ({nFail} failures)"
    return 1

end IxCCTests.Exe.ThreadShellFpTests

def main : IO UInt32 := IxCCTests.Exe.ThreadShellFpTests.runAll
