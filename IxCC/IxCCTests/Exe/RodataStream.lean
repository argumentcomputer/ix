import IxCC.X86.Exe.ValidateK
import IxCC.X86.Exe.StreamShell
import IxCC.X86.ELF
import IxCCTests.Exe.Run

/-!
# Proved `.rodata` Placement & Streaming `ByteArray` I/O Shell Tests (`IxCCTests.Exe.RodataStream`)

Verifies:
1. **Standalone `.rodata` placement & validation (`X86.Exe.{writeChecked, writeCheckedK}`):**
   - An ELF64 object carrying non-empty `.rodata` (32-byte compiled-in anchor/VK digest) is
     accepted by both `writeChecked` and `writeCheckedK`, emits 6 program headers with
     `PT_LOAD[1]` strictly `PF_R` (`flags = 4`) at fixed `rodataBase = 0x08000000` and
     4 KiB-aligned `rodataOffset`, and passes `checkWith` / `checkWithK` / `Shell.check`.
   - Mutating any `.rodata` byte, any zero-gap byte before `.rodata`, or `PT_LOAD[1]`'s flags
     (e.g. `PF_R` → `PF_RW` or `PF_RX`) is rejected by `checkWith` and `checkWithK`.
   - Live Linux execution (`--run`):
     - Reads the compiled-in `.rodata` word from `0x08000000` and prints `42` (exit 0).
     - Negative write-protection control: attempting to write to `0x08000000` traps with
       `SIGSEGV` (proving `PF_R` non-writability in the Linux kernel).
2. **Streaming `ByteArray` I/O shell (`X86.Exe.StreamShell`):**
   - `StreamLayout.check` accepts valid layouts and rejects invalid ones.
   - `StreamShell.writeChecked` certifies BOTH `.byteArray` echo and `.exitCode` `.rodata`-anchor
     verifier binaries (carrying `.rodata` + 3 RW segments = 7 PHDRs).
   - Live Linux execution (`--run`):
     - Echoes empty stdin, ASCII text, and 12,345-byte arbitrary binary stdin (with NULs)
       byte-for-byte identically to stdout (exit 0).
     - Rejects stdin exceeding `maxInput` (65 bytes with `maxInput = 64`) with exit 72.
     - `.rodata`-pinned anchor verifier compares stdin's first 8 bytes against compiled-in
       `.rodata` at `0x08000000`, exiting `0` on match and `1` on 1-bit tamper.
-/

namespace IxCCTests.Exe.RodataStream

open IxCC IxCC.X86 IxCC.X86.Exe IxCC.X86.Exe.StreamShell IxCCTests.Src IxCCTests.Corpus IxCCTests.Exe.Suite
open System

private def dummyProvenance : ELF.Provenance :=
  .ixir2 (IxCC.Ixon.Address.replicate 0x5a)

private def anchorRodata : ByteArray :=
  -- First 8 bytes: little-endian 42 (0x2a); remaining 24 bytes: recognizable VK digest pattern
  ⟨(le64 42 ++ (List.range 24).map fun i => UInt8.ofNat (0xa0 + i)).toArray⟩

private def movI (r : GPR) (v : Nat) : X86.Instr :=
  X86.Instr.mov .w64 r (.imm (UInt64.ofNat v))

private def movR (d s : GPR) : X86.Instr :=
  X86.Instr.mov .w64 d (.reg s)

private def addr (b : GPR) (disp : Nat := 0) : MemAddr :=
  { base := some b, index := none, scale := .one, displacement := UInt32.ofNat disp }

private def ld (d : GPR) (a : MemAddr) : X86.Instr :=
  X86.Instr.load .w64 d a

private def st (a : MemAddr) (s : GPR) : X86.Instr :=
  X86.Instr.store .w64 a s

/-- Build a minimal ELF64 object with `cx_init` (block 0), `cx_rodata_read` (block 1: reads
64-bit word at `rodataBase`, returns tagged Nat `2*w + 1`), and `cx_rodata_write` (block 2:
attempts to store into `rodataBase`, which must fault with SIGSEGV under `PF_R`). -/
private def buildRodataObject : Except String ByteArray := do
  let prog : X86.Program := {
    entry := 0
    blocks := #[
      -- 0: cx_init -> rax := 0, ret
      { instructions := #[movI .rax 0]
        terminator := .ret },
      -- 1: cx_rodata_read -> rdx := (*(uint64_t*)rodataBase << 1) | 1, rax := 0, ret
      { instructions := #[
          movI .rcx rodataBase,
          ld .rdx (addr .rcx 0),
          .op { mn := .shl, w := .w64, form := .MI } [.reg .rdx, .imm 1],
          X86.Instr.alu .or .w64 .rdx (.imm 1),
          movI .rax 0]
        terminator := .ret },
      -- 2: cx_rodata_write -> *(uint64_t*)rodataBase := 99 (must SIGSEGV!)
      { instructions := #[
          movI .rcx rodataBase,
          movI .rax 99,
          st (addr .rcx 0) .rax,
          movI .rdx 1,
          movI .rax 0]
        terminator := .ret }
    ]
  }
  let encoded ← (X86.Encode.Program.encode prog).mapError fun e => s!"encode failed: {repr e}"
  let obj ← (ELF.write {
    encoded
    entryBlock := 0
    exportName := "cx_init"
    exports := [("cx_rodata_read", 1), ("cx_rodata_write", 2)]
    provenance := dummyProvenance
    rodata := some anchorRodata
    rodataExports := [{ name := "cx_vk_anchor", offset := 0, size := anchorRodata.size }]
  }).mapError fun e => s!"ELF.write failed: {repr e}"
  pure obj

/-- Build an ELF64 object with `.rodata` (`anchorRodata`) and two streaming `ByteArray` roots:
- `cx_echo`: returns the input DR3 `ByteArray` pointer (`rdx := rsi`, `rax := 0`) unchanged.
- `cx_check_anchor`: requires `len >= 8` and `*(uint64_t*)(input + 24) == *(uint64_t*)rodataBase`;
  returns tagged `0` (`rdx = 1`) on match, tagged `1` (`rdx = 3`) on mismatch. -/
private def buildStreamObject : Except String ByteArray := do
  let prog : X86.Program := {
    entry := 0
    blocks := #[
      -- 0: cx_init
      { instructions := #[movI .rax 0]
        terminator := .ret },
      -- 1: cx_echo(region=rdi, inputByteArray=rsi) -> return rdx := rsi, rax := 0
      { instructions := #[movR .rdx .rsi, movI .rax 0]
        terminator := .ret },
      -- 2: cx_check_anchor: check len >= 8
      { instructions := #[ld .rcx (addr .rsi 8)]
        terminator := Terminator.compare { width := .w64, left := .rcx, right := .imm 8 }
          .unsignedLt 4 3 },
      -- 3: compare *(uint64_t*)(rsi + 24) against *(uint64_t*)rodataBase
      { instructions := #[
          ld .rcx (addr .rsi byteArrayPayloadOffset),
          movI .r8 rodataBase,
          ld .r9 (addr .r8 0)]
        terminator := Terminator.compare { width := .w64, left := .rcx, right := .reg .r9 }
          .eq 5 4 },
      -- 4: mismatch -> exit code 1 (tagged word 3)
      { instructions := #[movI .rdx 3, movI .rax 0]
        terminator := .ret },
      -- 5: match -> exit code 0 (tagged word 1)
      { instructions := #[movI .rdx 1, movI .rax 0]
        terminator := .ret }
    ]
  }
  let encoded ← (X86.Encode.Program.encode prog).mapError fun e => s!"encode failed: {repr e}"
  let obj ← (ELF.write {
    encoded
    entryBlock := 0
    exportName := "cx_init"
    exports := [("cx_echo", 1), ("cx_check_anchor", 2)]
    provenance := dummyProvenance
    rodata := some anchorRodata
    rodataExports := [{ name := "cx_vk_anchor", offset := 0, size := anchorRodata.size }]
  }).mapError fun e => s!"ELF.write failed: {repr e}"
  pure obj

/-- Build an adversarial uncertified `.o` object exercising `P2-1` `StreamShell` defense-in-depth
pointer guards (`(r12 & 7) == 0`, `r12 ≥ regionStart`, `r12 + 24 + len ≤ segEnd`):
- `cx_bad_align`: returns `rdi + 2` (even, passes `& 1 == 0`, fails 8-byte `& 7 == 0` -> exit 71).
- `cx_bad_oob_lo`: returns `dataBase` (stack segment `< regionStart` -> exit 71).
- `cx_bad_len_ovf`: writes valid DR3 header at `rdi + 256` with `len = cap = 0xFFFFFFFFFFFFFFF0`
  (64-bit wraparound `r12 + 24 + len` -> exit 71).
- `cx_bad_len_hi`: writes valid DR3 header at `rdi + 256` with `len = cap = 0x20000` (> 64 KiB
  `regionArea` -> exit 71).
- `cx_good_heap`: writes valid DR3 `ByteArray` `"OK"` at `rdi + 256` (8-aligned, in heap) -> exit 0. -/
private def buildP21DefenseObject : Except String ByteArray := do
  let prog : X86.Program := {
    entry := 0
    blocks := #[
      -- 0: cx_init
      { instructions := #[movI .rax 0], terminator := .ret },
      -- 1: cx_bad_align -> rdx := rdi + 2
      { instructions := #[
          X86.Instr.lea .rdx (addr .rdi 2),
          movI .rax 0],
        terminator := .ret },
      -- 2: cx_bad_oob_lo -> rdx := dataBase
      { instructions := #[
          movI .rdx dataBase,
          movI .rax 0],
        terminator := .ret },
      -- 3: cx_bad_len_ovf -> header at rdi+256 with len = cap = 0xFFFFFFFFFFFFFFF0
      { instructions := #[
          X86.Instr.lea .rdx (addr .rdi 256),
          movI .rcx immortalByteArrayHeader, st (addr .rdx 0) .rcx,
          movI .rcx 0xFFFFFFFFFFFFFFF0, st (addr .rdx 8) .rcx, st (addr .rdx 16) .rcx,
          movI .rax 0],
        terminator := .ret },
      -- 4: cx_bad_len_hi -> header at rdi+256 with len = cap = 0x20000 (> 64 KiB region)
      { instructions := #[
          X86.Instr.lea .rdx (addr .rdi 256),
          movI .rcx immortalByteArrayHeader, st (addr .rdx 0) .rcx,
          movI .rcx 0x20000, st (addr .rdx 8) .rcx, st (addr .rdx 16) .rcx,
          movI .rax 0],
        terminator := .ret },
      -- 5: cx_good_heap -> valid DR3 ByteArray "OK" at rdi+256
      { instructions := #[
          X86.Instr.lea .rdx (addr .rdi 256),
          movI .rcx immortalByteArrayHeader, st (addr .rdx 0) .rcx,
          movI .rcx 2, st (addr .rdx 8) .rcx, st (addr .rdx 16) .rcx,
          movI .rcx 0x4B4F, st (addr .rdx 24) .rcx,
          movI .rax 0],
        terminator := .ret }
    ]
  }
  let encoded ← (X86.Encode.Program.encode prog).mapError fun e => s!"encode p21 failed: {repr e}"
  let obj ← (ELF.write {
    encoded
    entryBlock := 0
    exportName := "cx_init"
    exports := [
      ("cx_bad_align", 1),
      ("cx_bad_oob_lo", 2),
      ("cx_bad_len_ovf", 3),
      ("cx_bad_len_hi", 4),
      ("cx_good_heap", 5)
    ]
    provenance := dummyProvenance
  }).mapError fun e => s!"ELF.write p21 failed: {repr e}"
  pure obj

private def flipByte (bs : ByteArray) (i : Nat) : ByteArray :=
  if h : i < bs.size then
    bs.set i (bs[i] ^^^ 0xFF)
  else bs

private def runWithStdinBytes (exe : FilePath) (stdinBytes : ByteArray) : IO (UInt32 × ByteArray × String) := do
  let child ← IO.Process.spawn {
    cmd := exe.toString
    args := #[]
    stdin := .piped
    stdout := .piped
    stderr := .piped
  }
  let (stdin, child) ← child.takeStdin
  stdin.write stdinBytes
  stdin.flush
  drop stdin
  let stdoutTask ← IO.asTask (child.stdout.readBinToEnd)
  let stderrTask ← IO.asTask (child.stderr.readToEnd)
  let code ← child.wait
  let outBytes ← IO.ofExcept stdoutTask.get
  let errStr ← IO.ofExcept stderrTask.get
  pure (code, outBytes, errStr)
where
  drop {α : Type} (_ : α) : IO Unit := pure ()

def part : Part := fun a o work => do
  let mut lines : Array String := #[]
  -- 1. Proved `.rodata` ELF64 placement & validation
  let obj ← IO.ofExcept buildRodataObject
  let input : X86.Exe.Input := {
    object := obj
    root := "cx_rodata_read"
    arity := 0
    result := .nat
    layout := {}
  }
  let ce ← match X86.Exe.writeChecked input with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"writeChecked(.rodata) failed: {e.render}")
  let ceK ← match X86.Exe.writeCheckedK input with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"writeCheckedK(.rodata) failed: {e.render}")
  expect a (ce.bytes == ceK.bytes) "writeChecked and writeCheckedK agree on .rodata object"
  expect a ce.plan.placement.hasRodata "placement marks hasRodata = true"
  expect a (ce.plan.placement.rodataSize == anchorRodata.size) "placement rodataSize matches"
  expect a (ce.plan.placement.rodataOffset % 0x1000 == 0) "rodataOffset is 4 KiB page-aligned"
  expect a (ce.plan.placement.dataOffset % 0x1000 == 0) "dataOffset is 4 KiB page-aligned (zero tail-page overlap with shell data/code)"
  expect a (X86.Exe.checkWith input ce.plan ce.bytes) "checkWith accepts .rodata exe"
  expect a (X86.Exe.checkWithK input ce.plan ce.bytes) "checkWithK accepts .rodata exe"

  -- Inspect parsed program headers: 6 PHDRs, PT_LOAD[1] is strictly PF_R at rodataBase
  match X86.Exe.Read.parse ce.bytes with
  | none => throw (IO.userError "Read.parse failed on .rodata exe")
  | some view =>
    expect a (view.programs.length == 6) s!"expected 6 program headers, got {view.programs.length}"
    match view.programs[1]? with
    | none => throw (IO.userError "missing PT_LOAD[1] for .rodata")
    | some ph1 =>
      expect a (ph1.kind == 1) "PT_LOAD[1] kind == PT_LOAD (1)"
      expect a (ph1.flags == 4) "PT_LOAD[1] flags == PF_R (4, non-writable, non-executable)"
      expect a (ph1.offset == ce.plan.placement.rodataOffset) "PT_LOAD[1] offset matches"
      expect a (ph1.address == rodataBase) "PT_LOAD[1] vaddr == rodataBase (0x08000000)"
      expect a (ph1.fileSize == anchorRodata.size && ph1.memorySize == anchorRodata.size)
        "PT_LOAD[1] filesz/memsz match .rodata size"

  -- Mutation controls: tampering with .rodata byte, zero-gap byte, or PT_LOAD[1] flags fails closed
  let roOff := ce.plan.placement.rodataOffset
  expect a (!X86.Exe.checkWith input ce.plan (flipByte ce.bytes roOff))
    "checkWith rejects mutated .rodata byte 0"
  expect a (!X86.Exe.checkWithK input ce.plan (flipByte ce.bytes (roOff + 15)))
    "checkWithK rejects mutated .rodata byte 15"
  if ce.plan.placement.textOffset + ce.plan.placement.textSize < roOff then
    expect a (!X86.Exe.checkWith input ce.plan (flipByte ce.bytes (roOff - 1)))
      "checkWith rejects nonzero byte in gap before .rodata"
  -- PT_LOAD[1] flags are at offset 64 + 56 + 4 = 124
  expect a (!X86.Exe.checkWith input ce.plan (flipByte ce.bytes 124))
    "checkWith rejects mutated PT_LOAD[1] flags (PF_R tamper)"

  -- 2. StreamLayout & StreamShell structural validation
  expect a ({} : StreamLayout).check "default StreamLayout passes check"
  expect a (!({ stack := 8193 } : StreamLayout).check) "unaligned stack rejected"
  expect a (!({ maxInput := 0 } : StreamLayout).check) "zero maxInput rejected"

  let streamObj ← IO.ofExcept buildStreamObject
  let smallLayout : StreamLayout := { stack := 65536, region := 65536, maxInput := 65536 }
  let tinyLayout : StreamLayout := { stack := 65536, region := 65536, maxInput := 64 }
  let echoCe ← match StreamShell.writeChecked smallLayout .byteArray "cx_echo" streamObj with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"StreamShell.writeChecked(echo) failed: {e.render}")
  let echoTinyCe ← match StreamShell.writeChecked tinyLayout .byteArray "cx_echo" streamObj with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"StreamShell.writeChecked(echo-tiny) failed: {e.render}")
  let anchorCe ← match StreamShell.writeChecked smallLayout .exitCode "cx_check_anchor" streamObj with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"StreamShell.writeChecked(anchor) failed: {e.render}")
  expect a (echoCe.checked.plan.placement.hasRodata) "streaming echo exe carries .rodata"
  match X86.Exe.Read.parse echoCe.checked.bytes with
  | none => throw (IO.userError "Read.parse failed on streaming exe")
  | some view =>
    -- file + .rodata + stack + region + ioBuf + note + GNU_STACK = 7 PHDRs
    expect a (view.programs.length == 7) s!"expected 7 program headers, got {view.programs.length}"

  -- 3. Live x86-64 Linux execution (--run)
  if o.run then
    -- 3a. Live .rodata read
    let roReadPath := work / "rodata_read"
    IxCCTests.Exe.writeExe roReadPath ce.bytes
    let rRead ← IxCCTests.Exe.run roReadPath []
    expect a (rRead.code == 0 && rRead.stdout == "42\n" && rRead.stderr == "")
      s!"live .rodata read: expected 42, got code={rRead.code} stdout={repr rRead.stdout} stderr={repr rRead.stderr}"

    -- 3b. Live .rodata PF_R write-protection negative control (must SIGSEGV / non-zero)
    let writeInput : X86.Exe.Input := { input with root := "cx_rodata_write" }
    let writeCe ← match X86.Exe.writeChecked writeInput with
      | .ok c => pure c
      | .error e => throw (IO.userError s!"writeChecked(.rodata write) failed: {e.render}")
    let roWritePath := work / "rodata_write"
    IxCCTests.Exe.writeExe roWritePath writeCe.bytes
    let rWrite ← IxCCTests.Exe.run roWritePath []
    expect a (rWrite.code != 0)
      s!"live .rodata PF_R write-protection: expected SIGSEGV/nonzero, got exit {rWrite.code}"

    -- 3c. Live streaming ByteArray echo (empty, text, 12345B binary with NULs)
    let echoPath := work / "stream_echo"
    IxCCTests.Exe.writeExe echoPath echoCe.checked.bytes
    let bigBin : ByteArray := ⟨(List.range 12345).map (fun i => UInt8.ofNat (i % 256)) |>.toArray⟩
    for (label, payload) in [("empty", ByteArray.empty), ("ascii", "hello pure ixcc!\n".toUTF8), ("12345B binary", bigBin)] do
      let (code, outBytes, errStr) ← runWithStdinBytes echoPath payload
      expect a (code == 0 && outBytes == payload && errStr == "")
        s!"live stream echo ({label}): code={code} outSize={outBytes.size} expected={payload.size} err={repr errStr}"

    -- 3d. Live streaming overflow fail-closed check (65 bytes > maxInput 64 -> exit 72)
    let echoTinyPath := work / "stream_echo_tiny"
    IxCCTests.Exe.writeExe echoTinyPath echoTinyCe.checked.bytes
    let exact64 : ByteArray := ⟨Array.replicate 64 0x41⟩
    let over65 : ByteArray := ⟨Array.replicate 65 0x41⟩
    let (c64, o64, _) ← runWithStdinBytes echoTinyPath exact64
    expect a (c64 == 0 && o64 == exact64) s!"live stream exact maxInput (64B): code={c64}"
    let (c65, _, e65) ← runWithStdinBytes echoTinyPath over65
    expect a (c65 == 72 && !e65.isEmpty) s!"live stream overflow (65B > 64B): expected exit 72, got {c65}"

    -- 3e. Live .rodata-pinned streaming verifier (.exitCode mode)
    let anchorPath := work / "stream_anchor"
    IxCCTests.Exe.writeExe anchorPath anchorCe.checked.bytes
    let goodIn : ByteArray := ⟨(le64 42 ++ [1, 2, 3, 4]).toArray⟩
    let badIn : ByteArray := ⟨(le64 43 ++ [1, 2, 3, 4]).toArray⟩
    let (cg, _, eg) ← runWithStdinBytes anchorPath goodIn
    expect a (cg == 0 && eg == "") s!"live .rodata anchor verifier (match): expected 0, got {cg} err={repr eg}"
    let (cb, _, eb) ← runWithStdinBytes anchorPath badIn
    expect a (cb == 1 && eb == "") s!"live .rodata anchor verifier (tamper): expected 1, got {cb} err={repr eb}"

    -- 3f. Live P2-1 StreamShell defense-in-depth pointer alignment & arena-range controls
    let p21Obj ← IO.ofExcept buildP21DefenseObject
    for (lbl, sym) in [
        ("unaligned_ptr_mod8", "cx_bad_align"),
        ("below_regionStart", "cx_bad_oob_lo"),
        ("len_u64_wraparound", "cx_bad_len_ovf"),
        ("len_past_regionEnd", "cx_bad_len_hi")
      ] do
      let ceBad ← match StreamShell.writeChecked smallLayout .byteArray sym p21Obj with
        | .ok c => pure c
        | .error e => throw (IO.userError s!"StreamShell.writeChecked({sym}) failed: {e.render}")
      let badPath := work / s!"stream_p21_{lbl}"
      IxCCTests.Exe.writeExe badPath ceBad.checked.bytes
      let (rcBad, outBad, errBad) ← runWithStdinBytes badPath ByteArray.empty
      expect a (rcBad == 71 && outBad.isEmpty && !errBad.isEmpty)
        s!"live P2-1 {lbl}: expected exit 71 + 0B stdout, got code={rcBad} out={outBad.size}B err={repr errBad}"
    let ceGoodHeap ← match StreamShell.writeChecked smallLayout .byteArray "cx_good_heap" p21Obj with
      | .ok c => pure c
      | .error e => throw (IO.userError s!"StreamShell.writeChecked(cx_good_heap) failed: {e.render}")
    let goodHeapPath := work / "stream_p21_good_heap"
    IxCCTests.Exe.writeExe goodHeapPath ceGoodHeap.checked.bytes
    let (rcGh, outGh, errGh) ← runWithStdinBytes goodHeapPath ByteArray.empty
    expect a (rcGh == 0 && outGh == "OK".toUTF8 && errGh == "")
      s!"live P2-1 valid heap ByteArray: expected OK (rc=0), got code={rcGh} out={repr outGh} err={repr errGh}"
    lines := lines.push "live Linux x86-64: .rodata PF_R read + SIGSEGV write guard + ByteArray streaming echo/overflow/anchor + P2-1 alignment/arena guards OK"
  else
    lines := lines.push "live Linux x86-64 skipped (pass --run)"

  return lines

end IxCCTests.Exe.RodataStream
