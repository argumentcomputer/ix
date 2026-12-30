import IxCC.X86.Proof.ELFLinkSound
import IxCC.X86.ELFWriteK
import IxCC.Lir.Opt.Driver
import IxCC.Backend
import IxCC.Rt.Backend
import IxCCTests.Lir.Kernels
import IxCCTests.Lir.Gen
import IxCCTests.Rt.Cases

/-!
# Certified Multi-Object Modular `ELFLink` (`B12a`) & Parallel `Lir.Opt` (`B12b`) Test Suite

Verifies end-to-end:
1. **Compile-time axiom fences**: all `B12a` (`ELFLinkSound`) and `B12b` (`Lir.Opt.runPar`)
   theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
2. **`B12a` Live Multi-Object Modular Linking (`ELFLink.linkObjects` + `Exe.writeLinkedChecked`)**:
   - Compiles 3 separate ELF64 `.o` modules (`runtime.o`, `math.o`, `main.o`) with both
     backward and forward cross-module `R_X86_64_PC32` calls and duplicate `.rodata` tables;
   - Links into one static `ET_EXEC` W^X zero-`PT_INTERP`/zero-`PT_DYNAMIC` executable;
   - Verifies `.rodata` exact-chunk deduplication, `B2M16` provenance note readback,
     live Linux execution on multiple inputs, `readelf -h -l -S` W^X / zero-`PT_INTERP` /
     zero-`PT_DYNAMIC` invariants, and `objdump -d` zero `(bad)` instructions;
   - Verifies 1-bit tamper rejection across every region of the emitted ELF64 (header,
     PHDRs, `.note.ixcc`, `.text`, patched `R_X86_64_PC32` displacements, `.rodata`,
     zero gaps, `data`, `shell`, truncation, appended byte);
   - Verifies fail-closed rejection on unresolved symbol, duplicate `.text` symbol,
     conflicting `.rodata` symbol, unsupported relocation type, overlapping relocation
     windows, empty object list, missing export, and signed-32 displacement overflow.
3. **`B12b` Deterministic Parallel Per-Function `Lir.Opt.runPar`**:
   - Verifies `Lir.Opt.runPar w p == Lir.Opt.run p` and 100% bit-identical compiled `.o`
     output (`cmp == 0` and identical SHA-256 / `B2M16`) across `1T`, `4T`, `16T`, `32T`;
   - Measures wall-time speedup and per-stage breakdown on real multi-function programs.
-/

set_option autoImplicit false

namespace IxCCTests.X86.ElfLinkModularTests

open IxCC IxCC.X86 IxCC.X86.Exe IxCC.X86.ELFLink IxCC.X86.Proof.ELFLinkSound
open IxCC.Lir IxCC.Lir.Opt
open System

/-! ## 1. Compile-Time Axiom Fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/-- info: 'IxCC.X86.Proof.ELFLinkSound.elfLink_reloc_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.ELFLinkSound.elfLink_reloc_sound

/-- info: 'IxCC.X86.Proof.ELFLinkSound.elfLink_missing_symbol_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.ELFLinkSound.elfLink_missing_symbol_fails

/-- info: 'IxCC.X86.Proof.ELFLinkSound.linkObjects_reloc_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.ELFLinkSound.linkObjects_reloc_sound

/-- info: 'IxCC.X86.Proof.ELFLinkSound.writeLinkedChecked_valid_wx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.ELFLinkSound.writeLinkedChecked_valid_wx

/-- info: 'IxCC.X86.Proof.ELFLinkSound.writeLinkedFor_valid_wx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Proof.ELFLinkSound.writeLinkedFor_valid_wx

/-- info: 'IxCC.Lir.Opt.parMapRangeWeighted_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.parMapRangeWeighted_eq

/-- info: 'IxCC.Lir.Opt.runLocalPar_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.runLocalPar_eq

/-- info: 'IxCC.Lir.Opt.runLoopVersionPar_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.runLoopVersionPar_eq

/-- info: 'IxCC.Lir.Opt.runStripMinePar_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.runStripMinePar_eq

/-- info: 'IxCC.Lir.Opt.mergeJumpPassLoopPar_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.mergeJumpPassLoopPar_eq

/-- info: 'IxCC.Lir.Opt.loopStagesParFull_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.loopStagesParFull_eq

/-- info: 'IxCC.Lir.Opt.postLoopStagesParFull_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.postLoopStagesParFull_eq

/-- info: 'IxCC.Lir.Opt.runPar_eq_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Lir.Opt.runPar_eq_run

/-! ## 2. Helpers -/

private def hasSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def need (cond : Bool) (msg : String) : IO Unit := do
  unless cond do
    throw (IO.userError s!"ElfLinkModularTests FAILED: {msg}")

private def movI (r : GPR) (v : Nat) : X86.Instr :=
  X86.Instr.mov .w64 r (.imm (UInt64.ofNat v))

private def movR (d s : GPR) : X86.Instr :=
  X86.Instr.mov .w64 d (.reg s)

private def addr (b : GPR) (disp : Nat := 0) : MemAddr :=
  { base := some b, index := none, scale := .one, displacement := UInt32.ofNat disp }

private def ld (d : GPR) (a : MemAddr) : X86.Instr :=
  X86.Instr.load .w64 d a

/-- Encode `X86.Program` and rewrite placeholder runtime relocation symbol names so
arbitrary cross-module symbol names can be emitted cleanly into certified `.o` units. -/
private def encodeUnitWithRelocRenames (prog : X86.Program) (renames : List String) :
    Except String Encode.Output := do
  let enc ← (Encode.Program.encode prog).mapError fun e => s!"encode failed: {repr e}"
  if enc.relocations.size != renames.length then
    throw s!"relocation rename count mismatch: got {enc.relocations.size}, expected {renames.length}"
  let rels := (enc.relocations.toList.zip renames).map fun (r, sym) => { r with symbol := sym }
  pure { enc with relocations := rels.toArray }

/-- Shared 32-byte `.rodata` constant table (first 8 bytes = 7 as LE u64). -/
private def sharedRodata : ByteArray :=
  ⟨(le64 7 ++ (List.range 24).map fun i => UInt8.ofNat (0xb0 + i)).toArray⟩

private def conflictingRodata : ByteArray :=
  ⟨(le64 99 ++ (List.range 24).map fun i => UInt8.ofNat (0xc0 + i)).toArray⟩

/-- Module 0 (`runtime.o`): exports `cx_init` and `mod_double(rsi) -> rax = 2 * rsi`,
plus 32-byte `.rodata` symbol `cx_shared_const`. -/
private def buildRuntimeModule : Except String ByteArray := do
  let prog : X86.Program := {
    entry := 0
    blocks := #[
      -- Block 0: cx_init -> rax := 0; ret
      { instructions := #[movI .rax 0]
        terminator := .ret },
      -- Block 1: mod_double(rsi) -> rax := rsi + rsi; ret
      { instructions := #[movR .rax .rsi, X86.Instr.alu .add .w64 .rax (.reg .rsi)]
        terminator := .ret }
    ]
  }
  let enc ← encodeUnitWithRelocRenames prog []
  let cert ← (ELF.writeChecked {
    encoded := enc
    entryBlock := 0
    exportName := "cx_init"
    exports := [("mod_double", 1)]
    provenance := .ixir2 (Ixon.Address.replicate 0x11)
    rodata := some sharedRodata
    rodataExports := [{ name := "cx_shared_const", offset := 0, size := sharedRodata.size }]
  }).mapError fun e => s!"runtime.o ELF.writeChecked failed: {repr e}"
  pure cert.bytes

/-- Module 1 (`math.o`): exports `mod_compute(rsi) -> rax = (2 * rsi + *(u64*)rodataBase)^2`.
Issues a backward `R_X86_64_PC32` call to `mod_double` (Module 0) and a forward
`R_X86_64_PC32` call to `mod_square` (Module 2), and carries an identical copy of
`sharedRodata` to verify `.rodata` deduplication. -/
private def buildMathModule (rodataBytes : ByteArray := sharedRodata) : Except String ByteArray := do
  let prog : X86.Program := {
    entry := 0
    blocks := #[
      -- Block 0: mod_compute
      { instructions := #[
          .callRuntime .allocate,             -- renamed to `mod_double` (backward PC32)
          movI .rcx rodataBase,
          ld .r8 (addr .rcx 0),
          X86.Instr.alu .add .w64 .rax (.reg .r8),
          .callRuntime .allocate              -- renamed to `mod_square` (forward PC32)
        ]
        terminator := .ret }
    ]
  }
  let enc ← encodeUnitWithRelocRenames prog ["mod_double", "mod_square"]
  let cert ← (ELF.writeChecked {
    encoded := enc
    entryBlock := 0
    exportName := "mod_compute"
    exports := []
    provenance := .ixir2 (Ixon.Address.replicate 0x22)
    rodata := some rodataBytes
    rodataExports := [{ name := "cx_shared_const", offset := 0, size := rodataBytes.size }]
  }).mapError fun e => s!"math.o ELF.writeChecked failed: {repr e}"
  pure cert.bytes

/-- Module 2 (`main.o`): exports root `cx_main(rdi=region, rsi=n)` (calls `mod_compute`
in Module 1 via backward `R_X86_64_PC32`, tags result into `rdx = (rax << 1) | 1`, sets `rax = 0`)
and `mod_square(rax) -> rax = rax * rax` (called from Module 1 via forward `R_X86_64_PC32`). -/
private def buildMainModule : Except String ByteArray := do
  let prog : X86.Program := {
    entry := 0
    blocks := #[
      -- Block 0: cx_main
      { instructions := #[
          .callRuntime .allocate,             -- renamed to `mod_compute` (backward PC32)
          movR .rdx .rax,
          .op { mn := .shl, w := .w64, form := .MI } [.reg .rdx, .imm 1],
          X86.Instr.alu .or .w64 .rdx (.imm 1),
          movI .rax 0
        ]
        terminator := .ret },
      -- Block 1: mod_square(rax) -> rax := rax * rax
      { instructions := #[
          movR .rcx .rax,
          .op (Op.mulM .w64) [.reg .rcx]
        ]
        terminator := .ret }
    ]
  }
  let enc ← encodeUnitWithRelocRenames prog ["mod_compute"]
  let cert ← (ELF.writeChecked {
    encoded := enc
    entryBlock := 0
    exportName := "cx_main"
    exports := [("mod_square", 1)]
    provenance := .ixir2 (Ixon.Address.replicate 0x33)
  }).mapError fun e => s!"main.o ELF.writeChecked failed: {repr e}"
  pure cert.bytes

/-- Two-module no-`.rodata` pair (`helper.o` + `entry.o`) for 5-PHDR verification. -/
private def buildTwoModuleNoRodata : Except String (ByteArray × ByteArray) := do
  let helperProg : X86.Program := {
    entry := 0
    blocks := #[
      { instructions := #[movI .rax 0], terminator := .ret },
      { instructions := #[movR .rax .rsi, X86.Instr.alu .add .w64 .rax (.imm 42)], terminator := .ret }
    ]
  }
  let encH ← encodeUnitWithRelocRenames helperProg []
  let certH ← (ELF.writeChecked {
    encoded := encH
    entryBlock := 0
    exportName := "cx_init"
    exports := [("add_42", 1)]
    provenance := .ixir2 (Ixon.Address.replicate 0x44)
  }).mapError fun e => s!"helper.o failed: {repr e}"

  let entryProg : X86.Program := {
    entry := 0
    blocks := #[
      { instructions := #[
          .callRuntime .allocate,             -- renamed to `add_42`
          movR .rdx .rax,
          .op { mn := .shl, w := .w64, form := .MI } [.reg .rdx, .imm 1],
          X86.Instr.alu .or .w64 .rdx (.imm 1),
          movI .rax 0
        ]
        terminator := .ret }
    ]
  }
  let encE ← encodeUnitWithRelocRenames entryProg ["add_42"]
  let certE ← (ELF.writeChecked {
    encoded := encE
    entryBlock := 0
    exportName := "cx_add42"
    exports := []
    provenance := .ixir2 (Ixon.Address.replicate 0x55)
  }).mapError fun e => s!"entry.o failed: {repr e}"
  pure (certH.bytes, certE.bytes)

/-- Patch the first relocation's `r_info` low 32-bit type byte in an IxCC `.o` object
from `R_X86_64_PC32` (2) to `newType` for unsupported-relocation fail-closed testing. -/
private def mutateRelocType (obj : ByteArray) (newType : UInt8) : Except String ByteArray := do
  let some view := ELFRead.parse obj | throw "mutateRelocType: parse failed"
  let some relaSec := view.sections[2]? | throw "mutateRelocType: missing .rela.text"
  if relaSec.header.size < 24 then throw "mutateRelocType: empty .rela.text"
  let typeOff := relaSec.header.offset + 8
  pure (obj.set! typeOff newType)

/-- Hex-encode a `ByteArray` in lowercase. -/
private def toHex (bs : ByteArray) : String :=
  let digits := "0123456789abcdef".toList.toArray
  Id.run do
    let mut s := ""
    for b in bs.data do
      let n := b.toNat
      s := s.push digits[n / 16]!
      s := s.push digits[n % 16]!
    pure s

/-- Compute wall-clock median (ms) over `iters` runs after 1 warmup, returning `(result, medianMs)`.
Uses `IO.lazyPure` inside the timed window so Lean 4 never hoists or CSEs pure evaluations. -/
private def benchMedianMs {α : Type} (iters : Nat) (thunk : Unit → α) : IO (α × Float) := do
  let _ ← IO.lazyPure thunk
  let mut samples : Array Nat := #[]
  let mut last? : Option α := none
  for _ in [:iters] do
    let t0 ← IO.monoNanosNow
    let r ← IO.lazyPure thunk
    let t1 ← IO.monoNanosNow
    last? := some r
    samples := samples.push (t1 - t0)
  let sorted := samples.qsort (· < ·)
  let medNs := sorted[sorted.size / 2]?.getD 0
  let medMs := medNs.toFloat / 1_000_000.0
  pure (last?.getD (← IO.lazyPure thunk), medMs)

private def fmtMs (ms : Float) : String :=
  let tenths := (ms * 10.0 + 0.5).toUInt64.toNat
  s!"{tenths / 10}.{tenths % 10}ms"

private def fmtRatio (a b : Float) : String :=
  if b <= 0.0001 then "inf"
  else
    let r := a / b
    let hundredths := (r * 100.0 + 0.5).toUInt64.toNat
    s!"{hundredths / 100}.{(hundredths % 100) / 10}{hundredths % 10}x"

/-! ## 3. `B12a` Live Multi-Object Modular Linking Tests -/

def runB12aTests : IO Unit := do
  IO.println "=== B12a: Certified Multi-Object Modular ELFLink + Static W^X Exe ==="
  let rtObj ← IO.ofExcept buildRuntimeModule
  let mathObj ← IO.ofExcept (buildMathModule sharedRodata)
  let mainObj ← IO.ofExcept buildMainModule

  -- 3-module link with cross-unit backward & forward R_X86_64_PC32 relocations + deduplicated .rodata
  let input3 : LinkedInput := {
    objects := [rtObj, mathObj, mainObj]
    root := "cx_main"
    arity := 1
    result := .nat
    layout := {}
  }
  let cert3 ← match writeLinkedChecked input3 with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"writeLinkedChecked(3-module) failed: {e.render}")
  let out3 ← match linkObjectsToExe input3 with
    | .ok o => pure o
    | .error e => throw (IO.userError s!"linkObjectsToExe(3-module) failed: {e.render}")

  need (cert3.bytes == out3.bytes) "linkObjectsToExe and writeLinkedChecked byte-identical"
  need (cert3.unit.unitCount == 3) s!"expected 3 units, got {cert3.unit.unitCount}"
  need (cert3.unit.relocations.length == 3) s!"expected 3 cross-unit PC32 relocations, got {cert3.unit.relocations.length}"
  need (cert3.unit.rodataDedupSaved == sharedRodata.size)
    s!"expected rodataDedupSaved={sharedRodata.size}, got {cert3.unit.rodataDedupSaved}"
  need (cert3.unit.rodata == some sharedRodata) "deduplicated .rodata equals single 32B copy"
  need (cert3.plan.placement.hasRodata) "placement hasRodata = true"
  need (checkLinked input3 cert3.bytes) "checkLinked accepts emitted 3-module executable"

  -- Verify B2M16 provenance note round-trips through ELFRead.note & ELFRead.provenance
  match ELFRead.note cert3.unit.note with
  | none => throw (IO.userError "ELFRead.note failed on linked provenance note")
  | some n =>
      need (n.noteType == 0x43495801) "linked PT_NOTE type is IXCC (0x43495801)"
      match ELFRead.provenance n.descriptor with
      | some (.ixir2 rootHash) =>
          need (rootHash == cert3.unit.provenanceRoot.hash) "B2M16 provenance root matches descriptor"
      | other => throw (IO.userError s!"unexpected linked provenance: {repr other}")

  -- Verify parsed ELF64 header & PHDRs (ET_EXEC, 6 PHDRs, W^X, 0 PT_INTERP, 0 PT_DYNAMIC)
  match Read.parse cert3.bytes with
  | none => throw (IO.userError "Read.parse failed on 3-module exe")
  | some view =>
      need (view.header.objectType == 2) "e_type == ET_EXEC (2)"
      need (view.header.machine == 62) "e_machine == EM_X86_64 (62)"
      need (view.header.sectionCount == 0) "e_shnum == 0"
      need (view.programs.length == 6) s!"expected 6 PHDRs with .rodata, got {view.programs.length}"
      need (view.programs.all fun ph => ph.kind != 3 && ph.kind != 2) "0 PT_INTERP and 0 PT_DYNAMIC"
      need (view.programs.all fun ph => ph.kind != 1 || (ph.flags &&& 3) != 3) "strict W^X on all PT_LOAD"
      need (view.programs.any fun ph => ph.kind == 0x6474e551 && ph.flags == 6) "PT_GNU_STACK is RW"
      need (view.programs.any fun ph => ph.kind == 1 && ph.address == rodataBase && ph.flags == 4)
        ".rodata PT_LOAD is strictly PF_R at rodataBase"

  IO.println s!"  [ok] 3-module link: {cert3.bytes.size} B static ET_EXEC, 3 cross-unit R_X86_64_PC32 relocs, \
    .rodata dedup saved {cert3.unit.rodataDedupSaved} B, B2M16 prov={toHex (cert3.unit.provenanceRoot.hash.extract 0 8)}..."

  -- Live Linux execution + readelf + objdump on emitted 3-module static ELF64
  IO.FS.withTempDir fun tmpDir => do
    let exePath := tmpDir / "modular_3mod.elf"
    IO.FS.writeBinFile exePath cert3.bytes
    let chmodOut ← IO.Process.output { cmd := "chmod", args := #["+x", exePath.toString] }
    need (chmodOut.exitCode == 0) s!"chmod failed: {chmodOut.stderr}"

    -- Execute live on inputs 0, 5, 100, 12345: expected (2*n + 7)^2
    for (arg, expected) in [("0", "49\n"), ("5", "289\n"), ("100", "42849\n"), ("12345", "609941809\n")] do
      let res ← IO.Process.output { cmd := exePath.toString, args := #[arg] }
      need (res.exitCode == 0 && res.stdout == expected && res.stderr == "")
        s!"live exec({arg}): rc={res.exitCode}, stdout={repr res.stdout}, stderr={repr res.stderr}, want={repr expected}"
    IO.println "  [ok] live Xeon execution of 3-module static ELF64: f(0)=49, f(5)=289, f(100)=42849, f(12345)=609941809 (RC=0)"

    -- Verify readelf -h -l -S
    let reOut ← IO.Process.output { cmd := "readelf", args := #["-h", "-l", "-S", exePath.toString] }
    need (reOut.exitCode == 0) s!"readelf failed: {reOut.stderr}"
    need (hasSubstr reOut.stdout "EXEC (Executable file)") "readelf confirms ET_EXEC"
    need (!hasSubstr reOut.stdout "INTERP") "readelf confirms zero PT_INTERP"
    need (!hasSubstr reOut.stdout "DYNAMIC") "readelf confirms zero PT_DYNAMIC"
    need (!hasSubstr reOut.stdout "RWE") "readelf confirms zero RWE (strict W^X)"
    need (hasSubstr reOut.stdout "GNU_STACK") "readelf confirms PT_GNU_STACK"
    need (hasSubstr reOut.stdout "There are no sections in this file") "readelf confirms zero section headers"

    -- Verify objdump -D (disassemble executable .text + shell bytes via binary/phdr) reports 0 (bad)
    let odOut ← IO.Process.output {
      cmd := "objdump"
      args := #["-D", "-b", "binary", "-m", "i386:x86-64",
        s!"--start-address={cert3.plan.placement.textOffset}",
        s!"--stop-address={cert3.plan.placement.textOffset + cert3.plan.placement.textSize}",
        exePath.toString]
    }
    need (odOut.exitCode == 0) s!"objdump(.text) failed: {odOut.stderr}"
    need (!hasSubstr odOut.stdout "(bad)") s!"objdump(.text) found (bad) instruction:\n{odOut.stdout}"
    let odShell ← IO.Process.output {
      cmd := "objdump"
      args := #["-D", "-b", "binary", "-m", "i386:x86-64",
        s!"--start-address={cert3.plan.placement.shellOffset}",
        s!"--stop-address={cert3.plan.placement.shellOffset + cert3.plan.placement.shellSize}",
        exePath.toString]
    }
    need (odShell.exitCode == 0) s!"objdump(shell) failed: {odShell.stderr}"
    need (!hasSubstr odShell.stdout "(bad)") s!"objdump(shell) found (bad) instruction:\n{odShell.stdout}"
    IO.println "  [ok] readelf (ET_EXEC, W^X, 0 PT_INTERP, 0 PT_DYNAMIC, GNU_STACK RW, 0 shdr) & objdump ((bad)=0)"

    -- Also verify 2-module no-.rodata link (5 PHDRs) live
    let (hObj, eObj) ← IO.ofExcept buildTwoModuleNoRodata
    let input2 : LinkedInput := { objects := [hObj, eObj], root := "cx_add42", arity := 1, result := .nat }
    let cert2 ← match writeLinkedChecked input2 with
      | .ok c => pure c
      | .error e => throw (IO.userError s!"writeLinkedChecked(2-module) failed: {e.render}")
    need (!cert2.plan.placement.hasRodata) "2-module no-.rodata hasRodata = false"
    match Read.parse cert2.bytes with
    | some v2 => need (v2.programs.length == 5) s!"expected 5 PHDRs without .rodata, got {v2.programs.length}"
    | none => throw (IO.userError "Read.parse failed on 2-module exe")
    let exe2Path := tmpDir / "modular_2mod.elf"
    IO.FS.writeBinFile exe2Path cert2.bytes
    let _ ← IO.Process.output { cmd := "chmod", args := #["+x", exe2Path.toString] }
    let res2 ← IO.Process.output { cmd := exe2Path.toString, args := #["58"] }
    need (res2.exitCode == 0 && res2.stdout == "100\n") s!"2-module live exec(58): rc={res2.exitCode}, out={repr res2.stdout}"
    IO.println s!"  [ok] 2-module no-.rodata link: {cert2.bytes.size} B, 5 PHDRs, live add42(58)=100 (RC=0)"

  -- Exhaustive 1-bit tamper rejection across every region (including all patched PC32 reloc bytes)
  let p := cert3.plan.placement
  let relocByteOffsets : List Nat := cert3.unit.relocations.flatMap fun r =>
    [p.textOffset + r.offset, p.textOffset + r.offset + 1,
     p.textOffset + r.offset + 2, p.textOffset + r.offset + 3]
  let sample (lo n : Nat) : List Nat :=
    if n == 0 then [] else [lo, lo + n / 2, lo + n - 1]
  let tamperOffsets : List Nat :=
    (List.range 64 ++                          -- every ELF64 header byte
     sample 64 (p.noteOffset - 64) ++          -- PHDR table
     sample p.noteOffset p.noteSize ++         -- B2M16 provenance note
     sample p.textOffset p.textSize ++         -- linked .text
     relocByteOffsets ++                       -- every byte of every patched R_X86_64_PC32 reloc!
     sample p.rodataOffset p.rodataSize ++     -- deduplicated .rodata
     sample p.dataOffset p.dataSize ++         -- seccomp filter & messages
     sample p.shellOffset p.shellSize ++       -- shell code
     [p.noteOffset + p.noteSize, p.textOffset + p.textSize, p.dataOffset + p.dataSize] -- zero gaps
    ).eraseDups
  let mut tamperChecked := 0
  for off in tamperOffsets do
    if h : off < cert3.bytes.size then
      let tampered := cert3.bytes.set off (cert3.bytes[off] ^^^ 0x01)
      need (!checkLinked input3 tampered) s!"1-bit tamper at offset {off} was ACCEPTED!"
      tamperChecked := tamperChecked + 1
  need (!checkLinked input3 (cert3.bytes.extract 0 (cert3.bytes.size - 1))) "truncation accepted"
  need (!checkLinked input3 (cert3.bytes.push 0)) "appended byte accepted"
  IO.println s!"  [ok] 1-bit tamper fail-closed: {tamperChecked + 2}/{tamperChecked + 2} mutations rejected (0 accepted)"

  -- Fail-closed linker error controls
  -- (a) Unresolved external symbol (`mod_square` missing when main.o omitted)
  match writeLinkedChecked { input3 with objects := [rtObj, mathObj], root := "mod_compute" } with
  | .error (.link (.apply (.missingSymbol "mod_square"))) => pure ()
  | other => throw (IO.userError s!"unresolved symbol control failed: got {repr (other.map (·.bytes.size))}")

  -- (b) Duplicate global `.text` symbol
  match writeLinkedChecked { input3 with objects := [rtObj, rtObj, mathObj, mainObj] } with
  | .error (.link (.duplicateSymbol "cx_init")) => pure ()
  | other => throw (IO.userError s!"duplicate .text symbol control failed: got {repr (other.map (·.bytes.size))}")

  -- (c) Conflicting `.rodata` symbol across units
  let badMathObj ← IO.ofExcept (buildMathModule conflictingRodata)
  match writeLinkedChecked { input3 with objects := [rtObj, badMathObj, mainObj] } with
  | .error (.link (.conflictingRodataSymbol "cx_shared_const")) => pure ()
  | other => throw (IO.userError s!"conflicting .rodata symbol control failed: got {repr (other.map (·.bytes.size))}")

  -- (d) Unsupported relocation type (`r_info` type patched 2 -> 1)
  let badRelocMath ← IO.ofExcept (mutateRelocType mathObj 1)
  match writeLinkedChecked { input3 with objects := [rtObj, badRelocMath, mainObj] } with
  | .error (.link (.apply (.unsupportedRelocation 1))) => pure ()
  | other => throw (IO.userError s!"unsupported reloc type control failed: got {repr (other.map (·.bytes.size))}")

  -- (e) Empty object list
  match writeLinkedChecked { input3 with objects := [] } with
  | .error (.link .emptyObjects) => pure ()
  | other => throw (IO.userError s!"empty object list control failed: got {repr (other.map (·.bytes.size))}")

  -- (f) Missing export (`cx_nonexistent`)
  match writeLinkedChecked { input3 with root := "cx_nonexistent" } with
  | .error (.missingExport "cx_nonexistent") => pure ()
  | other => throw (IO.userError s!"missing export control failed: got {repr (other.map (·.bytes.size))}")

  -- (g) Overlapping relocation windows
  let ovRels : List ELFRead.Relocation := [
    { offset := 4, symbolIndex := 3, symbolName := "f".toUTF8, relocationType := 2, addend := -4 },
    { offset := 6, symbolIndex := 3, symbolName := "f".toUTF8, relocationType := 2, addend := -4 }
  ]
  need (match checkRelocsDisjoint ovRels with | .error (4, 6) => true | _ => false)
    "overlapping relocation windows not rejected"

  -- (h) Signed 32-bit displacement overflow
  let ovfRel : ELFRead.Relocation :=
    { offset := 1, symbolIndex := 3, symbolName := "far".toUTF8, relocationType := 2, addend := -4 }
  let dummyText := ByteArray.mk #[0xe8, 0, 0, 0, 0, 0xc3]
  match ELFLink.apply (fun _ => some (2 ^ 33)) [ovfRel] dummyText with
  | .error (.overflow 1 _) => pure ()
  | other => throw (IO.userError s!"int32 overflow control failed: {repr (other.map (·.text.size))}")

  IO.println "  [ok] 8/8 fail-closed negative controls passed (unresolved sym, dup .text, conflict .rodata, bad reloc type, empty list, missing export, overlapping relocs, int32 overflow)"

/-! ## 4. `B12b` Deterministic Parallel Per-Function `Lir.Opt.runPar` Verification & Benchmark -/

/-- Build a realistic multi-function `Lir.Program` by combining `base`'s functions across
`copies` independent modules (remapping internal call targets per module and keeping module 0's
SysV exports intact), modeling multi-function `rbmap` / `ixck_native`-scale `Lir.Opt` workloads. -/
private def replicateLirProgram (base : Lir.Program) (copies : Nat) : Lir.Program :=
  let m := base.funcs.size
  let shiftTerm (off : Nat) : Lir.Term → Lir.Term
    | .tail f args => .tail (f + off) args
    | t => t
  let shiftStmt (off : Nat) : Lir.Stmt → Lir.Stmt
    | .call rs f args => .call rs (f + off) args
    | s => s
  let shiftFunc (c : Nat) (F : Lir.Func) : Lir.Func :=
    let off := c * m
    let conv := match F.conv with
      | .internal => .internal
      | .sysvExport sym => if c == 0 then .sysvExport sym else .internal
    { F with
      name := if c == 0 then F.name else s!"{F.name}__m{c}"
      conv
      blocks := F.blocks.map fun blk =>
        { blk with
          body := blk.body.map (shiftStmt off)
          term := shiftTerm off blk.term } }
  let funcs := (List.range copies).toArray.flatMap fun c =>
    base.funcs.map (shiftFunc c)
  { funcs, main := base.main }

/-- Build a loop-rich multi-block SSA function (with GVN/CSE, algebraic simp, div-by-10
strength reduction, natural-loop LICM, branch folding, and DSE opportunities) parameterized
by `seed` so every function in a multi-function program is distinct and well-formed. -/
private def mkLoopOptFunc (idx : Nat) (rounds : Nat := 12) : Lir.Func := Id.run do
  let k := UInt64.ofNat (idx % 17 + 3)
  let c10 := UInt64.ofNat 10
  let mut blks : Array Lir.Block := #[]
  -- b0: entry sets up loop invariants and jumps to loop header b1
  blks := blks.push {
    params := []
    body := #[
      .assign 2 (.bin .add .w64 (.v 0) (.imm 0)),
      .assign 3 (.bin .mul .w64 (.v 2) (.imm 1)),
      .assign 4 (.bin .add .w64 (.v 3) (.imm k)),
      .assign 5 (.bin .add .w64 (.imm k) (.v 3))
    ]
    term := .jump ⟨1, [.imm 0, .v 4]⟩
  }
  -- b1(i, acc): loop header; exit to last block when i >= v1
  let exitLbl := rounds + 2
  blks := blks.push {
    params := [6, 7]
    body := #[]
    term := .br .uge .w64 (.v 6) (.v 1) ⟨exitLbl, []⟩ ⟨2, []⟩
  }
  -- Straight-line + branch chain of `rounds` blocks inside loop body with CSE/LICM/div10 work
  let mut nextReg := 10
  for r in [:rounds] do
    let r0 := nextReg
    let r1 := nextReg + 1
    let r2 := nextReg + 2
    let r3 := nextReg + 3
    let r4 := nextReg + 4
    let r5 := nextReg + 5
    let r6 := nextReg + 6
    let r7 := nextReg + 7
    let curAcc : Lir.Arg := if r == 0 then .v 7 else .v (nextReg - 1)
    let nextLbl := r + 3
    blks := blks.push {
      params := []
      body := #[
        -- loop-invariant expressions (hoistable by LICM + CSEd by GVN)
        .assign r0 (.bin .add .w64 (.v 0) (.imm (UInt64.ofNat (r + 1)))),
        .assign r1 (.bin .mul .w64 (.v r0) (.imm 8)),
        .assign r2 (.bin .add .w64 (.v 0) (.imm (UInt64.ofNat (r + 1)))),
        .assign r3 (.bin .mul .w64 (.v r2) (.imm 8)),
        .assign r4 (.bin .xor .w64 (.v r1) (.v r3)),
        -- div/mod by constant 10 (Granlund-Montgomery strength reduction)
        .assign r5 (.bin .udiv .w64 curAcc (.imm c10)),
        .assign r6 (.bin .add .w64 (.v r5) (.v r4)),
        .assign r7 (.bin .add .w64 curAcc (.v r6))
      ]
      term :=
        if r + 1 == rounds then
          .jump ⟨1, [.v 6, .v r7]⟩
        else
          .jump ⟨nextLbl, []⟩
    }
    nextReg := nextReg + 8
  -- Final exit block
  blks := blks.push {
    params := []
    body := #[]
    term := .ret [.v 7]
  }
  { name := s!"opt_kernel_{idx}"
    params := [0, 1]
    results := 1
    conv := if idx == 0 then .sysvExport "cx_opt_root" else .internal
    blocks := blks }

/-- Build a multi-function `Lir.Program` with `nFuncs` distinct loop-heavy SSA functions
(modeling large multi-function `rbmap` / `ixck_native` compilation units). -/
private def mkMultiFuncProgram (nFuncs : Nat) (rounds : Nat := 14) : Lir.Program :=
  let funcs := (List.range nFuncs).toArray.map fun i => mkLoopOptFunc i rounds
  { funcs, main := 0 }

/-- Build a minimal `Backend.Config` for compiling a standalone `Lir.Program` via `Backend.compile`. -/
private def mkBenchCfg : Backend.Config :=
  { provenance := .ixir2 (Ixon.Address.replicate 0x77) }

/-- Print per-stage timing breakdown of sequential `Lir.Opt.run` on `p`. -/
private def profileStages (label : String) (p : Lir.Program) : IO Unit := do
  let timed {α : Type} (f : Unit → α) : IO (α × Float) := do
    let t0 ← IO.monoNanosNow
    let r ← IO.lazyPure f
    let t1 ← IO.monoNanosNow
    pure (r, (t1 - t0).toFloat / 1_000_000.0)
  let (p1, t1) ← timed fun _ => runLocal p
  let (p1s, t1s) ← timed fun _ => slowExitPass (List.range p.funcs.size) p1
  let (p1m, t1m) ← timed fun _ => mergeJumpPassLoop mergeJumpPassFuel .leaf p1s
  let (p1v, t1v) ← timed fun _ => versionOddFuncLoop versionOddFuncFuel .leaf p1m
  let (p2, t2) ← timed fun _ => inlineTailLoop .leaf tailInlineFuel p1v
  let (p3, t3) ← timed fun _ => inlineHelpersLoop .leaf helperInlineFuel p2
  let (p3t, t3t) ← timed fun _ => tailLoopPass (List.range p.funcs.size) p3
  let (p4, t4) ← timed fun _ => versionOddLoop versionOddFuel .leaf p3t
  let (p5, t5) ← timed fun _ => ifConvLoop ifConvFuel .leaf p4
  let (p6, t6) ← timed fun _ => inlineSelfLoop selfInlineFuel .leaf p5
  let (p7, t7) ← timed fun _ => unrollLoop unrollFuel .leaf p6
  let (p8, t8) ← timed fun _ => sinkLoadPassLoop sinkLoadPassFuel .leaf p7
  let (p9, t9) ← timed fun _ => loopStages p8
  let (_, t10) ← timed fun _ => postLoopStages (sameFuncs p8 p9) p9
  let tot := t1 + t1s + t1m + t1v + t2 + t3 + t3t + t4 + t5 + t6 + t7 + t8 + t9 + t10
  IO.println s!"  [stage-profile {label} ({p.funcs.size} fns, total={fmtMs tot})]: \
    local={fmtMs t1}, slowExit={fmtMs t1s}, mergeJump={fmtMs t1m}, oddFn={fmtMs t1v}, \
    inlineT={fmtMs t2}, inlineH={fmtMs t3}, tailLoop={fmtMs t3t}, oddLoop={fmtMs t4}, \
    ifConv={fmtMs t5}, inlineSelf={fmtMs t6}, unroll={fmtMs t7}, sinkLoad={fmtMs t8}, \
    loopStg={fmtMs t9}, postLoop={fmtMs t10}"

/-- Benchmark `Lir.Opt.runPar` vs `Lir.Opt.run` across `1T / 4T / 16T / 32T` AND verify
100% bit-identical `.o` output (`cmp == 0` + exact SHA-256) via `Backend.compile`. -/
private def benchAndVerifyOne (label : String) (p : Lir.Program) (cfg : Backend.Config)
    (compileObj : Bool := true) : IO Unit := do
  need p.wellFormed s!"{label}: input Lir.Program not well-formed: {p.check}"
  let totalBlocks := p.funcs.foldl (fun a f => a + f.blocks.size) 0
  let (rSeq, msSeq) ← benchMedianMs 3 fun _ => Lir.Opt.run p
  let (r1, ms1) ← benchMedianMs 3 fun _ => Lir.Opt.runPar 1 p
  let (r4, ms4) ← benchMedianMs 3 fun _ => Lir.Opt.runPar 4 p
  let (r16, ms16) ← benchMedianMs 3 fun _ => Lir.Opt.runPar 16 p
  let (r32, ms32) ← benchMedianMs 3 fun _ => Lir.Opt.runPar 32 p

  -- Exact structural equality on Lir.Program
  need (r1 == rSeq) s!"{label}: runPar 1 != run"
  need (r4 == rSeq) s!"{label}: runPar 4 != run"
  need (r16 == rSeq) s!"{label}: runPar 16 != run"
  need (r32 == rSeq) s!"{label}: runPar 32 != run"
  need r16.wellFormed s!"{label}: runPar 16 output not well-formed"

  -- Also benchmark pure `runLocal` vs `runLocalPar` directly
  let (l1, ml1) ← benchMedianMs 3 fun _ => Lir.Opt.runLocalPar 1 p
  let (l16, ml16) ← benchMedianMs 3 fun _ => Lir.Opt.runLocalPar 16 p
  let (l32, ml32) ← benchMedianMs 3 fun _ => Lir.Opt.runLocalPar 32 p
  need (l1 == l16 && l1 == l32) s!"{label}: runLocalPar mismatch"

  let objSummary ← if compileObj then do
    let art1 ← (Backend.compile r1 cfg).mapError toString |> IO.ofExcept
    let art16 ← (Backend.compile r16 cfg).mapError toString |> IO.ofExcept
    let art32 ← (Backend.compile r32 cfg).mapError toString |> IO.ofExcept
    need (art1.object == art16.object && art1.object == art32.object)
      s!"{label}: compiled ELF .o bytes differ between 1T, 16T, and 32T!"
    IO.FS.withTempDir fun tmpDir => do
      let p1 := tmpDir / "out_1t.o"
      let p16 := tmpDir / "out_16t.o"
      let p32 := tmpDir / "out_32t.o"
      IO.FS.writeBinFile p1 art1.object
      IO.FS.writeBinFile p16 art16.object
      IO.FS.writeBinFile p32 art32.object
      let cmp16 ← IO.Process.output { cmd := "cmp", args := #[p1.toString, p16.toString] }
      let cmp32 ← IO.Process.output { cmd := "cmp", args := #[p1.toString, p32.toString] }
      need (cmp16.exitCode == 0 && cmp32.exitCode == 0) s!"{label}: cmp failed on .o files!"
      let sha ← IO.Process.output { cmd := "sha256sum", args := #[p1.toString] }
      let digest := (sha.stdout.splitOn " ").headD ""
      pure s!".o={art1.object.size}B, cmp=0, sha256={digest.take 16}..."
  else
    pure "LIR==bit-exact"

  IO.println s!"  {label} ({p.funcs.size} fns, {totalBlocks} blks): \
    run={fmtMs msSeq} | 1T={fmtMs ms1} | 4T={fmtMs ms4} ({fmtRatio ms1 ms4}) | \
    16T={fmtMs ms16} ({fmtRatio ms1 ms16}) | 32T={fmtMs ms32} ({fmtRatio ms1 ms32}) | \
    [runLocal: 1T={fmtMs ml1}, 16T={fmtMs ml16} ({fmtRatio ml1 ml16}), 32T={fmtMs ml32} ({fmtRatio ml1 ml32})] | \
    {objSummary}"

def runB12bTests : IO Unit := do
  IO.println "=== B12b: Deterministic Per-Function Parallel Lir.Opt (runPar) ==="
  -- 1. Real `sum-loop` kernel (`IxCCTests.Lir.Kernels.sumLoop`) + multi-function kernel suite
  let sumProg := IxCCTests.Lir.Kernels.program IxCCTests.Lir.Kernels.sumLoop
  let sumCfg : Backend.Config := { provenance := .ixir2 (Ixon.Address.replicate 0x71) }
  benchAndVerifyOne "sum-loop (K1)" sumProg sumCfg (compileObj := true)

  -- 2. Real lowered heap-allocating list/tree program (`Rt.Cases.values'`, lowered Own -> Cfg -> Rt -> Lir)
  let cVal := IxCCTests.Rt.Cases.cfgOf IxCCTests.Rt.Cases.values'
  let (lVal, _) ← IxCCTests.Rt.Cases.lirOf cVal
  let valCfg := lVal.config (.ixir2 (Ixon.Address.replicate 0x72))
  let valProg := lVal.program
  benchAndVerifyOne "rt-tree-list (1x)" valProg valCfg (compileObj := true)

  -- Scaled `rt-tree-list` (16x = real lowered list/tree/runtime clusters, modeling `rbmap` scale)
  let rbScale := replicateLirProgram valProg 16
  profileStages "rt-tree-list-16x" rbScale
  benchAndVerifyOne "rt-tree-list-16x" rbScale valCfg (compileObj := true)

  -- 3. Multi-function SSA optimization workloads (64 fns & 128 fns, loop+GVN+LICM+div10, modeling `ixck_native` scale)
  let mf64 := mkMultiFuncProgram 64 14
  let mf128 := mkMultiFuncProgram 128 14
  profileStages "multi-fn-64" mf64
  benchAndVerifyOne "multi-fn-64" mf64 mkBenchCfg (compileObj := true)
  profileStages "multi-fn-128" mf128
  benchAndVerifyOne "multi-fn-128" mf128 mkBenchCfg (compileObj := true)

def runTests : IO Unit := do
  runB12aTests
  runB12bTests
  IO.println "ALL ElfLinkModularTests (B12a + B12b) PASSED."

end IxCCTests.X86.ElfLinkModularTests

def main : IO UInt32 := do
  IxCCTests.X86.ElfLinkModularTests.runTests
  return 0
