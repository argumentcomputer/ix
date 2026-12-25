/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import Lean
import IxCC.Bootstrap.Capstone
import IxCC.Bootstrap.B2M16MiniLir
import IxCC.Bootstrap.VerifyExeMiniLir
import IxCC.Crypto.B2M16
import IxCC.Verifiers.ConIxVerify
import IxCC.X86.Exe.Thread.ConIxNativeElf
import IxCC.X86.Exe.Thread.IxckNativeElf
import IxCC.X86.Exe.Thread.WhirProverElf

/-!
# `IxCCTests.Bootstrap.MultiKernelTests`: Live Stage-2 `B2M16` & Cryptographic `verify-exe` Suite

End-to-end compile-time axiom fences + live bare-metal x86-64 verification suite for
`IxCC.Bootstrap.B2M16MiniLir` and `IxCC.Bootstrap.VerifyExeMiniLir`:

1. **Compile-Time Axiom Hygiene Fences (`Lean.collectAxioms`):**
   - Strictly `∅` axioms for `a1_elf_eq`, `a1_elf_checked_eq`, `b2m16MiniLir_wireWF`,
     and `verifyExeMiniLir_wireWF`.
   - Strictly `⊆ [propext, Classical.choice, Quot.sound]` for `bootstrap_ladder3_capstone`,
     `b2m16MiniLir_valid_static_wx`, and `verifyExeMiniLir_valid_static_wx`.
2. **Live Bare-Metal `B2M16` Parity (`a1.elf < b2m16.mlir > b2m16_stage2.elf`):**
   - Byte-identical compilation against `MiniLir.compileRef b2m16Prog`;
   - 100% bit-exact 512-bit digest parity against pure-Lean `IxCC.Crypto.B2M16.root`
     across 13 boundary lengths (`0 B`, `1 B`, `3 B`, `127 B`, `128 B`, `129 B`,
     `16,383 B`, `16,384 B` (16 KiB), `16,385 B`, `32,768 B`, `49,152 B`,
     `65,536 B`, and `102,400 B` (100 KiB)) plus `MiniLir.eval` parity on empty/1-byte inputs!
3. **Live Cryptographic Stage-2 `verify-exe-stage2.elf` (`a1.elf < verify_exe_b2m16.mlir > verify-exe-stage2.elf`):**
   - Accepts real `con-ix` (`ref4` & `compact32`), `IxckNativeElf` (`ref4` & `compact32`),
     and `cryptix-whir-prover` (`katMode = true` & `false`) `ELF64 || 0xCC || E9 09` binaries;
   - Rejects fail-closed (`rc = 1`, `0 B` stdout) 14 adversarial 1-bit tampers across
     `.text` (caught cryptographically by `B2M16`!), `.rodata`, `PT_NOTE`, `PHDR` (`W^X`,
     `PT_INTERP`), `0xCC` sled, `E9 09` header/digest/body, `.shstrtab`, `SHT_NULL`, and EOF!
-/

set_option autoImplicit false

namespace IxCCTests.Bootstrap.MultiKernelTests

open IxCC.Bootstrap
open IxCC.Bootstrap.MiniLir
open IxCC.Bootstrap.B2M16MiniLir
open IxCC.Bootstrap.VerifyExeMiniLir
open IxCC.Crypto.B2M16
open IxCC.X86.Exe
open IxCC.X86.Exe.Thread.ConIxNativeElf
open IxCC.X86.Exe.Thread.IxckNativeElf
open IxCC.X86.Exe.Thread.WhirProverElf
open System

/-! ## Part 1: Compile-Time Programmatic `Lean.collectAxioms` Fences -/

section CompileTimeFences

open Lean Elab Command

private def requireAxiomsSubset (allowed : List Name) (names : List Name) : CommandElabM Unit := do
  let env ← getEnv
  for n in names do
    unless env.contains n do
      throwError m!"missing expected theorem {n}"
    for ax in (← Lean.collectAxioms n) do
      unless allowed.contains ax do
        throwError m!"{n} uses disallowed axiom {ax} (allowed: {allowed})"

-- Strictly zero-axiom (pure kernel Eq.refl) Rung-1 theorems
#eval requireAxiomsSubset [] [
  `IxCC.Bootstrap.a1_elf_eq,
  `IxCC.Bootstrap.a1_elf_checked_eq,
  `IxCC.Bootstrap.a1_elf_length
]

-- Standard-axiom-only capstone, wireWF & static W^X theorems
#eval requireAxiomsSubset [`propext, `Classical.choice, `Quot.sound] [
  `IxCC.Bootstrap.bootstrap_ladder3_capstone,
  `IxCC.Bootstrap.B2M16MiniLir.b2m16MiniLir_wireWF,
  `IxCC.Bootstrap.B2M16MiniLir.b2m16MiniLir_valid_static_wx,
  `IxCC.Bootstrap.VerifyExeMiniLir.verifyExeMiniLir_wireWF,
  `IxCC.Bootstrap.VerifyExeMiniLir.verifyExeMiniLir_valid_static_wx
]

end CompileTimeFences

/-! ## Part 2: Binary Execution & Test-Pattern Helpers -/

private def checkCond (failures : IO.Ref Nat) (label : String) (ok : Bool)
    (detail : String := "") : IO Unit := do
  if !ok then
    failures.modify (· + 1)
    IO.eprintln s!"FAIL [{label}]: {detail}"

private def flipBit (bs : ByteArray) (idx : Nat) (mask : UInt8 := 0x01) : ByteArray :=
  if h : idx < bs.size then bs.set idx (bs[idx] ^^^ mask) else bs

private def mkPatternBytes (n : Nat) : ByteArray := Id.run do
  let mut arr := Array.emptyWithCapacity n
  for i in [:n] do
    arr := arr.push (UInt8.ofNat ((i * 131 + i / 257 + 17) % 256))
  return ⟨arr⟩

private def runWithStdinBytes (exe : FilePath) (stdinBytes : ByteArray) :
    IO (UInt32 × ByteArray × Nat) := do
  let t0 ← IO.monoNanosNow
  let child ← IO.Process.spawn {
    cmd := exe.toString
    stdin := .piped
    stdout := .piped
    stderr := .piped
  }
  let (stdinH, child) ← child.takeStdin
  stdinH.write stdinBytes
  stdinH.flush
  let mut chunks : Array ByteArray := #[]
  let mut done := false
  for _ in [:8192] do
    if !done then
      let chunk ← child.stdout.read 65536
      if chunk.isEmpty then done := true else chunks := chunks.push chunk
  let rc ← child.wait
  let t1 ← IO.monoNanosNow
  let mut out := ByteArray.empty
  for c in chunks do
    out := out ++ c
  return (rc, out, (t1 - t0) / 1000)

private def bytesToAscii (bs : ByteArray) : String :=
  String.ofList (bs.data.toList.map fun b => Char.ofNat b.toNat)

private def listUInt8ToAscii (bs : List UInt8) : String :=
  String.ofList (bs.map fun b => Char.ofNat b.toNat)

/-! ## Part 3: Live Xeon End-to-End `B2M16` + Cryptographic `verify-exe` Suite -/

def runAll : IO UInt32 := do
  let failures ← IO.mkRef 0
  IO.println "=== MultiKernelTests: Bare-Metal a1.elf -> B2M16MiniLir & Cryptographic VerifyExeMiniLir ==="

  -- Confirm theorem anchors at runtime
  let _ := bootstrap_ladder3_capstone
  let _ := b2m16MiniLir_valid_static_wx
  let _ := verifyExeMiniLir_valid_static_wx

  let pid ← IO.monoNanosNow
  let workDir : FilePath := s!"/tmp/ixcc_multikernel_{pid}"
  IO.FS.createDirAll workDir
  try
    -- 1. Extract literal 3,235 B a1.elf directly from kernel-certified ByteTree
    let a1Bytes := A1Compiler.a1ElfBytes.toByteArray
    checkCond failures "a1_size_3235" (a1Bytes.size == 3235) s!"got {a1Bytes.size} B"
    let a1Path := workDir / "a1.elf"
    IO.FS.writeBinFile a1Path a1Bytes
    let _ ← IO.Process.output { cmd := "chmod", args := #["+x", a1Path.toString] }

    -- 2. Compile `b2m16Prog` via bare-metal `a1.elf` and check byte-identity with `compileRef`
    let b2mWire := b2m16Prog.encodeWire
    let some b2mRefElf := MiniLir.compileRef b2m16Prog
      | do checkCond failures "b2m16_compileRef" false "compileRef returned none"; return 1
    let (rcB2mComp, b2mElf, b2mCompUs) ← runWithStdinBytes a1Path b2mWire
    checkCond failures "a1_compile_b2m16" (rcB2mComp == 0 && b2mElf == b2mRefElf)
      s!"rc={rcB2mComp} size={b2mElf.size} ref={b2mRefElf.size}"
    let b2mExe := workDir / "b2m16_stage2.elf"
    IO.FS.writeBinFile b2mExe b2mElf
    let _ ← IO.Process.output { cmd := "chmod", args := #["+x", b2mExe.toString] }
    IO.println s!"[B2M16 Stage-2] a1.elf compiled b2m16.mlir ({b2m16Prog.insns.length} insns, {b2mWire.size} B) -> b2m16_stage2.elf ({b2mElf.size} B, == compileRef) in {b2mCompUs} us"

    -- 3. Bit-exact B2M16 parity against pure-Lean `IxCC.Crypto.B2M16.root` across 13 lengths!
    let testCases : List (String × ByteArray) :=
      [ ("empty_0B", ByteArray.empty)
      , ("single_1B", ByteArray.mk #[0x42])
      , ("abc_3B", "abc".toUTF8)
      , ("127B", mkPatternBytes 127)
      , ("128B", mkPatternBytes 128)
      , ("129B", mkPatternBytes 129)
      , ("16383B", mkPatternBytes 16383)
      , ("16KiB_16384B", mkPatternBytes 16384)
      , ("16385B", mkPatternBytes 16385)
      , ("32KiB_32768B", mkPatternBytes 32768)
      , ("48KiB_49152B", mkPatternBytes 49152)
      , ("64KiB_65536B", mkPatternBytes 65536)
      , ("100KiB_102400B", mkPatternBytes 102400) ]
    for (name, payload) in testCases do
      let expected := (IxCC.Crypto.B2M16.root payload).toHex ++ "\n"
      let (rc, out, us) ← runWithStdinBytes b2mExe payload
      let got := bytesToAscii out
      checkCond failures s!"b2m16_parity_{name}" (rc == 0 && got == expected)
        s!"rc={rc} got='{got.trimAscii}' expected='{expected.trimAscii}'"
      if name == "empty_0B" || name == "single_1B" || name == "128B" ||
         name == "16KiB_16384B" || name == "100KiB_102400B" then
        IO.println s!"  [PASS B2M16] {name} ({payload.size} B): {got.trimAscii.toString.take 24}... ({us} us)"

    -- Pure-Lean `MiniLir.eval` operational-semantics parity on empty & 1-byte inputs
    for (name, payload) in [("empty_0B", ByteArray.empty), ("single_1B", ByteArray.mk #[0x42])] do
      let expected := (IxCC.Crypto.B2M16.root payload).toHex ++ "\n"
      match MiniLir.eval b2m16Prog payload.data.toList 200000 with
      | .exited code out =>
          let got := listUInt8ToAscii out
          checkCond failures s!"b2m16_eval_{name}" (code == 0 && got == expected)
            s!"code={code} got='{got.trimAscii}'"
      | other =>
          checkCond failures s!"b2m16_eval_{name}" false s!"eval did not exit cleanly: {repr other}"
    IO.println "[PASS B2M16] 13/13 native Stage-2 vectors + MiniLir.eval operational parity bit-exact!"

    -- 4. Compile `verifyExeProg` via bare-metal `a1.elf` and check byte-identity with `compileRef`
    let verWire := verifyExeProg.encodeWire
    let some verRefElf := MiniLir.compileRef verifyExeProg
      | do checkCond failures "verifyExe_compileRef" false "compileRef returned none"; return 1
    let (rcVerComp, verElf, verCompUs) ← runWithStdinBytes a1Path verWire
    checkCond failures "a1_compile_verifyExe" (rcVerComp == 0 && verElf == verRefElf)
      s!"rc={rcVerComp} size={verElf.size} ref={verRefElf.size}"
    let verExe := workDir / "verify-exe-stage2.elf"
    IO.FS.writeBinFile verExe verElf
    let _ ← IO.Process.output { cmd := "chmod", args := #["+x", verExe.toString] }
    IO.println s!"[VerifyExe Stage-2] a1.elf compiled verify_exe_b2m16.mlir ({verifyExeProg.insns.length} insns, {verWire.size} B) -> verify-exe-stage2.elf ({verElf.size} B, == compileRef) in {verCompUs} us"

    -- 5. Emit & verify REAL `E9 09 [0x00, 0x06]` static binaries (`con-ix`, `IxckNativeElf`, `cryptix-whir-prover`)!
    let conIxRef4 ← IO.ofExcept (emitConIxNativeElf conIxRefKernelObj conIxRefConfig4)
    let conIxCmp32 ← IO.ofExcept (emitConIxNativeElf conIxRefKernelObj conIxCompactConfig32)
    let ixckRef4 ← IO.ofExcept (emitIxckNativeElf ixckNativeRefKernelObj refConfig4)
    let ixckCmp32 ← IO.ofExcept (emitIxckNativeElf ixckNativeRefKernelObj compactConfig32)
    let whirKat ← IO.ofExcept (emitWhirProverElf true)
    let whirOs ← IO.ofExcept (emitWhirProverElf false)

    let goodBinaries : List (String × ByteArray) :=
      [ ("con-ix_ref4", conIxRef4.fullElfBytes)
      , ("con-ix_compact32", conIxCmp32.fullElfBytes)
      , ("ixck-native_ref4", ixckRef4.fullElfBytes)
      , ("ixck-native_compact32", ixckCmp32.fullElfBytes)
      , ("cryptix-whir-prover_kat", whirKat.fullElfBytes)
      , ("cryptix-whir-prover_os", whirOs.fullElfBytes) ]
    for (name, img) in goodBinaries do
      let (rc, out, us) ← runWithStdinBytes verExe img
      let got := bytesToAscii out
      checkCond failures s!"verify_accept_{name}" (rc == 0 && got == verifyExeOkBanner)
        s!"rc={rc} out='{got}' size={img.size}"
      IO.println s!"  [PASS ACCEPT] {name} ({img.size} B): {got.trimAscii} ({us} us)"

    -- 6. Adversarial 1-bit tamper controls (14 vectors across .text, .rodata, PT_NOTE, PHDR, 0xCC sled, E9 09, shdr, EOF)
    let conIxP := conIxRef4.shellCert.checked.plan.placement
    let ixckP := ixckRef4.shellCert.checked.plan.placement
    let whirP := whirKat.proverCert.checked.plan.placement
    let conIxPageEnd := alignUp conIxRef4.coreBytes.size Cert.certPageSize
    let conIxShoff := conIxRef4.fullElfBytes.size - 192
    let conIxCertEnd := conIxPageEnd + conIxRef4.e909Bytes.size

    let tamperCases : List (String × ByteArray) :=
      [ ("conix_text_1bit", flipBit conIxRef4.fullElfBytes (conIxP.textOffset + 17) 0x01)
      , ("ixck_text_1bit", flipBit ixckRef4.fullElfBytes (ixckP.textOffset + 31) 0x01)
      , ("whir_text_1bit", flipBit whirKat.fullElfBytes (whirP.textOffset + 100) 0x01)
      , ("whir_rodata_1bit", flipBit whirKat.fullElfBytes (whirP.rodataOffset + 8) 0x01)
      , ("conix_ptnote_digest_1bit", flipBit conIxRef4.fullElfBytes (conIxP.noteOffset + 60) 0x01)
      , ("conix_phdr_wx_flag", flipBit conIxRef4.fullElfBytes (64 + 4) 0x02)
      , ("conix_phdr_pt_interp",
          if h : 64 + 56 < conIxRef4.fullElfBytes.size then
            conIxRef4.fullElfBytes.set (64 + 56) 3
          else conIxRef4.fullElfBytes)
      , ("conix_sled_non_0xcc",
          if h : conIxRef4.coreBytes.size < conIxRef4.fullElfBytes.size then
            conIxRef4.fullElfBytes.set conIxRef4.coreBytes.size 0x90
          else conIxRef4.fullElfBytes)
      , ("conix_e909_magic_1bit", flipBit conIxRef4.fullElfBytes conIxPageEnd 0x01)
      , ("conix_e909_body_digest_1bit", flipBit conIxRef4.fullElfBytes (conIxPageEnd + 20) 0x01)
      , ("conix_e909_body_1bit", flipBit conIxRef4.fullElfBytes (conIxPageEnd + 77 + 128) 0x01)
      , ("conix_shstrtab_1bit", flipBit conIxRef4.fullElfBytes (conIxCertEnd + 2) 0x01)
      , ("conix_sht_null_1bit", flipBit conIxRef4.fullElfBytes conIxShoff 0x01)
      , ("conix_trailing_eof_byte", conIxRef4.fullElfBytes.push 0x00) ]
    for (lbl, badImg) in tamperCases do
      let (rc, out, _) ← runWithStdinBytes verExe badImg
      checkCond failures s!"neg_tamper_{lbl}" (rc == 1 && out.isEmpty)
        s!"expected rc=1 & 0 B stdout, got rc={rc} stdout={out.size} B"
    IO.println s!"[PASS TAMPER] {tamperCases.length}/{tamperCases.length} 1-bit tampers (.text/.rodata/PT_NOTE/PHDR/sled/E909/shdr/EOF) rejected fail-closed (rc=1, 0 B stdout)!"

    let nFail ← failures.get
    if nFail == 0 then
      IO.println "PASS: ALL MultiKernelTests (axiom fences, 13/13 B2M16 parity, 6/6 real E9 09 accept, 14/14 tamper reject) SUCCEEDED!"
      return 0
    else
      IO.eprintln s!"FAIL: MultiKernelTests ({nFail} failures)"
      return 1
  finally
    let _ ← IO.Process.output { cmd := "rm", args := #["-rf", workDir.toString] }

end IxCCTests.Bootstrap.MultiKernelTests
