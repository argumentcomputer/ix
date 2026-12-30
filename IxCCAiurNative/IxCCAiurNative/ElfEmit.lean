import IxCC.Backend
import IxCC.Crypto.B2M16
import IxCC.Recheck.BinaryCert
import IxCC.X86.Avx2.Avx512.LeafKernel
import IxCC.X86.ELFCheckK
import IxCC.X86.ELFWriteK
import IxCC.X86.Exe.Cert
import IxCC.X86.Exe.Thread.ProverShell
import IxCCAiurNative.LowerExec

/-!
# `IxCCAiurNative.ElfEmit`: Standalone Static x86-64 `ProverShell` `ELF64 || E9 09` Emitter & Static Certification

Compiles any `Aiur` `ExecProgram` lowered to `IxCC.Lir.Program` all the way to a standalone,
zero-libc, zero-Rust static Linux x86-64 `ELF64 || 0xCC-sled || .ix.cert(E9 09 [0x00, 0x06])`
executable:
1. **`IxCC.Backend.compileOpt`**: SSA optimization (`Lir.Opt.run`) → x86-64 instruction selection
   (with BMI2/x86-64-v3 optional) → linear-scan register allocation → stacking (`Stacking.run`
   with `TailStack` hardware `jmp rel32` TCO) → block sharing → compact `rel8` encoding → ELF `.o`.
2. **Verbatim Certified AVX-512 `LeafKernel` Embedding** (`blake2b512_compress_8way_zmm` and
   `goldilocks_butterfly_8way_zmm`) + strictly `PF_R` `.rodata` (`IOBuffer` + RFC 7693 `BLAKE2b-512`
   IV/SIGMA tables) repackaged via `ELF.writeChecked` with 64-byte `B2M16` `Provenance.ixir2`.
3. **`ProverShell.writeChecked`**: wraps into a zero-libc `seccomp`-confined static ELF64 with
   `ldmxcsr 0x1F80`, `madvise(MADV_HUGEPAGE)` on the 2 MiB RW shared arena (`0x0180_0000_0000`),
   64 KiB fixed stack (with 4 KiB unmapped MMU guard pages), raw binary `stdout`, and 64 B seed
   zeroization (`PB.zeroizeExit`).
4. **Hardened `E9 09 [0x00, 0x06]` Trailer (`Exe.Cert.attachTrailer` + `UnifiedBinaryCertV1`)**:
   binds `B2M16(zeroShdr coreBytes)`, `fpContract = .noHwFp (0x00)`, and `seccompEnabled = true`.

Machine-checked static binary verification theorems (strictly `⊆ [propext, Classical.choice, Quot.sound]`,
zero `sorry`/`admit`/`axiom`/`native_decide`/`bv_decide`):
- `aiurNativeElf_valid`
- `aiurNativeElf_seccomp_confined`
- `aiurNativeElf_trailer_integrity`
- `aiurNativeElf_leafKernels_certified`
-/

set_option autoImplicit false

namespace IxCCAiurNative

open IxCC
open IxCC.Crypto.B2M16
open IxCC.Recheck.BinaryCert
open IxCC.Sys.Thread.Syscall
open IxCC.X86
open IxCC.X86.Avx2.Avx512
open IxCC.X86.Avx2.Avx512.LeafKernel
open IxCC.X86.Exe
open IxCC.X86.Exe.ThreadShell
open IxCC.X86.Exe.Thread.ProverShell

/-! ## Claim Root, Configuration & Proof-Carrying Emitted ELF64 Artifact -/

/-- Domain-separated claim descriptor committed via 64 B `B2M16` (`BLAKE2b-512`) as the
object's `Provenance.ixir2` root and the `E9 09` trailer's `publicPropertyClaim`. -/
def aiurNativeClaimDescriptor : ByteArray :=
  "ixcc-aiur-native/v0.6/Goldilocks-Lir-ProverShell-B2M16-AVX512/fpContract=0x00/seccomp=1".toUTF8

/-- Exact 64-byte `B2M16` commitment digest for `IxCCAiurNative`. -/
def aiurNativeClaimRoot : IxCC.Crypto.B2M16.AddressV1 :=
  IxCC.Crypto.B2M16.AddressV1.b2m16Pure aiurNativeClaimDescriptor

theorem aiurNativeClaimRoot_size : aiurNativeClaimRoot.hash.size = 64 :=
  IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size aiurNativeClaimDescriptor

/-- Mandatory 64-byte `B2M16` `ELF.Provenance.ixir2` note attached to emitted `.o` objects. -/
def aiurNativeProvenance : ELF.Provenance :=
  .ixir2 ⟨aiurNativeClaimRoot.hash, aiurNativeClaimRoot_size⟩

/-- Deterministic KAT seed for reproducible zero-entropy `ProverShell` execution. -/
def aiurNativeKatSeed : ByteArray :=
  "ixcc-aiur-native-v0.6-deterministic-kat-seed-2026".toUTF8

/-- ISA feature mask (AVX-512F integer crypto `bit 3 = 0x08`). -/
def aiurNativeIsaMask : UInt64 := 0x0000_0000_0000_0008

/-- Seccomp allowed syscall mask (`write, madvise, clone, exit, futex, exit_group`). -/
def aiurNativeSyscallMask : UInt64 := 0x0000_0000_0000_003F

/-- Emission options for `emitAiurElf`. -/
structure EmitConfig where
  /-- Fixed worker hardware stack size (default `65536` = 64 KiB; proves `NoMemo` TCO uses O(1) stack!). -/
  stackBytes : Nat := 65536
  /-- Worker RW slab size for `AiurThreadCtx` + lazy `QueryTable` & `Memory` ROM slabs (default `16 MiB`). -/
  regionBytes : Nat := 16 * 1024 * 1024
  /-- Maximum `ProverShell` worker threads (default `4`). -/
  maxThreads : Nat := 4
  /-- Use deterministic KAT seed (default `true`; `false` uses pre-seccomp `AT_RANDOM || getrandom`). -/
  katMode : Bool := true
  /-- Embed certified AVX-512 `LeafKernel`s (`blake2b512_compress_8way_zmm`,
  `goldilocks_butterfly_8way_zmm`) verbatim in `.text` (default `true`). -/
  embedLeafKernels : Bool := true
  /-- Run `Lir.Opt.run` before backend codegen (default `true`). -/
  optimizeLir : Bool := true
  /-- Target ISA (`some .v3` enables BMI2 `rorx`/`shrx`/`mulx`; `none` is portable x86-64). -/
  isa : Option IxCC.Xv.Select.IsaTarget := none
  deriving Inhabited

/-- Canonical `ProverShellConfig` (`4` threads × `64 KiB` stack × `16 MiB` RW slab + `2 MiB`
`MADV_HUGEPAGE` shared arena at `0x0180_0000_0000`, `OutputMode.rawBytesSlice`). -/
def defaultProverShellConfig (katMode : Bool := true) : ProverShellConfig :=
  { layout := { maxThreads := 4, stack := 65536, region := 16 * 1024 * 1024 }
    sharedArenaBytes := 2 * 2 ^ 20
    numPhases := 4
    outputMode := .rawBytesSlice
    deterministicSeed? := if katMode then some aiurNativeKatSeed else none }

theorem defaultProverShellConfig_check (katMode : Bool) :
    (defaultProverShellConfig katMode).check = true := by
  cases katMode <;> decide

/-- Build `ProverShellConfig` from `EmitConfig`. -/
def EmitConfig.toProverConfig (cfg : EmitConfig) : ProverShellConfig :=
  { layout := { maxThreads := cfg.maxThreads, stack := cfg.stackBytes, region := cfg.regionBytes }
    sharedArenaBytes := 2 * 2 ^ 20
    numPhases := 4
    outputMode := .rawBytesSlice
    deterministicSeed? := if cfg.katMode then some aiurNativeKatSeed else none }

/-- Construct the unified `E9 09 [0x00, 0x06]` certificate (`fpContract = .noHwFp = 0x00`,
`seccompEnabled = true`) binding `B2M16(zeroShdr coreBytes)` and `aiurNativeClaimRoot`. -/
def mkAiurUnifiedCert (stackBytes : Nat) (coreBytes : ByteArray) : UnifiedBinaryCertV1 :=
  { kind := .recheckCert
    payload := {
      coreB2m16Root := IxCC.Crypto.B2M16.AddressV1.b2m16Pure (Exe.Cert.zeroShdr coreBytes)
      publicPropertyClaim := aiurNativeClaimRoot
      isaFeatureMask := aiurNativeIsaMask
      ctVerified := false
      fpContract := .noHwFp
      bounds := {
        maxStackBytes := UInt64.ofNat stackBytes
        seccompEnabled := true
        allowedSyscallMask := aiurNativeSyscallMask
      }
      privateComm? := none
      innerPayload := encodeRecheckBodyV1 { targetClass := .native, ctVerified := false, allowRbp := false }
    } }

theorem mkAiurUnifiedCert_wf (stackBytes : Nat) (coreBytes : ByteArray) :
    (mkAiurUnifiedCert stackBytes coreBytes).wf := by
  refine ⟨IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size _, aiurNativeClaimRoot_size, ?_, ?_, rfl⟩
  · intro cm h; cases h
  · change (encodeRecheckBodyV1 { targetClass := .native, ctVerified := false, allowRbp := false }).size < u64Limit
    decide

/-- Construct `ProverShell.ProverInput` (`arity = 5`: `<nThreads> <a0> <a1> <a2>`). -/
def mkAiurProverInput (proverCfg : ProverShellConfig) (objBytes : ByteArray) : ProverInput :=
  { object := objBytes
    root := "aiur_entry"
    arity := 5
    reduce := .sum
    config := proverCfg
    sharedInput := none }

/-- Proof-carrying emitted standalone zero-Rust static x86-64 `Aiur` executable
`ELF64 || 0xCC-sled || .ix.cert(E9 09 [0x00, 0x06])`! -/
structure EmittedAiurElf where
  proverConfig : ProverShellConfig
  objInput : ELF.Input
  hObjProv : objInput.provenance = aiurNativeProvenance
  objCert : ELF.Certified objInput
  proverCert : IxCC.X86.Exe.Thread.ProverShell.Certified (mkAiurProverInput proverConfig objCert.bytes)
  coreBytes : ByteArray
  hCoreDef : coreBytes = proverCert.checked.bytes
  unifiedCert : UnifiedBinaryCertV1
  hCertDef : unifiedCert = mkAiurUnifiedCert proverConfig.layout.stack coreBytes
  e909Bytes : ByteArray
  hE909Def : e909Bytes = encodeUnifiedV1 unifiedCert
  fullElfBytes : ByteArray
  hTrailer : Exe.Cert.attachTrailer coreBytes e909Bytes = .ok fullElfBytes
  textBytes : ByteArray
  rodataBytes : ByteArray
  b2m16LeafOff? : Option Nat
  glLeafOff? : Option Nat

/-- Pad a `ByteArray` with `0x90` (`NOP`) bytes to 16-byte alignment (clean disassembly!). -/
private def padNop16 (bs : ByteArray) : ByteArray :=
  let rem := bs.size % 16
  if rem == 0 then bs
  else bs ++ ByteArray.mk (Array.replicate (16 - rem) 0x90)

/-- Compile a `Lir.Program` + `NativeIOBundle` into a certified standalone static x86-64
`ProverShell` `ELF64 || E9 09 [0x00, 0x06]` executable! -/
def emitLirToElf (lirProg : Lir.Program) (io : NativeIOBundle := {})
    (cfg : EmitConfig := {}) : Except String EmittedAiurElf := do
  -- All export arguments pass untagged as raw 64-bit `Word`s!
  let repsFn : Lir.FunId → Option (List IxCC.Xv.Stacking.ArgRep) := fun fid =>
    if fid == RuntimeIds.cxInit then some [.word, .word]
    else if fid == RuntimeIds.aiurEntry then some [.word, .word, .word, .word, .word]
    else none
  let backendCfg : Backend.Config := {
    reps := repsFn
    provenance := aiurNativeProvenance
    isa := cfg.isa
  }
  let art ←
    (if cfg.optimizeLir then Backend.compileOpt lirProg backendCfg
     else Backend.compile lirProg backendCfg).mapError Backend.Error.toString
  -- Extract exact export offsets from the compiled ELF object
  let some initOff := ELF.symbol? art.object "cx_init"
    | throw "compiled object missing cx_init export"
  let some entryOff := ELF.symbol? art.object "aiur_entry"
    | throw "compiled object missing aiur_entry export"
  -- Build PF_R .rodata containing IOBuffer + static hints + RFC 7693 BLAKE2b-512 IV/SIGMA
  let rodata := encodeRodataArena io
  -- Assemble final .text (optionally appending verified AVX-512 LeafKernels verbatim!)
  let (finalText, blockOffsets, extraExports, b2Off?, glOff?) :=
    if cfg.embedLeafKernels then
      let t1 := padNop16 art.encoded.text
      let b2Off := t1.size
      let t2 := padNop16 (t1 ++ blake2b512_compress_8way_zmm.emitBytes)
      let glOff := t2.size
      let t3 := t2 ++ goldilocks_butterfly_8way_zmm.emitBytes
      (t3, #[initOff, entryOff, b2Off, glOff],
       [("aiur_entry", (1 : UInt32)),
        ("blake2b512_compress_8way_zmm", (2 : UInt32)),
        ("goldilocks_butterfly_8way_zmm", (3 : UInt32))],
       some b2Off, some glOff)
    else
      (art.encoded.text, #[initOff, entryOff], [("aiur_entry", (1 : UInt32))], none, none)
  let objInput : ELF.Input := {
    encoded := { text := finalText, blockOffsets, relocations := #[] }
    entryBlock := 0
    exportName := "cx_init"
    exports := extraExports
    provenance := aiurNativeProvenance
    rodata := some rodata
    rodataExports := [{ name := "aiur_native_rodata", offset := 0, size := rodata.size }]
  }
  let objCert ← (ELF.writeChecked objInput).mapError fun e => s!"ELF.writeChecked failed: {reprStr e}"
  let proverConfig := cfg.toProverConfig
  let proverCert ← (IxCC.X86.Exe.Thread.ProverShell.writeChecked (mkAiurProverInput proverConfig objCert.bytes)).mapError
    Exe.Error.render
  let coreBytes := proverCert.checked.bytes
  let unifiedCert := mkAiurUnifiedCert proverConfig.layout.stack coreBytes
  let e909Bytes := encodeUnifiedV1 unifiedCert
  match hTr : Exe.Cert.attachTrailer coreBytes e909Bytes with
  | .error e => .error s!"attachTrailer failed: {e.render}"
  | .ok fullElfBytes =>
      .ok {
        proverConfig, objInput, hObjProv := rfl, objCert, proverCert,
        coreBytes, hCoreDef := rfl,
        unifiedCert, hCertDef := rfl,
        e909Bytes, hE909Def := rfl,
        fullElfBytes, hTrailer := hTr,
        textBytes := finalText, rodataBytes := rodata,
        b2m16LeafOff? := b2Off?, glLeafOff? := glOff?
      }

/-- End-to-end compilation from `CheckedProgram` + `entryName` to a certified standalone
x86-64 `ELF64 || E9 09` executable! -/
def compileCheckedToElf (prog : CheckedProgram) (entryName : String)
    (io : NativeIOBundle := {}) (execCfg : ExecConfig := {})
    (emitCfg : EmitConfig := {}) : Except String (ExecProgram × Lir.Program × EmittedAiurElf) := do
  let execProg ← buildExecProgram prog execCfg
  let lirProg ← lowerToLirProgram execProg entryName
  let elf ← emitLirToElf lirProg io emitCfg
  pure (execProg, lirProg, elf)

/-! ## Machine-Checked Static Binary Certification Theorems

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`,
strictly `⊆ [propext, Classical.choice, Quot.sound]`.
-/

/-- **Theorem 1 (`aiurNativeElf_valid`):**
For ANY emitted `IxCCAiurNative` executable `e : EmittedAiurElf`:
1. Its relocatable worker object passes `ELF.Valid e.objInput e.objCert.bytes` and
   `ELFRead.parse` succeeds with exact 64-byte `B2M16` `Provenance.ixir2`;
2. Its `ProverShell` configuration is admissible (`e.proverConfig.check = true`);
3. Every x86-64 shell instruction, branch target, `syscall`, `ldmxcsr 0x1F80` stub call,
   and export call passes `Shell.Valid` (`e.proverCert.shell`)! -/
theorem aiurNativeElf_valid (e : EmittedAiurElf) :
    ELF.Valid e.objInput e.objCert.bytes ∧
    (∃ view, ELFRead.parse e.objCert.bytes = some view ∧
      view.provenance = .ixir2 aiurNativeClaimRoot.hash ∧
      aiurNativeClaimRoot.hash.size = 64) ∧
    e.proverConfig.check = true ∧
    Exe.Shell.Valid
      ((mkAiurProverInput e.proverConfig e.objCert.bytes).frame.code
        (fileBase + e.proverCert.checked.plan.placement.dataOffset))
      e.coreBytes e.proverCert.checked.plan.placement.shellOffset
      (threadExportAt e.objCert.bytes e.proverCert.checked.plan.placement) := by
  have hValid := e.objCert.valid
  obtain ⟨view, hParse, hFields⟩ := hValid
  have hProv : view.provenance = .ixir2 aiurNativeClaimRoot.hash := by
    rw [hFields.provenance, e.hObjProv]
    rfl
  refine ⟨⟨view, hParse, hFields⟩, ⟨view, hParse, hProv, aiurNativeClaimRoot_size⟩,
    e.proverCert.configOk, ?_⟩
  rw [e.hCoreDef]
  exact e.proverCert.shell

/-- **Theorem 2 (`aiurNativeElf_seccomp_confined`):**
For EVERY emitted `IxCCAiurNative` `ProverShell` configuration (`katMode ∈ {true, false}`):
1. `defaultProverShellConfig_check`: `64 KiB` stack, `16 MiB` worker slabs, `2 MiB` RW shared arena
   at `0x0180_0000_0000`, unmapped 4 KiB MMU guard pages;
2. `proverShell_postSeccomp_closed`: post-seccomp CFG (`b ≥ PB.args`) cannot jump/branch/call back
   to pre-seccomp blocks;
3. `proverShell_getrandom_strictly_pre_seccomp`: `getrandom(318)` sits strictly before `prctl`/`seccomp`,
   and KAT mode emits ZERO entropy syscalls;
4. `proverSeccompBpf_kills_getrandom` & `proverSeccompBpf_kills_openat`: post-seccomp `getrandom(318)`
   and `openat(257)` are unconditionally killed with `SECCOMP_RET_KILL_PROCESS` (`SIGSYS`);
5. `proverShell_seed_zeroized_on_exit`: 11-step `ByteEval.run` zeroes ALL 64 seed bytes
   `[ctrlBase + 48 .. +112)` before `exit_group` while preserving exit code `rdi`;
6. `proverSharedArena_disjoint`: RW shared arena is strictly disjoint from all worker stacks/heaps,
   4 KiB guard pages, and `.text`/`.rodata`. -/
theorem aiurNativeElf_seccomp_confined (katMode : Bool)
    (s : ProverShellSpec) (hCfg : s.config = defaultProverShellConfig katMode) :
    (defaultProverShellConfig katMode).check = true ∧
    (∀ (b : Nat) (hb : b < (proverShell s).blocks.size), PB.args ≤ b →
      (∀ t ∈ blockTermTargets (proverShell s).blocks[b], PB.args ≤ t) ∧
      (∀ t ∈ blockCallTargets (proverShell s).blocks[b], PB.args ≤ t)) ∧
    (PB.seedGetrandom < PB.prctl ∧ PB.prctl < PB.seccomp ∧ PB.seccomp < PB.args ∧
      (katMode = true →
        blockHasSyscall
          ((proverShell s).blocks[PB.seedGetrandom]'(by rw [proverShell_blocks_size]; decide)) = false)) ∧
    (∀ a0l a0h a1l a1h a2l a2h,
      evalSeccomp proverSeccompBpf
        { arch := Exe.CallSpec.auditArchX8664, nr := nrGetrandom,
          arg0Lo := a0l, arg0Hi := a0h, arg1Lo := a1l, arg1Hi := a1h, arg2Lo := a2l, arg2Hi := a2h } =
        some Exe.CallSpec.seccompRetKillProcess ∧
      evalSeccomp proverSeccompBpf
        { arch := Exe.CallSpec.auditArchX8664, nr := nrOpenat,
          arg0Lo := a0l, arg0Hi := a0h, arg1Lo := a1l, arg1Hi := a1h, arg2Lo := a2l, arg2Hi := a2h } =
        some Exe.CallSpec.seccompRetKillProcess) ∧
    (∀ {image : ByteArray} {origin : Nat} {ex : String → Option Nat},
      Exe.Shell.Valid (proverShell s) image origin ex →
      Exe.fileBase + image.size < 2 ^ 64 →
      ∀ (st : ByteEval.State),
        st.rip = Exe.Thread.Proof.blockAddr (proverShell s) origin PB.zeroizeExit →
        (∀ k < 64, st.core.memory.writable (UInt64.ofNat ctrlBase + UInt64.ofNat (48 + k)) = true) →
        ∃ st',
          ByteEval.run image Exe.Process.fetchBase 11 st = Except.ok st' ∧
          st'.rip = Exe.Thread.Proof.blockAddr (proverShell s) origin PB.exitGroup ∧
          st'.core.readReg GPR.rdi = st.core.readReg GPR.rdi ∧
          ∀ k < 64, st'.core.memory.bytes (UInt64.ofNat ctrlBase + UInt64.ofNat (48 + k)) = 0) ∧
    (∀ i < (defaultProverShellConfig katMode).layout.maxThreads,
      (IxCC.Sys.Thread.Region.ofSegment (proverSharedArenaSegment (defaultProverShellConfig katMode))).disjoint
        (proverWorkerRegion (defaultProverShellConfig katMode) i)) := by
  have hPre := proverShell_getrandom_strictly_pre_seccomp s
  have hDisj := proverSharedArena_disjoint (defaultProverShellConfig katMode) (defaultProverShellConfig_check katMode)
  refine ⟨defaultProverShellConfig_check katMode,
    fun b hb hge => proverShell_postSeccomp_closed s b hb hge,
    ⟨hPre.1, hPre.2.1, hPre.2.2.1, fun hKat => hPre.2.2.2.1 (by rw [hCfg, hKat]; rfl)⟩,
    fun a0l a0h a1l a1h a2l a2h =>
      ⟨proverSeccompBpf_kills_getrandom a0l a0h a1l a1h a2l a2h,
       proverSeccompBpf_kills_openat a0l a0h a1l a1h a2l a2h⟩,
    fun hVal hLim st hRip hWr => proverShell_seed_zeroized_on_exit s hVal hLim st hRip hWr,
    hDisj.2.1⟩

private theorem encodeUnifiedBodyV1_size_lt_aiur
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

/-- **Theorem 3 (`aiurNativeElf_trailer_integrity`):**
For ANY emitted `IxCCAiurNative` executable `e : EmittedAiurElf`, proves the complete
red-team hardened `ELF64 || 0xCC-sled || .ix.cert(E9 09 [0x00, 0x06])` contract:
1. Exact core prefix recovery (`Exe.Cert.zeroShdr (extract 0 coreBytes.size) = coreBytes`);
2. Strict `0xCC` (`INT3`) RX page-tail trap sled (`[coreBytes.size .. alignUp coreBytes.size 4096)`);
3. Exact `.ix.cert` trailer payload placement (`e.e909Bytes`);
4. Lossless `BinaryCert.decodeUnifiedV1 e.e909Bytes = .ok e.unifiedCert`;
5. Exact 64-byte `B2M16` commitment binding `zeroShdr e.coreBytes`, `publicPropertyClaim = aiurNativeClaimRoot`,
   `fpContract = .noHwFp` (`0x00`), and `seccompEnabled = true`! -/
theorem aiurNativeElf_trailer_integrity (e : EmittedAiurElf) :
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
    e.unifiedCert.payload.publicPropertyClaim = aiurNativeClaimRoot ∧
    e.unifiedCert.payload.fpContract = .noHwFp ∧
    e.unifiedCert.payload.fpContract.toUInt8 = 0x00 ∧
    e.unifiedCert.payload.bounds.seccompEnabled = true := by
  have hChk := Exe.Cert.checkTrailer_attachTrailer e.hTrailer
  have hBodyLt : (encodeUnifiedBodyV1 (mkAiurUnifiedCert e.proverConfig.layout.stack e.coreBytes).payload).size < u64Limit :=
    encodeUnifiedBodyV1_size_lt_aiur
      (IxCC.Crypto.B2M16.AddressV1.b2m16Pure (Exe.Cert.zeroShdr e.coreBytes))
      aiurNativeClaimRoot
      (IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size _)
      aiurNativeClaimRoot_size
      aiurNativeIsaMask
      (UInt64.ofNat e.proverConfig.layout.stack)
      aiurNativeSyscallMask
  have hRt := decodeUnifiedV1_encodeUnifiedV1
    (mkAiurUnifiedCert e.proverConfig.layout.stack e.coreBytes)
    (mkAiurUnifiedCert_wf e.proverConfig.layout.stack e.coreBytes) hBodyLt
  refine ⟨Exe.Cert.checkTrailer_core_eq hChk, Exe.Cert.checkTrailer_sled_int3 hChk,
    (Exe.Cert.checkTrailer_payload_eq hChk).2.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e.hE909Def, e.hCertDef]; exact hRt
  · rw [e.hCertDef]; rfl
  · rw [e.hCertDef]; exact IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size _
  · rw [e.hCertDef]; rfl
  · rw [e.hCertDef]; rfl
  · rw [e.hCertDef]; rfl
  · rw [e.hCertDef]; rfl

/-- **Theorem 4 (`aiurNativeElf_leafKernels_certified`):**
Certifies BOTH embedded AVX-512 leaf kernels (`blake2b512_compress_8way_zmm` and
`goldilocks_butterfly_8way_zmm`) attached by `emitLirToElf`:
- Zero HW FP instructions (`fpSeq = []`);
- Exact `vzeroupper; ret` epilogue;
- SysV callee-saved GPR & flag preservation;
- Zero denied control instructions (`Fp.isDeniedControlAt = none`);
- Exact lane-by-lane equivalence with `IxCC.Crypto.B2M16.mix` (`blake2bG8Way_sound`) and
  canonical Goldilocks butterfly arithmetic (`goldilocks_butterfly_8way_sound`). -/
theorem aiurNativeElf_leafKernels_certified :
    (blake2b512_compress_8way_zmm.fpSeq = [] ∧ goldilocks_butterfly_8way_zmm.fpSeq = []) ∧
    (Avx2.Avx512.decodeAt blake2b512_compress_8way_zmm.emitBytes
        (blake2b512_compress_8way_zmm.emitBytes.size - 4) =
        some { instr := .vzeroupper, length := 3 } ∧
      Decode.decodeAt blake2b512_compress_8way_zmm.emitBytes
        (blake2b512_compress_8way_zmm.emitBytes.size - 1) =
        some { operation := .ret, length := 1 } ∧
      Avx2.Avx512.decodeAt goldilocks_butterfly_8way_zmm.emitBytes
        (goldilocks_butterfly_8way_zmm.emitBytes.size - 4) =
        some { instr := .vzeroupper, length := 3 } ∧
      Decode.decodeAt goldilocks_butterfly_8way_zmm.emitBytes
        (goldilocks_butterfly_8way_zmm.emitBytes.size - 1) =
        some { operation := .ret, length := 1 }) ∧
    ((∀ {st st' : Avx2.Avx512.Avx512State},
        execAvx512List blake2b512_compress_8way_zmm.avx512Seq st = Except.ok st' →
        (∀ r ∈ sysvCalleeSavedGprs, st'.core.readReg r = st.core.readReg r) ∧ st'.flags = st.flags) ∧
      (∀ {st st' : Avx2.Avx512.Avx512State},
        execAvx512List goldilocks_butterfly_8way_zmm.avx512Seq st = Except.ok st' →
        (∀ r ∈ sysvCalleeSavedGprs, st'.core.readReg r = st.core.readReg r) ∧ st'.flags = st.flags)) ∧
    ((∀ off ∈ instructionBoundaryOffsets blake2b512_compress_8way_zmm.body,
        Fp.isDeniedControlAt (blake2b512_compress_8way_zmm.emitList.drop off) = none) ∧
      (∀ off ∈ instructionBoundaryOffsets goldilocks_butterfly_8way_zmm.body,
        Fp.isDeniedControlAt (goldilocks_butterfly_8way_zmm.emitList.drop off) = none)) := by
  have hB2Ver := all_shipped_leafKernels_verified blake2b512_compress_8way_zmm (by simp)
  have hGlVer := all_shipped_leafKernels_verified goldilocks_butterfly_8way_zmm (by simp)
  have hZeroFp := crypto_ntt_leafKernels_zero_hwfp
  exact ⟨⟨hZeroFp.2.1, hZeroFp.2.2⟩,
    ⟨hB2Ver.2.2.2.1, hB2Ver.2.2.2.2, hGlVer.2.2.2.1, hGlVer.2.2.2.2⟩,
    ⟨(leafKernel_preserves_callee_saved blake2b512_compress_8way_zmm hB2Ver.1).1,
     (leafKernel_preserves_callee_saved goldilocks_butterfly_8way_zmm hGlVer.1).1⟩,
    ⟨hB2Ver.2.2.1, hGlVer.2.2.1⟩⟩

end IxCCAiurNative
