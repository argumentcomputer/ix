/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import IxCC.Bootstrap.A1Compiler
import IxCC.Bootstrap.MiniLir
import IxCC.Crypto.B2M16
import IxCC.Exe.Cert.WhirAcc
import IxCC.Recheck.BinaryCert
import IxCC.X86.Exe.Cert
import IxCC.X86.Exe.Thread.IxckShellDefs

/-!
# `IxCC.Verifiers.ConIxVerify`: Zero-TCB Pure-Lean Certificate & Binary Verifier for `con-ix`

Pure, total, mode-friendly verifier kernel (`zero modelModule imports`, zero `sorry`,
zero `partial`/`unsafe`, zero `native_decide`) certifying standalone static Linux x86-64
`con-ix` `ELF64 || 0xCC-sled || .ix.cert(E9 09 [0x00, 0x06])` executables:

1. **Multi-PHDR `.ix.cert` v1 Trailer & `0xCC` Sled Verification (`extractTrailerMultiPhdr`):**
   - Verifies strict `SHT_NULL`, non-alloc `.ix.cert`, `.shstrtab`, zero padding, flush EOF,
     and every byte in `[coreSz, alignUp coreSz 4096)` equals `0xCC` (`INT3`).
2. **Static `ELF64` W^X + Zero-`PT_INTERP` + Zero-`PT_DYNAMIC` + `ConIxNativeElf` Layout (`checkConIxElfLayout`):**
   - Verifies `ET_EXEC (2)`, `EM_X86_64 (62)`, zero `PT_INTERP (3)`, zero `PT_DYNAMIC (2)`;
   - Verifies strict W^X on every program header (`(ph.flags &&& 3) ≠ 3`);
   - Verifies RX `PT_LOAD` (`PF_R | PF_X = 5`), dedicated RW `env_region` at `0x0180_0000_0000`,
     non-executable `PT_GNU_STACK` (`flags = 6`), embedded `lockXaddStubBytes` (`F0 48 0F C1 07 C3`)
     and `ldmxcsrStubBytes` (`0x1F80`), and 64-byte `B2M16` `PT_NOTE` `Provenance.ixir2`!
3. **Unified `E9 09 [0x00, 0x06]` `BinaryCert` & Policy Verification:**
   - Verifies `B2M16(zeroShdr(coreBytes)) == coreB2m16Root`, `kind == .recheckCert`,
     inner `Recheck` record consistency, `fpContract == .noHwFp (0x00)`, `seccompEnabled == true`,
     `allowedSyscallMask ⊆ ixckAllowedSyscallMask`, `isaFeatureMask == conIxIsaMask`, and
     `publicPropertyClaim == expectedClaim`.
4. **Ladder-3 Zero-TCB Bootstrap Support (Route A `MiniLir` Stage-2 Verifier):**
   - `conIxStage2CheckProg`: verified `MiniLir.Program` (`conIxStage2CheckProg_wireWF = true`)
     compiled natively by the kernel-`Eq.refl`-emitted `3,235 B` `a1.elf` into a bare-metal
     zero-C Stage-2 verifier checking ELF64 magic, `ET_EXEC`/`EM_X86_64`, zero `PT_INTERP`/
     `PT_DYNAMIC`, W^X, `env_region` at `0x0180_0000_0000`, flush EOF, `0xCC` sled, and `E9 09`!
-/

set_option autoImplicit false

namespace IxCC.Verifiers.ConIxVerify

open IxCC.Bootstrap
open IxCC.Bootstrap.MiniLir
open IxCC.Crypto.B2M16
open IxCC.Recheck.BinaryCert
open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.ThreadShell
open IxCC.X86.Exe.Thread.IxckShell

/-! ## Section 0: Shared `ConIxNativeElf` Cryptographic Provenance & ISA Constants -/

/-- Exact `ConIxNativeElf` AVX2 + AVX-512F ISA feature mask recorded in `E9 09` certificates. -/
def conIxIsaMask : UInt64 := 0x0000_0000_0000_0003

/-- Domain-separated claim descriptor for `ConIxNativeElf` `E9 09 [0x00, 0x06]` certificates. -/
def conIxClaimDescriptor : ByteArray :=
  "ixcc/con-ix-native-elf/v0.6/dual-ingress/ixe-v6-b2m16-merklev1/arena-pipe-olean/mprotect-seal/seccomp=1/fpContract=0x00".toUTF8

/-- Exact 64-byte `B2M16` commitment digest for `ConIxNativeElf`. -/
def conIxClaimRoot : IxCC.Crypto.B2M16.AddressV1 :=
  IxCC.Crypto.B2M16.AddressV1.b2m16Pure conIxClaimDescriptor

theorem conIxClaimRoot_size : conIxClaimRoot.hash.size = 64 :=
  IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size conIxClaimDescriptor

/-- Mandatory 64-byte `B2M16` `ELF.Provenance.ixir2` note for `ConIxNativeElf` combined objects. -/
def conIxProvenance : ELF.Provenance :=
  .ixir2 ⟨conIxClaimRoot.hash, conIxClaimRoot_size⟩

/-! ## Section 1: Pure-Lean `ConIxNativeElf` Static ELF64, Provenance & Trailer Verifier -/

def ptLoad     : Nat := 1
def ptDynamic  : Nat := 2
def ptInterp   : Nat := 3
def ptNote     : Nat := 4
def ptGnuStack : Nat := 0x6474e551

/-- Strict W^X predicate: no program header is simultaneously writable (`PF_W = 2`) and
executable (`PF_X = 1`). -/
def isWxProgram (p : X86.Exe.Read.ProgramHeader) : Bool :=
  (p.flags &&& 3) != 3

/-- Whether `p` is the dedicated RW (`PF_R | PF_W = 6`) `env_region` at `0x0180_0000_0000`. -/
def isConIxEnvRegion (p : X86.Exe.Read.ProgramHeader) : Bool :=
  p.kind == ptLoad && p.flags == 6 && p.address == ixckEnvRegionBase && p.fileSize == 0 && 4096 ≤ p.memorySize

/-- Whether `p` is a non-executable `PT_GNU_STACK` (`flags == 6`). -/
def isNonExecGnuStack (p : X86.Exe.Read.ProgramHeader) : Bool :=
  p.kind == ptGnuStack && p.flags == 6

/-- Check whether `needle` occurs verbatim as a contiguous slice inside `haystack[0 .. limit)`. -/
def containsSubBytes (haystack : ByteArray) (limit : Nat) (needle : ByteArray) : Bool :=
  if needle.size == 0 then true
  else if limit < needle.size || haystack.size < limit then false
  else
    let nChecks := limit - needle.size + 1
    let rec go : Nat → Nat → Bool
      | 0, _ => false
      | rem + 1, off =>
          if ELFRead.slice haystack off needle.size == some needle then true
          else go rem (off + 1)
    go nChecks 0

/-- Extract and validate the 64-byte `B2M16` `ELF.Provenance.ixir2` digest from the unique
`PT_NOTE` program header inside `core`. Rejects both `0` and `> 1` `PT_NOTE` PHDRs to prevent
first-vs-last polyglot ambiguity. -/
def extractB2m16NoteDigest (core : ByteArray) (programs : List X86.Exe.Read.ProgramHeader) :
    Option Crypto.B2M16.AddressV1 :=
  match programs.filter (fun p => p.kind == ptNote) with
  | [ph] =>
      match ELFRead.slice core ph.offset ph.fileSize with
      | none => none
      | some noteBytes =>
          match ELFRead.noteK noteBytes with
          | none => none
          | some note =>
              if note.name.data.toList == "IXCC".toUTF8.data.toList ++ [0] &&
                  note.noteType == 0x43495801 then
                match ELFRead.provenanceK note.descriptor with
                | some (.ixir2 digest) =>
                    if digest.size == 64 then some ⟨digest⟩ else none
                | _ => none
              else none
  | _ => none

theorem extractB2m16NoteDigest_eq_some_unique {core : ByteArray}
    {programs : List X86.Exe.Read.ProgramHeader} {root : Crypto.B2M16.AddressV1}
    (h : extractB2m16NoteDigest core programs = some root) :
    (programs.filter (fun p => p.kind == ptNote)).length = 1 := by
  unfold extractB2m16NoteDigest at h
  cases hf : programs.filter (fun p => p.kind == ptNote) with
  | nil => rw [hf] at h; cases h
  | cons ph rest =>
    cases rest with
    | nil => rfl
    | cons _ _ => rw [hf] at h; cases h

/-- Structural check of a `ConIxNativeElf` core ELF64 image:
1. `ET_EXEC (2)` & `EM_X86_64 (62)`;
2. Zero `PT_DYNAMIC (2)` and zero `PT_INTERP (3)`;
3. Strict W^X across all program headers;
4. At least one non-writable RX `PT_LOAD` (`PF_R | PF_X = 5`) inside `coreSz`;
5. Dedicated RW `env_region` `PT_LOAD` at `0x0180_0000_0000`;
6. Non-executable `PT_GNU_STACK` (`flags = 6`). -/
def checkConIxElfLayout (coreSz : Nat) (view : X86.Exe.Read.View) : Bool :=
  view.header.objectType == 2 &&
  view.header.machine == 62 &&
  view.programs.all (fun p => p.kind != ptDynamic && p.kind != ptInterp && isWxProgram p) &&
  view.programs.any (isRxLoadSegment coreSz) &&
  view.programs.any isConIxEnvRegion &&
  view.programs.any isNonExecGnuStack

/-- Verified metadata returned by `verifyConIxElfBytes`. -/
structure ConIxVerifySummary where
  coreSize           : Nat
  certSize           : Nat
  phdrCount          : Nat
  coreRoot           : Crypto.B2M16.AddressV1
  propertyClaim      : Crypto.B2M16.AddressV1
  noteProvenanceRoot : Crypto.B2M16.AddressV1
  isaFeatureMask     : UInt64
  fpContract         : FpContract
  seccompEnabled     : Bool
  allowedSyscallMask : UInt64
  hasLockXaddStub    : Bool
  hasLdmxcsrStub     : Bool
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Check an optional pinned 64-byte `coreB2m16Root` digest fail-closed. -/
def checkExpectedCoreRoot (actualCoreRoot : ByteArray) : Option ByteArray → Except String Unit
  | none => .ok ()
  | some expRoot =>
      if expRoot.size != 64 then
        .error s!"verify-con-ix: expectedCoreRoot must be 64 bytes, got {expRoot.size}"
      else if actualCoreRoot != expRoot then
        .error "verify-con-ix: coreB2m16Root does not match expected pinned core B2M16 digest"
      else .ok ()

/-- Pure-Lean verifier for a standalone static `con-ix` `ELF64 || 0xCC-sled || .ix.cert(E9 09 [0x00, 0x06])`
executable (envelope, `PT_NOTE == 1`, RX stubs, policy, and optional claim check). -/
def verifyConIxElfBytesCore (image : ByteArray)
    (expectedClaim? : Option Crypto.B2M16.AddressV1 := some conIxClaimRoot) :
    Except String ConIxVerifySummary := do
  let (coreSz, certBytes) ← (extractTrailerMultiPhdr image).mapError fun e =>
    s!"verify-con-ix: trailer: {e.render}"
  let core := image.extract 0 coreSz
  let some elfView := parseMultiPhdr core
    | throw "verify-con-ix: unreadable ELF64 program headers"
  if !checkConIxElfLayout coreSz elfView then
    throw "verify-con-ix: ELF64 violates static W^X / zero-PT_INTERP / zero-PT_DYNAMIC / env_region layout"
  let some noteRoot := extractB2m16NoteDigest core elfView.programs
    | throw "verify-con-ix: missing, duplicate (>1), or invalid 64-byte B2M16 PT_NOTE provenance"
  let some rxPh := elfView.programs.find? (isRxLoadSegment coreSz)
    | throw "verify-con-ix: missing RX PT_LOAD segment"
  let rxEnd := rxPh.offset + rxPh.fileSize
  if !containsSubBytes core rxEnd lockXaddStubBytes then
    throw "verify-con-ix: RX PT_LOAD missing certified lock xadd stub (F0 48 0F C1 07 C3)"
  if !containsSubBytes core rxEnd ldmxcsrStubBytes then
    throw "verify-con-ix: RX PT_LOAD missing certified ldmxcsr 0x1F80 stub"
  let cert ← verifyUnifiedCertAgainstElfV1 image coreSz certBytes
  if cert.kind != .recheckCert then
    throw "verify-con-ix: expected E9 09 kind 0x01 (recheckCert)"
  let inner ← decodeRecheckBodyV1 cert.payload.innerPayload
  if !funcRecordsConsistent inner.allowRbp inner.ctVerified inner.functions then
    throw "verify-con-ix: inner Recheck BinaryCert has inconsistent records"
  if cert.payload.fpContract != .noHwFp then
    throw "verify-con-ix: fpContract must be noHwFp (0x00)"
  if !cert.payload.bounds.seccompEnabled then
    throw "verify-con-ix: seccompEnabled must be true"
  if (cert.payload.bounds.allowedSyscallMask &&& (~~~ixckAllowedSyscallMask)) != 0 then
    throw "verify-con-ix: allowedSyscallMask exceeds certified ConIx post-seccomp allowlist"
  if cert.payload.isaFeatureMask != conIxIsaMask then
    throw "verify-con-ix: isaFeatureMask mismatch (expected AVX2+AVX512F = 0x03)"
  if noteRoot != cert.payload.publicPropertyClaim then
    throw "verify-con-ix: PT_NOTE B2M16 provenance digest disagrees with E9 09 publicPropertyClaim"
  match expectedClaim? with
  | some exp =>
      if cert.payload.publicPropertyClaim != exp then
        throw "verify-con-ix: publicPropertyClaim does not match expected ConIx claim digest"
  | none => pure ()
  pure {
    coreSize := coreSz
    certSize := certBytes.size
    phdrCount := elfView.programs.length
    coreRoot := cert.payload.coreB2m16Root
    propertyClaim := cert.payload.publicPropertyClaim
    noteProvenanceRoot := noteRoot
    isaFeatureMask := cert.payload.isaFeatureMask
    fpContract := cert.payload.fpContract
    seccompEnabled := cert.payload.bounds.seccompEnabled
    allowedSyscallMask := cert.payload.bounds.allowedSyscallMask
    hasLockXaddStub := true
    hasLdmxcsrStub := true
  }

/-- Pure-Lean verifier for a standalone static `con-ix` `ELF64 || 0xCC-sled || .ix.cert(E9 09 [0x00, 0x06])`
executable. Fail-closed on any ELF, W^X, `PT_INTERP`/`PT_DYNAMIC`, multi-`PT_NOTE`, `env_region`,
`0xCC` sled, `B2M16` provenance note, RX stub, `E9 09` digest, `seccomp`, `fpContract`, claim, or
optional pinned `expectedCoreRoot?` violation! -/
def verifyConIxElfBytes (image : ByteArray)
    (expectedClaim? : Option Crypto.B2M16.AddressV1 := some conIxClaimRoot)
    (expectedCoreRoot? : Option ByteArray := none) :
    Except String ConIxVerifySummary := do
  let sum ← verifyConIxElfBytesCore image expectedClaim?
  checkExpectedCoreRoot sum.coreRoot.hash expectedCoreRoot?
  pure sum

/-- Explicit bounded admission policy for `verifyConIxElfAccBytes` (`E9 24 00 06`). -/
structure ConIxAccPolicy where
  requireZk                : Bool := false
  maxStackBytes            : UInt64 := 16777216
  allowedSyscallMask       : UInt64 := ixckAllowedSyscallMask
  expectedSourceRoot?      : Option ByteArray := none
  expectedCompilerProfile? : Option UInt32 := none
  expectedAbiTag?          : Option UInt32 := none
  expectedPinnedVk?        : Option ByteArray := none
  deriving BEq, DecidableEq, Inhabited

/-- Verified metadata returned by `verifyConIxElfAccBytes` for WHIR ACC (`E9 24 00 06`) binaries. -/
structure ConIxAccVerifySummary where
  coreSize           : Nat
  trailerSize        : Nat
  phdrCount          : Nat
  coreRoot           : ByteArray
  sourceRoot         : ByteArray
  noteProvenanceRoot : Crypto.B2M16.AddressV1
  statementDigest64  : ByteArray
  proofMode          : IxCC.Exe.Cert.WhirAcc.AccProofMode
  compilerProfileTag : UInt32
  abiTag             : UInt32
  seccompEnabled     : Bool
  allowedSyscallMask : UInt64
  maxStackBytes      : UInt64
  deriving BEq, DecidableEq, Inhabited

/-- Pure-Lean verifier for a static `con-ix` `ELF64 || 0xCC-sled || .ix.cert(E9 24 00 06)`
WHIR ACC executable: enforces all static W^X / zero-`PT_INTERP` / zero-`PT_DYNAMIC` /
`env_region` / unique `PT_NOTE` provenance / RX stub / `0xCC` sled / `B2M16(zeroShdr(core))` /
seccomp / bounded syscall & stack / optional claim & metadata invariants AND delegates the
Option D2 v2 `CertiWHIR` proof to `whirVerify` (fail-closed by default in standalone `IxCC`;
full cryptographic Option D2 v2 verification runs via `ix verify --acc-binary <con-ix-acc.elf>`). -/
def verifyConIxElfAccBytes (image : ByteArray)
    (expectedClaim? : Option Crypto.B2M16.AddressV1 := some conIxClaimRoot)
    (accPolicy : ConIxAccPolicy := {})
    (whirVerify : IxCC.Exe.Cert.WhirAcc.WhirBoundVerifierFn :=
      IxCC.Exe.Cert.WhirAcc.failClosedWhirBoundVerifier)
    (expectedCoreRoot? : Option ByteArray := none) :
    Except String ConIxAccVerifySummary := do
  let (coreSz, trailerBytes) ← (extractTrailerMultiPhdr image).mapError fun e =>
    s!"verify-con-ix: trailer: {e.render}"
  let core := image.extract 0 coreSz
  let some elfView := parseMultiPhdr core
    | throw "verify-con-ix: unreadable ELF64 program headers"
  if !checkConIxElfLayout coreSz elfView then
    throw "verify-con-ix: ELF64 violates static W^X / zero-PT_INTERP / zero-PT_DYNAMIC / env_region layout"
  let some noteRoot := extractB2m16NoteDigest core elfView.programs
    | throw "verify-con-ix: missing, duplicate (>1), or invalid 64-byte B2M16 PT_NOTE provenance"
  match expectedClaim? with
  | some exp =>
      if noteRoot != exp then
        throw "verify-con-ix: PT_NOTE provenance digest does not match expected ConIx claim digest"
  | none => pure ()
  let some rxPh := elfView.programs.find? (isRxLoadSegment coreSz)
    | throw "verify-con-ix: missing RX PT_LOAD segment"
  let rxEnd := rxPh.offset + rxPh.fileSize
  if !containsSubBytes core rxEnd lockXaddStubBytes then
    throw "verify-con-ix: RX PT_LOAD missing certified lock xadd stub (F0 48 0F C1 07 C3)"
  if !containsSubBytes core rxEnd ldmxcsrStubBytes then
    throw "verify-con-ix: RX PT_LOAD missing certified ldmxcsr 0x1F80 stub"
  let (trailer, stmtDig) ←
    IxCC.Exe.Cert.WhirAcc.verifyIxCertAccAgainstElfWith image coreSz trailerBytes whirVerify
  if accPolicy.requireZk && !trailer.proofMode.isZk then
    throw "verify-con-ix: WHIR ACC policy requires F9 05 ZK proof mode"
  if !trailer.statement.seccompPolicy.seccompEnabled then
    throw "verify-con-ix: WHIR ACC seccompEnabled must be true"
  if (trailer.statement.seccompPolicy.allowedSyscallMask &&& (~~~accPolicy.allowedSyscallMask)) != 0 then
    throw "verify-con-ix: WHIR ACC allowedSyscallMask exceeds certified ConIx allowlist"
  if accPolicy.maxStackBytes == 0 || trailer.statement.seccompPolicy.maxStackBytes > accPolicy.maxStackBytes then
    throw "verify-con-ix: WHIR ACC maxStackBytes exceeds policy ceiling"
  if let some expSrc := accPolicy.expectedSourceRoot? then
    if trailer.statement.sourceRootB2M16 != expSrc then
      throw "verify-con-ix: WHIR ACC sourceRootB2M16 does not match policy"
  if let some expProf := accPolicy.expectedCompilerProfile? then
    if trailer.statement.compilerProfileTag != expProf then
      throw "verify-con-ix: WHIR ACC compilerProfileTag does not match policy"
  if let some expAbi := accPolicy.expectedAbiTag? then
    if trailer.statement.abiTag != expAbi then
      throw "verify-con-ix: WHIR ACC abiTag does not match policy"
  if let some expVk := accPolicy.expectedPinnedVk? then
    if trailer.pinnedVkDigest64 != expVk then
      throw "verify-con-ix: WHIR ACC pinnedVkDigest64 does not match expected pinned VK"
  checkExpectedCoreRoot trailer.statement.binaryCoreB2M16 expectedCoreRoot?
  pure {
    coreSize := coreSz
    trailerSize := trailerBytes.size
    phdrCount := elfView.programs.length
    coreRoot := trailer.statement.binaryCoreB2M16
    sourceRoot := trailer.statement.sourceRootB2M16
    noteProvenanceRoot := noteRoot
    statementDigest64 := stmtDig
    proofMode := trailer.proofMode
    compilerProfileTag := trailer.statement.compilerProfileTag
    abiTag := trailer.statement.abiTag
    seccompEnabled := trailer.statement.seccompPolicy.seccompEnabled
    allowedSyscallMask := trailer.statement.seccompPolicy.allowedSyscallMask
    maxStackBytes := trailer.statement.seccompPolicy.maxStackBytes
  }

/-- Deterministic exit code for standalone `verify-con-ix` (`0` = accepted, `1` = rejected). -/
def verifyConIxExitCode (image : ByteArray)
    (expectedClaim? : Option Crypto.B2M16.AddressV1 := some conIxClaimRoot)
    (expectedCoreRoot? : Option ByteArray := none) : UInt64 :=
  match verifyConIxElfBytes image expectedClaim? expectedCoreRoot? with
  | .ok _ => 0
  | .error _ => 1

/-! ## Section 2: Certified Soundness & Tamper-Rejection Theorems -/

theorem checkConIxElfLayout_no_interp_dynamic_wx {coreSz : Nat} {view : X86.Exe.Read.View}
    (hok : checkConIxElfLayout coreSz view = true) :
    view.header.objectType = 2 ∧
    view.header.machine = 62 ∧
    (∀ p ∈ view.programs, p.kind ≠ ptDynamic ∧ p.kind ≠ ptInterp ∧ (p.flags &&& 3) ≠ 3) ∧
    (∃ p ∈ view.programs, isRxLoadSegment coreSz p = true) ∧
    (∃ p ∈ view.programs, isConIxEnvRegion p = true) ∧
    (∃ p ∈ view.programs, isNonExecGnuStack p = true) := by
  unfold checkConIxElfLayout isWxProgram at hok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.any_eq_true, bne_iff_ne] at hok
  obtain ⟨⟨⟨⟨⟨hobj, hmach⟩, hall⟩, hrx⟩, henv⟩, hstk⟩ := hok
  refine ⟨hobj, hmach, ?_, hrx, henv, hstk⟩
  intro p hp
  have hp' := hall p hp
  exact ⟨hp'.1.1, hp'.1.2, hp'.2⟩

private theorem verifyConIxElfBytes_of_core_err {image : ByteArray}
    {expectedClaim? : Option Crypto.B2M16.AddressV1} {expectedCoreRoot? : Option ByteArray}
    (herr : (verifyConIxElfBytesCore image expectedClaim?).isOk = false) :
    (verifyConIxElfBytes image expectedClaim? expectedCoreRoot?).isOk = false := by
  unfold verifyConIxElfBytes
  cases hc : verifyConIxElfBytesCore image expectedClaim? with
  | error _ => rfl
  | ok _ => simp [hc, Except.isOk, Except.toBool] at herr

theorem verifyConIxElfBytes_rejects_interp_or_dynamic
    {image : ByteArray} {coreSz : Nat} {certBytes : ByteArray}
    {elfView : X86.Exe.Read.View} {p : X86.Exe.Read.ProgramHeader}
    {expectedClaim? : Option Crypto.B2M16.AddressV1}
    {expectedCoreRoot? : Option ByteArray}
    (htr : extractTrailerMultiPhdr image = .ok (coreSz, certBytes))
    (helf : parseMultiPhdr (image.extract 0 coreSz) = some elfView)
    (hmem : p ∈ elfView.programs)
    (hbad : p.kind = ptDynamic ∨ p.kind = ptInterp) :
    (verifyConIxElfBytes image expectedClaim? expectedCoreRoot?).isOk = false := by
  apply verifyConIxElfBytes_of_core_err
  unfold verifyConIxElfBytesCore
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
    htr, Except.mapError, helf]
  have hfalse : checkConIxElfLayout coreSz elfView = false := by
    cases hst : checkConIxElfLayout coreSz elfView with
    | false => rfl
    | true =>
      have h := (checkConIxElfLayout_no_interp_dynamic_wx hst).2.2.1 p hmem
      rcases hbad with hd | hi
      · exact absurd hd h.1
      · exact absurd hi h.2.1
  simp [hfalse, Except.isOk, Except.toBool]

theorem verifyConIxElfBytes_rejects_wx_violation
    {image : ByteArray} {coreSz : Nat} {certBytes : ByteArray}
    {elfView : X86.Exe.Read.View} {p : X86.Exe.Read.ProgramHeader}
    {expectedClaim? : Option Crypto.B2M16.AddressV1}
    {expectedCoreRoot? : Option ByteArray}
    (htr : extractTrailerMultiPhdr image = .ok (coreSz, certBytes))
    (helf : parseMultiPhdr (image.extract 0 coreSz) = some elfView)
    (hmem : p ∈ elfView.programs)
    (hwx : (p.flags &&& 3) = 3) :
    (verifyConIxElfBytes image expectedClaim? expectedCoreRoot?).isOk = false := by
  apply verifyConIxElfBytes_of_core_err
  unfold verifyConIxElfBytesCore
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
    htr, Except.mapError, helf]
  have hfalse : checkConIxElfLayout coreSz elfView = false := by
    cases hst : checkConIxElfLayout coreSz elfView with
    | false => rfl
    | true =>
      have h := (checkConIxElfLayout_no_interp_dynamic_wx hst).2.2.1 p hmem
      exact absurd hwx h.2.2
  simp [hfalse, Except.isOk, Except.toBool]

theorem verifyConIxElfBytes_rejects_missing_env_region
    {image : ByteArray} {coreSz : Nat} {certBytes : ByteArray}
    {elfView : X86.Exe.Read.View} {expectedClaim? : Option Crypto.B2M16.AddressV1}
    {expectedCoreRoot? : Option ByteArray}
    (htr : extractTrailerMultiPhdr image = .ok (coreSz, certBytes))
    (helf : parseMultiPhdr (image.extract 0 coreSz) = some elfView)
    (hno : ∀ p ∈ elfView.programs, isConIxEnvRegion p = false) :
    (verifyConIxElfBytes image expectedClaim? expectedCoreRoot?).isOk = false := by
  apply verifyConIxElfBytes_of_core_err
  unfold verifyConIxElfBytesCore
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
    htr, Except.mapError, helf]
  have hfalse : checkConIxElfLayout coreSz elfView = false := by
    cases hst : checkConIxElfLayout coreSz elfView with
    | false => rfl
    | true =>
      obtain ⟨p, hp, his⟩ := (checkConIxElfLayout_no_interp_dynamic_wx hst).2.2.2.2.1
      rw [hno p hp] at his; exact Bool.noConfusion his
  simp [hfalse, Except.isOk, Except.toBool]

theorem verifyConIxElfBytes_rejects_multi_pt_note
    {image : ByteArray} {coreSz : Nat} {certBytes : ByteArray}
    {elfView : X86.Exe.Read.View} {expectedClaim? : Option Crypto.B2M16.AddressV1}
    {expectedCoreRoot? : Option ByteArray}
    (htr : extractTrailerMultiPhdr image = .ok (coreSz, certBytes))
    (helf : parseMultiPhdr (image.extract 0 coreSz) = some elfView)
    (hne : (elfView.programs.filter (fun p => p.kind == ptNote)).length ≠ 1) :
    (verifyConIxElfBytes image expectedClaim? expectedCoreRoot?).isOk = false := by
  apply verifyConIxElfBytes_of_core_err
  unfold verifyConIxElfBytesCore
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
    htr, Except.mapError, helf]
  cases checkConIxElfLayout coreSz elfView with
  | false => simp [Except.isOk, Except.toBool]
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hnone : extractB2m16NoteDigest (image.extract 0 coreSz) elfView.programs = none := by
      cases hn : extractB2m16NoteDigest (image.extract 0 coreSz) elfView.programs with
      | none => rfl
      | some r => exact absurd (extractB2m16NoteDigest_eq_some_unique hn) hne
    simp [hnone, Except.isOk, Except.toBool]

theorem verifyConIxElfBytes_rejects_core_or_sled_tamper
    {image : ByteArray} {coreSz : Nat} {certBytes : ByteArray}
    {expectedClaim? : Option Crypto.B2M16.AddressV1}
    {expectedCoreRoot? : Option ByteArray} {err : String}
    (htr : extractTrailerMultiPhdr image = .ok (coreSz, certBytes))
    (hfail : verifyUnifiedCertAgainstElfV1 image coreSz certBytes = .error err) :
    (verifyConIxElfBytes image expectedClaim? expectedCoreRoot?).isOk = false := by
  apply verifyConIxElfBytes_of_core_err
  unfold verifyConIxElfBytesCore
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
    htr, Except.mapError]
  cases parseMultiPhdr (image.extract 0 coreSz) with
  | none => simp [Except.isOk, Except.toBool]
  | some elfView =>
    simp only
    cases checkConIxElfLayout coreSz elfView with
    | false => simp [Except.isOk, Except.toBool]
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases extractB2m16NoteDigest (image.extract 0 coreSz) elfView.programs with
      | none => simp [Except.isOk, Except.toBool]
      | some noteRoot =>
        simp only
        cases elfView.programs.find? (isRxLoadSegment coreSz) with
        | none => simp [Except.isOk, Except.toBool]
        | some rxPh =>
          simp only
          cases containsSubBytes (image.extract 0 coreSz) (rxPh.offset + rxPh.fileSize) lockXaddStubBytes with
          | false => simp [Except.isOk, Except.toBool]
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases containsSubBytes (image.extract 0 coreSz) (rxPh.offset + rxPh.fileSize) ldmxcsrStubBytes with
            | false => simp [Except.isOk, Except.toBool]
            | true =>
              simp [hfail, Except.isOk, Except.toBool]

private theorem checkExpectedCoreRoot_ok {actual : ByteArray} {exp? : Option ByteArray}
    (h : checkExpectedCoreRoot actual exp? = .ok ()) :
    ∀ expRoot, exp? = some expRoot → expRoot.size = 64 ∧ actual = expRoot := by
  intro expRoot heq
  subst heq
  unfold checkExpectedCoreRoot at h
  by_cases hsz : (expRoot.size != 64) = true
  · simp [hsz] at h
  simp only [hsz, Bool.false_eq_true, ↓reduceIte] at h
  by_cases heq' : (actual != expRoot) = true
  · simp [heq'] at h
  exact ⟨by simpa [bne_iff_ne] using hsz, by simpa [bne_iff_ne] using heq'⟩

private theorem verifyConIxElfBytesCore_ok_spec {image : ByteArray}
    {expectedClaim? : Option Crypto.B2M16.AddressV1} {sum : ConIxVerifySummary}
    (hok : verifyConIxElfBytesCore image expectedClaim? = .ok sum) :
    ∃ coreSz certBytes elfView cert,
      extractTrailerMultiPhdr image = .ok (coreSz, certBytes) ∧
      parseMultiPhdr (image.extract 0 coreSz) = some elfView ∧
      checkConIxElfLayout coreSz elfView = true ∧
      (elfView.programs.filter (fun p => p.kind == ptNote)).length = 1 ∧
      verifyUnifiedCertAgainstElfV1 image coreSz certBytes = .ok cert ∧
      sum.coreSize = coreSz ∧
      sum.certSize = certBytes.size ∧
      sum.coreRoot = cert.payload.coreB2m16Root ∧
      sum.propertyClaim = cert.payload.publicPropertyClaim ∧
      sum.noteProvenanceRoot = cert.payload.publicPropertyClaim ∧
      sum.isaFeatureMask = conIxIsaMask ∧
      sum.fpContract = .noHwFp ∧
      sum.seccompEnabled = true ∧
      (sum.allowedSyscallMask &&& (~~~ixckAllowedSyscallMask)) = 0 ∧
      sum.hasLockXaddStub = true ∧
      sum.hasLdmxcsrStub = true ∧
      (∀ exp, expectedClaim? = some exp → sum.propertyClaim = exp) := by
  unfold verifyConIxElfBytesCore at hok
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hok
  cases htr : extractTrailerMultiPhdr image with
  | error _ => simp [htr, Except.mapError] at hok
  | ok pair =>
    rcases pair with ⟨coreSz, certBytes⟩
    simp only [htr, Except.mapError] at hok
    cases helf : parseMultiPhdr (image.extract 0 coreSz) with
    | none => simp [helf] at hok
    | some elfView =>
      simp only [helf] at hok
      cases hlay : checkConIxElfLayout coreSz elfView with
      | false => simp [hlay] at hok
      | true =>
        simp only [hlay, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
        cases hnote : extractB2m16NoteDigest (image.extract 0 coreSz) elfView.programs with
        | none => simp [hnote] at hok
        | some noteRoot =>
          have hNoteUniq : (elfView.programs.filter (fun p => p.kind == ptNote)).length = 1 :=
            extractB2m16NoteDigest_eq_some_unique hnote
          simp only [hnote] at hok
          cases hrx : elfView.programs.find? (isRxLoadSegment coreSz) with
          | none => simp [hrx] at hok
          | some rxPh =>
            simp only [hrx] at hok
            cases hlx : containsSubBytes (image.extract 0 coreSz) (rxPh.offset + rxPh.fileSize) lockXaddStubBytes with
            | false => simp [hlx] at hok
            | true =>
              simp only [hlx, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
              cases hmx : containsSubBytes (image.extract 0 coreSz) (rxPh.offset + rxPh.fileSize) ldmxcsrStubBytes with
              | false => simp [hmx] at hok
              | true =>
                simp only [hmx, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
                cases hvu : verifyUnifiedCertAgainstElfV1 image coreSz certBytes with
                | error _ => simp [hvu] at hok
                | ok cert =>
                  simp only [hvu] at hok
                  by_cases hk : (cert.kind != .recheckCert) = true
                  · simp [hk] at hok
                  simp only [hk, Bool.false_eq_true, ↓reduceIte] at hok
                  cases hin : decodeRecheckBodyV1 cert.payload.innerPayload with
                  | error _ => simp [hin] at hok
                  | ok inner =>
                    simp only [hin] at hok
                    cases hcons : funcRecordsConsistent inner.allowRbp inner.ctVerified inner.functions with
                    | false => simp [hcons] at hok
                    | true =>
                      simp only [hcons, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
                      by_cases hfp : (cert.payload.fpContract != .noHwFp) = true
                      · simp [hfp] at hok
                      simp only [hfp, Bool.false_eq_true, ↓reduceIte] at hok
                      cases hsec : cert.payload.bounds.seccompEnabled with
                      | false => simp [hsec] at hok
                      | true =>
                        simp only [hsec, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
                        by_cases hsys : ((cert.payload.bounds.allowedSyscallMask &&& (~~~ixckAllowedSyscallMask)) != 0) = true
                        · simp [hsys] at hok
                        simp only [hsys, Bool.false_eq_true, ↓reduceIte] at hok
                        by_cases hisa : (cert.payload.isaFeatureMask != conIxIsaMask) = true
                        · simp [hisa] at hok
                        simp only [hisa, Bool.false_eq_true, ↓reduceIte] at hok
                        by_cases hnr : (noteRoot != cert.payload.publicPropertyClaim) = true
                        · simp [hnr] at hok
                        simp only [hnr, Bool.false_eq_true, ↓reduceIte] at hok
                        have hfpEq : cert.payload.fpContract = .noHwFp := by
                          cases hfc : cert.payload.fpContract <;>
                            first | rfl | (rw [hfc] at hfp; exact absurd hfp (by decide))
                        have hsysEq : (cert.payload.bounds.allowedSyscallMask &&& (~~~ixckAllowedSyscallMask)) = 0 := by
                          simpa [bne_iff_ne] using hsys
                        have hisaEq : cert.payload.isaFeatureMask = conIxIsaMask := by
                          simpa [bne_iff_ne] using hisa
                        have hnrEq : noteRoot = cert.payload.publicPropertyClaim := by
                          simpa [bne_iff_ne] using hnr
                        cases hexp : expectedClaim? with
                        | none =>
                          simp only [hexp, pure, Except.pure, Except.ok.injEq] at hok
                          subst hok
                          exact ⟨coreSz, certBytes, elfView, cert, rfl, helf, hlay, hNoteUniq, hvu,
                            rfl, rfl, rfl, rfl, hnrEq, hisaEq, hfpEq, rfl, hsysEq, rfl, rfl,
                            fun _ h => by cases h⟩
                        | some exp =>
                          simp only [hexp] at hok
                          by_cases hcl : (cert.payload.publicPropertyClaim != exp) = true
                          · simp [hcl] at hok
                          simp only [hcl, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hok
                          subst hok
                          have hclEq : cert.payload.publicPropertyClaim = exp := by
                            simpa [bne_iff_ne] using hcl
                          exact ⟨coreSz, certBytes, elfView, cert, rfl, helf, hlay, hNoteUniq, hvu,
                            rfl, rfl, rfl, rfl, hnrEq, hisaEq, hfpEq, rfl, hsysEq, rfl, rfl,
                            fun _ h => by cases h; exact hclEq⟩

theorem verifyConIxElfBytes_ok_spec {image : ByteArray}
    {expectedClaim? : Option Crypto.B2M16.AddressV1}
    {expectedCoreRoot? : Option ByteArray} {sum : ConIxVerifySummary}
    (hok : verifyConIxElfBytes image expectedClaim? expectedCoreRoot? = .ok sum) :
    ∃ coreSz certBytes elfView cert,
      extractTrailerMultiPhdr image = .ok (coreSz, certBytes) ∧
      parseMultiPhdr (image.extract 0 coreSz) = some elfView ∧
      checkConIxElfLayout coreSz elfView = true ∧
      (elfView.programs.filter (fun p => p.kind == ptNote)).length = 1 ∧
      verifyUnifiedCertAgainstElfV1 image coreSz certBytes = .ok cert ∧
      sum.coreSize = coreSz ∧
      sum.certSize = certBytes.size ∧
      sum.coreRoot = cert.payload.coreB2m16Root ∧
      sum.propertyClaim = cert.payload.publicPropertyClaim ∧
      sum.noteProvenanceRoot = cert.payload.publicPropertyClaim ∧
      sum.isaFeatureMask = conIxIsaMask ∧
      sum.fpContract = .noHwFp ∧
      sum.seccompEnabled = true ∧
      (sum.allowedSyscallMask &&& (~~~ixckAllowedSyscallMask)) = 0 ∧
      sum.hasLockXaddStub = true ∧
      sum.hasLdmxcsrStub = true ∧
      (∀ exp, expectedClaim? = some exp → sum.propertyClaim = exp) ∧
      (∀ expRoot, expectedCoreRoot? = some expRoot → expRoot.size = 64 ∧ sum.coreRoot.hash = expRoot) := by
  unfold verifyConIxElfBytes at hok
  simp only [bind, Except.bind, pure, Except.pure] at hok
  cases hcore : verifyConIxElfBytesCore image expectedClaim? with
  | error _ => simp [hcore] at hok
  | ok s =>
    simp only [hcore] at hok
    cases hpin : checkExpectedCoreRoot s.coreRoot.hash expectedCoreRoot? with
    | error _ => simp [hpin] at hok
    | ok u =>
      cases u
      simp only [hpin, Except.ok.injEq] at hok
      subst hok
      obtain ⟨coreSz, certBytes, elfView, cert, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ :=
        verifyConIxElfBytesCore_ok_spec hcore
      exact ⟨coreSz, certBytes, elfView, cert, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
        checkExpectedCoreRoot_ok hpin⟩

theorem verifyConIxElfBytes_rejects_core_root_mismatch {image : ByteArray}
    {expectedClaim? : Option Crypto.B2M16.AddressV1} {expRoot : ByteArray}
    (hmis : ∀ sum, verifyConIxElfBytes image expectedClaim? none = .ok sum →
      expRoot.size ≠ 64 ∨ sum.coreRoot.hash ≠ expRoot) :
    (verifyConIxElfBytes image expectedClaim? (some expRoot)).isOk = false := by
  unfold verifyConIxElfBytes
  simp only [bind, Except.bind, pure, Except.pure]
  cases hcore : verifyConIxElfBytesCore image expectedClaim? with
  | error _ => rfl
  | ok s =>
    have hnone : verifyConIxElfBytes image expectedClaim? none = .ok s := by
      simp [verifyConIxElfBytes, hcore, checkExpectedCoreRoot, bind, Except.bind, pure, Except.pure]
    cases hpin : checkExpectedCoreRoot s.coreRoot.hash (some expRoot) with
    | error _ => simp [hpin, Except.isOk, Except.toBool]
    | ok u =>
      cases u
      obtain ⟨hsz, hreq⟩ := checkExpectedCoreRoot_ok hpin expRoot rfl
      rcases hmis s hnone with hbadSz | hbadEq
      · exact absurd hsz hbadSz
      · exact absurd hreq hbadEq

/-! ## Section 3: Stage-2 `MiniLir` Verifier Program Compiled Directly by Ladder-3 `a1.elf` (`3,235 B`)

Compiled natively on Linux x86-64 via `a1.elf < verify_con_ix.mlir > verify-con-ix-stage2.elf`
with ZERO trust in `clang`, `gcc`, `llvm`, `rustc`, `leanc`, or `glibc`!

Reads a candidate `con-ix` static ELF64 binary on `stdin` (up to `~2 MiB`) and verifies:
1. ELF64 magic (`\x7fELF`), 64-bit LE (`class=2, data=1, ver=1`), `ET_EXEC (2)`, `EM_X86_64 (62)`;
2. `e_phentsize == 56`, `1 ≤ e_phnum ≤ 256`, `e_shentsize == 64`, `e_shnum == 3`, `e_shstrndx == 2`;
3. Flush EOF (`e_shoff + 192 == fileLen`) and PHDR table strictly inside `fileLen`;
4. Every PHDR: zero `PT_DYNAMIC (2)`, zero `PT_INTERP (3)`, strict W^X (`(p_flags & 3) != 3`);
5. Presence of RX `PT_LOAD` (`p_flags == 5`) AND `env_region` (`p_vaddr == 0x0180_0000_0000`, `p_flags == 6`);
6. Strict `0xCC` (`INT3`) RX page-tail sled over `[coreSz .. alignUp(coreSz, 4096))`;
7. `.ix.cert` header at `pageEnd` begins with `[0xE9, 0x09, 0x00, 0x06, 0x01]` (`recheckCert`)!
Writes `"CONIX-STAGE2-OK\n"` and exits `0` on accept, or exits `1` fail-closed on any violation. -/

def conIxStage2CheckProg : MiniLir.Program :=
  -- Slots:
  --   0=zero, 1=one, 2=off/fileLen, 3=readCap(0x1F0000), 4=chunkSz(65536), 5=nRead, 6=rem
  --   7=tmp0, 8=tmp1, 9=tmp2, 10=ePhoff, 11=eShoff, 12=ePhnum, 13=i, 14=phOff
  --   15=pType, 16=pFlags, 17=pOffset, 18=pVaddr, 19=pFilesz, 20=coreSz, 21=hasRx, 22=hasEnv
  --   23=pageEnd, 24=const56, 25=const64, 26=const0xCC, 27=mask32, 28=mask16, 29=shift32
  --   30=shift16, 31=shift48, 32=envBase, 33=const2, 34=const3, 35=const5, 36=const6
  --   37=msgOff(0x1F8000), 38=msgLen(16), 39=wrRet
  { entryLabel := 0
    insns :=
      [ .func 0 42
      , .const64 0 0
      , .const64 1 1
      , .const64 2 0                    -- fileLen = 0
      , .const64 3 0x1F0000             -- max read offset (< 2 MiB sysMask)
      , .const64 4 65536                -- read chunk size
      -- Read stdin loop to EOF
      , .label 1
      , .brCmp .uge 99 2 3              -- if fileLen >= 0x1F0000 fail
      , .sub64 6 3 2                    -- rem = cap - fileLen
      , .brCmp .ule 2 6 4               -- if rem <= 65536 use rem
      , .mov64 6 4                      -- else chunk = 65536
      , .label 2
      , .sysRead 5 2 6                  -- nRead = read(0, arena + fileLen, chunk)
      , .brCmp .eq 3 5 0                -- if nRead == 0 (EOF) goto check_elf
      , .brCmp .ugt 99 5 6              -- if nRead > chunk (e.g. negative errno) fail
      , .add64 2 2 5                    -- fileLen += nRead
      , .jmp 1
      -- Check ELF64 header (fileLen >= 64)
      , .label 3
      , .const64 25 64
      , .brCmp .ult 99 2 25             -- if fileLen < 64 fail
      -- Load [0..8): check \x7fELF + class=2 + data=1 + ver=1 (low 56 bits)
      , .load64 7 0
      , .const64 8 0x00FFFFFFFFFFFFFF
      , .and64 7 7 8
      , .const64 8 0x00010102464C457F
      , .brCmp .ne 99 7 8
      -- Load [16..24): check ET_EXEC(2) + EM_X86_64(62) in low 32 bits
      , .const64 9 16
      , .load64 7 9
      , .const64 27 0xFFFFFFFF
      , .and64 7 7 27
      , .const64 8 0x003E0002
      , .brCmp .ne 99 7 8
      -- Load e_phoff [32], e_shoff [40]
      , .const64 9 32
      , .load64 10 9                    -- ePhoff
      , .const64 9 40
      , .load64 11 9                    -- eShoff
      -- Check ePhoff == 64 (8-byte aligned!)
      , .brCmp .ne 99 10 25
      -- Load [48..56): check e_phentsize (top 16 bits) == 56
      , .const64 9 48
      , .load64 7 9
      , .const64 31 48
      , .shr64 7 7 31
      , .const64 24 56
      , .brCmp .ne 99 7 24
      -- Load [56..64): e_phnum (low 16), e_shentsize=64, e_shnum=3, e_shstrndx=2 (upper 48 bits)
      , .load64 7 24                    -- slot 24 == 56!
      , .const64 28 0xFFFF
      , .and64 12 7 28                  -- ePhnum
      , .const64 30 16
      , .shr64 7 7 30
      , .const64 8 0x000200030040
      , .brCmp .ne 99 7 8
      -- Check 1 <= ePhnum <= 256
      , .brCmp .ult 99 12 1
      , .const64 8 256
      , .brCmp .ugt 99 12 8
      -- Check flush EOF: eShoff + 192 == fileLen
      , .const64 8 192
      , .add64 7 11 8
      , .brCmp .ne 99 7 2
      -- Check PHDR table fits inside fileLen: ePhoff + ePhnum * 56 <= fileLen
      , .mul64 7 12 24
      , .add64 7 7 10
      , .brCmp .ugt 99 7 2
      -- Scan all ePhnum program headers
      , .const64 13 0                   -- i = 0
      , .const64 20 0                   -- coreSz = 0
      , .const64 21 0                   -- hasRx = 0
      , .const64 22 0                   -- hasEnv = 0
      , .const64 29 32
      , .const64 32 0x018000000000      -- ixckEnvRegionBase
      , .const64 33 2                   -- PT_DYNAMIC
      , .const64 34 3                   -- PT_INTERP & W^X mask (PF_W|PF_X)
      , .const64 35 5                   -- PF_R|PF_X
      , .const64 36 6                   -- PF_R|PF_W
      , .label 10
      , .brCmp .uge 20 13 12            -- if i >= ePhnum goto phdr_done
      , .mul64 14 13 24
      , .add64 14 14 10                 -- phOff = ePhoff + i * 56
      , .load64 7 14
      , .and64 15 7 27                  -- pType
      , .shr64 16 7 29                  -- pFlags
      -- Reject PT_DYNAMIC (2) and PT_INTERP (3)
      , .brCmp .eq 99 15 33
      , .brCmp .eq 99 15 34
      -- Enforce W^X: (pFlags & 3) != 3
      , .and64 7 16 34
      , .brCmp .eq 99 7 34
      -- If PT_LOAD (1), inspect RX / env_region / coreSz
      , .brCmp .ne 15 15 1
      , .const64 8 8
      , .add64 9 14 8
      , .load64 17 9                    -- pOffset
      , .const64 8 16
      , .add64 9 14 8
      , .load64 18 9                    -- pVaddr
      , .const64 8 32
      , .add64 9 14 8
      , .load64 19 9                    -- pFilesz
      -- Check RX PT_LOAD (pFlags == 5 && pOffset == 0 && pFilesz > 0)
      , .brCmp .ne 11 16 35
      , .brCmp .ne 11 17 0
      , .brCmp .eq 11 19 0
      , .const64 21 1                   -- hasRx = 1
      , .label 11
      -- Check env_region (pFlags == 6 && pVaddr == 0x018000000000 && pFilesz == 0)
      , .brCmp .ne 12 16 36
      , .brCmp .ne 12 18 32
      , .brCmp .ne 12 19 0
      , .const64 22 1                   -- hasEnv = 1
      , .label 12
      -- Update coreSz = max(coreSz, pOffset + pFilesz) when pFilesz > 0
      , .brCmp .eq 15 19 0
      , .add64 7 17 19
      , .brCmp .ule 15 7 20
      , .mov64 20 7
      , .label 15
      , .add64 13 13 1
      , .jmp 10
      -- After PHDR scan: require hasRx == 1, hasEnv == 1, 64 <= coreSz <= fileLen
      , .label 20
      , .brCmp .ne 99 21 1
      , .brCmp .ne 99 22 1
      , .brCmp .ult 99 20 25
      , .brCmp .ugt 99 20 2
      -- Compute pageEnd = (coreSz + 4095) & ~4095
      , .const64 8 4095
      , .add64 23 20 8
      , .const64 8 0xFFFFFFFFFFFFF000
      , .and64 23 23 8
      -- Require pageEnd + 8 <= eShoff
      , .const64 8 8
      , .add64 7 23 8
      , .brCmp .ugt 99 7 11
      -- Check every byte in [coreSz .. pageEnd) == 0xCC (INT3 sled!)
      , .const64 26 0xCC
      , .mov64 13 20
      , .label 25
      , .brCmp .uge 26 13 23
      , .load8u 7 13
      , .brCmp .ne 99 7 26
      , .add64 13 13 1
      , .jmp 25
      -- Check E9 09 [0x00, 0x06] kind=0x01 at pageEnd (pageEnd % 4096 == 0 => 8-byte aligned!)
      , .label 26
      , .load64 7 23
      , .const64 8 0x000000FFFFFFFFFF
      , .and64 7 7 8
      , .const64 8 0x00000001060009E9
      , .brCmp .ne 99 7 8
      -- Emit "CONIX-STAGE2-OK\n" (16 bytes) at arena offset 0x1F8000 and exit 0!
      , .const64 37 0x1F8000
      , .const64 7 0x54532D58494E4F43   -- "CONIX-ST" LE
      , .store64 37 7
      , .const64 8 8
      , .add64 9 37 8
      , .const64 7 0x0A4B4F2D32454741   -- "AGE2-OK\n" LE
      , .store64 9 7
      , .const64 38 16
      , .sysWrite 39 37 38
      , .sysExit 0
      -- Fail closed: exit 1
      , .label 99
      , .sysExit 1 ] }

theorem conIxStage2CheckProg_wireWF : conIxStage2CheckProg.wireWF = true := by
  decide +kernel

/-! ## Section 4: Pure Total `lean4export` 3.1.0 NDJSON Emitter for `A1Compiler.a1ElfBytes`

Allows `scripts/bootstrap-con-ix.sh` (Route A) to feed a freshly exported, pure-constructor
`lean4export 3.1.0` NDJSON term of `IxCC.Bootstrap.A1Compiler.a1ElfBytes` into
`scripts/extract_rung1.py` with zero external artifacts and verify bit-for-bit equality
against the kernel-`Eq.refl`-certified `3,235 B` `a1.elf`! -/

private def revByteList : ByteList → List SByte → List SByte
  | .nil, acc => acc
  | .cons b tl, acc => revByteList tl (b :: acc)

private def emitByteListExport (eBLNil eBLCons eSBMk : Nat) (nibExprIdx : Array Nat)
    (bs : ByteList) (ls : Array String) (ne : Nat) : Array String × Nat × Nat :=
  let rec go (xs : List SByte) (cur : Nat) (ls : Array String) (ne : Nat) : Array String × Nat × Nat :=
    match xs with
    | [] => (ls, cur, ne)
    | b :: rest =>
      let hiE := nibExprIdx.getD b.hi.toNat 0
      let loE := nibExprIdx.getD b.lo.toNat 0
      let a1 := ne
      let ls := ls.push s!"\{\"ie\":{a1},\"app\":\{\"fn\":{eSBMk},\"arg\":{hiE}}}"
      let sbE := a1 + 1
      let ls := ls.push s!"\{\"ie\":{sbE},\"app\":\{\"fn\":{a1},\"arg\":{loE}}}"
      let c1 := sbE + 1
      let ls := ls.push s!"\{\"ie\":{c1},\"app\":\{\"fn\":{eBLCons},\"arg\":{sbE}}}"
      let c2 := c1 + 1
      let ls := ls.push s!"\{\"ie\":{c2},\"app\":\{\"fn\":{c1},\"arg\":{cur}}}"
      go rest c2 ls (c2 + 1)
  go (revByteList bs []) eBLNil ls ne

private def emitByteTreeExport (eBTEmpty eBTLeaf eBTNode eBLNil eBLCons eSBMk : Nat)
    (nibExprIdx : Array Nat) : ByteTree → Array String → Nat → Array String × Nat × Nat
  | .empty, ls, ne => (ls, eBTEmpty, ne)
  | .leaf bs, ls, ne =>
    let (ls1, blE, ne1) := emitByteListExport eBLNil eBLCons eSBMk nibExprIdx bs ls ne
    (ls1.push s!"\{\"ie\":{ne1},\"app\":\{\"fn\":{eBTLeaf},\"arg\":{blE}}}", ne1, ne1 + 1)
  | .node l r, ls, ne =>
    let (ls1, lE, ne1) := emitByteTreeExport eBTEmpty eBTLeaf eBTNode eBLNil eBLCons eSBMk nibExprIdx l ls ne
    let (ls2, rE, ne2) := emitByteTreeExport eBTEmpty eBTLeaf eBTNode eBLNil eBLCons eSBMk nibExprIdx r ls1 ne1
    let n1 := ne2
    let ls3 := ls2.push s!"\{\"ie\":{n1},\"app\":\{\"fn\":{eBTNode},\"arg\":{lE}}}"
    let n2 := n1 + 1
    let ls4 := ls3.push s!"\{\"ie\":{n2},\"app\":\{\"fn\":{n1},\"arg\":{rE}}}"
    (ls4, n2, n2 + 1)

/-- Emit a canonical theorem-anchored `lean4export 3.1.0` NDJSON file defining
`IxCC.Bootstrap.A1Compiler.a1ElfBytes` and `IxCC.Bootstrap.a1_elf_eq :
Eq ByteTree (B0Elf.emitStaticElf A1Compiler.a1Prog) A1Compiler.a1ElfBytes`
for zero-TCB Rung-1 extraction via `scripts/extract_rung1.py`. -/
def buildA1Lean4ExportNdjson (t : ByteTree := A1Compiler.a1ElfBytes) : String :=
  let ls0 : Array String := #[
    "{\"meta\":{\"exporter\":{\"name\":\"lean4export\",\"version\":\"3.1.0\"},\"format\":{\"version\":\"3.1.0\"},\"lean\":{\"version\":\"4.37.1\",\"githash\":\"con-ix-bootstrap\"}}}",
    "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"IxCC\"}}",
    "{\"in\":2,\"str\":{\"pre\":1,\"str\":\"Bootstrap\"}}",
    "{\"in\":3,\"str\":{\"pre\":2,\"str\":\"A1Compiler\"}}",
    "{\"in\":4,\"str\":{\"pre\":3,\"str\":\"a1ElfBytes\"}}",
    "{\"in\":5,\"str\":{\"pre\":2,\"str\":\"ByteTree\"}}",
    "{\"in\":6,\"str\":{\"pre\":5,\"str\":\"empty\"}}",
    "{\"in\":7,\"str\":{\"pre\":5,\"str\":\"leaf\"}}",
    "{\"in\":8,\"str\":{\"pre\":5,\"str\":\"node\"}}",
    "{\"in\":9,\"str\":{\"pre\":2,\"str\":\"ByteList\"}}",
    "{\"in\":10,\"str\":{\"pre\":9,\"str\":\"nil\"}}",
    "{\"in\":11,\"str\":{\"pre\":9,\"str\":\"cons\"}}",
    "{\"in\":12,\"str\":{\"pre\":2,\"str\":\"SByte\"}}",
    "{\"in\":13,\"str\":{\"pre\":12,\"str\":\"mk\"}}",
    "{\"in\":14,\"str\":{\"pre\":2,\"str\":\"Nib\"}}"
  ]
  let hexChars : List String := ["0","1","2","3","4","5","6","7","8","9","A","B","C","D","E","F"]
  let (ls1, _, nibNameIdx) := hexChars.foldl
    (fun (ls, nn, idxs) h =>
      (ls.push s!"\{\"in\":{nn},\"str\":\{\"pre\":14,\"str\":\"x{h}\"}}", nn + 1, idxs.push nn))
    (ls0, 15, #[])
  -- Names 31..36 for theorem-anchored `IxCC.Bootstrap.a1_elf_eq`
  let ls1b := ls1
    |>.push "{\"in\":31,\"str\":{\"pre\":0,\"str\":\"Eq\"}}"
    |>.push "{\"in\":32,\"str\":{\"pre\":31,\"str\":\"refl\"}}"
    |>.push "{\"in\":33,\"str\":{\"pre\":2,\"str\":\"B0Elf\"}}"
    |>.push "{\"in\":34,\"str\":{\"pre\":33,\"str\":\"emitStaticElf\"}}"
    |>.push "{\"in\":35,\"str\":{\"pre\":3,\"str\":\"a1Prog\"}}"
    |>.push "{\"in\":36,\"str\":{\"pre\":2,\"str\":\"a1_elf_eq\"}}"
  let ls2 := ls1b
    |>.push "{\"ie\":0,\"const\":{\"name\":5,\"us\":[]}}"
    |>.push "{\"ie\":1,\"const\":{\"name\":6,\"us\":[]}}"
    |>.push "{\"ie\":2,\"const\":{\"name\":7,\"us\":[]}}"
    |>.push "{\"ie\":3,\"const\":{\"name\":8,\"us\":[]}}"
    |>.push "{\"ie\":4,\"const\":{\"name\":10,\"us\":[]}}"
    |>.push "{\"ie\":5,\"const\":{\"name\":11,\"us\":[]}}"
    |>.push "{\"ie\":6,\"const\":{\"name\":13,\"us\":[]}}"
  let (ls3, nextExpr, nibExprIdx) := nibNameIdx.foldl
    (fun (ls, ne, idxs) nIdx =>
      (ls.push s!"\{\"ie\":{ne},\"const\":\{\"name\":{nIdx},\"us\":[]}}", ne + 1, idxs.push ne))
    (ls2, 7, #[])
  let (ls4, rootE, ne) := emitByteTreeExport 1 2 3 4 5 6 nibExprIdx t ls3 nextExpr
  let eEq := ne
  let eEqRefl := ne + 1
  let eEmit := ne + 2
  let eProg := ne + 3
  let eA1Bytes := ne + 4
  let eLhs := ne + 5
  let eEq1 := ne + 6
  let eEq2 := ne + 7
  let eThmTyp := ne + 8
  let eRefl1 := ne + 9
  let eThmVal := ne + 10
  let lsFinal := ls4
    |>.push s!"\{\"ie\":{eEq},\"const\":\{\"name\":31,\"us\":[]}}"
    |>.push s!"\{\"ie\":{eEqRefl},\"const\":\{\"name\":32,\"us\":[]}}"
    |>.push s!"\{\"ie\":{eEmit},\"const\":\{\"name\":34,\"us\":[]}}"
    |>.push s!"\{\"ie\":{eProg},\"const\":\{\"name\":35,\"us\":[]}}"
    |>.push s!"\{\"ie\":{eA1Bytes},\"const\":\{\"name\":4,\"us\":[]}}"
    |>.push s!"\{\"ie\":{eLhs},\"app\":\{\"fn\":{eEmit},\"arg\":{eProg}}}"
    |>.push s!"\{\"ie\":{eEq1},\"app\":\{\"fn\":{eEq},\"arg\":0}}"
    |>.push s!"\{\"ie\":{eEq2},\"app\":\{\"fn\":{eEq1},\"arg\":{eLhs}}}"
    |>.push s!"\{\"ie\":{eThmTyp},\"app\":\{\"fn\":{eEq2},\"arg\":{eA1Bytes}}}"
    |>.push s!"\{\"ie\":{eRefl1},\"app\":\{\"fn\":{eEqRefl},\"arg\":0}}"
    |>.push s!"\{\"ie\":{eThmVal},\"app\":\{\"fn\":{eRefl1},\"arg\":{eA1Bytes}}}"
    |>.push s!"\{\"def\":\{\"name\":4,\"levelParams\":[],\"type\":0,\"value\":{rootE},\"hints\":\"opaque\",\"safety\":\"safe\",\"all\":[4]}}"
    |>.push s!"\{\"thm\":\{\"name\":36,\"levelParams\":[],\"type\":{eThmTyp},\"value\":{eThmVal},\"all\":[36]}}"
  String.intercalate "\n" lsFinal.toList ++ "\n"

end IxCC.Verifiers.ConIxVerify
