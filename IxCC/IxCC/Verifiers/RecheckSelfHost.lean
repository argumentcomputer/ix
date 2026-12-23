import IxCC.Recheck.BinaryCert
import IxCC.X86.Exe.Cert
import IxCC.X86.Exe.Read
import IxCC.Crypto.B2M16

/-!
# Self-Hosted `ixcc-recheck` Zero-Rust Verifier Kernel (`W4-C`)

Pure, total, mode-friendly Lean verifier kernel checking hardened static ELF64
executables carrying unified `Ix 0.6` `E9 09 [0x00, 0x06]` `B2M16` trailers:
1. Strict `.ix.cert` v1 layout, non-alloc sections, zero padding, flush EOF, and
   `0xCC` RX page-tail sled (`X86.Exe.Cert.extractTrailer`).
2. Zero `PT_INTERP` (`3`) and zero `PT_DYNAMIC` (`2`) program headers, plus at
   least one non-writable RX (`PF_R | PF_X`, `!PF_W`) `PT_LOAD` (`1`) segment
   (no dynamic linker, no `libc`, no Rust runtime).
3. Unified `E9 09 [0x00, 0x06]` digest, discriminator (`0x01|0x02|0x03`),
   `zeroShdr(elf_core)` `B2M16` root, optional `expectedProp?` claim match,
   duplicate-free RX `PT_LOAD` `CtArtifact` binding when `ctVerified = true`, and
   unconditional inner `Recheck` `BinaryCert` decoding + record consistency
   whenever `kind = .recheckCert`.
4. Canonical `IxON` `E9 0F 00 06` (`VerifyReport`) binary report encoder matching
   `Ix.Diagnostics.VerifyReport.decode` bit-for-bit (zero JSON).
-/

set_option autoImplicit false

namespace IxCC.Verifiers.RecheckSelfHost

open IxCC.Recheck.BinaryCert

/-- ELF64 `PT_DYNAMIC` program header type. -/
def ptDynamic : Nat := 2

/-- ELF64 `PT_INTERP` program header type. -/
def ptInterp : Nat := 3

/-- ELF64 `PT_LOAD` program header type. -/
def ptLoad : Nat := 1

/-- Check that an ELF64 program-header table has zero `PT_DYNAMIC`, zero
`PT_INTERP`, and at least one non-writable RX (`PF_R | PF_X`, `!PF_W`)
`PT_LOAD` segment bounded inside `coreSz`. -/
def checkElfStaticNoRust (coreSz : Nat) (programs : List X86.Exe.Read.ProgramHeader) : Bool :=
  programs.all (fun p => p.kind != ptDynamic && p.kind != ptInterp) &&
  programs.any (isRxLoadSegment coreSz)

/-- Verified metadata returned by `verifyRecheckImage`. -/
structure RecheckSummary where
  coreSize : Nat
  certSize : Nat
  kind : PayloadKind
  coreRoot : Crypto.B2M16.AddressV1
  propertyClaim : Crypto.B2M16.AddressV1
  ctVerified : Bool
  hasPrivateComm : Bool
  staticZeroInterpZeroDynamic : Bool
  deriving BEq, DecidableEq, Inhabited

/-- Verify a hardened static ELF64 executable carrying a unified `E9 09 [0x00, 0x06]`
`B2M16` trailer. Fail-closed on trailer corruption, `PT_DYNAMIC`/`PT_INTERP`, missing RX
`PT_LOAD`, digest mismatch, property claim mismatch, invalid `CtArtifact` binding, or
malformed inner `Recheck` `BinaryCert`. -/
def verifyRecheckImage (image : ByteArray)
    (expectedProp? : Option Crypto.B2M16.AddressV1 := none)
    (arts : List CtArtifact := [])
    (expectedFunIds? : Option (List Nat) := none) :
    Except String RecheckSummary := do
  let (coreSz, certBytes) ← (X86.Exe.Cert.extractTrailer image).mapError fun e =>
    s!"ixcc-recheck: trailer: {e.render}"
  let some elfView := X86.Exe.Read.parse (image.extract 0 coreSz)
    | throw "ixcc-recheck: unreadable ELF64 program headers"
  if !checkElfStaticNoRust coreSz elfView.programs then
    throw "ixcc-recheck: ELF64 violates static zero-PT_INTERP/zero-PT_DYNAMIC/RX policy"
  let cert ← verifyUnifiedCertAgainstElfV1 image coreSz certBytes arts expectedFunIds?
  match expectedProp? with
  | some exp =>
    if cert.payload.publicPropertyClaim != exp then
      throw "ixcc-recheck: publicPropertyClaim does not match expected digest"
  | none => pure ()
  if cert.kind == .recheckCert then
    let inner ← decodeRecheckBodyV1 cert.payload.innerPayload
    if !funcRecordsConsistent inner.allowRbp inner.ctVerified inner.functions then
      throw "ixcc-recheck: inner Recheck BinaryCert has inconsistent records"
  pure {
    coreSize := coreSz
    certSize := certBytes.size
    kind := cert.kind
    coreRoot := cert.payload.coreB2m16Root
    propertyClaim := cert.payload.publicPropertyClaim
    ctVerified := cert.payload.ctVerified
    hasPrivateComm := cert.payload.privateComm?.isSome
    staticZeroInterpZeroDynamic := true
  }

/-- Deterministic exit code for standalone `ixcc-recheck` execution (`0` = accepted). -/
def ixccRecheckExitCode (image : ByteArray)
    (expectedProp? : Option Crypto.B2M16.AddressV1 := none)
    (arts : List CtArtifact := [])
    (expectedFunIds? : Option (List Nat) := none) : UInt64 :=
  match verifyRecheckImage image expectedProp? arts expectedFunIds? with
  | .ok _ => 0
  | .error _ => 1

/-! ## Canonical `IxON` `E9 0F 00 06` (`VerifyReport`) Binary Encoder (Zero JSON) -/

private def pushU32LE (buf : ByteArray) (v : UInt32) : ByteArray :=
  (((buf.push v.toUInt8).push (v >>> 8).toUInt8).push (v >>> 16).toUInt8).push (v >>> 24).toUInt8

private def pushStrU32 (buf : ByteArray) (s : String) : ByteArray :=
  let bs := s.toUTF8
  pushU32LE buf (UInt32.ofNat bs.size) ++ bs

private def pushOptStrU32 (buf : ByteArray) : Option String → ByteArray
  | none => buf.push 0
  | some s => pushStrU32 (buf.push 1) s

/-- Emit a canonical `IxON` `E9 0F 00 06` (`ToolReportKind.verifyReport = 0x00`) binary
report matching `Ix.Diagnostics.VerifyReport.decode` bit-for-bit (zero JSON).
Outcome tags: `0` = `accepted`, `1` = `rejected`. -/
def encodeVerifyReportE90F (accepted : Bool) (exitCode : UInt8)
    (tool target : String) (claimDigestHex? : Option String) (statement : String) : ByteArray :=
  -- Byte 4 = 0x00 (`Ix.Diagnostics.ToolReportKind.verifyReport`)
  let out := ByteArray.mk #[0xE9, 0x0F, 0x00, 0x06, 0x00, if accepted then 0 else 1, exitCode]
  let out := pushStrU32 out tool
  let out := pushStrU32 out target
  let out := pushOptStrU32 out claimDigestHex?
  let out := pushStrU32 out statement
  -- `abridged = false`, `diagnostics.size = 0`
  pushU32LE (out.push 0) 0

/-! ## Pure Soundness & Rejection Theorems -/

theorem checkElfStaticNoRust_no_dynamic {coreSz : Nat} {ps : List X86.Exe.Read.ProgramHeader}
    (hok : checkElfStaticNoRust coreSz ps = true) :
    ∀ p ∈ ps, p.kind ≠ ptDynamic := by
  unfold checkElfStaticNoRust at hok
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at hok
  intro p hp
  exact (hok.1 p hp).1

theorem checkElfStaticNoRust_no_interp {coreSz : Nat} {ps : List X86.Exe.Read.ProgramHeader}
    (hok : checkElfStaticNoRust coreSz ps = true) :
    ∀ p ∈ ps, p.kind ≠ ptInterp := by
  unfold checkElfStaticNoRust at hok
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at hok
  intro p hp
  exact (hok.1 p hp).2

theorem checkElfStaticNoRust_has_rx {coreSz : Nat} {ps : List X86.Exe.Read.ProgramHeader}
    (hok : checkElfStaticNoRust coreSz ps = true) :
    ∃ p ∈ ps, isRxLoadSegment coreSz p = true := by
  unfold checkElfStaticNoRust at hok
  simp only [Bool.and_eq_true, List.any_eq_true] at hok
  exact hok.2

theorem verifyRecheckImage_rejects_dynamic_or_interp
    {image : ByteArray} {coreSz : Nat} {certBytes : ByteArray}
    {elfView : X86.Exe.Read.View} {p : X86.Exe.Read.ProgramHeader}
    {expectedProp? : Option Crypto.B2M16.AddressV1} {arts : List CtArtifact}
    {expectedFunIds? : Option (List Nat)}
    (htr : X86.Exe.Cert.extractTrailer image = .ok (coreSz, certBytes))
    (helf : X86.Exe.Read.parse (image.extract 0 coreSz) = some elfView)
    (hmem : p ∈ elfView.programs)
    (hbad : p.kind = ptDynamic ∨ p.kind = ptInterp) :
    (verifyRecheckImage image expectedProp? arts expectedFunIds?).isOk = false := by
  unfold verifyRecheckImage
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
    htr, Except.mapError, helf]
  have hfalse : checkElfStaticNoRust coreSz elfView.programs = false := by
    cases hst : checkElfStaticNoRust coreSz elfView.programs with
    | false => rfl
    | true =>
      rcases hbad with hd | hi
      · exact absurd hd (checkElfStaticNoRust_no_dynamic hst p hmem)
      · exact absurd hi (checkElfStaticNoRust_no_interp hst p hmem)
  simp [hfalse, Except.isOk, Except.toBool]

theorem verifyRecheckImage_ok_implies_static_and_unified
    {image : ByteArray} {expectedProp? : Option Crypto.B2M16.AddressV1}
    {arts : List CtArtifact} {expectedFunIds? : Option (List Nat)}
    {sum : RecheckSummary}
    (hok : verifyRecheckImage image expectedProp? arts expectedFunIds? = .ok sum) :
    ∃ coreSz certBytes elfView cert,
      X86.Exe.Cert.extractTrailer image = .ok (coreSz, certBytes) ∧
      X86.Exe.Read.parse (image.extract 0 coreSz) = some elfView ∧
      checkElfStaticNoRust coreSz elfView.programs = true ∧
      verifyUnifiedCertAgainstElfV1 image coreSz certBytes arts expectedFunIds? = .ok cert ∧
      sum.coreSize = coreSz ∧
      sum.certSize = certBytes.size ∧
      sum.kind = cert.kind ∧
      sum.coreRoot = cert.payload.coreB2m16Root ∧
      sum.propertyClaim = cert.payload.publicPropertyClaim ∧
      sum.ctVerified = cert.payload.ctVerified ∧
      sum.staticZeroInterpZeroDynamic = true ∧
      (∀ exp, expectedProp? = some exp → cert.payload.publicPropertyClaim = exp) ∧
      (cert.kind = .recheckCert →
        ∃ inner, decodeRecheckBodyV1 cert.payload.innerPayload = .ok inner ∧
          funcRecordsConsistent inner.allowRbp inner.ctVerified inner.functions = true) := by
  unfold verifyRecheckImage at hok
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hok
  cases htr : X86.Exe.Cert.extractTrailer image with
  | error e => simp [htr, Except.mapError] at hok
  | ok pair =>
    rcases pair with ⟨coreSz, certBytes⟩
    simp only [htr, Except.mapError] at hok
    cases helf : X86.Exe.Read.parse (image.extract 0 coreSz) with
    | none => simp [helf] at hok
    | some elfView =>
      simp only [helf] at hok
      cases hst : checkElfStaticNoRust coreSz elfView.programs with
      | false => simp [hst] at hok
      | true =>
        simp only [hst, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
        cases hvu : verifyUnifiedCertAgainstElfV1 image coreSz certBytes arts expectedFunIds? with
        | error e => simp [hvu] at hok
        | ok cert =>
          simp only [hvu] at hok
          have hprop : ∀ exp, expectedProp? = some exp → cert.payload.publicPropertyClaim = exp := by
            cases hexp : expectedProp? with
            | none => intro _ h; cases h
            | some exp =>
              simp only [hexp] at hok
              by_cases hne : cert.payload.publicPropertyClaim ≠ exp
              · have hb : (cert.payload.publicPropertyClaim != exp) = true := by
                  rw [bne_iff_ne]; exact hne
                simp [hb] at hok
              · intro exp' heq
                cases heq
                exact Classical.not_not.mp hne
          have hinnerOk : cert.kind = .recheckCert →
              ∃ inner, decodeRecheckBodyV1 cert.payload.innerPayload = .ok inner ∧
                funcRecordsConsistent inner.allowRbp inner.ctVerified inner.functions = true := by
            intro hkind
            cases hexp : expectedProp? with
            | none =>
              simp only [hexp, hkind] at hok
              have hbeq : (PayloadKind.recheckCert == PayloadKind.recheckCert) = true := rfl
              rw [hbeq] at hok; simp only [↓reduceIte] at hok
              cases hi : decodeRecheckBodyV1 cert.payload.innerPayload with
              | error e => simp [hi] at hok
              | ok inner =>
                simp only [hi] at hok
                cases hcons : funcRecordsConsistent inner.allowRbp inner.ctVerified inner.functions with
                | false => simp [hcons] at hok
                | true => exact ⟨inner, rfl, hcons⟩
            | some exp =>
              have hp := hprop exp hexp
              simp only [hexp, hp, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hkind] at hok
              have hbeq : (PayloadKind.recheckCert == PayloadKind.recheckCert) = true := rfl
              rw [hbeq] at hok; simp only [↓reduceIte] at hok
              cases hi : decodeRecheckBodyV1 cert.payload.innerPayload with
              | error e => simp [hi] at hok
              | ok inner =>
                simp only [hi] at hok
                cases hcons : funcRecordsConsistent inner.allowRbp inner.ctVerified inner.functions with
                | false => simp [hcons] at hok
                | true => exact ⟨inner, rfl, hcons⟩
          have htail : sum = {
              coreSize := coreSz
              certSize := certBytes.size
              kind := cert.kind
              coreRoot := cert.payload.coreB2m16Root
              propertyClaim := cert.payload.publicPropertyClaim
              ctVerified := cert.payload.ctVerified
              hasPrivateComm := cert.payload.privateComm?.isSome
              staticZeroInterpZeroDynamic := true
            } := by
            cases hexp : expectedProp? with
            | none =>
              simp only [hexp] at hok
              cases hk : cert.kind with
              | transparentPqArg =>
                simp only [hk] at hok
                have hbf : (PayloadKind.transparentPqArg == PayloadKind.recheckCert) = false := rfl
                rw [hbf] at hok; simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hok
                exact hok.symm
              | zkPqArg =>
                simp only [hk] at hok
                have hbf : (PayloadKind.zkPqArg == PayloadKind.recheckCert) = false := rfl
                rw [hbf] at hok; simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hok
                exact hok.symm
              | recheckCert =>
                obtain ⟨inner, hi, hcons⟩ := hinnerOk hk
                simp only [hk] at hok
                have hbt : (PayloadKind.recheckCert == PayloadKind.recheckCert) = true := rfl
                rw [hbt] at hok
                simp only [↓reduceIte, hi, hcons, Bool.not_true, Bool.false_eq_true,
                  Except.ok.injEq] at hok
                exact hok.symm
            | some exp =>
              have hp := hprop exp hexp
              simp only [hexp, hp, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hok
              cases hk : cert.kind with
              | transparentPqArg =>
                simp only [hk] at hok
                have hbf : (PayloadKind.transparentPqArg == PayloadKind.recheckCert) = false := rfl
                rw [hbf] at hok; simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hok
                rw [hp]; exact hok.symm
              | zkPqArg =>
                simp only [hk] at hok
                have hbf : (PayloadKind.zkPqArg == PayloadKind.recheckCert) = false := rfl
                rw [hbf] at hok; simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hok
                rw [hp]; exact hok.symm
              | recheckCert =>
                obtain ⟨inner, hi, hcons⟩ := hinnerOk hk
                simp only [hk] at hok
                have hbt : (PayloadKind.recheckCert == PayloadKind.recheckCert) = true := rfl
                rw [hbt] at hok
                simp only [↓reduceIte, hi, hcons, Bool.not_true, Bool.false_eq_true,
                  Except.ok.injEq] at hok
                rw [hp]; exact hok.symm
          subst htail
          exact ⟨coreSz, certBytes, elfView, cert, rfl, helf, hst, hvu,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, hprop, hinnerOk⟩

theorem ixccRecheckExitCode_eq_zero_iff
    {image : ByteArray} {expectedProp? : Option Crypto.B2M16.AddressV1}
    {arts : List CtArtifact} {expectedFunIds? : Option (List Nat)} :
    ixccRecheckExitCode image expectedProp? arts expectedFunIds? = 0 ↔
      (verifyRecheckImage image expectedProp? arts expectedFunIds?).isOk = true := by
  unfold ixccRecheckExitCode
  cases verifyRecheckImage image expectedProp? arts expectedFunIds? <;> simp [Except.isOk, Except.toBool]

end IxCC.Verifiers.RecheckSelfHost
