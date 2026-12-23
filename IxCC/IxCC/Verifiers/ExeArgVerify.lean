import IxCC.Crypto.B2M16
import IxCC.Recheck.BinaryCert
import IxCC.Verifiers.IxonVerify
import IxCC.Verifiers.CertiFriV7Verify

/-! # End-to-End `ELF64 || E9 09 [0x00, 0x06]` Argument-Carrying Executable Verifier

Pure, total, `@[no_rc]`-friendly verifier combining:
1. `UnifiedBinaryCertV1` (`E9 09 [0x00, 0x06]`) decoding & `B2M16` body digest check;
2. `checkCoreAndSledV1`: `B2M16(zeroShdr(elf_core))` + strict `0xCC` RX page-tail sled;
3. Policy enforcement on `isaFeatureMask`, `ctVerified` (+ optional `CtArtifact` check),
   `maxStackBytes`, `seccompEnabled`, `allowedSyscallMask`, and optional `0xE1` `CommV1`
   private-source/witness commitment (zero source disclosure);
4. Full `CertiFriV7Verify.verifyV7ProofEnvelope` verification of the attached `0x02`
   (`F9 00` transparent) or `0x03` (`F9 02` ZK) PQ argument proof against `expectedClaim`. -/

set_option autoImplicit false

namespace IxCC.Verifiers.ExeArgVerify

open IxCC.Crypto.B2M16
open IxCC.Recheck.BinaryCert
open IxCC.Verifiers.CertiFriV7Verify

/-- Security policy enforced when verifying an argument-carrying executable. -/
structure ExeArgPolicy where
  /-- Require `PayloadKind.zkPqArg` (`0x03`, `F9 02` zero-knowledge proof). -/
  requireZk : Bool := false
  /-- Require `ctVerified = true` (and verified `CtArtifact`s if `arts` check requested). -/
  requireCt : Bool := false
  /-- Allow hardware floating-point determinism contract (`FpContract.ieeeRne1f80Det = 0x01`).
  When `false`, only `FpContract.noHwFp = 0x00` is accepted. -/
  allowHwFp : Bool := true
  /-- If `some ids`, require exact duplicate-free `CtArtifact` `funId` equality with `ids`
  when `ctVerified = true` (passed explicitly to `verifyUnifiedCertAgainstElfV1`). -/
  expectedCtFunIds? : Option (List Nat) := none
  /-- Bitmask of allowed Mode `0x04` ISA feature bits. -/
  allowedIsaMask : UInt64 := 0xFFFFFFFFFFFFFFFF
  /-- Maximum admitted stack bound in bytes. -/
  maxStackBytes : UInt64 := 16 * 1024 * 1024
  /-- Require `seccompEnabled = true`. -/
  requireSeccomp : Bool := true
  /-- Bitmask of permitted Linux syscalls (`allowedSyscallMask &&& ~~~policy == 0`). -/
  allowedSyscallMask : UInt64 := 0xFFFFFFFFFFFFFFFF
  /-- Require presence of an `0xE1` `CommV1` private-source commitment. -/
  requirePrivateComm : Bool := false
  /-- If `some c`, require `cert.payload.privateComm? == some c`. -/
  expectedComm? : Option IxCC.Crypto.B2M16.AddressV1 := none
  /-- If `some vk`, require `v7Header.shrinkerVkDigest64 == vk`. -/
  expectedVk? : Option IxCC.Crypto.B2M16.AddressV1 := none
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Summary returned by an accepted `verifyArgExeWithCore` / `verifyArgExeBundle` run. -/
structure VerifiedArgExe where
  kind : PayloadKind
  coreB2m16Root : IxCC.Crypto.B2M16.AddressV1
  publicPropertyClaim : IxCC.Crypto.B2M16.AddressV1
  isaFeatureMask : UInt64
  ctVerified : Bool
  fpContract : FpContract
  maxStackBytes : UInt64
  seccompEnabled : Bool
  allowedSyscallMask : UInt64
  privateComm? : Option IxCC.Crypto.B2M16.AddressV1
  v7Header : V7Header
  deriving BEq, DecidableEq, Repr

/-- Pad `core` with strict `0xCC` (`int3`) sled up to the 4 KiB page boundary and attach
a unified `E9 09 [0x00, 0x06]` trailer via `X86.Exe.Cert.attachTrailer`. -/
def attachUnifiedArgTrailer (core : ByteArray) (cert : UnifiedBinaryCertV1) :
    Except String ByteArray := do
  let trailerBytes := encodeUnifiedV1 cert
  (X86.Exe.Cert.attachTrailer core trailerBytes).mapError (fun e => e.render)

private def finishArgExe (cert : UnifiedBinaryCertV1) (v7h : V7Header) :
    Except String VerifiedArgExe :=
  if cert.kind == .transparentPqArg && v7h.zk then
    .error "exe arg verify: kind 0x02 (transparentPqArg) must carry F9 00, not F9 02"
  else
    let p := cert.payload
    .ok {
      kind := cert.kind
      coreB2m16Root := p.coreB2m16Root
      publicPropertyClaim := p.publicPropertyClaim
      isaFeatureMask := p.isaFeatureMask
      ctVerified := p.ctVerified
      fpContract := p.fpContract
      maxStackBytes := p.bounds.maxStackBytes
      seccompEnabled := p.bounds.seccompEnabled
      allowedSyscallMask := p.bounds.allowedSyscallMask
      privateComm? := p.privateComm?
      v7Header := v7h
    }

/-- True iff a caller-supplied `expectedFunIds?` would weaken or contradict
`policy.expectedCtFunIds?`. -/
def expectedFunIdsConflict (policyIds? callerIds? : Option (List Nat)) : Bool :=
  match policyIds?, callerIds? with
  | some _, none => true
  | some pIds, some cIds => pIds != cIds
  | none, _ => false

/-- Verify an `ELF64` core image + `coreSz` + raw `E9 09 [0x00, 0x06]` trailer bytes
against `expectedClaim` and `policy` (zero source disclosure). -/
def verifyArgExeWithCore (image : ByteArray) (coreSz : Nat) (certBytes : ByteArray)
    (expectedClaim : IxCC.Crypto.B2M16.AddressV1) (policy : ExeArgPolicy := {})
    (arts : List CtArtifact := [])
    (expectedFunIds? : Option (List Nat) := policy.expectedCtFunIds?) :
    Except String VerifiedArgExe :=
  if expectedFunIdsConflict policy.expectedCtFunIds? expectedFunIds? then
    .error "exe arg verify: expectedFunIds? weakens or disagrees with policy.expectedCtFunIds?"
  else
    match verifyUnifiedCertAgainstElfV1 image coreSz certBytes arts expectedFunIds? with
    | .error e => .error e
    | .ok cert =>
      let p := cert.payload
      if cert.kind == .recheckCert then
        .error "exe arg verify: E9 09 kind 0x01 (recheckCert) carries no F9 00/02 PQ argument"
      else if cert.kind == .transparentPqArg && policy.requireZk then
        .error "exe arg verify: policy requires ZK argument (0x03 / F9 02), got 0x02 / F9 00"
      else if p.publicPropertyClaim != expectedClaim then
        .error "exe arg verify: publicPropertyClaim does not match expected claim"
      else if (p.isaFeatureMask &&& (~~~policy.allowedIsaMask)) != 0 then
        .error "exe arg verify: isaFeatureMask exceeds policy.allowedIsaMask"
      else if policy.requireCt && !p.ctVerified then
        .error "exe arg verify: policy requires ctVerified = true"
      else if !policy.allowHwFp && p.fpContract != .noHwFp then
        .error "exe arg verify: policy disallows hardware floating-point contract (requires noHwFp)"
      else if p.bounds.maxStackBytes > policy.maxStackBytes then
        .error "exe arg verify: maxStackBytes exceeds policy.maxStackBytes"
      else if policy.requireSeccomp && !p.bounds.seccompEnabled then
        .error "exe arg verify: policy requires seccompEnabled = true"
      else if (p.bounds.allowedSyscallMask &&& (~~~policy.allowedSyscallMask)) != 0 then
        .error "exe arg verify: allowedSyscallMask exceeds policy.allowedSyscallMask"
      else if policy.requirePrivateComm && p.privateComm?.isNone then
        .error "exe arg verify: policy requires 0xE1 CommV1 private-source commitment"
      else if match policy.expectedComm? with
              | some expComm => p.privateComm? != some expComm
              | none => false then
        .error "exe arg verify: 0xE1 CommV1 private-source commitment mismatch"
      else
        match verifyV7ProofEnvelope p.innerPayload expectedClaim policy.expectedVk?
            (policy.requireZk || cert.kind == .zkPqArg) with
        | .error e => .error e
        | .ok v7h => finishArgExe cert v7h

/-- Verify a self-contained `ELF64 || 0xCC sled || E9 09 [0x00, 0x06]` executable bundle
by extracting the embedded trailer with `X86.Exe.Cert.extractTrailer` and running all checks. -/
def verifyArgExeBundle (bundle : ByteArray) (expectedClaim : IxCC.Crypto.B2M16.AddressV1)
    (policy : ExeArgPolicy := {}) (arts : List CtArtifact := [])
    (expectedFunIds? : Option (List Nat) := policy.expectedCtFunIds?) :
    Except String VerifiedArgExe := do
  let (coreSz, trailerBytes) ←
    (X86.Exe.Cert.extractTrailer bundle).mapError (fun e => e.render)
  verifyArgExeWithCore bundle coreSz trailerBytes expectedClaim policy arts expectedFunIds?

/-! ## Soundness & Tamper-Rejection Theorems -/

theorem verifyArgExeWithCore_rejects_recheck_only {image certBytes : ByteArray}
    {coreSz : Nat} {expectedClaim : IxCC.Crypto.B2M16.AddressV1} {policy : ExeArgPolicy}
    {arts : List CtArtifact} {expectedFunIds? : Option (List Nat)}
    {cert : UnifiedBinaryCertV1}
    (hv : verifyUnifiedCertAgainstElfV1 image coreSz certBytes arts expectedFunIds? = .ok cert)
    (hk : cert.kind = .recheckCert) :
    (verifyArgExeWithCore image coreSz certBytes expectedClaim policy arts expectedFunIds?).isOk = false := by
  unfold verifyArgExeWithCore
  by_cases hids : expectedFunIdsConflict policy.expectedCtFunIds? expectedFunIds? = true
  · rw [ite_eq_left hids]; rfl
  · rw [ite_eq_right hids, hv]
    dsimp only
    rw [hk]
    have hbeq : (PayloadKind.recheckCert == PayloadKind.recheckCert) = true := rfl
    simp only [hbeq, ↓reduceIte, Except.isOk, Except.toBool]

theorem verifyArgExeWithCore_rejects_core_or_sled_tamper {image certBytes : ByteArray}
    {coreSz : Nat} {expectedClaim : IxCC.Crypto.B2M16.AddressV1} {policy : ExeArgPolicy}
    {arts : List CtArtifact} {expectedFunIds? : Option (List Nat)} {err : String}
    (hfail : checkCoreAndSledV1 image coreSz
      ((decodeUnifiedV1 certBytes).toOption.getD default).payload.coreB2m16Root = .error err)
    (hdec : ∃ c, decodeUnifiedV1 certBytes = .ok c) :
    (verifyArgExeWithCore image coreSz certBytes expectedClaim policy arts expectedFunIds?).isOk = false := by
  obtain ⟨c, hc⟩ := hdec
  simp only [hc, Except.toOption, Option.getD_some] at hfail
  unfold verifyArgExeWithCore
  by_cases hids : expectedFunIdsConflict policy.expectedCtFunIds? expectedFunIds? = true
  · rw [ite_eq_left hids]; rfl
  · rw [ite_eq_right hids]
    unfold verifyUnifiedCertAgainstElfV1
    simp only [hc, hfail, bind, Except.bind, Except.isOk, Except.toBool]

theorem verifyArgExeWithCore_ok_spec {image certBytes : ByteArray}
    {coreSz : Nat} {expectedClaim : IxCC.Crypto.B2M16.AddressV1} {policy : ExeArgPolicy}
    {arts : List CtArtifact} {expectedFunIds? : Option (List Nat)} {res : VerifiedArgExe}
    (hok : verifyArgExeWithCore image coreSz certBytes expectedClaim policy arts expectedFunIds? = .ok res) :
    (res.kind = .transparentPqArg ∨ res.kind = .zkPqArg) ∧
    (policy.requireZk = true → res.kind = .zkPqArg) ∧
    res.publicPropertyClaim = expectedClaim ∧
    res.v7Header.claimDigest64.toBytes = expectedClaim.hash ∧
    meetsCdhz25Floor res.v7Header.params = true ∧
    (res.isaFeatureMask &&& (~~~policy.allowedIsaMask)) = 0 ∧
    (policy.requireCt = true → res.ctVerified = true) ∧
    (policy.allowHwFp = false → res.fpContract = .noHwFp) ∧
    res.maxStackBytes ≤ policy.maxStackBytes ∧
    (policy.requireSeccomp = true → res.seccompEnabled = true) ∧
    (res.allowedSyscallMask &&& (~~~policy.allowedSyscallMask)) = 0 ∧
    (policy.requirePrivateComm = true → res.privateComm?.isSome = true) ∧
    (res.kind = .zkPqArg → res.v7Header.zk = true ∧ res.v7Header.fixedOuterShape = true ∧
      res.v7Header.saltBytes = zkLeafSaltBytes.toUInt8) ∧
    (res.kind = .transparentPqArg → res.v7Header.zk = false) ∧
    (∃ cert, verifyUnifiedCertAgainstElfV1 image coreSz certBytes arts expectedFunIds? = .ok cert ∧
      cert.payload.coreB2m16Root = res.coreB2m16Root ∧
      checkCoreAndSledV1 image coreSz res.coreB2m16Root = .ok () ∧
      (res.ctVerified = true →
        arts ≠ [] ∧ ctFunIdCoverageOk arts expectedFunIds? = true ∧ (arts.map (·.funId)).Nodup)) := by
  unfold verifyArgExeWithCore at hok
  by_cases hids : expectedFunIdsConflict policy.expectedCtFunIds? expectedFunIds? = true
  · rw [ite_eq_left hids] at hok; cases hok
  rw [ite_eq_right hids] at hok
  cases hv : verifyUnifiedCertAgainstElfV1 image coreSz certBytes arts expectedFunIds? with
  | error e => rw [hv] at hok; cases hok
  | ok cert =>
    rw [hv] at hok
    dsimp only at hok
    have ⟨_, hsled, hctImp⟩ := verifyUnifiedCertAgainstElfV1_ok_implies_bound hv
    by_cases hk : (cert.kind == .recheckCert) = true
    · rw [ite_eq_left hk] at hok; cases hok
    rw [ite_eq_right hk] at hok
    by_cases hzk : (cert.kind == .transparentPqArg && policy.requireZk) = true
    · rw [ite_eq_left hzk] at hok; cases hok
    rw [ite_eq_right hzk] at hok
    by_cases hcl : (cert.payload.publicPropertyClaim != expectedClaim) = true
    · rw [ite_eq_left hcl] at hok; cases hok
    rw [ite_eq_right hcl] at hok
    by_cases hisa : (cert.payload.isaFeatureMask &&& (~~~policy.allowedIsaMask) != 0) = true
    · rw [ite_eq_left hisa] at hok; cases hok
    rw [ite_eq_right hisa] at hok
    by_cases hct : (policy.requireCt && !cert.payload.ctVerified) = true
    · rw [ite_eq_left hct] at hok; cases hok
    rw [ite_eq_right hct] at hok
    by_cases hfp : (!policy.allowHwFp && cert.payload.fpContract != .noHwFp) = true
    · rw [ite_eq_left hfp] at hok; cases hok
    rw [ite_eq_right hfp] at hok
    by_cases hstk : cert.payload.bounds.maxStackBytes > policy.maxStackBytes
    · rw [ite_eq_left hstk] at hok; cases hok
    rw [ite_eq_right hstk] at hok
    by_cases hsec : (policy.requireSeccomp && !cert.payload.bounds.seccompEnabled) = true
    · rw [ite_eq_left hsec] at hok; cases hok
    rw [ite_eq_right hsec] at hok
    by_cases hsys : (cert.payload.bounds.allowedSyscallMask &&& (~~~policy.allowedSyscallMask) != 0) = true
    · rw [ite_eq_left hsys] at hok; cases hok
    rw [ite_eq_right hsys] at hok
    by_cases hpc : (policy.requirePrivateComm && cert.payload.privateComm?.isNone) = true
    · rw [ite_eq_left hpc] at hok; cases hok
    rw [ite_eq_right hpc] at hok
    by_cases hcomm : (match policy.expectedComm? with
        | some expComm => cert.payload.privateComm? != some expComm
        | none => false) = true
    · rw [ite_eq_left hcomm] at hok; cases hok
    rw [ite_eq_right hcomm] at hok
    cases hv7e : verifyV7ProofEnvelope cert.payload.innerPayload expectedClaim
        policy.expectedVk? (policy.requireZk || cert.kind == .zkPqArg) with
    | error e => rw [hv7e] at hok; cases hok
    | ok v7h =>
      rw [hv7e] at hok
      unfold finishArgExe at hok
      by_cases hbij : (cert.kind == .transparentPqArg && v7h.zk) = true
      · simp only [hbij, ↓reduceIte] at hok; cases hok
      · simp only [hbij] at hok
        have hres := Except.ok.inj hok
        subst hres
        have hv7 := verifyV7ProofEnvelope_implies_certified_header hv7e
        have hkind : cert.kind = .transparentPqArg ∨ cert.kind = .zkPqArg := by
          cases hck : cert.kind with
          | recheckCert =>
            have hb : (PayloadKind.recheckCert == PayloadKind.recheckCert) = true := rfl
            simp [hck, hb] at hk
          | transparentPqArg => exact .inl rfl
          | zkPqArg => exact .inr rfl
        refine ⟨hkind, ?_, ?_, hv7.2.1, hv7.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ⟨cert, rfl, rfl, hsled, fun hctTrue => by
            have ⟨hne, hcov, hnd, _⟩ := hctImp hctTrue
            exact ⟨hne, hcov, hnd⟩⟩⟩
        · intro hrz
          rcases hkind with htr | hzk'
          · have hb : (PayloadKind.transparentPqArg == PayloadKind.transparentPqArg) = true := rfl
            simp [htr, hb, hrz] at hzk
          · exact hzk'
        · simpa [bne_iff_ne] using hcl
        · simpa [bne_iff_ne] using hisa
        · intro hrc; simpa [hrc] using hct
        · intro hnoFp
          cases hfc : cert.payload.fpContract with
          | noHwFp => rfl
          | ieeeRne1f80Det =>
            simp [hnoFp, hfc] at hfp
            exact absurd (by decide : (FpContract.ieeeRne1f80Det != FpContract.noHwFp) = true) (by simp [hfp])
        · exact UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp (by simpa [gt_iff_lt] using hstk))
        · intro hrs; simpa [hrs] using hsec
        · simpa [bne_iff_ne] using hsys
        · intro hrp
          cases hpm : cert.payload.privateComm? with
          | none => simp [hrp, hpm] at hpc
          | some _ => rfl
        · intro hzk'
          dsimp only at hzk'
          have hb : (PayloadKind.zkPqArg == PayloadKind.zkPqArg) = true := rfl
          have hzv := hv7.2.2.1 (by simp [hzk', hb])
          exact ⟨hzv, hv7.2.2.2 hzv⟩
        · intro htr'
          dsimp only at htr'
          have hb : (PayloadKind.transparentPqArg == PayloadKind.transparentPqArg) = true := rfl
          cases hvz : v7h.zk with
          | false => rfl
          | true => simp [htr', hb, hvz] at hbij

end IxCC.Verifiers.ExeArgVerify
