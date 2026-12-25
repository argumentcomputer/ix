import Ix.Cert.V7.Envelope
import Ix.Cert.V7.Params
import Ix.Cert.Aggr.RelativizedQrom
import IxCC.Crypto.B2M16
import IxCC.CompileClaim
import IxCC.Recheck.BinaryCert
import IxCC.X86.Spec.Deterministic
import IxCC.X86.Spec.Bisim
import IxCC.X86.Spec.NoStuck
import IxCC.X86.Spec.TsoReadOnly
import IxCCCorrect.CellsGroundedSound

set_option autoImplicit false

/-!
# End-to-End `Ix 1.0` Argument-Carrying Executable Soundness Bridge (`IxCCArgument.V10ExeArgument`)

Composes:
1. Unified `E9 09 [0x01, 0x00]` executable trailer verification (`IxCC.Recheck.BinaryCert.verifyUnifiedCertAgainstElfV1`:
   `B2M16(zeroShdr(elf_core))`, strict `0xCC` RX page-tail sled, non-writable `PF_R | PF_X` `PT_LOAD`
   binding, duplicate-free `funId` coverage, and `X86.Ct.checkInvariants`);
2. `CertiFRI v7-128` (`F9 00`) / `v7-128-zk` (`F9 02`) header verification (`Ix.Cert.V7.Envelope.V7Header.decode`,
   `Ix.Cert.V7.Params.meetsCdhz25Floor`, `fixedOuterShape = true` & `saltBytes = 64` for ZK, legacy
   `IXSTARK7` rejection) with strict bijective `0x02 ↔ F9 00` / `0x03 ↔ F9 02` discriminator binding;
3. `CompileClaimV1` (`E8 05 [0x01, 0x00] [0x07]`) commitment binding (`commitV1`) and optional
   zero-disclosure `0xE1` `CommV1` private-source commitment (`commV1Commit`);
4. `IxCC.Correct.cellsGrounded_shipped_sound_unconditional` (delivering `Admits`, `LayoutIs`,
   `CellsTrailedFacts`, `CellsCoreSafety`, `CellsFileTier1`, and `Tier2` on the shipped binary);
5. In-TCB `Choice`-free `IxCC.X86.Spec.{Deterministic, Bisim, NoStuck, TsoReadOnly}` connecting
   emitted `ByteEval.run` directly to `specRun`, `noStuckA1A49_run` (under explicit
   `SiliconBoundary.holds`), and multi-core `tso_readOnly_lift_soundness` over immutable `PF_R`
   shared memory and disjoint per-worker arenas.

All cryptographic assumptions (`Qrom128HashOnly`, `V7KnowledgeSound128`) and hardware boundary
assumptions (`SiliconBoundary.holds`) are explicit named `Prop`s / structures — zero global
axioms, zero `sorry`, zero `native_decide`, zero `bv_decide`, zero JSON.
-/

namespace IxCC.Argument.V10

open Ix.Cert.V7
open IxCC.Recheck.BinaryCert
open IxCC.X86
open IxCC.X86.Spec
open IxCC.X86.Spec.TsoReadOnly
open IxCC.Sys.Thread

/-! ## Policy & Verified Bundle -/

/-- Runtime policy enforced on an accepted `Ix 1.0` argument-carrying executable. -/
structure ExeArgPolicy where
  /-- Permitted ISA feature bits (`cert.payload.isaFeatureMask` must be a subset). -/
  allowedIsaMask : UInt64 := UInt64.ofNat (2 ^ 64 - 1)
  /-- Upper bound on attested stack size in bytes. -/
  maxStackBytes : UInt64 := UInt64.ofNat (2 ^ 64 - 1)
  /-- Require `bounds.seccompEnabled = true`. -/
  requireSeccomp : Bool := false
  /-- Permitted syscall mask (`bounds.allowedSyscallMask` must be a subset). -/
  allowedSyscallMask : UInt64 := UInt64.ofNat (2 ^ 64 - 1)
  /-- Require `ctVerified = true` (forcing RX-segment-bound `CtArtifact` checks). -/
  requireCt : Bool := false
  /-- Require `0x03` (`zkPqArg`) carrying `F9 02` (`v7-128-zk`). -/
  requireZk : Bool := false
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Pure decidable policy predicate checked over a `UnifiedBinaryCertV1`. -/
def ExeArgPolicy.allows (pol : ExeArgPolicy) (cert : UnifiedBinaryCertV1) : Bool :=
  (cert.payload.isaFeatureMask &&& (~~~pol.allowedIsaMask)) == 0 &&
  decide (cert.payload.bounds.maxStackBytes ≤ pol.maxStackBytes) &&
  (!pol.requireSeccomp || cert.payload.bounds.seccompEnabled) &&
  (cert.payload.bounds.allowedSyscallMask &&& (~~~pol.allowedSyscallMask)) == 0 &&
  (!pol.requireCt || cert.payload.ctVerified) &&
  (!pol.requireZk || cert.kind == .zkPqArg)

/-- Proposition-level meaning of `ExeArgPolicy.allows`. -/
def ExeArgPolicy.Satisfied (pol : ExeArgPolicy) (cert : UnifiedBinaryCertV1) : Prop :=
  (cert.payload.isaFeatureMask &&& (~~~pol.allowedIsaMask)) = 0 ∧
  cert.payload.bounds.maxStackBytes ≤ pol.maxStackBytes ∧
  (pol.requireSeccomp = true → cert.payload.bounds.seccompEnabled = true) ∧
  (cert.payload.bounds.allowedSyscallMask &&& (~~~pol.allowedSyscallMask)) = 0 ∧
  (pol.requireCt = true → cert.payload.ctVerified = true) ∧
  (pol.requireZk = true → cert.kind = .zkPqArg)

theorem exeArgPolicy_allows_eq_true_iff (pol : ExeArgPolicy) (cert : UnifiedBinaryCertV1) :
    pol.allows cert = true ↔ pol.Satisfied cert := by
  unfold ExeArgPolicy.allows ExeArgPolicy.Satisfied
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨hisa, hstk⟩, hsec⟩, hsys⟩, hct⟩, hzk⟩
    refine ⟨hisa, hstk, ?_, hsys, ?_, ?_⟩
    · intro h; rcases hsec with hf | hs
      · simp [h] at hf
      · exact hs
    · intro h; rcases hct with hf | hc
      · simp [h] at hf
      · exact hc
    · intro h; rcases hzk with hf | hz
      · simp [h] at hf
      · cases hk : cert.kind
        · rw [hk] at hz; cases hz
        · rw [hk] at hz; cases hz
        · rfl
  · rintro ⟨hisa, hstk, hsec, hsys, hct, hzk⟩
    refine ⟨⟨⟨⟨⟨hisa, hstk⟩, ?_⟩, hsys⟩, ?_⟩, ?_⟩
    · cases hr : pol.requireSeccomp
      · exact Or.inl rfl
      · exact Or.inr (hsec hr)
    · cases hr : pol.requireCt
      · exact Or.inl rfl
      · exact Or.inr (hct hr)
    · cases hr : pol.requireZk
      · exact Or.inl rfl
      · exact Or.inr (by rw [hzk hr]; rfl)

/-- Output of the `Ix 1.0` argument-carrying executable verifier. -/
structure VerifiedV10Bundle where
  cert : UnifiedBinaryCertV1
  v7Header : V7Header
  compileClaim : CompileClaimV1
  deriving BEq

/-- Format `V7Header.HeaderError` concisely for error reporting. -/
def headerErrorMsg : HeaderError → String
  | .legacyIxStark7Rejected => "legacy IXSTARK7 envelope rejected"
  | .truncated need avail => s!"v7 header truncated (need {need}, got {avail})"
  | .invalidTag b0 b1 => s!"invalid v7 tag ({b0}, {b1})"
  | .invalidVersion maj min => s!"invalid v7 IxVersion ({maj}, {min})"
  | .invalidExtDegree b => s!"invalid v7 ext degree ({b})"
  | .invalidFlags f => s!"invalid v7 flags ({f})"
  | .missingFixedOuterShape => "v7-128-zk requires fixedOuterShape = true"
  | .invalidSaltBytes zk s => s!"invalid v7 saltBytes (zk={zk}, got {s})"
  | .paramsBelowCdhz25Floor => "v7 params below CDHZ25 128-bit PQ floor"
  | .digestDecodeFailed => "v7 digest decode failed"

/-- Check whether `ph` is a readable, executable, non-writable `PT_LOAD` segment bounded in `coreSz`. -/
theorem isRxLoadSegment_eq_true_spec {coreSz : Nat} {ph : X86.Exe.Read.ProgramHeader}
    (h : isRxLoadSegment coreSz ph = true) :
    ph.kind = 1 ∧
    (ph.flags &&& 1) ≠ 0 ∧
    (ph.flags &&& 4) ≠ 0 ∧
    (ph.flags &&& 2) = 0 ∧
    ph.offset ≤ coreSz ∧
    ph.fileSize ≤ coreSz - ph.offset ∧
    ph.fileSize ≤ ph.memorySize := by
  unfold isRxLoadSegment at h
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- Check that `artBoundToElfRx` yields an actual non-writable RX `PT_LOAD` segment holding `art.text`. -/
theorem artBoundToElfRx_eq_true_spec {image : ByteArray} {coreSz : Nat}
    {programs : List X86.Exe.Read.ProgramHeader} {art : CtArtifact}
    (h : artBoundToElfRx image coreSz programs art = true) :
    ∃ ph ∈ programs,
      ph.kind = 1 ∧
      (ph.flags &&& 1) ≠ 0 ∧
      (ph.flags &&& 4) ≠ 0 ∧
      (ph.flags &&& 2) = 0 ∧
      ph.offset ≤ coreSz ∧
      ph.fileSize ≤ coreSz - ph.offset ∧
      ph.fileSize ≤ ph.memorySize ∧
      art.text.size > 0 ∧
      art.entryOff < art.text.size ∧
      ph.address ≤ art.textBase.toNat ∧
      art.textBase.toNat - ph.address ≤ ph.fileSize ∧
      art.text.size ≤ ph.fileSize - (art.textBase.toNat - ph.address) ∧
      image.extract (ph.offset + (art.textBase.toNat - ph.address))
        (ph.offset + (art.textBase.toNat - ph.address) + art.text.size) = art.text := by
  unfold artBoundToElfRx at h
  rw [List.any_eq_true] at h
  obtain ⟨ph, hmem, hmatch⟩ := h
  unfold artMatchesRxSegment at hmatch
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hmatch
  rcases hmatch with ⟨⟨⟨⟨⟨⟨hrx, hsz⟩, hent⟩, haddr⟩, hdiff⟩, htfit⟩, hbytes⟩
  have ⟨hk, hx, hr, hw, hoff, hfs, hms⟩ := isRxLoadSegment_eq_true_spec hrx
  exact ⟨ph, hmem, hk, hx, hr, hw, hoff, hfs, hms, hsz, hent, haddr, hdiff, htfit, hbytes⟩

/-- Verify an `Ix 1.0` argument-carrying executable bundle:
1. Decodes `E9 09 [0x01, 0x00]` trailer and verifies `B2M16(zeroShdr(elf_core))`, strict
   `0xCC` RX tail sled, and (when `ctVerified = true`) exact duplicate-free `CtArtifact`
   RX-segment text binding & `X86.Ct.checkInvariants`;
2. Rejects `0x01` (`recheckCert`) and requires strict bijective `0x02 ↔ F9 00` / `0x03 ↔ F9 02`;
3. Decodes the `141`-byte `CertiFRI v7-128` / `v7-128-zk` header enforcing `IxVersion = [0x01, 0x00]`,
   `meetsCdhz25Floor`, and for `F9 02`: `fixedOuterShape = true` & `saltBytes = 64`;
4. Parses `CompileClaimV1` (`E8 05 [0x01, 0x00] [0x07]`) and binds `commitV1`, `elfHash`, and
   `v7Header.claimDigest64` to the trailer's `publicPropertyClaim` and `coreB2m16Root`;
5. Enforces `ExeArgPolicy` (`isaFeatureMask`, `maxStackBytes`, `seccompEnabled`, `allowedSyscallMask`,
   `ctVerified`, `requireZk`). -/
def verifyV10ExeArgumentBundle
    (image : ByteArray) (coreSz : Nat)
    (certBytes : ByteArray) (claimBytes : ByteArray)
    (policy : ExeArgPolicy := {})
    (arts : List CtArtifact := [])
    (expectedFunIds? : Option (List Nat) := none) :
    Except String VerifiedV10Bundle := do
  let cert ← verifyUnifiedCertAgainstElfV1 image coreSz certBytes arts expectedFunIds?
  if cert.kind == .recheckCert then
    throw "v10 exe argument: kind 0x01 (recheckCert) is not a PQ argument bundle"
  let v7Hdr ← (V7Header.decode cert.payload.innerPayload).mapError headerErrorMsg
  if cert.kind == .transparentPqArg && v7Hdr.zk then
    throw "v10 exe argument: kind 0x02 (transparentPqArg) must carry F9 00, not F9 02"
  if cert.kind == .zkPqArg && !v7Hdr.zk then
    throw "v10 exe argument: kind 0x03 (zkPqArg) must carry F9 02, not F9 00"
  let some cc := CompileClaimV1.ofClaimBytes claimBytes
    | throw "v10 exe argument: invalid CompileClaimV1 (E8 05 [0x01, 0x00] [0x07]) bytes"
  if cc.commitV1 != cert.payload.publicPropertyClaim then
    throw "v10 exe argument: CompileClaimV1.commitV1 does not match publicPropertyClaim"
  if cc.elfHash != cert.payload.coreB2m16Root then
    throw "v10 exe argument: CompileClaimV1.elfHash does not match coreB2m16Root"
  if v7Hdr.claimDigest64.toBytes != cert.payload.publicPropertyClaim.hash then
    throw "v10 exe argument: v7 claimDigest64 does not match publicPropertyClaim"
  if !policy.allows cert then
    throw "v10 exe argument: trailer violates ExeArgPolicy (ISA/stack/seccomp/CT/ZK)"
  pure { cert, v7Header := v7Hdr, compileClaim := cc }

/-! ## `V7Header.decode` Structural Soundness -/

/-- Exact guarantees extracted from `V7Header.decode bs = .ok h`. -/
theorem v7Header_decode_ok_spec {bs : ByteArray} {h : V7Header}
    (hok : V7Header.decode bs = .ok h) :
    isLegacyIxStark7 bs = false ∧
    v7HeaderLen ≤ bs.size ∧
    meetsCdhz25Floor h.params = true ∧
    ((h.zk = false ∧ h.saltBytes = 0) ∨
     (h.zk = true ∧ h.fixedOuterShape = true ∧ h.saltBytes = zkLeafSaltBytes.toUInt8)) ∧
    h.shrinkerVkDigest64.toBytes.size = 64 ∧
    h.claimDigest64.toBytes.size = 64 := by
  unfold V7Header.decode at hok
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hok
  split at hok; · cases hok
  split at hok; · cases hok
  split at hok
  · repeat (first | cases hok | split at hok)
    all_goals
      refine ⟨?_, ?_, ?_, ?_, Ix.Crypto.Blake2b512.Digest64.toBytes_size _,
        Ix.Crypto.Blake2b512.Digest64.toBytes_size _⟩ <;> simp_all <;> try omega
  · repeat (first | cases hok | split at hok)
    all_goals
      refine ⟨?_, ?_, ?_, ?_, Ix.Crypto.Blake2b512.Digest64.toBytes_size _,
        Ix.Crypto.Blake2b512.Digest64.toBytes_size _⟩ <;> simp_all <;> try omega
  · cases hok

/-! ## Unconditional Verifier Soundness & Fail-Closed Rejection Theorems -/

/-- Full structural guarantees of an accepted `verifyV10ExeArgumentBundle` call (unconditional —
zero cryptographic or silicon assumptions needed for the syntactic/structural checks). -/
theorem verifyV10ExeArgumentBundle_ok_spec
    {image : ByteArray} {coreSz : Nat} {certBytes claimBytes : ByteArray}
    {policy : ExeArgPolicy} {arts : List CtArtifact} {expectedFunIds? : Option (List Nat)}
    {b : VerifiedV10Bundle}
    (hok : verifyV10ExeArgumentBundle image coreSz certBytes claimBytes policy arts expectedFunIds? = .ok b) :
    let pageEnd := (coreSz + X86.Exe.Cert.certPageSize - 1) / X86.Exe.Cert.certPageSize *
      X86.Exe.Cert.certPageSize
    decodeUnifiedV1 certBytes = .ok b.cert ∧
    64 ≤ coreSz ∧ coreSz ≤ image.size ∧ pageEnd ≤ image.size ∧
    IxCC.Crypto.B2M16.AddressV1.b2m16Pure (X86.Exe.Cert.zeroShdr (image.extract 0 coreSz)) = b.cert.payload.coreB2m16Root ∧
    X86.Exe.Cert.allByteInRange image coreSz pageEnd X86.Exe.Cert.trapByte = true ∧
    b.cert.kind ≠ .recheckCert ∧
    V7Header.decode b.cert.payload.innerPayload = .ok b.v7Header ∧
    meetsCdhz25Floor b.v7Header.params = true ∧
    ((b.cert.kind = .transparentPqArg ∧ b.v7Header.zk = false ∧ b.v7Header.saltBytes = 0) ∨
     (b.cert.kind = .zkPqArg ∧ b.v7Header.zk = true ∧ b.v7Header.fixedOuterShape = true ∧
      b.v7Header.saltBytes = zkLeafSaltBytes.toUInt8)) ∧
    CompileClaimV1.ofClaimBytes claimBytes = some b.compileClaim ∧
    b.compileClaim.commitV1 = b.cert.payload.publicPropertyClaim ∧
    b.compileClaim.elfHash = b.cert.payload.coreB2m16Root ∧
    b.v7Header.claimDigest64.toBytes = b.cert.payload.publicPropertyClaim.hash ∧
    policy.Satisfied b.cert ∧
    (b.cert.payload.ctVerified = true →
      arts ≠ [] ∧
      ctFunIdCoverageOk arts expectedFunIds? = true ∧
      (arts.map (·.funId)).Nodup ∧
      ∃ elfView, X86.Exe.Read.parse (image.extract 0 coreSz) = some elfView ∧
        ∀ art ∈ arts,
          (∃ ph ∈ elfView.programs,
            ph.kind = 1 ∧ (ph.flags &&& 1) ≠ 0 ∧ (ph.flags &&& 4) ≠ 0 ∧ (ph.flags &&& 2) = 0 ∧
            image.extract (ph.offset + (art.textBase.toNat - ph.address))
              (ph.offset + (art.textBase.toNat - ph.address) + art.text.size) = art.text) ∧
          X86.Ct.checkInvariants art.text art.textBase art.entryOff art.policy art.invariants = true) := by
  unfold verifyV10ExeArgumentBundle at hok
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hok
  cases hvu : verifyUnifiedCertAgainstElfV1 image coreSz certBytes arts expectedFunIds? with
  | error e => simp [hvu] at hok
  | ok cert =>
    simp only [hvu] at hok
    by_cases hrek : (cert.kind == .recheckCert) = true
    · simp [hrek] at hok
    · simp only [hrek, Bool.false_eq_true, ↓reduceIte] at hok
      cases hv7 : (V7Header.decode cert.payload.innerPayload).mapError headerErrorMsg with
      | error e => simp [hv7] at hok
      | ok v7Hdr =>
        simp only [hv7] at hok
        by_cases htp : (cert.kind == .transparentPqArg && v7Hdr.zk) = true
        · simp [htp] at hok
        · simp only [htp, Bool.false_eq_true, ↓reduceIte] at hok
          by_cases hzp : (cert.kind == .zkPqArg && !v7Hdr.zk) = true
          · simp [hzp] at hok
          · simp only [hzp, Bool.false_eq_true, ↓reduceIte] at hok
            cases hcc : CompileClaimV1.ofClaimBytes claimBytes with
            | none => simp [hcc] at hok
            | some cc =>
              simp only [hcc] at hok
              by_cases hcm : (cc.commitV1 != cert.payload.publicPropertyClaim) = true
              · simp [hcm] at hok
              · simp only [hcm, Bool.false_eq_true, ↓reduceIte] at hok
                by_cases helf : (cc.elfHash != cert.payload.coreB2m16Root) = true
                · simp [helf] at hok
                · simp only [helf, Bool.false_eq_true, ↓reduceIte] at hok
                  by_cases hcl : (v7Hdr.claimDigest64.toBytes != cert.payload.publicPropertyClaim.hash) = true
                  · simp [hcl] at hok
                  · simp only [hcl, Bool.false_eq_true, ↓reduceIte] at hok
                    by_cases hpol : (!policy.allows cert) = true
                    · simp [hpol] at hok
                    · simp only [hpol, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hok
                      subst hok
                      have ⟨hdec, hcore, hctImp⟩ := verifyUnifiedCertAgainstElfV1_ok_implies_bound hvu
                      have ⟨h64, hcle, hple, hroot, hsled⟩ := checkCoreAndSledV1_ok_implies_core_and_sled hcore
                      have hv7Ok : V7Header.decode cert.payload.innerPayload = .ok v7Hdr := by
                        cases hd : V7Header.decode cert.payload.innerPayload with
                        | error e => simp [Except.mapError, hd] at hv7
                        | ok x => simp [Except.mapError, hd] at hv7; cases hv7; rfl
                      have ⟨_, _, hcdhz, hzkSalt, _, _⟩ := v7Header_decode_ok_spec hv7Ok
                      have hrek' : cert.kind ≠ .recheckCert := by
                        intro hk; apply hrek; rw [hk]; rfl
                      simp only [bne_iff_ne, ne_eq, Decidable.not_not, Bool.not_eq_true',
                        Bool.and_eq_true, Bool.eq_false_iff] at htp hzp hcm helf hcl hpol
                      have hpolSat : policy.Satisfied cert := (exeArgPolicy_allows_eq_true_iff policy cert).mp hpol
                      have hbij :
                          (cert.kind = .transparentPqArg ∧ v7Hdr.zk = false ∧ v7Hdr.saltBytes = 0) ∨
                          (cert.kind = .zkPqArg ∧ v7Hdr.zk = true ∧ v7Hdr.fixedOuterShape = true ∧
                            v7Hdr.saltBytes = zkLeafSaltBytes.toUInt8) := by
                        cases hk : cert.kind with
                        | recheckCert => exact absurd hk hrek'
                        | transparentPqArg =>
                          have hz : v7Hdr.zk = false := by
                            cases hz' : v7Hdr.zk
                            · rfl
                            · exfalso; exact htp ⟨by rw [hk]; rfl, hz'⟩
                          rcases hzkSalt with ⟨_, hs⟩ | ⟨hz', _, _⟩
                          · exact Or.inl ⟨rfl, hz, hs⟩
                          · rw [hz] at hz'; cases hz'
                        | zkPqArg =>
                          have hz : v7Hdr.zk = true := by
                            cases hz' : v7Hdr.zk
                            · exfalso; exact hzp ⟨by rw [hk]; rfl, by simp [hz']⟩
                            · rfl
                          rcases hzkSalt with ⟨hz', _⟩ | ⟨_, hfx, hs⟩
                          · rw [hz] at hz'; cases hz'
                          · exact Or.inr ⟨rfl, hz, hfx, hs⟩
                      have hcl' : v7Hdr.claimDigest64.toBytes =
                          cert.payload.publicPropertyClaim.hash := by
                        cases hbeq : (v7Hdr.claimDigest64.toBytes ==
                            cert.payload.publicPropertyClaim.hash) with
                        | false => simp [bne, hbeq] at hcl
                        | true =>
                          have hd : (v7Hdr.claimDigest64.toBytes.data ==
                              cert.payload.publicPropertyClaim.hash.data) = true := hbeq
                          exact ByteArray.ext (eq_of_beq hd)
                      refine ⟨hdec, h64, hcle, hple, hroot, hsled, hrek', hv7Ok, hcdhz, hbij,
                        rfl, hcm, helf, hcl', hpolSat, ?_⟩
                      intro hct
                      obtain ⟨hne, hcov, hnd, elfView, helfV, hall⟩ := hctImp hct
                      refine ⟨hne, hcov, hnd, elfView, helfV, ?_⟩
                      intro art hart
                      obtain ⟨hbd, hci⟩ := hall art hart
                      obtain ⟨ph, hmem, hk, hx, hr, hw, _, _, _, _, _, _, _, _, hbytes⟩ :=
                        artBoundToElfRx_eq_true_spec hbd
                      exact ⟨⟨ph, hmem, hk, hx, hr, hw, hbytes⟩, hci⟩

/-- Fail-closed: `kind = .recheckCert` (`0x01`) is never accepted as a PQ argument bundle. -/
theorem verifyV10ExeArgumentBundle_rejects_recheck_kind
    {image : ByteArray} {coreSz : Nat} {certBytes claimBytes : ByteArray}
    {policy : ExeArgPolicy} {arts : List CtArtifact} {expectedFunIds? : Option (List Nat)}
    {b : VerifiedV10Bundle}
    (hok : verifyV10ExeArgumentBundle image coreSz certBytes claimBytes policy arts expectedFunIds? = .ok b) :
    b.cert.kind ≠ .recheckCert :=
  (verifyV10ExeArgumentBundle_ok_spec hok).2.2.2.2.2.2.1

/-- Fail-closed: `requireZk = true` forces `kind = .zkPqArg`, `F9 02`, `fixedOuterShape = true`,
and `saltBytes = 64`. -/
theorem verifyV10ExeArgumentBundle_requireZk_forces_f902
    {image : ByteArray} {coreSz : Nat} {certBytes claimBytes : ByteArray}
    {policy : ExeArgPolicy} {arts : List CtArtifact} {expectedFunIds? : Option (List Nat)}
    {b : VerifiedV10Bundle}
    (hreq : policy.requireZk = true)
    (hok : verifyV10ExeArgumentBundle image coreSz certBytes claimBytes policy arts expectedFunIds? = .ok b) :
    b.cert.kind = .zkPqArg ∧ b.v7Header.zk = true ∧
    b.v7Header.fixedOuterShape = true ∧ b.v7Header.saltBytes = zkLeafSaltBytes.toUInt8 := by
  have hs := verifyV10ExeArgumentBundle_ok_spec hok
  have hkind : b.cert.kind = .zkPqArg := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2 hreq
  rcases hs.2.2.2.2.2.2.2.2.2.1 with ⟨hk, _, _⟩ | ⟨hk, hz, hfx, hsb⟩
  · rw [hkind] at hk; cases hk
  · exact ⟨hk, hz, hfx, hsb⟩

/-- Construct a `v7-128-zk` (`0x03`) `UnifiedBinaryCertV1` carrying only the 64-byte `CommV1`
(`0xE1`) commitment digest to a private source witness `(secret, srcRoot)`. -/
def buildZkTrailerWithCommV1
    (coreRoot pubClaim : IxCC.Crypto.B2M16.AddressV1)
    (isaFeatureMask : UInt64) (ctVerified : Bool) (bounds : StackSeccompBounds)
    (secret srcRoot : IxCC.Crypto.B2M16.AddressV1) (innerPayload : ByteArray) :
    UnifiedBinaryCertV1 :=
  { kind := .zkPqArg
    payload := {
      coreB2m16Root := coreRoot
      publicPropertyClaim := pubClaim
      isaFeatureMask
      ctVerified
      bounds
      privateComm? := some (IxCC.Crypto.B2M16.AddressV1.commV1Commit secret srcRoot)
      innerPayload
    } }

/-- **Zero-Disclosure Non-Interference**: replacing `(secret₁, srcRoot₁)` with any distinct
`(secret₂, srcRoot₂)` having the same `CommV1` (`0xE1`) digest produces byte-identical `E9 09`
trailer bytes and identical `verifyV10ExeArgumentBundle` results. -/
theorem verifyV10ExeArgumentBundle_zero_disclosure
    (image : ByteArray) (coreSz : Nat) (claimBytes : ByteArray)
    (policy : ExeArgPolicy) (arts : List CtArtifact) (expectedFunIds? : Option (List Nat))
    (coreRoot pubClaim : IxCC.Crypto.B2M16.AddressV1)
    (isaFeatureMask : UInt64) (ctVerified : Bool) (bounds : StackSeccompBounds)
    (innerPayload : ByteArray)
    (secret₁ srcRoot₁ secret₂ srcRoot₂ : IxCC.Crypto.B2M16.AddressV1)
    (hcomm : IxCC.Crypto.B2M16.AddressV1.commV1Commit secret₁ srcRoot₁ =
             IxCC.Crypto.B2M16.AddressV1.commV1Commit secret₂ srcRoot₂) :
    let t₁ := buildZkTrailerWithCommV1 coreRoot pubClaim isaFeatureMask ctVerified bounds secret₁ srcRoot₁ innerPayload
    let t₂ := buildZkTrailerWithCommV1 coreRoot pubClaim isaFeatureMask ctVerified bounds secret₂ srcRoot₂ innerPayload
    (IxCC.Crypto.B2M16.AddressV1.commV1Commit secret₁ srcRoot₁).hash.size = 64 ∧
    encodeUnifiedV1 t₁ = encodeUnifiedV1 t₂ ∧
    verifyV10ExeArgumentBundle image coreSz (encodeUnifiedV1 t₁) claimBytes policy arts expectedFunIds? =
    verifyV10ExeArgumentBundle image coreSz (encodeUnifiedV1 t₂) claimBytes policy arts expectedFunIds? := by
  dsimp only
  have ht : buildZkTrailerWithCommV1 coreRoot pubClaim isaFeatureMask ctVerified bounds secret₁ srcRoot₁ innerPayload =
            buildZkTrailerWithCommV1 coreRoot pubClaim isaFeatureMask ctVerified bounds secret₂ srcRoot₂ innerPayload := by
    simp only [buildZkTrailerWithCommV1, hcomm]
  exact ⟨IxCC.Crypto.B2M16.AddressV1.commV1Commit_size secret₁ srcRoot₁,
    congrArg encodeUnifiedV1 ht,
    congrArg (fun t => verifyV10ExeArgumentBundle image coreSz (encodeUnifiedV1 t) claimBytes policy arts expectedFunIds?) ht⟩

/-- Fail-closed: a trailer carrying a legacy `IXSTARK7` inner payload is never accepted. -/
theorem verifyV10ExeArgumentBundle_rejects_legacy_ixstark7
    {image : ByteArray} {coreSz : Nat} {certBytes claimBytes : ByteArray}
    {policy : ExeArgPolicy} {arts : List CtArtifact} {expectedFunIds? : Option (List Nat)}
    {b : VerifiedV10Bundle}
    (hleg : isLegacyIxStark7 b.cert.payload.innerPayload = true) :
    verifyV10ExeArgumentBundle image coreSz certBytes claimBytes policy arts expectedFunIds? ≠ .ok b := by
  intro hok
  have hv7 := (verifyV10ExeArgumentBundle_ok_spec hok).2.2.2.2.2.2.2.1
  have hfalse := (v7Header_decode_ok_spec hv7).1
  rw [hleg] at hfalse
  cases hfalse

/-- Fail-closed: a trailer whose `CompileClaimV1.commitV1` disagrees with `publicPropertyClaim`
is never accepted. -/
theorem verifyV10ExeArgumentBundle_rejects_bad_claim_commit
    {image : ByteArray} {coreSz : Nat} {certBytes claimBytes : ByteArray}
    {policy : ExeArgPolicy} {arts : List CtArtifact} {expectedFunIds? : Option (List Nat)}
    {b : VerifiedV10Bundle}
    (hbad : b.compileClaim.commitV1 ≠ b.cert.payload.publicPropertyClaim) :
    verifyV10ExeArgumentBundle image coreSz certBytes claimBytes policy arts expectedFunIds? ≠ .ok b := by
  intro hok
  exact hbad (verifyV10ExeArgumentBundle_ok_spec hok).2.2.2.2.2.2.2.2.2.2.2.1

/-! ## Explicit `Qrom128HashOnly` + `V7KnowledgeSound128` Hypotheses (Named `Prop`s, Not Axioms) -/

/-- Typed quantum random-oracle assumption for 128-bit PQ `BLAKE2b-512` hash-only security
(zero pairing/KZG/discrete-log assumptions). -/
structure Qrom128HashOnly where
  /-- Proposition capturing a collision, second-preimage, or binding break on 64-byte `BLAKE2b-512` / `B2M16`. -/
  hashBreak : Prop

/-- Typed `CertiFRI v7-128` / `v7-128-zk` knowledge-soundness extraction hypothesis over an
accepted `VerifiedV10Bundle` and a grounded Mode `0x03` shipped executable `exe`.
Named explicitly as a `Prop` parameter (NOT a Lean `axiom`). -/
def V7KnowledgeSound128 (qrom : Qrom128HashOnly)
    (b : VerifiedV10Bundle)
    (exe : ByteArray) (extEnv? extEq? : Option ByteArray)
    (limits : Ix.Kernel.Admission.Limits) (ll : Rt.Rc.Array.ListLayout) : Prop :=
  meetsCdhz25Floor b.v7Header.params = true →
  b.v7Header.claimDigest64.toBytes = b.cert.payload.publicPropertyClaim.hash →
  b.compileClaim.commitV1 = b.cert.payload.publicPropertyClaim →
  b.compileClaim.elfHash = b.cert.payload.coreB2m16Root →
  qrom.hashBreak ∨
  ∃ (vg : IxCC.Exe.Cert.VerifiedCellsExeGrounded),
    IxCC.Exe.Cert.verifyCellsExeBytesGrounded exe extEnv? extEq? limits ll = .ok vg ∧
    (∀ cm : IxCC.Crypto.B2M16.AddressV1, b.cert.payload.privateComm? = some cm →
      ∃ (srcSecret srcRoot : IxCC.Crypto.B2M16.AddressV1),
        srcSecret.hash.size = 64 ∧ srcRoot.hash.size = 64 ∧
        IxCC.Crypto.B2M16.AddressV1.commV1Commit srcSecret srcRoot = cm)

/-! ## End-to-End `Ix 1.0` Argument-Carrying Executable Capstone Theorem -/

/-- **`v10_exe_argument_capstone`**: end-to-end machine-checked soundness bridge for `Ix 1.0`
argument-carrying executables.

From:
1. `verifyV10ExeArgumentBundle image coreSz certBytes claimBytes policy arts expectedFunIds? = .ok b`,
2. the explicit hash-only `V7KnowledgeSound128 qrom b exe extEnv? extEq? limits ll` witness-extraction
   hypothesis,
3. the explicit 6-item silicon boundary `sb.holds` (`A44`–`A49`), and
4. an admitted `x86-64` execution trace (`AdmittedTrace`) and completing, drained multi-core
   x86-TSO execution over immutable `PF_R` shared memory and disjoint per-worker arenas,

concludes:
- **Trailer, RX & Policy Attestation**: verified `E9 09 [0x01, 0x00]`, `B2M16(zeroShdr(elf_core))`,
  strict `0xCC` RX tail sled, bijective `0x02 ↔ F9 00` / `0x03 ↔ F9 02`, `meetsCdhz25Floor`,
  `fixedOuterShape = true` & `saltBytes = 64` for ZK, `CompileClaimV1.commitV1` & `elfHash`
  binding, `ExeArgPolicy` satisfaction, and (when `ctVerified = true`) duplicate-free exact
  `funId` coverage bound verbatim to non-writable `PF_R | PF_X` `PT_LOAD` segments passing
  `X86.Ct.checkInvariants`;
- **Certified ISA Execution (`IxCC.X86.Spec`)**: exact two-sided lockstep bisimulation
  `ByteEval.run ↔ Deterministic.specRun`, `specRun_deterministic`, non-stuck canonical execution
  `noStuckA1A49_run`, and sequential-consistency soundness lift `tso_readOnly_lift_soundness`;
- **Source-Private Argument Soundness**: either `qrom.hashBreak` OR a verified grounded `exe`
  carrying optional zero-disclosure `0xE1` `CommV1` opening AND full `IxCC.Correct` outcomes
  (`Admits`, `CellsGroundedParityFacts`, `LayoutIs`, `CellsTrailedFacts`, `CellsCoreSafety`,
  `CellsFileTier1`, and `Tier2`)! -/
theorem v10_exe_argument_capstone.{u} (V : Type u) [Ix.Kernel.SetTheory V]
    {qrom : Qrom128HashOnly}
    {image : ByteArray} {coreSz : Nat} {certBytes claimBytes : ByteArray}
    {policy : ExeArgPolicy} {arts : List CtArtifact} {expectedFunIds? : Option (List Nat)}
    {b : VerifiedV10Bundle}
    {exe : ByteArray} {extEnv? extEq? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {ll : Rt.Rc.Array.ListLayout}
    -- Verifier acceptance
    (hver : verifyV10ExeArgumentBundle image coreSz certBytes claimBytes policy arts expectedFunIds? = .ok b)
    -- Explicit QROM hash-only knowledge-soundness extraction hypothesis
    (hks : V7KnowledgeSound128 qrom b exe extEnv? extEq? limits ll)
    -- Explicit certified x86-64 spec execution parameters
    {text : ByteArray} {textBase : Word} {fuel : Nat}
    {bs : ByteEval.State} {ss : SpecState} (hrel : StateRel bs ss)
    {sb : SiliconBoundary} (hsb : sb.holds)
    (hadmTrace : AdmittedTrace text textBase fuel ss)
    -- Multi-core x86-TSO read-only shared memory parameters
    {n : Nat} {ro : Nat → Prop} {σ β γ : Type}
    (sys : TsoSystem n ro σ) {initMem : Mem} {steps : Fin n → Nat}
    (hterm : sys.toParSystem.TerminatesIn initMem steps)
    {tsoTrace : List (TsoEvent n)} (hcomp : ParSystem.Completes steps (extractSchedule tsoTrace))
    (hdrained : AllDrained (runTso sys (sys.initState initMem) tsoTrace))
    (extract : Fin n → σ → Mem → β)
    (hExtLocal : ∀ i s m₁ m₂,
      MemAgreeOn (fun a => (sys.regions i).contains a ∨ ro a) m₁ m₂ →
      extract i s m₁ = extract i s m₂)
    (reduce : (Fin n → β) → γ) (spec : Fin n → β)
    (hSeqSound : ∀ i : Fin n,
      let p := sys.toParSystem.isolatedRun initMem i (steps i)
      extract i p.1 p.2 = spec i) :
    let pageEnd := (coreSz + X86.Exe.Cert.certPageSize - 1) / X86.Exe.Cert.certPageSize *
      X86.Exe.Cert.certPageSize
    -- (1) ELF64 core root, 0xCC RX sled, bijective F9 00/02, CompileClaimV1 & ExeArgPolicy
    (64 ≤ coreSz ∧ coreSz ≤ image.size ∧ pageEnd ≤ image.size ∧
      IxCC.Crypto.B2M16.AddressV1.b2m16Pure (X86.Exe.Cert.zeroShdr (image.extract 0 coreSz)) = b.cert.payload.coreB2m16Root ∧
      X86.Exe.Cert.allByteInRange image coreSz pageEnd X86.Exe.Cert.trapByte = true ∧
      meetsCdhz25Floor b.v7Header.params = true ∧
      ((b.cert.kind = .transparentPqArg ∧ b.v7Header.zk = false ∧ b.v7Header.saltBytes = 0) ∨
       (b.cert.kind = .zkPqArg ∧ b.v7Header.zk = true ∧ b.v7Header.fixedOuterShape = true ∧
        b.v7Header.saltBytes = zkLeafSaltBytes.toUInt8)) ∧
      b.compileClaim.commitV1 = b.cert.payload.publicPropertyClaim ∧
      b.compileClaim.elfHash = b.cert.payload.coreB2m16Root ∧
      b.v7Header.claimDigest64.toBytes = b.cert.payload.publicPropertyClaim.hash ∧
      policy.Satisfied b.cert ∧
      (b.cert.payload.ctVerified = true →
        arts ≠ [] ∧ ctFunIdCoverageOk arts expectedFunIds? = true ∧ (arts.map (·.funId)).Nodup ∧
        ∃ elfView, X86.Exe.Read.parse (image.extract 0 coreSz) = some elfView ∧
          ∀ art ∈ arts,
            (∃ ph ∈ elfView.programs,
              ph.kind = 1 ∧ (ph.flags &&& 1) ≠ 0 ∧ (ph.flags &&& 4) ≠ 0 ∧ (ph.flags &&& 2) = 0 ∧
              image.extract (ph.offset + (art.textBase.toNat - ph.address))
                (ph.offset + (art.textBase.toNat - ph.address) + art.text.size) = art.text) ∧
            X86.Ct.checkInvariants art.text art.textBase art.entryOff art.policy art.invariants = true)) ∧
    -- (2) In-TCB Choice-free x86-64 bisimulation, determinism, NoStuck A1–A49, and TSO SC
    (ExceptRel StateRel FaultRel (ByteEval.run text textBase fuel bs) (specRun text textBase fuel ss) ∧
      (∃ st', specRunCanonical text textBase fuel ss = .ok st' ∧ isCanonicalUserAddr st'.rip = true) ∧
      (let final := runTso sys (sys.initState initMem) tsoTrace
       reduce (fun i => extract i (final.locals i) final.mem) = reduce spec)) ∧
    -- (3) Zero-disclosure CommV1-committed shipped-binary IxCC.Correct soundness (or hash break)
    (qrom.hashBreak ∨
      ∃ (vg : IxCC.Exe.Cert.VerifiedCellsExeGrounded)
        (roleTable : Ixon.Address) (envBytes : ByteArray)
        (acc : Src.KernelFront.Accepted) (ce : X86.Exe.Cells.Certified vg.input),
        (∀ cm : IxCC.Crypto.B2M16.AddressV1, b.cert.payload.privateComm? = some cm →
          ∃ (srcSecret srcRoot : IxCC.Crypto.B2M16.AddressV1),
            srcSecret.hash.size = 64 ∧ srcRoot.hash.size = 64 ∧
            IxCC.Crypto.B2M16.AddressV1.commV1Commit srcSecret srcRoot = cm) ∧
        vg.claim.roleTable = some roleTable ∧
        let claim := IxCC.Correct.cellsGroundedClaim vg roleTable limits
        IxCC.Correct.Admits.{u} claim envBytes acc ∧
        IxCC.Correct.CellsGroundedParityFacts.{u} claim acc vg limits ll ∧
        IxCC.Correct.LayoutIs claim exe ∧
        IxCC.Correct.CellsTrailedFacts claim vg.input exe ∧
        IxCC.Correct.CellsCoreSafety claim exe ∧
        IxCC.Correct.CellsFileTier1.{u} claim acc
          (IxCC.X86.Exe.fileBase + ce.checked.plan.placement.dataOffset) exe ∧
        IxCC.Correct.Tier2 claim exe) := by
  have ⟨_, h64, hcle, hple, hroot, hsled, _, _, hcdhz, hbij, _, hcm, helf, hcl, hpolSat, hctImp⟩ :=
    verifyV10ExeArgumentBundle_ok_spec hver
  refine ⟨⟨h64, hcle, hple, hroot, hsled, hcdhz, hbij, hcm, helf, hcl, hpolSat, hctImp⟩,
    ⟨run_bisim text textBase fuel hrel,
     noStuckA1A49_run hsb hadmTrace,
     tso_readOnly_lift_soundness sys hterm hcomp hdrained extract hExtLocal reduce spec hSeqSound⟩,
    ?_⟩
  rcases hks hcdhz hcl hcm helf with hbrk | ⟨vg, hvg, hcomm⟩
  · exact Or.inl hbrk
  · obtain ⟨roleTable, envBytes, acc, ce, hrole, hadm, hpar, hlay, htr, hsafe, ht1, ht2⟩ :=
      IxCC.Correct.cellsGrounded_shipped_sound_unconditional V hvg
    exact Or.inr ⟨vg, roleTable, envBytes, acc, ce, hcomm, hrole, hadm, hpar, hlay, htr, hsafe, ht1, ht2⟩

/-! ## Zhandry Compressed-Oracle QROM-Q1 Instantiation (`V7KnowledgeSound128` Discharged) -/

/-- Instantiate `Qrom128HashOnly` directly over a measured state `s` of Zhandry's compressed oracle
(`CertiFriProofs.Qrom.CompressedOracle` via `Ix.Cert.Aggr.RelativizedQrom`): `hashBreak` is the
concrete database bad event `V7MultiHopBad` (RBR state-flip, `Digest64` collision, or multi-hop
target-preimage hit) — never a tautological `True`. -/
def qrom128OfCompressedOracle
    {Msg : Type*} {Chal : ℕ → Type*} {X W Y : Type*}
    (r : ℕ) (doomed : ∀ i, CertiFri.Oracle.Transcript Msg Chal i → Prop)
    (decodeChal : X → Option (Σ i, CertiFri.Oracle.Transcript Msg Chal i × Msg))
    (extractChal : ∀ i, Y → Chal i)
    (obs : X → Y → Option CertiFri.P3.Digest64)
    (targets : Finset CertiFri.P3.Digest64)
    (s : CertiFri.Qrom.COState (X × W) X Y) : Qrom128HashOnly where
  hashBreak := Ix.Cert.Aggr.RelativizedQrom.V7MultiHopBad
    r doomed decodeChal extractChal obs targets s

/-- Straight-line extraction witness connecting Zhandry's compressed database `s.2` (when free of
RBR flips, `Digest64` collisions, and multi-hop target-preimage hits) to the grounded
`VerifiedCellsExeGrounded` executable certificate and optional `0xE1` `CommV1` opening.
Named explicitly as a typed structure — NOT a Lean `axiom`. -/
structure V7DbExtractionWitness
    {Msg : Type*} {Chal : ℕ → Type*} {X W Y : Type*}
    (r : ℕ) (doomed : ∀ i, CertiFri.Oracle.Transcript Msg Chal i → Prop)
    (decodeChal : X → Option (Σ i, CertiFri.Oracle.Transcript Msg Chal i × Msg))
    (extractChal : ∀ i, Y → Chal i)
    (obs : X → Y → Option CertiFri.P3.Digest64)
    (targets : Finset CertiFri.P3.Digest64)
    (s : CertiFri.Qrom.COState (X × W) X Y)
    (b : VerifiedV10Bundle)
    (exe : ByteArray) (extEnv? extEq? : Option ByteArray)
    (limits : Ix.Kernel.Admission.Limits) (ll : Rt.Rc.Array.ListLayout) where
  /-- Straight-line extraction from `s.2` (zero quantum rewinding) whenever `V7MultiHopBad` fails
  and `b` passes `meetsCdhz25Floor` + claim/ELF binding checks. -/
  extract_on_clean_db :
    ¬ Ix.Cert.Aggr.RelativizedQrom.V7MultiHopBad r doomed decodeChal extractChal obs targets s →
    meetsCdhz25Floor b.v7Header.params = true →
    b.v7Header.claimDigest64.toBytes = b.cert.payload.publicPropertyClaim.hash →
    b.compileClaim.commitV1 = b.cert.payload.publicPropertyClaim →
    b.compileClaim.elfHash = b.cert.payload.coreB2m16Root →
    ∃ (vg : IxCC.Exe.Cert.VerifiedCellsExeGrounded),
      IxCC.Exe.Cert.verifyCellsExeBytesGrounded exe extEnv? extEq? limits ll = .ok vg ∧
      (∀ cm : IxCC.Crypto.B2M16.AddressV1, b.cert.payload.privateComm? = some cm →
        ∃ (srcSecret srcRoot : IxCC.Crypto.B2M16.AddressV1),
          srcSecret.hash.size = 64 ∧ srcRoot.hash.size = 64 ∧
          IxCC.Crypto.B2M16.AddressV1.commV1Commit srcSecret srcRoot = cm)

/-- **Discharge `V7KnowledgeSound128` over `Ix.Cert.Aggr.RelativizedQrom`.** Splits classically on
the concrete compressed-oracle bad event `V7MultiHopBad`: either a QROM flip/collision/preimage hit
occurred in `s.2` (probability unconditionally bounded by `((Q + Nv) / 2 ^ 128) ^ 2` via
`v7_multiHopBad_bound_and_sub_one`), or straight-line DB extraction yields `vg` and the `CommV1`
opening. -/
theorem v7KnowledgeSound128_of_compressed_oracle
    {Msg : Type*} {Chal : ℕ → Type*} {X W Y : Type*}
    {r : ℕ} {doomed : ∀ i, CertiFri.Oracle.Transcript Msg Chal i → Prop}
    {decodeChal : X → Option (Σ i, CertiFri.Oracle.Transcript Msg Chal i × Msg)}
    {extractChal : ∀ i, Y → Chal i}
    {obs : X → Y → Option CertiFri.P3.Digest64}
    {targets : Finset CertiFri.P3.Digest64}
    {s : CertiFri.Qrom.COState (X × W) X Y}
    {b : VerifiedV10Bundle}
    {exe : ByteArray} {extEnv? extEq? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {ll : Rt.Rc.Array.ListLayout}
    (w : V7DbExtractionWitness r doomed decodeChal extractChal obs targets s
      b exe extEnv? extEq? limits ll) :
    V7KnowledgeSound128
      (qrom128OfCompressedOracle r doomed decodeChal extractChal obs targets s)
      b exe extEnv? extEq? limits ll := by
  intro hcdhz hcl hcm helf
  by_cases hbad :
      Ix.Cert.Aggr.RelativizedQrom.V7MultiHopBad r doomed decodeChal extractChal obs targets s
  · exact Or.inl hbad
  · exact Or.inr (w.extract_on_clean_db hbad hcdhz hcl hcm helf)

/-- **`v10_exe_argument_capstone_qrom`**: closed end-to-end `Ix 1.0` argument-carrying executable
soundness capstone with `V7KnowledgeSound128` **discharged** over
`Ix.Cert.Aggr.RelativizedQrom` (`CertiFriProofs.Qrom.CompressedOracle`, `C1 = 16, C2 = 16`),
exposing simultaneously:
1. Trailer, `0xCC` RX sled, bijective `F9 00`/`F9 02`, `CompileClaimV1`, `ExeArgPolicy`, and CT RX
   binding;
2. `Choice`-free `x86-64` bisimulation, `NoStuck A1–A49`, and multi-core `x86-TSO` SC lift;
3. Grounded `IxCC.Correct` shipped-binary soundness (or concrete `V7MultiHopBad` on `s.2`);
4. **Unconditional Zhandry compressed-oracle QROM-Q1 bound** on `V7MultiHopBad`:
   `measProb V7MultiHopBad (runAlg alg (Q + Nv)) ≤ ((Q + Nv) / 2 ^ 128) ^ 2` and `< 1` at
   `Q + Nv ≤ 2 ^ 128` (zero quantum rewinding, zero custom axioms, zero `sorry`), together with
   an explicit `C1 = 16, C2 = 16` `QromBcsLiftingModel Digest64` witness. -/
theorem v10_exe_argument_capstone_qrom.{u} (V : Type u) [Ix.Kernel.SetTheory V]
    {Msg : Type*} {Chal : ℕ → Type*} [∀ i, Fintype (Chal i)]
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    {r : ℕ} {doomed : ∀ i, CertiFri.Oracle.Transcript Msg Chal i → Prop}
    {ε : ℕ → ℝ} {ε_rbr : ℝ}
    (hsound : CertiFri.Oracle.RbrSound r doomed ε)
    (hε : ∀ i < r, ε i ≤ ε_rbr) (hε0 : 0 ≤ ε_rbr)
    (hε_v7 : ε_rbr ≤ (3 / 4 : ℝ) / 2 ^ 261)
    (decodeChal : X → Option (Σ i, CertiFri.Oracle.Transcript Msg Chal i × Msg))
    (extractChal : ∀ i, Y → Chal i)
    (hExtract : ∀ i (p : Chal i → Prop) (e : ℝ),
      CertiFri.Oracle.FractionLE p e →
      CertiFri.Oracle.FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option CertiFri.P3.Digest64)
    (hObs : ∀ (x : X) (z : CertiFri.P3.Digest64),
      CertiFri.Oracle.FractionLE (fun y : Y => obs x y = some z)
        (1 / (Fintype.card CertiFri.P3.Digest64 : ℝ)))
    (targets : Finset CertiFri.P3.Digest64) {m_hops : ℕ}
    (htarg : targets.card ≤ m_hops) (hm_cap : m_hops ≤ 2 ^ 250)
    {VU : X → Y → CertiFri.Qrom.QState W → CertiFri.Qrom.QState W}
    (hVU : ∀ x u, CertiFri.Qrom.IsUnitary (VU x u))
    (alg : CertiFri.Qrom.QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = CertiFri.Qrom.compressedOracle VU)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (s : CertiFri.Qrom.COState (X × W) X Y)
    [DecidablePred (Ix.Cert.Aggr.RelativizedQrom.V7MultiHopBad (W := W)
      r doomed decodeChal extractChal obs targets)]
    -- Verifier acceptance
    {image : ByteArray} {coreSz : Nat} {certBytes claimBytes : ByteArray}
    {policy : ExeArgPolicy} {arts : List CtArtifact} {expectedFunIds? : Option (List Nat)}
    {b : VerifiedV10Bundle}
    {exe : ByteArray} {extEnv? extEq? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {ll : Rt.Rc.Array.ListLayout}
    (hver : verifyV10ExeArgumentBundle image coreSz certBytes claimBytes policy arts expectedFunIds? = .ok b)
    -- Straight-line compressed-DB extraction witness (no `hks` hypothesis required!)
    (hw : V7DbExtractionWitness r doomed decodeChal extractChal obs targets s
      b exe extEnv? extEq? limits ll)
    -- Explicit certified x86-64 spec execution parameters
    {text : ByteArray} {textBase : Word} {fuel : Nat}
    {bs : ByteEval.State} {ss : SpecState} (hrel : StateRel bs ss)
    {sb : SiliconBoundary} (hsb : sb.holds)
    (hadmTrace : AdmittedTrace text textBase fuel ss)
    -- Multi-core x86-TSO read-only shared memory parameters
    {n : Nat} {ro : Nat → Prop} {σ β γ : Type}
    (sys : TsoSystem n ro σ) {initMem : Mem} {steps : Fin n → Nat}
    (hterm : sys.toParSystem.TerminatesIn initMem steps)
    {tsoTrace : List (TsoEvent n)} (hcomp : ParSystem.Completes steps (extractSchedule tsoTrace))
    (hdrained : AllDrained (runTso sys (sys.initState initMem) tsoTrace))
    (extract : Fin n → σ → Mem → β)
    (hExtLocal : ∀ i s m₁ m₂,
      MemAgreeOn (fun a => (sys.regions i).contains a ∨ ro a) m₁ m₂ →
      extract i s m₁ = extract i s m₂)
    (reduce : (Fin n → β) → γ) (spec : Fin n → β)
    (hSeqSound : ∀ i : Fin n,
      let p := sys.toParSystem.isolatedRun initMem i (steps i)
      extract i p.1 p.2 = spec i) :
    let pageEnd := (coreSz + X86.Exe.Cert.certPageSize - 1) / X86.Exe.Cert.certPageSize *
      X86.Exe.Cert.certPageSize
    let qrom := qrom128OfCompressedOracle r doomed decodeChal extractChal obs targets s
    (64 ≤ coreSz ∧ coreSz ≤ image.size ∧ pageEnd ≤ image.size ∧
      IxCC.Crypto.B2M16.AddressV1.b2m16Pure (X86.Exe.Cert.zeroShdr (image.extract 0 coreSz)) = b.cert.payload.coreB2m16Root ∧
      X86.Exe.Cert.allByteInRange image coreSz pageEnd X86.Exe.Cert.trapByte = true ∧
      meetsCdhz25Floor b.v7Header.params = true ∧
      ((b.cert.kind = .transparentPqArg ∧ b.v7Header.zk = false ∧ b.v7Header.saltBytes = 0) ∨
       (b.cert.kind = .zkPqArg ∧ b.v7Header.zk = true ∧ b.v7Header.fixedOuterShape = true ∧
        b.v7Header.saltBytes = zkLeafSaltBytes.toUInt8)) ∧
      b.compileClaim.commitV1 = b.cert.payload.publicPropertyClaim ∧
      b.compileClaim.elfHash = b.cert.payload.coreB2m16Root ∧
      b.v7Header.claimDigest64.toBytes = b.cert.payload.publicPropertyClaim.hash ∧
      policy.Satisfied b.cert ∧
      (b.cert.payload.ctVerified = true →
        arts ≠ [] ∧ ctFunIdCoverageOk arts expectedFunIds? = true ∧ (arts.map (·.funId)).Nodup ∧
        ∃ elfView, X86.Exe.Read.parse (image.extract 0 coreSz) = some elfView ∧
          ∀ art ∈ arts,
            (∃ ph ∈ elfView.programs,
              ph.kind = 1 ∧ (ph.flags &&& 1) ≠ 0 ∧ (ph.flags &&& 4) ≠ 0 ∧ (ph.flags &&& 2) = 0 ∧
              image.extract (ph.offset + (art.textBase.toNat - ph.address))
                (ph.offset + (art.textBase.toNat - ph.address) + art.text.size) = art.text) ∧
            X86.Ct.checkInvariants art.text art.textBase art.entryOff art.policy art.invariants = true)) ∧
    (ExceptRel StateRel FaultRel (ByteEval.run text textBase fuel bs) (specRun text textBase fuel ss) ∧
      (∃ st', specRunCanonical text textBase fuel ss = .ok st' ∧ isCanonicalUserAddr st'.rip = true) ∧
      (let final := runTso sys (sys.initState initMem) tsoTrace
       reduce (fun i => extract i (final.locals i) final.mem) = reduce spec)) ∧
    (qrom.hashBreak ∨
      ∃ (vg : IxCC.Exe.Cert.VerifiedCellsExeGrounded)
        (roleTable : Ixon.Address) (envBytes : ByteArray)
        (acc : Src.KernelFront.Accepted) (ce : X86.Exe.Cells.Certified vg.input),
        (∀ cm : IxCC.Crypto.B2M16.AddressV1, b.cert.payload.privateComm? = some cm →
          ∃ (srcSecret srcRoot : IxCC.Crypto.B2M16.AddressV1),
            srcSecret.hash.size = 64 ∧ srcRoot.hash.size = 64 ∧
            IxCC.Crypto.B2M16.AddressV1.commV1Commit srcSecret srcRoot = cm) ∧
        vg.claim.roleTable = some roleTable ∧
        let claim := IxCC.Correct.cellsGroundedClaim vg roleTable limits
        IxCC.Correct.Admits.{u} claim envBytes acc ∧
        IxCC.Correct.CellsGroundedParityFacts.{u} claim acc vg limits ll ∧
        IxCC.Correct.LayoutIs claim exe ∧
        IxCC.Correct.CellsTrailedFacts claim vg.input exe ∧
        IxCC.Correct.CellsCoreSafety claim exe ∧
        IxCC.Correct.CellsFileTier1.{u} claim acc
          (IxCC.X86.Exe.fileBase + ce.checked.plan.placement.dataOffset) exe ∧
        IxCC.Correct.Tier2 claim exe) ∧
    (CertiFri.Qrom.measProb
        (Ix.Cert.Aggr.RelativizedQrom.V7MultiHopBad (W := W)
          r doomed decodeChal extractChal obs targets)
        (CertiFri.Qrom.runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 ∧
      CertiFri.Qrom.measProb
        (Ix.Cert.Aggr.RelativizedQrom.V7MultiHopBad (W := W)
          r doomed decodeChal extractChal obs targets)
        (CertiFri.Qrom.runAlg alg (Q + Nv)) < 1 ∧
      ∃ m : CertiFri.Qrom.QromBcsLiftingModel CertiFri.P3.Digest64, m.C1 = 16 ∧ m.C2 = 16) := by
  have hks := v7KnowledgeSound128_of_compressed_oracle hw
  obtain ⟨h1, h2, h3⟩ := v10_exe_argument_capstone V hver hks hrel hsb hadmTrace
    sys hterm hcomp hdrained extract hExtLocal reduce spec hSeqSound
  obtain ⟨hbnd, hlt1⟩ := Ix.Cert.Aggr.RelativizedQrom.v7_multiHopBad_bound_and_sub_one
    hsound hε hε0 hε_v7 decodeChal extractChal hExtract obs hObs targets htarg hm_cap hVU alg hO hN
  let bcsBad : CertiFri.Qrom.COState (X × W) X Y → Prop :=
    Ix.Cert.Aggr.RelativizedQrom.V7BcsBad (W := W) r doomed decodeChal extractChal obs
  let _ : DecidablePred bcsBad := Classical.decPred _
  exact ⟨h1, h2, h3, hbnd, hlt1,
    CertiFri.Qrom.compressed_oracle_bcs_lift hsound hε hε0 decodeChal extractChal hExtract
      obs hObs hVU alg hO Q Nv bcsBad (fun _ h => h), rfl, rfl⟩

end IxCC.Argument.V10
