import IxCCArgument.AccFfi.Codec
import IxCCArgument.AccFfi.StaticCheck
import IxCCArgument.V10ExeArgument

/-!
# Fail-Closed Pure-`v7` Argument-Carrying FFI Verifier (`IxCCArgument.AccFfi.Verify`)

Implements the pure, fail-closed `.ixffi` verifier `verifyAccFfiArtifact` backed by
full `CertiFRI v7-128` (`F9 00`) / `v7-128-zk` (`F9 02`) Multi-STARK verification over
`Goldilocks` + `GoldilocksExt5` + `BLAKE2b-512` (`V7Challenger`) + `prunedMmcs` /
`hidingMmcs` (64 B leaf salts), reusing `IxCCArgument.V10ExeArgument` primitives:

1. Decodes canonical `AccFfiArtifact` (`[0xE9, 0x17, 0x00, 0x06]`) via `decodeAccFfiArtifact`;
2. Enforces exact 64-byte `B2M16(codeBytes) == claim.codeHash64`;
3. Enforces pure machine-code CFG / ISA / stack safety via `checkCodeSafe`;
4. Decodes the 141-byte `V7Header` (`F9 00` / `F9 02`, `IxVersion = [0x00, 0x06]`,
   `meetsCdhz25Floor`, and for `F9 02`: `fixedOuterShape = true`, `saltBytes = 64`);
5. Binds `v7Hdr.claimDigest64` directly to canonical `claim.digest64 := B2M16(encodeAccFfiClaim claim)`;
6. Pins `expectedShrinkerVkDigest64` (64 B) against BOTH `v7Hdr.shrinkerVkDigest64` and
   `v7VkDomain.hashBytes shrinkerVkBytes`, rejects 141-byte header-only envelopes fail-closed,
   and runs full `Cryptix.CertiFRI.Stark.{verifyTensor, verifyTensorMultiArity, verifyTensorZk,
   verifyTensorMultiArityZk}` over `accFfiStatementClaims claim.digest64`;
7. Enforces `AccFfiPolicy` (`allowedIsaMask`, `maxStackBytes`, `requireCt`, `requireZk`).

Proves `verifyAccFfiArtifact_ok_spec` plus all 6 fail-closed negative theorems:
- `verifyAccFfi_rejects_header_only`
- `verifyAccFfi_rejects_vk_mismatch`
- `verifyAccFfi_rejects_code_tamper`
- `verifyAccFfi_rejects_spec_tamper`
- `verifyAccFfi_rejects_policy_violation`
- `verifyAccFfi_rejects_unsafe_cfg`
-/

set_option autoImplicit false

namespace IxCC.Argument.AccFfi

open Ix.Cert.V7
open IxCC.Argument.V10
open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
  Cryptix.CertiFRI.P3.Wire

/-! ## Error & Verified Output Types -/

/-- Typed fail-closed rejection reasons for `verifyAccFfiArtifact`. -/
inductive AccFfiError where
  | codec (msg : String)
  | codeHashMismatch
  | unsafeCode
  | headerDecode (err : HeaderError)
  | claimDigestMismatch
  | badExpectedVkLength
  | headerVkMismatch
  | vkBytesDigestMismatch
  | missingStarkProofBody
  | unsupportedExtDegree
  | invalidShrinkerVk
  | starkVerifyFailed
  | policyViolation
  deriving BEq, DecidableEq, Repr, Inhabited

def AccFfiError.render : AccFfiError → String
  | .codec msg => s!"acc-ffi: codec error: {msg}"
  | .codeHashMismatch => "acc-ffi: codeHash64 does not match B2M16(codeBytes)"
  | .unsafeCode => "acc-ffi: machine code failed checkCodeSafe (CFG/ISA/stack safety)"
  | .headerDecode err => s!"acc-ffi: invalid v7 header: {headerErrorMsg err}"
  | .claimDigestMismatch => "acc-ffi: v7 claimDigest64 does not match canonical claim.digest64"
  | .badExpectedVkLength => "acc-ffi: expectedShrinkerVkDigest64 must be 64 bytes"
  | .headerVkMismatch => "acc-ffi: v7 shrinkerVkDigest64 does not match pinned expectedShrinkerVkDigest64"
  | .vkBytesDigestMismatch => "acc-ffi: shrinkerVkBytes digest does not match pinned expectedShrinkerVkDigest64"
  | .missingStarkProofBody => "acc-ffi: header-only v7 envelope (missing STARK proof body after 141 B)"
  | .unsupportedExtDegree => "acc-ffi: v7 STARK verifier requires Fp^5 (extDegree = 5)"
  | .invalidShrinkerVk => "acc-ffi: invalid v7 STARK shrinker verifying key"
  | .starkVerifyFailed => "acc-ffi: CertiFRI v7 STARK verification failed"
  | .policyViolation => "acc-ffi: claim/envelope violates AccFfiPolicy (ISA/stack/CT/ZK)"

/-- Output of the fail-closed `AccFfi` artifact verifier. -/
structure VerifiedAccFfi where
  claim : AccFfiClaim
  codeBytes : ByteArray
  v7Header : V7Header
  deriving BEq

/-! ## Pure-`v7` / `v7-zk` STARK Statement Binding & Verification -/

/-- Canonical 16-claim LogUp statement binding all 64 bytes (`16 × u32` LE limbs) of
`claim.digest64` directly into the `Cryptix.CertiFRI.Stark` LogUp accumulator:
`claims[i] = #[Goldilocks.ofNat i, limb_i]`. -/
def accFfiStatementClaims (claimDigest64 : ByteArray) : Array (Array Goldilocks) :=
  let limbs := digestBytesToGoldilocksLimbs claimDigest64
  (List.range 16).toArray.map fun i =>
    #[Goldilocks.ofNat i, limbs.getD i Goldilocks.zero]

/-- Build the `acc-ffi/v7` or `acc-ffi/v7-zk` challenger seed binding protocol tag, `V7Params`,
pinned `shrinkerVkDigest64`, and canonical `claim.digest64`. -/
def accFfiStarkSeed (hdr : V7Header) (claimDigest64 : ByteArray) : ByteArray :=
  let tag := if hdr.zk then "acc-ffi/v7-zk".toUTF8 else "acc-ffi/v7".toUTF8
  let p := hdr.params
  let paramsBs :=
    pushU64LE (pushU64LE (pushU64LE (pushU64LE (pushU64LE (pushU64LE (pushU64LE
      (pushU64LE (pushU64LE ByteArray.empty 5) 1)
      p.logBlowup.toUInt64) p.capHeight.toUInt64) p.logFinalPolyLen.toUInt64)
      p.maxLogArity.toUInt64) p.numQueries.toUInt64) p.commitPowBits.toUInt64)
      p.queryPowBits.toUInt64
  tag ++ paramsBs ++ hdr.shrinkerVkDigest64.toBytes ++ claimDigest64

/-- Initialize the `Cryptix.CertiFRI.P3.V7.V7Challenger` for single-proof `AccFfi` STARK
verification with RFC 7693 domain separation. -/
def accFfiStarkInit (hdr : V7Header) (claimDigest64 : ByteArray) :
    Cryptix.CertiFRI.P3.V7.V7Challenger × Bool :=
  let (absDom, sqzDom) :=
    if hdr.zk then
      (Blake2bDomain.v7ZkTranscriptAbsorbSingle, Blake2bDomain.v7ZkTranscriptSqueezeSingle)
    else
      (Blake2bDomain.v7TranscriptAbsorbSingle, Blake2bDomain.v7TranscriptSqueezeSingle)
  (Cryptix.CertiFRI.P3.V7.V7Challenger.init (accFfiStarkSeed hdr claimDigest64) absDom sqzDom, true)

/-- **Full Pure-`v7` / `v7-zk` STARK Verifier for `AccFfi`**:
1. Enforces non-free pinned 64-byte `expectedShrinkerVkDigest64` matching BOTH
   `hdr.shrinkerVkDigest64.toBytes` AND `(v7VkDomain hdr.zk).hashBytes shrinkerVkBytes`;
2. Rejects 141-byte header-only envelopes (`starkEnvelope.size ≤ v7HeaderLen`) fail-closed;
3. Enforces `hdr.extDegree = .fp5` and decodes `shrinkerVkBytes` via `v7SystemDec hdr.params`;
4. Runs full `Cryptix.CertiFRI.Stark.{verifyTensor, verifyTensorMultiArity, verifyTensorZk,
   verifyTensorMultiArityZk}` over `GoldilocksExt5`, `V7Challenger`, and `prunedMmcs` /
   `hidingMmcs` (`64 B` leaf salts) bound to `accFfiStatementClaims claimDigest64`. -/
def verifyAccFfiV7Stark
    (expectedShrinkerVkDigest64 : ByteArray)
    (shrinkerVkBytes : ByteArray)
    (hdr : V7Header)
    (claimDigest64 : ByteArray)
    (starkEnvelope : ByteArray) : Except AccFfiError Unit := do
  if expectedShrinkerVkDigest64.size != 64 then
    throw .badExpectedVkLength
  if hdr.shrinkerVkDigest64.toBytes != expectedShrinkerVkDigest64 then
    throw .headerVkMismatch
  if ((v7VkDomain hdr.zk).hashBytes shrinkerVkBytes).toBytes != expectedShrinkerVkDigest64 then
    throw .vkBytesDigestMismatch
  if starkEnvelope.size ≤ v7HeaderLen then
    throw .missingStarkProofBody
  if hdr.extDegree != .fp5 then
    throw .unsupportedExtDegree
  let some sys := Decoder.run (v7SystemDec hdr.params) shrinkerVkBytes
    | throw .invalidShrinkerVk
  let proofBody := starkEnvelope.extract v7HeaderLen starkEnvelope.size
  let claims := accFfiStatementClaims claimDigest64
  let init := accFfiStarkInit hdr claimDigest64
  let multiArity := decide (hdr.params.maxLogArity > 1)
  let ok : Bool :=
    if hdr.zk then
      match Decoder.run (v7ProofDecWith v7HidingPathsDec) proofBody with
      | none => false
      | some proof =>
        let hp := Cryptix.CertiFRI.Stark.HidingParams.ofFri sys.fri 5 32
        if multiArity then
          Cryptix.CertiFRI.Stark.verifyTensorMultiArityZk hp v7ZkInputMmcs v7ZkFriMmcs
            v7StarkChallenger init sys claims proof
        else
          Cryptix.CertiFRI.Stark.verifyTensorZk hp v7ZkInputMmcs v7ZkFriMmcs
            v7StarkChallenger init sys claims proof
    else
      match Decoder.run (v7ProofDecWith v7PrunedPathsDec) proofBody with
      | none => false
      | some proof =>
        if multiArity then
          Cryptix.CertiFRI.Stark.verifyTensorMultiArity v7InputMmcs v7FriMmcs
            v7StarkChallenger init sys claims proof
        else
          Cryptix.CertiFRI.Stark.verifyTensor v7InputMmcs v7FriMmcs
            v7StarkChallenger init sys claims proof
  unless ok do
    throw .starkVerifyFailed

/-- **Top-Level Fail-Closed `.ixffi` Verifier (`verifyAccFfiArtifact`)**:
verifies canonical encoding, `codeHash64 == B2M16(codeBytes)`, `checkCodeSafe`,
`V7Header.decode` (`meetsCdhz25Floor`), `v7Hdr.claimDigest64 == claim.digest64`,
pinned-VK full Pure-`v7`/`v7-zk` STARK proof (`verifyAccFfiV7Stark`), and `AccFfiPolicy`. -/
def verifyAccFfiArtifact
    (expectedShrinkerVkDigest64 : ByteArray)
    (shrinkerVkBytes : ByteArray)
    (policy : AccFfiPolicy)
    (artifactBytes : ByteArray) : Except AccFfiError VerifiedAccFfi := do
  let art ← (decodeAccFfiArtifact artifactBytes).mapError AccFfiError.codec
  if art.claim.codeHash64 != codeHash64Of art.codeBytes then
    throw .codeHashMismatch
  if !checkCodeSafe art.claim.abi art.claim.retOffset art.codeBytes then
    throw .unsafeCode
  let v7Hdr ← (V7Header.decode art.starkEnvelope).mapError AccFfiError.headerDecode
  let claimDigest := art.claim.digest64
  if v7Hdr.claimDigest64.toBytes != claimDigest then
    throw .claimDigestMismatch
  verifyAccFfiV7Stark expectedShrinkerVkDigest64 shrinkerVkBytes v7Hdr claimDigest art.starkEnvelope
  if !policy.allowsWithMode art.claim v7Hdr.zk then
    throw .policyViolation
  pure { claim := art.claim, codeBytes := art.codeBytes, v7Header := v7Hdr }

/-! ## Soundness Extraction Lemmas (`verifyAccFfiV7Stark_ok_spec`, `verifyAccFfiArtifact_ok_spec`) -/

private theorem byteArray_eq_of_bne_false {a b : ByteArray} (h : (a != b) = false) : a = b := by
  cases hbeq : (a == b) with
  | false => simp [bne, hbeq] at h
  | true => exact ByteArray.ext (eq_of_beq (show (a.data == b.data) = true from hbeq))

/-- Exact guarantees extracted from `verifyAccFfiV7Stark ... = .ok ()`. -/
theorem verifyAccFfiV7Stark_ok_spec
    {expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray}
    {hdr : V7Header} {claimDigest64 starkEnvelope : ByteArray}
    (hok : verifyAccFfiV7Stark expectedShrinkerVkDigest64 shrinkerVkBytes
      hdr claimDigest64 starkEnvelope = .ok ()) :
    expectedShrinkerVkDigest64.size = 64 ∧
    hdr.shrinkerVkDigest64.toBytes = expectedShrinkerVkDigest64 ∧
    ((v7VkDomain hdr.zk).hashBytes shrinkerVkBytes).toBytes = expectedShrinkerVkDigest64 ∧
    v7HeaderLen < starkEnvelope.size ∧
    hdr.extDegree = .fp5 := by
  unfold verifyAccFfiV7Stark at hok
  have h1 : (expectedShrinkerVkDigest64.size != 64) = false := by
    cases hc : (expectedShrinkerVkDigest64.size != 64)
    · rfl
    · simp only [hc, ↓reduceIte, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hok
      cases hok
  simp only [h1, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hok
  have h2 : (hdr.shrinkerVkDigest64.toBytes != expectedShrinkerVkDigest64) = false := by
    cases hc : (hdr.shrinkerVkDigest64.toBytes != expectedShrinkerVkDigest64)
    · rfl
    · simp only [hc, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hok
      cases hok
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at hok
  have h3 : (((v7VkDomain hdr.zk).hashBytes shrinkerVkBytes).toBytes != expectedShrinkerVkDigest64) = false := by
    cases hc : (((v7VkDomain hdr.zk).hashBytes shrinkerVkBytes).toBytes != expectedShrinkerVkDigest64)
    · rfl
    · simp only [hc, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hok
      cases hok
  simp only [h3, Bool.false_eq_true, ↓reduceIte] at hok
  have h4 : ¬ (starkEnvelope.size ≤ v7HeaderLen) := by
    intro hc
    simp only [hc, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hok
    cases hok
  simp only [h4, ↓reduceIte] at hok
  have h5 : (hdr.extDegree != .fp5) = false := by
    cases hc : (hdr.extDegree != .fp5)
    · rfl
    · simp only [hc, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hok
      cases hok
  have hsz' : expectedShrinkerVkDigest64.size = 64 := by
    simpa [bne_iff_ne] using h1
  have hext' : hdr.extDegree = .fp5 := by
    cases hdeg : hdr.extDegree with
    | fp5 => rfl
    | fp6 => rw [hdeg] at h5; exact absurd h5 (by decide)
  exact ⟨hsz', byteArray_eq_of_bne_false h2, byteArray_eq_of_bne_false h3, by omega, hext'⟩

/-- Exact guarantees extracted from `verifyAccFfiArtifact ... = .ok v`. -/
theorem verifyAccFfiArtifact_ok_spec
    {expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray}
    {policy : AccFfiPolicy} {artifactBytes : ByteArray} {v : VerifiedAccFfi}
    (hok : verifyAccFfiArtifact expectedShrinkerVkDigest64 shrinkerVkBytes
      policy artifactBytes = .ok v) :
    ∃ art : AccFfiArtifact,
      decodeAccFfiArtifact artifactBytes = .ok art ∧
      v.claim = art.claim ∧
      v.codeBytes = art.codeBytes ∧
      art.claim.codeHash64 = codeHash64Of art.codeBytes ∧
      checkCodeSafe art.claim.abi art.claim.retOffset art.codeBytes = true ∧
      V7Header.decode art.starkEnvelope = .ok v.v7Header ∧
      meetsCdhz25Floor v.v7Header.params = true ∧
      (v.v7Header.zk = true → v.v7Header.fixedOuterShape = true ∧
        v.v7Header.saltBytes = zkLeafSaltBytes.toUInt8) ∧
      v.v7Header.claimDigest64.toBytes = art.claim.digest64 ∧
      expectedShrinkerVkDigest64.size = 64 ∧
      v.v7Header.shrinkerVkDigest64.toBytes = expectedShrinkerVkDigest64 ∧
      ((v7VkDomain v.v7Header.zk).hashBytes shrinkerVkBytes).toBytes = expectedShrinkerVkDigest64 ∧
      v7HeaderLen < art.starkEnvelope.size ∧
      v.v7Header.extDegree = .fp5 ∧
      verifyAccFfiV7Stark expectedShrinkerVkDigest64 shrinkerVkBytes
        v.v7Header art.claim.digest64 art.starkEnvelope = .ok () ∧
      policy.SatisfiedWithMode art.claim v.v7Header.zk := by
  unfold verifyAccFfiArtifact at hok
  cases hdec : decodeAccFfiArtifact artifactBytes with
  | error e => simp [hdec, Except.mapError, bind, Except.bind] at hok
  | ok art =>
      simp only [hdec, Except.mapError, bind, Except.bind] at hok
      have hcode : (art.claim.codeHash64 != codeHash64Of art.codeBytes) = false := by
        cases hc : (art.claim.codeHash64 != codeHash64Of art.codeBytes)
        · rfl
        · simp only [hc, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hok; cases hok
      simp only [hcode, Bool.false_eq_true, ↓reduceIte] at hok
      have hsafe : checkCodeSafe art.claim.abi art.claim.retOffset art.codeBytes = true := by
        cases hc : checkCodeSafe art.claim.abi art.claim.retOffset art.codeBytes
        · simp only [hc, Bool.not_false, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hok
          cases hok
        · rfl
      simp only [hsafe, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      cases hv7 : V7Header.decode art.starkEnvelope with
      | error e => simp [hv7] at hok
      | ok hdr =>
          simp only [hv7] at hok
          have hcd : (hdr.claimDigest64.toBytes != art.claim.digest64) = false := by
            cases hc : (hdr.claimDigest64.toBytes != art.claim.digest64)
            · rfl
            · simp only [hc, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hok; cases hok
          simp only [hcd, Bool.false_eq_true, ↓reduceIte] at hok
          cases hst : verifyAccFfiV7Stark expectedShrinkerVkDigest64 shrinkerVkBytes
              hdr art.claim.digest64 art.starkEnvelope with
          | error e => simp [hst] at hok
          | ok u =>
              cases u
              simp only [hst] at hok
              have hpol : policy.allowsWithMode art.claim hdr.zk = true := by
                cases hc : policy.allowsWithMode art.claim hdr.zk
                · simp only [hc, Bool.not_false, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hok
                  cases hok
                · rfl
              simp only [hpol, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                pure, Except.pure, Except.ok.injEq] at hok
              subst hok
              have hv7Spec := V10.v7Header_decode_ok_spec hv7
              have hstSpec := verifyAccFfiV7Stark_ok_spec hst
              refine ⟨art, rfl, rfl, rfl, byteArray_eq_of_bne_false hcode, hsafe, hv7,
                hv7Spec.2.2.1, ?_, byteArray_eq_of_bne_false hcd,
                hstSpec.1, hstSpec.2.1, hstSpec.2.2.1, hstSpec.2.2.2.1, hstSpec.2.2.2.2,
                hst, (accFfiPolicy_allowsWithMode_eq_true_iff policy art.claim hdr.zk).mp hpol⟩
              intro hzk
              rcases hv7Spec.2.2.2.1 with ⟨hf, _⟩ | ⟨_, hfos, hsb⟩
              · rw [hzk] at hf; cases hf
              · exact ⟨hfos, hsb⟩

/-! ## All 6 Fail-Closed Negative Soundness Theorems -/

/-- **Negative Theorem 1 (`verifyAccFfi_rejects_header_only`)**:
any artifact carrying a 141-byte (or shorter) header-only `v7` envelope is rejected fail-closed! -/
theorem verifyAccFfi_rejects_header_only
    {expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray}
    {policy : AccFfiPolicy} {artifactBytes : ByteArray} {art : AccFfiArtifact}
    (hdec : decodeAccFfiArtifact artifactBytes = .ok art)
    (hlen : art.starkEnvelope.size ≤ v7HeaderLen) :
    (verifyAccFfiArtifact expectedShrinkerVkDigest64 shrinkerVkBytes
      policy artifactBytes).isOk = false := by
  cases hver : verifyAccFfiArtifact expectedShrinkerVkDigest64 shrinkerVkBytes
      policy artifactBytes with
  | error _ => rfl
  | ok v =>
      obtain ⟨art', hdec', _, _, _, _, _, _, _, _, _, _, _, hgt, _, _, _⟩ :=
        verifyAccFfiArtifact_ok_spec hver
      rw [hdec] at hdec'
      cases Option.some.inj (show some art = some art' by injection hdec'; congr)
      omega

/-- **Negative Theorem 2 (`verifyAccFfi_rejects_vk_mismatch`)**:
any artifact whose `V7Header.shrinkerVkDigest64` or `shrinkerVkBytes` digest disagrees with the
pinned 64-byte `expectedShrinkerVkDigest64` (or whose expected digest is not 64 bytes) is
rejected fail-closed! -/
theorem verifyAccFfi_rejects_vk_mismatch
    {expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray}
    {policy : AccFfiPolicy} {artifactBytes : ByteArray} {art : AccFfiArtifact}
    {hdr : V7Header}
    (hdec : decodeAccFfiArtifact artifactBytes = .ok art)
    (hv7 : V7Header.decode art.starkEnvelope = .ok hdr)
    (hmismatch : expectedShrinkerVkDigest64.size ≠ 64 ∨
      hdr.shrinkerVkDigest64.toBytes ≠ expectedShrinkerVkDigest64 ∨
      ((v7VkDomain hdr.zk).hashBytes shrinkerVkBytes).toBytes ≠ expectedShrinkerVkDigest64) :
    (verifyAccFfiArtifact expectedShrinkerVkDigest64 shrinkerVkBytes
      policy artifactBytes).isOk = false := by
  cases hver : verifyAccFfiArtifact expectedShrinkerVkDigest64 shrinkerVkBytes
      policy artifactBytes with
  | error _ => rfl
  | ok v =>
      obtain ⟨art', hdec', _, _, _, _, hv7', _, _, _, hsz, hvk1, hvk2, _, _, _, _⟩ :=
        verifyAccFfiArtifact_ok_spec hver
      rw [hdec] at hdec'; cases hdec'
      rw [hv7] at hv7'; cases hv7'
      rcases hmismatch with h | h | h
      · exact absurd hsz h
      · exact absurd hvk1 h
      · exact absurd hvk2 h

/-- **Negative Theorem 3 (`verifyAccFfi_rejects_code_tamper`)**:
tampering with `codeBytes` (either breaking `codeHash64 == B2M16(codeBytes)` OR rewriting
`claim.codeHash64` while keeping a STARK envelope committed to a different `claim.digest64`)
is rejected fail-closed! -/
theorem verifyAccFfi_rejects_code_tamper
    {expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray}
    {policy : AccFfiPolicy} {artifactBytes : ByteArray} {art : AccFfiArtifact}
    (hdec : decodeAccFfiArtifact artifactBytes = .ok art)
    (htamper : art.claim.codeHash64 ≠ codeHash64Of art.codeBytes ∨
      ∃ hdr, V7Header.decode art.starkEnvelope = .ok hdr ∧
        hdr.claimDigest64.toBytes ≠ art.claim.digest64) :
    (verifyAccFfiArtifact expectedShrinkerVkDigest64 shrinkerVkBytes
      policy artifactBytes).isOk = false := by
  cases hver : verifyAccFfiArtifact expectedShrinkerVkDigest64 shrinkerVkBytes
      policy artifactBytes with
  | error _ => rfl
  | ok v =>
      obtain ⟨art', hdec', _, _, hhash, _, hv7', _, _, hcd, _, _, _, _, _, _, _⟩ :=
        verifyAccFfiArtifact_ok_spec hver
      rw [hdec] at hdec'; cases hdec'
      rcases htamper with hne | ⟨hdr, hv7, hne⟩
      · exact absurd hhash hne
      · rw [hv7] at hv7'; cases hv7'
        exact absurd hcd hne

/-- **Negative Theorem 4 (`verifyAccFfi_rejects_spec_tamper`)**:
tampering with any spec-binding field of `claim` (`specConstAddr`, `symbolName`, `specDigest`,
`roleBinding`, `refinementTheoremAddr`, `abi`, `retOffset`) so that canonical `claim.digest64`
disagrees with the STARK header's `claimDigest64` is rejected fail-closed! -/
theorem verifyAccFfi_rejects_spec_tamper
    {expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray}
    {policy : AccFfiPolicy} {artifactBytes : ByteArray} {art : AccFfiArtifact}
    {hdr : V7Header}
    (hdec : decodeAccFfiArtifact artifactBytes = .ok art)
    (hv7 : V7Header.decode art.starkEnvelope = .ok hdr)
    (htamper : hdr.claimDigest64.toBytes ≠ art.claim.digest64) :
    (verifyAccFfiArtifact expectedShrinkerVkDigest64 shrinkerVkBytes
      policy artifactBytes).isOk = false := by
  cases hver : verifyAccFfiArtifact expectedShrinkerVkDigest64 shrinkerVkBytes
      policy artifactBytes with
  | error _ => rfl
  | ok v =>
      obtain ⟨art', hdec', _, _, _, _, hv7', _, _, hcd, _, _, _, _, _, _, _⟩ :=
        verifyAccFfiArtifact_ok_spec hver
      rw [hdec] at hdec'; cases hdec'
      rw [hv7] at hv7'; cases hv7'
      exact absurd hcd htamper

/-- **Negative Theorem 5 (`verifyAccFfi_rejects_policy_violation`)**:
any artifact whose claim or envelope mode (`F9 00` vs `F9 02`) violates `policy`
(ISA feature mask, stack budget, constant-time requirement, or ZK requirement) is
rejected fail-closed! -/
theorem verifyAccFfi_rejects_policy_violation
    {expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray}
    {policy : AccFfiPolicy} {artifactBytes : ByteArray} {art : AccFfiArtifact}
    {hdr : V7Header}
    (hdec : decodeAccFfiArtifact artifactBytes = .ok art)
    (hv7 : V7Header.decode art.starkEnvelope = .ok hdr)
    (hviol : ¬ policy.SatisfiedWithMode art.claim hdr.zk) :
    (verifyAccFfiArtifact expectedShrinkerVkDigest64 shrinkerVkBytes
      policy artifactBytes).isOk = false := by
  cases hver : verifyAccFfiArtifact expectedShrinkerVkDigest64 shrinkerVkBytes
      policy artifactBytes with
  | error _ => rfl
  | ok v =>
      obtain ⟨art', hdec', _, _, _, _, hv7', _, _, _, _, _, _, _, _, _, hsat⟩ :=
        verifyAccFfiArtifact_ok_spec hver
      rw [hdec] at hdec'; cases hdec'
      rw [hv7] at hv7'; cases hv7'
      exact absurd hsat hviol

/-- **Negative Theorem 6 (`verifyAccFfi_rejects_unsafe_cfg`)**:
any artifact whose machine code fails `checkCodeSafe` (illegal/undecodable opcode, length > 15,
disallowed ISA feature, `call`/`syscall`/`int`/premature `ret`, off-boundary branch target, or
stack imbalance / overflow exceeding `abi.maxStackBytes`) is rejected fail-closed! -/
theorem verifyAccFfi_rejects_unsafe_cfg
    {expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray}
    {policy : AccFfiPolicy} {artifactBytes : ByteArray} {art : AccFfiArtifact}
    (hdec : decodeAccFfiArtifact artifactBytes = .ok art)
    (hunsafe : checkCodeSafe art.claim.abi art.claim.retOffset art.codeBytes = false) :
    (verifyAccFfiArtifact expectedShrinkerVkDigest64 shrinkerVkBytes
      policy artifactBytes).isOk = false := by
  cases hver : verifyAccFfiArtifact expectedShrinkerVkDigest64 shrinkerVkBytes
      policy artifactBytes with
  | error _ => rfl
  | ok v =>
      obtain ⟨art', hdec', _, _, _, hsafe, _, _, _, _, _, _, _, _, _, _, _⟩ :=
        verifyAccFfiArtifact_ok_spec hver
      rw [hdec] at hdec'; cases hdec'
      rw [hunsafe] at hsafe
      cases hsafe

end IxCC.Argument.AccFfi
