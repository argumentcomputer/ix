import IxOS.Types
import IxOS.Format
import IxOS.NetAsymCrypto
import IxOS.NetBlake3

/-!
# Cryptographic Admission Verification (`IxOS.AdmissionVerify`)

Production cryptographic verification for `.ixsip` admission envelopes (`IxOS.Format.AdmissionProof`):

- **`.recheckCert claim cert` (`proofTag = 1`)**:
  Strict RFC 8032 Ed25519-signed deterministic compilation/recheck attestation bound to
  `(pinnedVkHash, codeHash, claim)` under the explicit domain separator `"IXOS-RECHECK-V1"`.
  Verifies both that `claim.take 32 == digestToBytesLe32 codeHash` and that `cert` is a valid
  canonical 64-byte Ed25519 signature (`S < L`, canonical `A`/`R` point encodings) under
  the pinned 32-byte Ed25519 public key packed in `pinnedVkHash`.
- **`.starkProof claim vk proof` (`proofTag = 2`)**:
  Verifies `vk == pinnedVkHash` and `claim.take 32 == digestToBytesLe32 codeHash` before
  invoking an explicitly configured external pinned EP1 STARK verifier callback, and **fails
  closed (`false`)** whenever no external verifier is configured or the verifier rejects.
  Ed25519 recheck attestations are NEVER labeled as STARK proofs.

Zero `sorry`, zero `partial`, zero `unsafe`, zero `native_decide`; all theorems depend
exclusively on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace IxOS.AdmissionVerify

open IxOS
open IxOS.Format
open IxOS.NetAsymCrypto
open IxOS.NetBlake3

/-! ## 1. Little-Endian `Digest` <-> 32-Byte Codec -/

/-- Unpack a 256-bit `Digest` (`4 × UInt64` little-endian) into an 8-word `NetBlake3.CV`
(`8 × UInt32` little-endian). -/
def digestToCV (d : Digest) : NetBlake3.CV :=
  { w0 := d.w0.toUInt32
    w1 := (d.w0 >>> 32).toUInt32
    w2 := d.w1.toUInt32
    w3 := (d.w1 >>> 32).toUInt32
    w4 := d.w2.toUInt32
    w5 := (d.w2 >>> 32).toUInt32
    w6 := d.w3.toUInt32
    w7 := (d.w3 >>> 32).toUInt32 }

/-- Exact 32-byte little-endian encoding of a 256-bit `Digest`, matching
`NetBlake3.blake3DigestOfList` and `blake3_mini.c`'s `memcpy(w, digest, 32)`. -/
def digestToBytesLe32 (d : Digest) : List UInt8 :=
  NetBlake3.cvToBytes (digestToCV d)

/-- Every encoded `Digest` has exact length 32 bytes. -/
theorem digestToBytesLe32_length (d : Digest) :
    (digestToBytesLe32 d).length = 32 := rfl

private theorem u64_recombine_u32 (v : UInt64) :
    v.toUInt32.toUInt64 ||| ((v >>> 32).toUInt32.toUInt64 <<< 32) = v := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  have hvlt : v.toNat < 2 ^ 64 := v.toBitVec.isLt
  have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
  rw [UInt64.toNat_or, Nat.testBit_or]
  rw [UInt32.toNat_toUInt64, UInt64.toNat_toUInt32, Nat.testBit_mod_two_pow]
  rw [UInt64.toNat_shiftLeft, h32, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  rw [UInt32.toNat_toUInt64, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, h32,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hi32 : i < 32
  · have hge : ¬ (32 ≤ i) := by omega
    simp [hi32, hge]
  · by_cases hi64 : i < 64
    · have hge : 32 ≤ i := by omega
      have hsub : i - 32 < 32 := by omega
      have hadd : 32 + (i - 32) = i := by omega
      simp [hi32, hi64, hge, hsub, hadd]
    · have hv0 : v.toNat.testBit i = false := by
        have hpow : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
          Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hvlt hpow)]
        rfl
      simp [hi32, hi64, hv0]

private theorem u32_lo_of_recombine (lo hi : UInt32) :
    (lo.toUInt64 ||| (hi.toUInt64 <<< 32)).toUInt32 = lo := by
  apply UInt32.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  have hlt : lo.toNat < 2 ^ 32 := lo.toBitVec.isLt
  have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
  rw [UInt64.toNat_toUInt32, Nat.testBit_mod_two_pow, UInt64.toNat_or, Nat.testBit_or,
    UInt32.toNat_toUInt64, UInt64.toNat_shiftLeft, h32, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftLeft]
  by_cases hi32 : i < 32
  · have hge : ¬ (32 ≤ i) := by omega
    simp [hi32, hge]
  · have hlo0 : lo.toNat.testBit i = false := by
      have hpow : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt hpow)]
      rfl
    simp [hi32, hlo0]

private theorem u32_hi_of_recombine (lo hi : UInt32) :
    ((lo.toUInt64 ||| (hi.toUInt64 <<< 32)) >>> 32).toUInt32 = hi := by
  apply UInt32.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  have hlo : lo.toNat < 2 ^ 32 := lo.toBitVec.isLt
  have hhi : hi.toNat < 2 ^ 32 := hi.toBitVec.isLt
  have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
  rw [UInt64.toNat_toUInt32, Nat.testBit_mod_two_pow, UInt64.toNat_shiftRight, h32,
    Nat.testBit_shiftRight, UInt64.toNat_or, Nat.testBit_or, UInt32.toNat_toUInt64,
    UInt64.toNat_shiftLeft, h32, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
    UInt32.toNat_toUInt64]
  have hlo0 : lo.toNat.testBit (32 + i) = false := by
    have hpow : 2 ^ 32 ≤ 2 ^ (32 + i) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlo hpow)]
    rfl
  by_cases hi32 : i < 32
  · have h64 : 32 + i < 64 := by omega
    have hge : 32 ≤ 32 + i := by omega
    have hsub : 32 + i - 32 = i := by omega
    simp [hi32, h64, hge, hsub, hlo0]
  · have hhi0 : hi.toNat.testBit i = false := by
      have hpow : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hhi hpow)]
      rfl
    simp [hi32, hhi0]

private theorem cvToDigest_digestToCV (d : Digest) :
    NetBlake3.cvToDigest (digestToCV d) = d := by
  cases d
  simp only [NetBlake3.cvToDigest, digestToCV, u64_recombine_u32]

private theorem digestToCV_cvToDigest (cv : NetBlake3.CV) :
    digestToCV (NetBlake3.cvToDigest cv) = cv := by
  cases cv
  simp only [digestToCV, NetBlake3.cvToDigest, u32_lo_of_recombine, u32_hi_of_recombine]

/-- Exact roundtrip between `digestToBytesLe32` and `NetBlake3.digestOfBytes32`. -/
theorem digestOfBytes32_digestToBytesLe32 (d : Digest) :
    NetBlake3.digestOfBytes32 (digestToBytesLe32 d) = d := by
  unfold NetBlake3.digestOfBytes32 digestToBytesLe32
  rw [NetBlake3.cvOfBytes_cvToBytes, cvToDigest_digestToCV]

/-- Exact ABI agreement: encoding a BLAKE3 `Digest` via `digestToBytesLe32` recovers the exact
32 raw bytes of `NetBlake3.blake3HashList`. -/
theorem digestToBytesLe32_blake3DigestOfList (bs : List UInt8) :
    digestToBytesLe32 (NetBlake3.blake3DigestOfList bs) = NetBlake3.blake3HashList bs := by
  simp only [digestToBytesLe32, NetBlake3.blake3DigestOfList, NetBlake3.blake3HashList,
    digestToCV_cvToDigest]

/-! ## 2. Production Recheck (Ed25519) & STARK Claim-Binding Verifiers -/

/-- Explicit ASCII domain separator for Ed25519-signed deterministic recheck attestations. -/
def recheckDomain : List UInt8 :=
  "IXOS-RECHECK-V1".toUTF8.data.toList

/-- Canonical signing payload binding the pinned Ed25519 public key (`vkHash`), the
pre-relocation `codeHash`, and the `claim` bytes under `recheckDomain`. -/
def recheckSigningMessage (vkHash codeHash : Digest) (claim : List UInt8) : List UInt8 :=
  recheckDomain ++ digestToBytesLe32 vkHash ++ digestToBytesLe32 codeHash ++ claim

/-- Verify that `claim` commits to the exact 32-byte little-endian pre-relocation `codeHash`
in its leading 32 bytes. -/
def claimBindsCodeHash (codeHash : Digest) (claim : List UInt8) : Bool :=
  claim.take 32 == digestToBytesLe32 codeHash

/-- Derive the pinned 256-bit `Digest` representation of the Ed25519 public key for `seed32`. -/
def recheckPublicKeyDigest (seed32 : List UInt8) : Digest :=
  NetBlake3.digestOfBytes32 (NetAsymCrypto.ed25519PublicKey seed32)

/-- Verify an Ed25519-signed deterministic compilation/recheck attestation (`.recheckCert`).
Checks that `claim` binds `codeHash` and runs strict RFC 8032 `NetAsymCrypto.ed25519Verify`
over `recheckSigningMessage pinnedPubDigest codeHash claim` using the pinned public key. -/
def verifyRecheckEd25519 (pinnedPubDigest : Digest) (codeHash : Digest)
    (claim cert : List UInt8) : Bool :=
  claimBindsCodeHash codeHash claim &&
  NetAsymCrypto.ed25519Verify
    (digestToBytesLe32 pinnedPubDigest)
    (recheckSigningMessage pinnedPubDigest codeHash claim)
    cert

/-- Deterministically sign a `.recheckCert` attestation using a 32-byte Ed25519 seed,
returning `(pubDigest, sig64)` where `pubDigest` is the exact pinned key `Digest`. -/
def signRecheckEd25519 (seed32 : List UInt8) (codeHash : Digest)
    (claim : List UInt8) : Digest × List UInt8 :=
  let pubDigest := recheckPublicKeyDigest seed32
  let msg := recheckSigningMessage pubDigest codeHash claim
  let sig64 := NetAsymCrypto.ed25519Sign seed32 msg
  (pubDigest, sig64)

/-- Verify that a `.starkProof` envelope matches the pinned verifier key hash `pinnedVk`
and commits its `claim` prefix to `codeHash`. -/
def verifyStarkClaimBinding (pinnedVk codeHash : Digest) (claim : List UInt8)
    (vk : Digest) : Bool :=
  vk == pinnedVk && claimBindsCodeHash codeHash claim

/-- Build production `Format.AdmissionVerifiers`:
- `verifyRecheck`: strict RFC 8032 Ed25519 attestation check bound to `(pinnedVk, codeHash, claim)`;
- `verifyStark`: enforces `verifyStarkClaimBinding` and delegates the proof bytes to
  `starkExternalCheck` (pass `fun _ _ _ _ => false` to fail closed when no external EP1
  STARK verifier binary is configured). -/
def mkProdVerifiers (pinnedVk : Digest)
    (starkExternalCheck : Digest → List UInt8 → Digest → List UInt8 → Bool) :
    Format.AdmissionVerifiers :=
  { verifyRecheck := fun codeHash claim cert =>
      verifyRecheckEd25519 pinnedVk codeHash claim cert
    verifyStark := fun codeHash claim vk proof =>
      verifyStarkClaimBinding pinnedVk codeHash claim vk &&
      starkExternalCheck codeHash claim vk proof }

/-! ## 3. Machine-Checked Security & Fail-Closed Rejection Theorems -/

/-- Any `.recheckCert` whose `claim` prefix does not equal `digestToBytesLe32 codeHash` is
unconditionally rejected. -/
theorem verifyRecheckEd25519_rejects_unbound_claim (pinnedPubDigest codeHash : Digest)
    (claim cert : List UInt8) (h : claim.take 32 ≠ digestToBytesLe32 codeHash) :
    verifyRecheckEd25519 pinnedPubDigest codeHash claim cert = false := by
  unfold verifyRecheckEd25519 claimBindsCodeHash
  have hf : (claim.take 32 == digestToBytesLe32 codeHash) = false := beq_false_of_ne h
  simp [hf]

/-- Any `.recheckCert` whose signature length is not exactly 64 bytes is unconditionally rejected. -/
theorem verifyRecheckEd25519_rejects_short_cert (pinnedPubDigest codeHash : Digest)
    (claim cert : List UInt8) (h : cert.length ≠ 64) :
    verifyRecheckEd25519 pinnedPubDigest codeHash claim cert = false := by
  unfold verifyRecheckEd25519
  rw [NetAsymCrypto.ed25519Verify_rejects_short_sig _ _ _ h]
  simp

/-- Any `.recheckCert` with non-canonical scalar `S ≥ ed25519L` is unconditionally rejected,
preventing signature malleability. -/
theorem verifyRecheckEd25519_rejects_noncanonical_sig (pinnedPubDigest codeHash : Digest)
    (claim cert : List UInt8)
    (hs : NetAsymCrypto.bytesToNatLe (cert.drop 32) ≥ NetAsymCrypto.ed25519L) :
    verifyRecheckEd25519 pinnedPubDigest codeHash claim cert = false := by
  unfold verifyRecheckEd25519
  rw [NetAsymCrypto.ed25519Verify_rejects_noncanonical_s _ _ _ hs]
  simp

/-- Any `.starkProof` carrying a verifier key hash `vk ≠ pinnedVk` fails claim binding. -/
theorem verifyStarkClaimBinding_rejects_wrong_vk (pinnedVk codeHash : Digest)
    (claim : List UInt8) (vk : Digest) (hne : vk ≠ pinnedVk) :
    verifyStarkClaimBinding pinnedVk codeHash claim vk = false := by
  unfold verifyStarkClaimBinding
  have hf : (vk == pinnedVk) = false := beq_false_of_ne hne
  simp [hf]

/-- Any `.starkProof` whose `claim` prefix does not equal `digestToBytesLe32 codeHash` fails
claim binding. -/
theorem verifyStarkClaimBinding_rejects_unbound_claim (pinnedVk codeHash : Digest)
    (claim : List UInt8) (vk : Digest) (h : claim.take 32 ≠ digestToBytesLe32 codeHash) :
    verifyStarkClaimBinding pinnedVk codeHash claim vk = false := by
  unfold verifyStarkClaimBinding claimBindsCodeHash
  have hf : (claim.take 32 == digestToBytesLe32 codeHash) = false := beq_false_of_ne h
  simp [hf]

/-! ## 4. Concrete End-to-End Production Admission & Adversarial Vector Proof -/

private def sampleBaseImg : IxSipImage :=
  { version := Format.currentVersion
    isa := .x86_64_base
    policy := .plainRc
    initOffset := 0
    minStackBytes := 65536
    envRoot := Digest.ofNats 1 2 3 4
    entries :=
      [{ targetAddr := Digest.ofNats 10 20 30 40
         textOffset := 0
         kind := .pure
         params := []
         retType := Digest.ofNats 0 0 0 1 }]
    text := [0xC3]
    rodata := []
    relocs := []
    boundaryTypes := []
    proof := .devUnsigned }

private def sampleCodeHash : Digest :=
  NetBlake3.blake3DigestOfList (Format.canonicalImageBytes sampleBaseImg)

private def sampleClaim : List UInt8 :=
  digestToBytesLe32 sampleCodeHash

private def sampleSignedPair : Digest × List UInt8 :=
  signRecheckEd25519 NetAsymCrypto.rfc8032Vec1Seed sampleCodeHash sampleClaim

private def samplePinnedVk : Digest :=
  sampleSignedPair.1

private def sampleCert : List UInt8 :=
  sampleSignedPair.2

private def sampleSignedImg : IxSipImage :=
  { sampleBaseImg with proof := .recheckCert sampleClaim sampleCert }

private def sampleFlippedCert0Img : IxSipImage :=
  { sampleBaseImg with
    proof := .recheckCert sampleClaim (NetAsymCrypto.flipByteBit sampleCert 0 0x01) }

private def sampleFlippedCert32Img : IxSipImage :=
  { sampleBaseImg with
    proof := .recheckCert sampleClaim (NetAsymCrypto.flipByteBit sampleCert 32 0x01) }

private def sampleStarkImg : IxSipImage :=
  { sampleBaseImg with proof := .starkProof sampleClaim samplePinnedVk [0x01, 0x02] }

private def sampleProdPolicy : AdmissionPolicy :=
  { allowDevUnsigned := false
    pinnedVkHash := samplePinnedVk
    hostIsa := .x86_64_base }

private def sampleWrongVkPolicy : AdmissionPolicy :=
  { allowDevUnsigned := false
    pinnedVkHash := NetBlake3.digestOfBytes32 NetAsymCrypto.rfc8032Vec2Pub
    hostIsa := .x86_64_base }

private def sampleProdVerifiers : AdmissionVerifiers :=
  mkProdVerifiers samplePinnedVk (fun _ _ _ _ => false)

private def sampleWrongVkVerifiers : AdmissionVerifiers :=
  mkProdVerifiers sampleWrongVkPolicy.pinnedVkHash (fun _ _ _ _ => false)

private def sampleRejectAllVerifiers : AdmissionVerifiers :=
  { verifyRecheck := fun _ _ _ => false
    verifyStark := fun _ _ _ _ => false }

private def sampleCacheKey : AdmissionCacheKey :=
  { codeHash := sampleCodeHash
    verifierKeyHash := samplePinnedVk
    isa := .x86_64_base
    policy := .plainRc }

private def sampleWrongCodeHash : Digest :=
  { sampleCodeHash with w0 := sampleCodeHash.w0 ^^^ 1 }

/-- **End-to-End Production Admission Vector (`admitImage_recheckEd25519_prod_vector`)**:
under strict production policy (`allowDevUnsigned = false`, RFC 8032 seed 1):
1. `Format.admitImage` admits & caches a valid Ed25519-signed `.recheckCert` `.ixsip`, and a
   subsequent load hits the cache even under reject-all verifiers;
2. rejects an unsigned `.devUnsigned` image;
3. rejects a flipped signature byte in `R` (byte 0) and in `S` (byte 32);
4. rejects a wrong `pinnedVkHash` (RFC 8032 TEST 2 public key);
5. rejects a mismatched `codeHash`;
6. fails closed on `.starkProof` when no external STARK verifier is configured. -/
theorem admitImage_recheckEd25519_prod_vector :
    let loadBase1 : UInt64 := 0x10000000
    let loadBase2 : UInt64 := 0x20000000
    let expectedCache := AdmissionCache.empty.insert sampleCacheKey
    Format.admitImage sampleProdPolicy sampleProdVerifiers AdmissionCache.empty
      sampleCodeHash loadBase1 sampleSignedImg =
      .admittedVerified (Format.toAdmittedCodeModule sampleCodeHash loadBase1 sampleSignedImg)
        expectedCache ∧
    Format.admitImage sampleProdPolicy sampleRejectAllVerifiers expectedCache
      sampleCodeHash loadBase2 sampleSignedImg =
      .admittedFromCache (Format.toAdmittedCodeModule sampleCodeHash loadBase2 sampleSignedImg)
        expectedCache ∧
    Format.admitImage sampleProdPolicy sampleProdVerifiers AdmissionCache.empty
      sampleCodeHash loadBase1 sampleBaseImg =
      .rejected "unsigned .ixsip refused under production admission policy" ∧
    Format.admitImage sampleProdPolicy sampleProdVerifiers AdmissionCache.empty
      sampleCodeHash loadBase1 sampleFlippedCert0Img =
      .rejected "recheck certificate verification failed" ∧
    Format.admitImage sampleProdPolicy sampleProdVerifiers AdmissionCache.empty
      sampleCodeHash loadBase1 sampleFlippedCert32Img =
      .rejected "recheck certificate verification failed" ∧
    Format.admitImage sampleWrongVkPolicy sampleWrongVkVerifiers AdmissionCache.empty
      sampleCodeHash loadBase1 sampleSignedImg =
      .rejected "recheck certificate verification failed" ∧
    Format.admitImage sampleProdPolicy sampleProdVerifiers AdmissionCache.empty
      sampleWrongCodeHash loadBase1 sampleSignedImg =
      .rejected "recheck certificate verification failed" ∧
    Format.admitImage sampleProdPolicy sampleProdVerifiers AdmissionCache.empty
      sampleCodeHash loadBase1 sampleStarkImg =
      .rejected "STARK proof verification failed" := by
  decide +kernel

end IxOS.AdmissionVerify
