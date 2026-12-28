/-
  `Ix.Zkml.Receipt`: Unified `IxInferenceReceipt` Wire Codec & Strict Tier Separation.

  Canonical deterministic binary wire format (`ObjectTag.softReceipt` `[0xEA, 0x06, major, minor]`):
  ```text
  Offset  Size    Field              Invariant / Meaning
  ------  ------  -----------------  ------------------------------------------------------
  0       4       header             [0xEA, 0x06, major, minor] (IxVersion [0x00, 0x06])
  4       1       tier               0x01 = FullZk, 0x02 = IxBisect, 0x03 = IxSlpAudit
  5       1       flags              0x01 = EXACT_DETERMINISTIC (bit 0 MUST be 1; bits 1..7 == 0;
                                     ZERO clipped-gap DiFR tolerance loopholes!)
  6       64      modelCommitId      Digest64 (B2M16 / CertiWHIR offline weight commitment)
  70      64      configHash         Digest64 (B2M16 hash of deterministic IxNN execution config)
  134     64      inputHash          Digest64 (B2M16 hash of input activation h_0)
  198     64      outputHash         Digest64 (B2M16 hash of output activation h_L)
  262     4       numLayers          u32_le (1 <= numLayers <= 65536; 0 rejected fail-closed)
  266     64      layerMerkleRoot    Digest64 (B2M16-topology Merkle root committing h_0 .. h_L)
  330     32      nonce              Nonce32 (4 x u64_le = 256-bit PQ anti-replay nonce)
  362     2       sigLen             u16_le (64 <= sigLen <= 32768; compact receipt uses 64 B)
  364     sigLen  sig                ByteArray (64 B keyed BLAKE2b-512 MAC or PQ sig / ref)
  ```
  Total size with canonical 64-byte compact provider authentication tag: **428 bytes**
  (`167 B` smaller than `FlashProve-Next`'s `595 B` receipt while carrying full 512-bit PQ digests!).

  Strict domain separation:
  - `receiptSigningDigest` hashes the 362-byte unsigned body under the tier's dedicated
    16-byte RFC 7693 `BLAKE2b-512` `personal` block (`ix/zkml/fzk/v1`, `ix/zkml/bis/v1`,
    `ix/zkml/slp/v1`), AND the unsigned body itself contains the canonical `tier` byte.
  - `admitReceipt` enforces fail-closed context isolation: `VerifierContext.fullZkOnly`
    strictly rejects `IxSlpAudit` and `IxBisect` receipts.
  - Zero `sorry`, zero `native_decide`/`bv_decide`, Mathlib-free Lean 4, standard axioms only.
-/

module

public import Ix.Version
public import Ix.TagRegistry
public import Ix.Crypto.Blake2b512
public import Ix.Zkml.LayerMerkle

set_option autoImplicit false

@[expose] public section

namespace Ix.Zkml

open Ix
open Ix.Crypto.Blake2b512

/-! ## Constants & Verification Tier Domain Separation -/

/-- Exact canonical `flags` byte: bit 0 (`exactDeterministic`) MUST be `1`;
bits `1..7` MUST be `0`. There is NO relaxed / clipped-gap `DiFR` tolerance mode. -/
def flagExactDeterministic : UInt8 := 0x01

/-- Reserved `flags` bitmask (`bits 1..7`); any non-zero bit is rejected fail-closed. -/
def flagReservedMask : UInt8 := 0xFE

/-- Fixed byte offset where `sigLen : u16_le` begins (unsigned receipt body size). -/
def receiptUnsignedSize : Nat := 362

/-- Fixed byte length before `sig` bytes (`362 + 2 = 364`). -/
def receiptHeaderAndMetaSize : Nat := 364

/-- Minimum signature / provider authentication tag length (`64 B` for `BLAKE2b-512` MAC
or detached PQ-signature `B2M16` commitment). -/
def minSigBytes : Nat := 64

/-- Maximum inline signature payload length (`32,768 B`, fits inline `SLH-DSA` `29,792 B`
or `ML-DSA-87` `4,627 B`). -/
def maxSigBytes : Nat := 32768

/-- Maximum supported layer count per receipt (`65,536` layers). -/
def maxLayers : Nat := 65536

/-- Compact receipt wire length (`364 + 64 = 428 B`, `< 595 B` target class). -/
def compactReceiptWireSize : Nat := receiptHeaderAndMetaSize + minSigBytes

/-- Verification assurance tier of an `IxInferenceReceipt`.
Strictly disjoint cryptographic claim boundaries — zero tolerant/clipped-gap `DiFR` tier. -/
inductive VerificationTier where
  /-- Full zero-knowledge proof (`2^-128` PQ QROM deterministic soundness). -/
  | fullZk
  /-- `Ix-Bisect` optimistic deterministic execution + `⌈log2 L⌉`-round ZK fraud proof. -/
  | ixBisect
  /-- `Ix-SLP` ("Seal, Then Sample") probabilistic batch audit tier (NEVER accepted as `FullZk`!). -/
  | ixSlpAudit
  deriving BEq, DecidableEq, Repr, Inhabited, Hashable

namespace VerificationTier

/-- Canonical 1-byte wire tag (`0x01`, `0x02`, `0x03`). -/
def code : VerificationTier → UInt8
  | .fullZk     => 0x01
  | .ixBisect   => 0x02
  | .ixSlpAudit => 0x03

/-- Fail-closed decoder for the 1-byte tier tag. -/
def ofCode? : UInt8 → Option VerificationTier
  | 0x01 => some .fullZk
  | 0x02 => some .ixBisect
  | 0x03 => some .ixSlpAudit
  | _    => none

/-- All 3 valid tiers. -/
def all : List VerificationTier := [.fullZk, .ixBisect, .ixSlpAudit]

/-- Dedicated 16-byte RFC 7693 `BLAKE2b-512` domain tag for signing/MAC separation. -/
def domainTag : VerificationTier → ZkmlDomainTag
  | .fullZk     => .fullZkReceipt
  | .ixBisect   => .bisectReceipt
  | .ixSlpAudit => .slpReceipt

/-- Exact 16-byte `personal` block for this tier. -/
def domainPersonal (t : VerificationTier) : ByteArray :=
  t.domainTag.personal

theorem ofCode?_code (t : VerificationTier) : ofCode? t.code = some t := by
  cases t <;> rfl

theorem code_injective {a b : VerificationTier} (h : a.code = b.code) : a = b := by
  have ha := ofCode?_code a
  rw [h, ofCode?_code b] at ha
  exact (Option.some.inj ha).symm

theorem domainTag_injective {a b : VerificationTier} (h : a.domainTag = b.domainTag) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

/-- Distinct tiers have distinct RFC 7693 `BLAKE2b-512` initial states. -/
theorem initState_tier_disjoint {a b : VerificationTier} (hne : a ≠ b) :
    a.domainTag.initState ≠ b.domainTag.initState := by
  intro heq
  exact hne (domainTag_injective (ZkmlDomainTag.initState_injective _ _ heq))

end VerificationTier

/-- Explicit verification context preventing cross-tier confusion / downgrade attacks. -/
inductive VerifierContext where
  /-- Requires full deterministic `2^-128` PQ QROM ZK proof (`FullZk` ONLY). -/
  | fullZkOnly
  /-- Interactive `Ix-Bisect` dispute settlement (`IxBisect` ONLY). -/
  | bisectDispute
  /-- Probabilistic `Ix-SLP` compliance audit (`IxSlpAudit` ONLY). -/
  | slpAudit
  deriving BEq, DecidableEq, Repr, Inhabited

/-! ## Little-Endian Integer Helpers & Exact Round-Trip Lemmas -/

/-- Append two little-endian bytes of `w : UInt16`. -/
@[inline] def pushWord16 (bytes : ByteArray) (w : UInt16) : ByteArray :=
  (bytes.push w.toUInt8).push (w >>> 8).toUInt8

/-- Read a 16-bit little-endian integer at byte offset `off`. -/
@[inline] def readU16LE (b : ByteArray) (off : Nat) : UInt16 :=
  (byteOrZero b off).toUInt16 ||| ((byteOrZero b (off + 1)).toUInt16 <<< 8)

/-- Read a 32-bit little-endian integer at byte offset `off`. -/
@[inline] def readU32LE (b : ByteArray) (off : Nat) : UInt32 :=
  (byteOrZero b off).toUInt32
    ||| ((byteOrZero b (off + 1)).toUInt32 <<< 8)
    ||| ((byteOrZero b (off + 2)).toUInt32 <<< 16)
    ||| ((byteOrZero b (off + 3)).toUInt32 <<< 24)

private theorem u16_reassemble (w : UInt16) :
    w.toUInt8.toUInt16 ||| ((w >>> 8).toUInt8.toUInt16 <<< 8) = w := by
  apply UInt16.eq_of_toBitVec_eq
  ext i hi
  simp only [UInt16.toBitVec_or, UInt16.toBitVec_shiftLeft, UInt16.toBitVec_ofNat,
    UInt8.toBitVec_toUInt16, UInt16.toBitVec_toUInt8, UInt16.toBitVec_shiftRight,
    BitVec.getElem_or, BitVec.getElem_setWidth]
  by_cases h8 : i < 8
  · simp [h8, BitVec.getLsbD_eq_getElem hi]
  · have hlt : i - 8 < 8 := by omega
    have hsub : 8 + (i - 8) = i := by omega
    simp [h8, hlt, hsub, BitVec.getLsbD_eq_getElem hi]

private theorem u32_reassemble (w : UInt32) :
    w.toUInt8.toUInt32
      ||| ((w >>> 8).toUInt8.toUInt32 <<< 8)
      ||| ((w >>> 16).toUInt8.toUInt32 <<< 16)
      ||| ((w >>> 24).toUInt8.toUInt32 <<< 24) = w := by
  apply UInt32.eq_of_toBitVec_eq
  ext i hi
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt32.toBitVec_ofNat,
    UInt8.toBitVec_toUInt32, UInt32.toBitVec_toUInt8, UInt32.toBitVec_shiftRight,
    BitVec.getElem_or, BitVec.getElem_setWidth]
  by_cases h8 : i < 8
  · simp [h8, show i < 16 by omega, show i < 24 by omega, BitVec.getLsbD_eq_getElem hi]
  · by_cases h16 : i < 16
    · simp [h8, h16, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega,
        show i < 24 by omega, BitVec.getLsbD_eq_getElem hi]
    · by_cases h24 : i < 24
      · simp [h8, h16, h24, show ¬ (i - 8 < 8) by omega, show i - 16 < 8 by omega,
          show 16 + (i - 16) = i by omega, BitVec.getLsbD_eq_getElem hi]
      · simp [h8, h16, h24, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
          show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega, BitVec.getLsbD_eq_getElem hi]

private theorem u64_reassemble (w : UInt64) :
    w.toUInt8.toUInt64
      ||| ((w >>> 8).toUInt8.toUInt64 <<< 8)
      ||| ((w >>> 16).toUInt8.toUInt64 <<< 16)
      ||| ((w >>> 24).toUInt8.toUInt64 <<< 24)
      ||| ((w >>> 32).toUInt8.toUInt64 <<< 32)
      ||| ((w >>> 40).toUInt8.toUInt64 <<< 40)
      ||| ((w >>> 48).toUInt8.toUInt64 <<< 48)
      ||| ((w >>> 56).toUInt8.toUInt64 <<< 56) = w := by
  apply UInt64.eq_of_toBitVec_eq
  ext i hi
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_ofNat,
    UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight,
    BitVec.getElem_or, BitVec.getElem_setWidth]
  by_cases h8 : i < 8
  · simp [h8, show i < 16 by omega, show i < 24 by omega, show i < 32 by omega,
      show i < 40 by omega, show i < 48 by omega, show i < 56 by omega, BitVec.getLsbD_eq_getElem hi]
  · by_cases h16 : i < 16
    · simp [h8, h16, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega,
        show i < 24 by omega, show i < 32 by omega, show i < 40 by omega,
        show i < 48 by omega, show i < 56 by omega, BitVec.getLsbD_eq_getElem hi]
    · by_cases h24 : i < 24
      · simp [h8, h16, h24, show ¬ (i - 8 < 8) by omega,
          show i - 16 < 8 by omega, show 16 + (i - 16) = i by omega,
          show i < 32 by omega, show i < 40 by omega, show i < 48 by omega, show i < 56 by omega,
          BitVec.getLsbD_eq_getElem hi]
      · by_cases h32 : i < 32
        · simp [h8, h16, h24, h32, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
            show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega,
            show i < 40 by omega, show i < 48 by omega, show i < 56 by omega,
            BitVec.getLsbD_eq_getElem hi]
        · by_cases h40 : i < 40
          · simp [h8, h16, h24, h32, h40, show ¬ (i - 8 < 8) by omega,
              show ¬ (i - 16 < 8) by omega, show ¬ (i - 24 < 8) by omega,
              show i - 32 < 8 by omega, show 32 + (i - 32) = i by omega,
              show i < 48 by omega, show i < 56 by omega, BitVec.getLsbD_eq_getElem hi]
          · by_cases h48 : i < 48
            · simp [h8, h16, h24, h32, h40, h48, show ¬ (i - 8 < 8) by omega,
                show ¬ (i - 16 < 8) by omega, show ¬ (i - 24 < 8) by omega,
                show ¬ (i - 32 < 8) by omega, show i - 40 < 8 by omega,
                show 40 + (i - 40) = i by omega, show i < 56 by omega, BitVec.getLsbD_eq_getElem hi]
            · by_cases h56 : i < 56
              · simp [h8, h16, h24, h32, h40, h48, h56, show ¬ (i - 8 < 8) by omega,
                  show ¬ (i - 16 < 8) by omega, show ¬ (i - 24 < 8) by omega,
                  show ¬ (i - 32 < 8) by omega, show ¬ (i - 40 < 8) by omega,
                  show i - 48 < 8 by omega, show 48 + (i - 48) = i by omega,
                  BitVec.getLsbD_eq_getElem hi]
              · simp [h8, h16, h24, h32, h40, h48, h56, show ¬ (i - 8 < 8) by omega,
                  show ¬ (i - 16 < 8) by omega, show ¬ (i - 24 < 8) by omega,
                  show ¬ (i - 32 < 8) by omega, show ¬ (i - 40 < 8) by omega,
                  show ¬ (i - 48 < 8) by omega, show i - 56 < 8 by omega,
                  show 56 + (i - 56) = i by omega, BitVec.getLsbD_eq_getElem hi]

/-! ## 256-Bit Anti-Replay Nonce (`Nonce32`) -/

/-- A 32-byte (256-bit) post-quantum anti-replay nonce as four little-endian `UInt64` words. -/
structure Nonce32 where
  n0 : UInt64
  n1 : UInt64
  n2 : UInt64
  n3 : UInt64
  deriving BEq, DecidableEq, Repr, Inhabited, Hashable

namespace Nonce32

def zero : Nonce32 := ⟨0, 0, 0, 0⟩

def toBytes (n : Nonce32) : ByteArray :=
  pushWord64 (pushWord64 (pushWord64 (pushWord64 (ByteArray.emptyWithCapacity 32) n.n0) n.n1) n.n2) n.n3

def ofBytesAt? (bytes : ByteArray) (off : Nat) : Option Nonce32 :=
  if off + 32 ≤ bytes.size then
    some ⟨word64 bytes off, word64 bytes (off + 8),
      word64 bytes (off + 16), word64 bytes (off + 24)⟩
  else none

theorem toBytes_size (n : Nonce32) : n.toBytes.size = 32 := by
  simp [toBytes, pushWord64, ByteArray.size_push, ByteArray.emptyWithCapacity, ByteArray.empty]

end Nonce32

/-! ## `IxInferenceReceipt` Structure, Errors & Canonical Codec -/

/-- Structured fail-closed error for `IxInferenceReceipt` encoding, decoding, and admission. -/
inductive ReceiptError where
  | headerError (err : TagRegistry.HeaderError)
  | wrongTag (actual : TagRegistry.ObjectTag)
  | truncated (needed available : Nat)
  | unknownTier (code : UInt8)
  | missingExactDeterminismFlag
  | reservedFlagsSet (flags : UInt8)
  | zeroLayersRejected
  | layersOutOfRange (actual maxAllowed : Nat)
  | sigTooShort (actual minAllowed : Nat)
  | sigTooLong (actual maxAllowed : Nat)
  | trailingBytes (expected actual : Nat)
  | tierNotAllowedForContext (actual : VerificationTier) (ctx : VerifierContext)
  | invalidMac
  deriving BEq, DecidableEq, Repr

/-- Unified `Ix 0.7` ("Gauss") verifiable inference receipt shared across `FullZk`,
`Ix-Bisect`, and `Ix-SLP` tiers. -/
structure IxInferenceReceipt where
  version : IxVersion := IxVersion.current
  tier : VerificationTier
  modelCommitId : Digest64
  configHash : Digest64
  inputHash : Digest64
  outputHash : Digest64
  numLayers : UInt32
  layerMerkleRoot : Digest64
  nonce : Nonce32
  sig : ByteArray
  deriving BEq, DecidableEq

/-- Validate all structural invariants of `r` fail-closed before wire encoding. -/
def IxInferenceReceipt.validate (r : IxInferenceReceipt) : Except ReceiptError Unit :=
  match IxVersion.validateProduction r.version with
  | .error ve => .error (.headerError (.versionError ve))
  | .ok _ =>
    let layers := r.numLayers.toNat
    if layers = 0 then
      .error .zeroLayersRejected
    else if layers > maxLayers then
      .error (.layersOutOfRange layers maxLayers)
    else if r.sig.size < minSigBytes then
      .error (.sigTooShort r.sig.size minSigBytes)
    else if r.sig.size > maxSigBytes then
      .error (.sigTooLong r.sig.size maxSigBytes)
    else
      .ok ()

/-- Canonical 4-byte `EA 06` header bytes `[0xEA, 0x06, major, minor]`. -/
def receiptHeaderBytes (v : IxVersion) : ByteArray :=
  TagRegistry.encodeHeader .softReceipt v

/-- Canonical 362-byte unsigned body (everything before `sigLen || sig`).
Used as input to tier-separated signing/MAC and `Ix-SLP` Fiat-Shamir sealing. -/
def IxInferenceReceipt.encodeUnsigned (r : IxInferenceReceipt) : ByteArray :=
  let b0 := receiptHeaderBytes r.version
  let b1 := (b0.push r.tier.code).push flagExactDeterministic
  let b2 := b1 ++ r.modelCommitId.toBytes
  let b3 := b2 ++ r.configHash.toBytes
  let b4 := b3 ++ r.inputHash.toBytes
  let b5 := b4 ++ r.outputHash.toBytes
  let b6 := pushWord32 b5 r.numLayers
  let b7 := b6 ++ r.layerMerkleRoot.toBytes
  b7 ++ r.nonce.toBytes

/-- Canonical raw bytes of `r` (`encodeUnsigned r || sigLen:u16_le || sig`). -/
def IxInferenceReceipt.encodeRaw (r : IxInferenceReceipt) : ByteArray :=
  pushWord16 r.encodeUnsigned r.sig.size.toUInt16 ++ r.sig

/-- Validate and encode `r` into canonical `EA 06` wire bytes. -/
def IxInferenceReceipt.encode (r : IxInferenceReceipt) : Except ReceiptError ByteArray :=
  match r.validate with
  | .error e => .error e
  | .ok () => .ok r.encodeRaw

/-- Tier-domain-separated 64-byte signing digest of `r`:
`BLAKE2b-512(personal = r.tier.domainPersonal, salt = 0^16, encodeUnsigned r)`. -/
def IxInferenceReceipt.signingDigest (r : IxInferenceReceipt) : Digest64 :=
  hashWithSaltPersonal
    (ByteArray.mk (Array.replicate 16 0))
    r.tier.domainPersonal
    r.encodeUnsigned

/-- Compute the canonical 64-byte keyed `BLAKE2b-512` provider authentication tag
(compact MAC mode yielding an exact `428 B` receipt). -/
def IxInferenceReceipt.computeMac (r : IxInferenceReceipt) (providerKey : ByteArray) :
    Option Digest64 :=
  hashKeyedWithSaltPersonal providerKey
    (ByteArray.mk (Array.replicate 16 0))
    r.tier.domainPersonal
    r.encodeUnsigned

/-- Verify `r.sig` against a 64-byte keyed `BLAKE2b-512` provider MAC under `r.tier`'s
dedicated RFC 7693 `personal` domain tag. -/
def IxInferenceReceipt.verifyMac (r : IxInferenceReceipt) (providerKey : ByteArray) :
    Except ReceiptError Unit :=
  match r.computeMac providerKey with
  | some expected =>
    if r.sig == expected.toBytes then .ok () else .error .invalidMac
  | none => .error .invalidMac

/-- Decode and fail-closed validate an `IxInferenceReceipt` wire buffer.
Rejects wrong tags, `0xFF.*`/wrong versions, unknown tier tags, missing exact-determinism
flag, set reserved flag bits, `numLayers == 0` or `> maxLayers`, out-of-range `sigLen`,
truncation, and any trailing bytes. -/
def IxInferenceReceipt.decode (bytes : ByteArray) (maxMinor? : Option UInt8 := none) :
    Except ReceiptError IxInferenceReceipt :=
  if bytes.size < 4 then
    .error (.truncated 4 bytes.size)
  else
    match TagRegistry.peekHeader bytes (allowTestOnly := false) (maxMinor? := maxMinor?) with
    | .error e => .error (.headerError e)
    | .ok h =>
      if h.tag ≠ .softReceipt then
        .error (.wrongTag h.tag)
      else if bytes.size < receiptHeaderAndMetaSize then
        .error (.truncated receiptHeaderAndMetaSize bytes.size)
      else
        let ver := h.version?.getD IxVersion.current
        let tierCode := byteOrZero bytes 4
        match VerificationTier.ofCode? tierCode with
        | none => .error (.unknownTier tierCode)
        | some tier =>
          let flags := byteOrZero bytes 5
          if (flags &&& flagReservedMask) ≠ 0 then
            .error (.reservedFlagsSet flags)
          else if (flags &&& flagExactDeterministic) = 0 then
            .error .missingExactDeterminismFlag
          else
            match Digest64.ofBytesAt? bytes 6,
                  Digest64.ofBytesAt? bytes 70,
                  Digest64.ofBytesAt? bytes 134,
                  Digest64.ofBytesAt? bytes 198,
                  Digest64.ofBytesAt? bytes 266,
                  Nonce32.ofBytesAt? bytes 330 with
            | some modelCommitId, some configHash, some inputHash,
              some outputHash, some layerMerkleRoot, some nonce =>
              let numLayers := readU32LE bytes 262
              let layersNat := numLayers.toNat
              if layersNat = 0 then
                .error .zeroLayersRejected
              else if layersNat > maxLayers then
                .error (.layersOutOfRange layersNat maxLayers)
              else
                let sigLen := (readU16LE bytes 362).toNat
                if sigLen < minSigBytes then
                  .error (.sigTooShort sigLen minSigBytes)
                else if sigLen > maxSigBytes then
                  .error (.sigTooLong sigLen maxSigBytes)
                else
                  let totalExpected := receiptHeaderAndMetaSize + sigLen
                  if bytes.size < totalExpected then
                    .error (.truncated totalExpected bytes.size)
                  else if bytes.size > totalExpected then
                    .error (.trailingBytes totalExpected bytes.size)
                  else
                    .ok {
                      version := ver
                      tier := tier
                      modelCommitId := modelCommitId
                      configHash := configHash
                      inputHash := inputHash
                      outputHash := outputHash
                      numLayers := numLayers
                      layerMerkleRoot := layerMerkleRoot
                      nonce := nonce
                      sig := bytes.extract receiptHeaderAndMetaSize totalExpected
                    }
            | _, _, _, _, _, _ => .error (.truncated receiptHeaderAndMetaSize bytes.size)

/-- Enforce strict tier-context isolation:
- `.fullZkOnly` accepts ONLY `.fullZk` (rejects `.ixSlpAudit` and `.ixBisect` fail-closed);
- `.bisectDispute` accepts ONLY `.ixBisect`;
- `.slpAudit` accepts ONLY `.ixSlpAudit`. -/
def admitReceipt (ctx : VerifierContext) (r : IxInferenceReceipt) : Except ReceiptError Unit :=
  match ctx, r.tier with
  | .fullZkOnly, .fullZk => .ok ()
  | .bisectDispute, .ixBisect => .ok ()
  | .slpAudit, .ixSlpAudit => .ok ()
  | c, t => .error (.tierNotAllowedForContext t c)

/-! ## ByteArray Slice & Little-Endian Round-Trip Machinery -/

private theorem byteOrZero_eq_get {b : ByteArray} {i : Nat} (hi : i < b.size) :
    byteOrZero b i = b[i]'hi := by
  unfold byteOrZero; simp [hi]

private theorem byteOrZero_append_left (a b : ByteArray) (i : Nat) (hi : i < a.size) :
    byteOrZero (a ++ b) i = byteOrZero a i := by
  have hi' : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  rw [byteOrZero_eq_get hi', byteOrZero_eq_get hi, ByteArray.getElem_append_left hi]

private theorem byteOrZero_append_right (a b : ByteArray) (i : Nat) (hge : a.size ≤ i) :
    byteOrZero (a ++ b) i = byteOrZero b (i - a.size) := by
  by_cases hlt : i < (a ++ b).size
  · have hlt' : i - a.size < b.size := by rw [ByteArray.size_append] at hlt; omega
    rw [byteOrZero_eq_get hlt, byteOrZero_eq_get hlt', ByteArray.getElem_append_right hge]
  · have hge' : ¬ (i - a.size < b.size) := by rw [ByteArray.size_append] at hlt; omega
    unfold byteOrZero
    simp only [hlt, ↓reduceDIte, hge']

private theorem byteOrZero_push_lt (a : ByteArray) (x : UInt8) (i : Nat) (hi : i < a.size) :
    byteOrZero (a.push x) i = byteOrZero a i := by
  have hi' : i < (a.push x).size := by rw [ByteArray.size_push]; omega
  rw [byteOrZero_eq_get hi', byteOrZero_eq_get hi]
  exact Array.getElem_push_lt hi

private theorem byteOrZero_push_eq (a : ByteArray) (x : UInt8) :
    byteOrZero (a.push x) a.size = x := by
  have hi' : a.size < (a.push x).size := by rw [ByteArray.size_push]; omega
  rw [byteOrZero_eq_get hi']
  exact Array.getElem_push_eq

private theorem pushWord16_size (a : ByteArray) (w : UInt16) :
    (pushWord16 a w).size = a.size + 2 := by
  simp [pushWord16, ByteArray.size_push]

private theorem pushWord32_size (a : ByteArray) (w : UInt32) :
    (pushWord32 a w).size = a.size + 4 := by
  simp [pushWord32, ByteArray.size_push]

private theorem pushWord64_size (a : ByteArray) (w : UInt64) :
    (pushWord64 a w).size = a.size + 8 := by
  simp [pushWord64, ByteArray.size_push]

private theorem byteOrZero_pushWord16_lt (a : ByteArray) (w : UInt16) (i : Nat) (hi : i < a.size) :
    byteOrZero (pushWord16 a w) i = byteOrZero a i := by
  unfold pushWord16
  rw [byteOrZero_push_lt _ _ _ (by rw [ByteArray.size_push]; omega)]
  exact byteOrZero_push_lt _ _ _ hi

private theorem byteOrZero_pushWord32_lt (a : ByteArray) (w : UInt32) (i : Nat) (hi : i < a.size) :
    byteOrZero (pushWord32 a w) i = byteOrZero a i := by
  unfold pushWord32
  rw [byteOrZero_push_lt _ _ _ (by simp [ByteArray.size_push]; omega)]
  rw [byteOrZero_push_lt _ _ _ (by simp [ByteArray.size_push]; omega)]
  rw [byteOrZero_push_lt _ _ _ (by simp [ByteArray.size_push]; omega)]
  exact byteOrZero_push_lt _ _ _ hi

private theorem byteOrZero_pushWord64_lt (a : ByteArray) (w : UInt64) (i : Nat) (hi : i < a.size) :
    byteOrZero (pushWord64 a w) i = byteOrZero a i := by
  unfold pushWord64
  rw [byteOrZero_push_lt _ _ _ (by simp [ByteArray.size_push]; omega)]
  rw [byteOrZero_push_lt _ _ _ (by simp [ByteArray.size_push]; omega)]
  rw [byteOrZero_push_lt _ _ _ (by simp [ByteArray.size_push]; omega)]
  rw [byteOrZero_push_lt _ _ _ (by simp [ByteArray.size_push]; omega)]
  rw [byteOrZero_push_lt _ _ _ (by simp [ByteArray.size_push]; omega)]
  rw [byteOrZero_push_lt _ _ _ (by simp [ByteArray.size_push]; omega)]
  rw [byteOrZero_push_lt _ _ _ (by simp [ByteArray.size_push]; omega)]
  exact byteOrZero_push_lt _ _ _ hi

private theorem readU16LE_pushWord16 (a : ByteArray) (w : UInt16) :
    readU16LE (pushWord16 a w) a.size = w := by
  unfold readU16LE pushWord16
  have h0 : byteOrZero ((a.push w.toUInt8).push (w >>> 8).toUInt8) a.size = w.toUInt8 := by
    rw [byteOrZero_push_lt _ _ _ (by rw [ByteArray.size_push]; omega)]
    exact byteOrZero_push_eq a w.toUInt8
  have h1 : byteOrZero ((a.push w.toUInt8).push (w >>> 8).toUInt8) (a.size + 1) = (w >>> 8).toUInt8 := by
    have hsz : (a.push w.toUInt8).size = a.size + 1 := ByteArray.size_push
    rw [← hsz]
    exact byteOrZero_push_eq (a.push w.toUInt8) (w >>> 8).toUInt8
  rw [h0, h1]
  exact u16_reassemble w

private theorem readU32LE_pushWord32 (a : ByteArray) (w : UInt32) :
    readU32LE (pushWord32 a w) a.size = w := by
  unfold readU32LE pushWord32
  let p1 := a.push w.toUInt8
  let p2 := p1.push (w >>> 8).toUInt8
  let p3 := p2.push (w >>> 16).toUInt8
  have hp1 : p1.size = a.size + 1 := ByteArray.size_push
  have hp2 : p2.size = a.size + 2 := by simp [p2, hp1, ByteArray.size_push]
  have hp3 : p3.size = a.size + 3 := by simp [p3, hp2, ByteArray.size_push]
  have h0 : byteOrZero (p3.push (w >>> 24).toUInt8) a.size = w.toUInt8 := by
    rw [byteOrZero_push_lt p3 _ _ (by omega), byteOrZero_push_lt p2 _ _ (by omega),
        byteOrZero_push_lt p1 _ _ (by omega)]
    exact byteOrZero_push_eq a _
  have h1 : byteOrZero (p3.push (w >>> 24).toUInt8) (a.size + 1) = (w >>> 8).toUInt8 := by
    rw [byteOrZero_push_lt p3 _ _ (by omega), byteOrZero_push_lt p2 _ _ (by omega), ← hp1]
    exact byteOrZero_push_eq p1 _
  have h2 : byteOrZero (p3.push (w >>> 24).toUInt8) (a.size + 2) = (w >>> 16).toUInt8 := by
    rw [byteOrZero_push_lt p3 _ _ (by omega), ← hp2]
    exact byteOrZero_push_eq p2 _
  have h3 : byteOrZero (p3.push (w >>> 24).toUInt8) (a.size + 3) = (w >>> 24).toUInt8 := by
    rw [← hp3]; exact byteOrZero_push_eq p3 _
  change (byteOrZero (p3.push (w >>> 24).toUInt8) a.size).toUInt32 |||
    ((byteOrZero (p3.push (w >>> 24).toUInt8) (a.size + 1)).toUInt32 <<< 8) |||
    ((byteOrZero (p3.push (w >>> 24).toUInt8) (a.size + 2)).toUInt32 <<< 16) |||
    ((byteOrZero (p3.push (w >>> 24).toUInt8) (a.size + 3)).toUInt32 <<< 24) = w
  rw [h0, h1, h2, h3]
  exact u32_reassemble w

private theorem word64_pushWord64 (a : ByteArray) (w : UInt64) :
    word64 (pushWord64 a w) a.size = w := by
  unfold word64 pushWord64
  let p1 := a.push w.toUInt8
  let p2 := p1.push (w >>> 8).toUInt8
  let p3 := p2.push (w >>> 16).toUInt8
  let p4 := p3.push (w >>> 24).toUInt8
  let p5 := p4.push (w >>> 32).toUInt8
  let p6 := p5.push (w >>> 40).toUInt8
  let p7 := p6.push (w >>> 48).toUInt8
  have hp1 : p1.size = a.size + 1 := ByteArray.size_push
  have hp2 : p2.size = a.size + 2 := by simp [p2, hp1, ByteArray.size_push]
  have hp3 : p3.size = a.size + 3 := by simp [p3, hp2, ByteArray.size_push]
  have hp4 : p4.size = a.size + 4 := by simp [p4, hp3, ByteArray.size_push]
  have hp5 : p5.size = a.size + 5 := by simp [p5, hp4, ByteArray.size_push]
  have hp6 : p6.size = a.size + 6 := by simp [p6, hp5, ByteArray.size_push]
  have hp7 : p7.size = a.size + 7 := by simp [p7, hp6, ByteArray.size_push]
  have h0 : byteOrZero (p7.push (w >>> 56).toUInt8) a.size = w.toUInt8 := by
    rw [byteOrZero_push_lt p7 _ _ (by omega), byteOrZero_push_lt p6 _ _ (by omega),
        byteOrZero_push_lt p5 _ _ (by omega), byteOrZero_push_lt p4 _ _ (by omega),
        byteOrZero_push_lt p3 _ _ (by omega), byteOrZero_push_lt p2 _ _ (by omega),
        byteOrZero_push_lt p1 _ _ (by omega)]
    exact byteOrZero_push_eq a _
  have h1 : byteOrZero (p7.push (w >>> 56).toUInt8) (a.size + 1) = (w >>> 8).toUInt8 := by
    rw [byteOrZero_push_lt p7 _ _ (by omega), byteOrZero_push_lt p6 _ _ (by omega),
        byteOrZero_push_lt p5 _ _ (by omega), byteOrZero_push_lt p4 _ _ (by omega),
        byteOrZero_push_lt p3 _ _ (by omega), byteOrZero_push_lt p2 _ _ (by omega), ← hp1]
    exact byteOrZero_push_eq p1 _
  have h2 : byteOrZero (p7.push (w >>> 56).toUInt8) (a.size + 2) = (w >>> 16).toUInt8 := by
    rw [byteOrZero_push_lt p7 _ _ (by omega), byteOrZero_push_lt p6 _ _ (by omega),
        byteOrZero_push_lt p5 _ _ (by omega), byteOrZero_push_lt p4 _ _ (by omega),
        byteOrZero_push_lt p3 _ _ (by omega), ← hp2]
    exact byteOrZero_push_eq p2 _
  have h3 : byteOrZero (p7.push (w >>> 56).toUInt8) (a.size + 3) = (w >>> 24).toUInt8 := by
    rw [byteOrZero_push_lt p7 _ _ (by omega), byteOrZero_push_lt p6 _ _ (by omega),
        byteOrZero_push_lt p5 _ _ (by omega), byteOrZero_push_lt p4 _ _ (by omega), ← hp3]
    exact byteOrZero_push_eq p3 _
  have h4 : byteOrZero (p7.push (w >>> 56).toUInt8) (a.size + 4) = (w >>> 32).toUInt8 := by
    rw [byteOrZero_push_lt p7 _ _ (by omega), byteOrZero_push_lt p6 _ _ (by omega),
        byteOrZero_push_lt p5 _ _ (by omega), ← hp4]
    exact byteOrZero_push_eq p4 _
  have h5 : byteOrZero (p7.push (w >>> 56).toUInt8) (a.size + 5) = (w >>> 40).toUInt8 := by
    rw [byteOrZero_push_lt p7 _ _ (by omega), byteOrZero_push_lt p6 _ _ (by omega), ← hp5]
    exact byteOrZero_push_eq p5 _
  have h6 : byteOrZero (p7.push (w >>> 56).toUInt8) (a.size + 6) = (w >>> 48).toUInt8 := by
    rw [byteOrZero_push_lt p7 _ _ (by omega), ← hp6]
    exact byteOrZero_push_eq p6 _
  have h7 : byteOrZero (p7.push (w >>> 56).toUInt8) (a.size + 7) = (w >>> 56).toUInt8 := by
    rw [← hp7]; exact byteOrZero_push_eq p7 _
  change (byteOrZero (p7.push (w >>> 56).toUInt8) a.size).toUInt64 |||
    ((byteOrZero (p7.push (w >>> 56).toUInt8) (a.size + 1)).toUInt64 <<< 8) |||
    ((byteOrZero (p7.push (w >>> 56).toUInt8) (a.size + 2)).toUInt64 <<< 16) |||
    ((byteOrZero (p7.push (w >>> 56).toUInt8) (a.size + 3)).toUInt64 <<< 24) |||
    ((byteOrZero (p7.push (w >>> 56).toUInt8) (a.size + 4)).toUInt64 <<< 32) |||
    ((byteOrZero (p7.push (w >>> 56).toUInt8) (a.size + 5)).toUInt64 <<< 40) |||
    ((byteOrZero (p7.push (w >>> 56).toUInt8) (a.size + 6)).toUInt64 <<< 48) |||
    ((byteOrZero (p7.push (w >>> 56).toUInt8) (a.size + 7)).toUInt64 <<< 56) = w
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  exact u64_reassemble w

private theorem word64_congr (a b : ByteArray) (off : Nat)
    (h : ∀ k < 8, byteOrZero a (off + k) = byteOrZero b (off + k)) :
    word64 a off = word64 b off := by
  unfold word64
  have h0 := h 0 (by omega); simp only [Nat.add_zero] at h0
  rw [h0, h 1 (by omega), h 2 (by omega), h 3 (by omega),
      h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]

private theorem readU32LE_congr (a b : ByteArray) (off : Nat)
    (h : ∀ k < 4, byteOrZero a (off + k) = byteOrZero b (off + k)) :
    readU32LE a off = readU32LE b off := by
  unfold readU32LE
  have h0 := h 0 (by omega); simp only [Nat.add_zero] at h0
  rw [h0, h 1 (by omega), h 2 (by omega), h 3 (by omega)]

private theorem readU16LE_congr (a b : ByteArray) (off : Nat)
    (h : ∀ k < 2, byteOrZero a (off + k) = byteOrZero b (off + k)) :
    readU16LE a off = readU16LE b off := by
  unfold readU16LE
  have h0 := h 0 (by omega); simp only [Nat.add_zero] at h0
  rw [h0, h 1 (by omega)]

private theorem word64_pushWord64_lt (a : ByteArray) (w : UInt64) (off : Nat)
    (h : off + 8 ≤ a.size) :
    word64 (pushWord64 a w) off = word64 a off :=
  word64_congr _ _ off fun k hk => byteOrZero_pushWord64_lt a w (off + k) (by omega)

private theorem digest64_ofBytesAt_zero_of_words (b : ByteArray)
    (w0 w1 w2 w3 w4 w5 w6 w7 : UInt64)
    (hsz : b.size = 64)
    (h0 : word64 b 0 = w0) (h1 : word64 b 8 = w1)
    (h2 : word64 b 16 = w2) (h3 : word64 b 24 = w3)
    (h4 : word64 b 32 = w4) (h5 : word64 b 40 = w5)
    (h6 : word64 b 48 = w6) (h7 : word64 b 56 = w7) :
    Digest64.ofBytesAt? b 0 = some ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩ := by
  unfold Digest64.ofBytesAt?
  simp only [hsz, Nat.zero_add, Nat.le_refl, ↓reduceIte, h0, h1, h2, h3, h4, h5, h6, h7]

private theorem nonce32_ofBytesAt_zero_of_words (b : ByteArray)
    (n0 n1 n2 n3 : UInt64)
    (hsz : b.size = 32)
    (h0 : word64 b 0 = n0) (h1 : word64 b 8 = n1)
    (h2 : word64 b 16 = n2) (h3 : word64 b 24 = n3) :
    Nonce32.ofBytesAt? b 0 = some ⟨n0, n1, n2, n3⟩ := by
  unfold Nonce32.ofBytesAt?
  simp only [hsz, Nat.zero_add, Nat.le_refl, ↓reduceIte, h0, h1, h2, h3]

private theorem digest64_ofBytes_toBytes (d : Digest64) :
    Digest64.ofBytesAt? d.toBytes 0 = some d := by
  cases d with
  | mk w0 w1 w2 w3 w4 w5 w6 w7 =>
    unfold Digest64.toBytes
    simp only [List.foldl_cons, List.foldl_nil]
    let a0 := ByteArray.emptyWithCapacity 64
    let a1 := pushWord64 a0 w0
    let a2 := pushWord64 a1 w1
    let a3 := pushWord64 a2 w2
    let a4 := pushWord64 a3 w3
    let a5 := pushWord64 a4 w4
    let a6 := pushWord64 a5 w5
    let a7 := pushWord64 a6 w6
    let a8 := pushWord64 a7 w7
    have ha0 : a0.size = 0 := rfl
    have ha1 : a1.size = 8 := by simp [a1, pushWord64_size, ha0]
    have ha2 : a2.size = 16 := by simp [a2, pushWord64_size, ha1]
    have ha3 : a3.size = 24 := by simp [a3, pushWord64_size, ha2]
    have ha4 : a4.size = 32 := by simp [a4, pushWord64_size, ha3]
    have ha5 : a5.size = 40 := by simp [a5, pushWord64_size, ha4]
    have ha6 : a6.size = 48 := by simp [a6, pushWord64_size, ha5]
    have ha7 : a7.size = 56 := by simp [a7, pushWord64_size, ha6]
    have ha8 : a8.size = 64 := by simp [a8, pushWord64_size, ha7]
    have hw0 : word64 a8 0 = w0 := by
      rw [word64_pushWord64_lt a7 w7 0 (by omega), word64_pushWord64_lt a6 w6 0 (by omega),
          word64_pushWord64_lt a5 w5 0 (by omega), word64_pushWord64_lt a4 w4 0 (by omega),
          word64_pushWord64_lt a3 w3 0 (by omega), word64_pushWord64_lt a2 w2 0 (by omega),
          word64_pushWord64_lt a1 w1 0 (by omega), ← ha0]
      exact word64_pushWord64 a0 w0
    have hw1 : word64 a8 8 = w1 := by
      rw [word64_pushWord64_lt a7 w7 8 (by omega), word64_pushWord64_lt a6 w6 8 (by omega),
          word64_pushWord64_lt a5 w5 8 (by omega), word64_pushWord64_lt a4 w4 8 (by omega),
          word64_pushWord64_lt a3 w3 8 (by omega), word64_pushWord64_lt a2 w2 8 (by omega), ← ha1]
      exact word64_pushWord64 a1 w1
    have hw2 : word64 a8 16 = w2 := by
      rw [word64_pushWord64_lt a7 w7 16 (by omega), word64_pushWord64_lt a6 w6 16 (by omega),
          word64_pushWord64_lt a5 w5 16 (by omega), word64_pushWord64_lt a4 w4 16 (by omega),
          word64_pushWord64_lt a3 w3 16 (by omega), ← ha2]
      exact word64_pushWord64 a2 w2
    have hw3 : word64 a8 24 = w3 := by
      rw [word64_pushWord64_lt a7 w7 24 (by omega), word64_pushWord64_lt a6 w6 24 (by omega),
          word64_pushWord64_lt a5 w5 24 (by omega), word64_pushWord64_lt a4 w4 24 (by omega), ← ha3]
      exact word64_pushWord64 a3 w3
    have hw4 : word64 a8 32 = w4 := by
      rw [word64_pushWord64_lt a7 w7 32 (by omega), word64_pushWord64_lt a6 w6 32 (by omega),
          word64_pushWord64_lt a5 w5 32 (by omega), ← ha4]
      exact word64_pushWord64 a4 w4
    have hw5 : word64 a8 40 = w5 := by
      rw [word64_pushWord64_lt a7 w7 40 (by omega), word64_pushWord64_lt a6 w6 40 (by omega), ← ha5]
      exact word64_pushWord64 a5 w5
    have hw6 : word64 a8 48 = w6 := by
      rw [word64_pushWord64_lt a7 w7 48 (by omega), ← ha6]
      exact word64_pushWord64 a6 w6
    have hw7 : word64 a8 56 = w7 := by
      rw [← ha7]; exact word64_pushWord64 a7 w7
    exact digest64_ofBytesAt_zero_of_words a8 w0 w1 w2 w3 w4 w5 w6 w7
      ha8 hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7

private theorem nonce32_ofBytes_toBytes (n : Nonce32) :
    Nonce32.ofBytesAt? n.toBytes 0 = some n := by
  cases n with
  | mk n0 n1 n2 n3 =>
    unfold Nonce32.toBytes
    let a0 := ByteArray.emptyWithCapacity 32
    let a1 := pushWord64 a0 n0
    let a2 := pushWord64 a1 n1
    let a3 := pushWord64 a2 n2
    let a4 := pushWord64 a3 n3
    have ha0 : a0.size = 0 := rfl
    have ha1 : a1.size = 8 := by simp [a1, pushWord64_size, ha0]
    have ha2 : a2.size = 16 := by simp [a2, pushWord64_size, ha1]
    have ha3 : a3.size = 24 := by simp [a3, pushWord64_size, ha2]
    have ha4 : a4.size = 32 := by simp [a4, pushWord64_size, ha3]
    have hn0 : word64 a4 0 = n0 := by
      rw [word64_pushWord64_lt a3 n3 0 (by omega), word64_pushWord64_lt a2 n2 0 (by omega),
          word64_pushWord64_lt a1 n1 0 (by omega), ← ha0]
      exact word64_pushWord64 a0 n0
    have hn1 : word64 a4 8 = n1 := by
      rw [word64_pushWord64_lt a3 n3 8 (by omega), word64_pushWord64_lt a2 n2 8 (by omega), ← ha1]
      exact word64_pushWord64 a1 n1
    have hn2 : word64 a4 16 = n2 := by
      rw [word64_pushWord64_lt a3 n3 16 (by omega), ← ha2]
      exact word64_pushWord64 a2 n2
    have hn3 : word64 a4 24 = n3 := by
      rw [← ha3]; exact word64_pushWord64 a3 n3
    exact nonce32_ofBytesAt_zero_of_words a4 n0 n1 n2 n3 ha4 hn0 hn1 hn2 hn3

private theorem digest64_ofBytesAt_slice (b : ByteArray) (off : Nat) (d : Digest64)
    (hle : off + 64 ≤ b.size)
    (heq : ∀ k < 64, byteOrZero b (off + k) = byteOrZero d.toBytes k) :
    Digest64.ofBytesAt? b off = some d := by
  have hd := digest64_ofBytes_toBytes d
  unfold Digest64.ofBytesAt? at hd ⊢
  simp only [hle, ↓reduceIte, Digest64.toBytes_size, Nat.zero_add, Nat.le_refl] at hd ⊢
  have hw : ∀ m, m + 8 ≤ 64 → word64 b (off + m) = word64 d.toBytes m := fun m hm => by
    unfold word64
    have h0 := heq (m + 0) (by omega)
    have h1 := heq (m + 1) (by omega)
    have h2 := heq (m + 2) (by omega)
    have h3 := heq (m + 3) (by omega)
    have h4 := heq (m + 4) (by omega)
    have h5 := heq (m + 5) (by omega)
    have h6 := heq (m + 6) (by omega)
    have h7 := heq (m + 7) (by omega)
    simp only [Nat.add_zero, ← Nat.add_assoc] at h0 h1 h2 h3 h4 h5 h6 h7
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
  have hw0 := hw 0 (by omega)
  have hw1 := hw 8 (by omega)
  have hw2 := hw 16 (by omega)
  have hw3 := hw 24 (by omega)
  have hw4 := hw 32 (by omega)
  have hw5 := hw 40 (by omega)
  have hw6 := hw 48 (by omega)
  have hw7 := hw 56 (by omega)
  simp only [Nat.add_zero] at hw0
  rw [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7]
  exact hd

private theorem nonce32_ofBytesAt_slice (b : ByteArray) (off : Nat) (n : Nonce32)
    (hle : off + 32 ≤ b.size)
    (heq : ∀ k < 32, byteOrZero b (off + k) = byteOrZero n.toBytes k) :
    Nonce32.ofBytesAt? b off = some n := by
  have hn := nonce32_ofBytes_toBytes n
  unfold Nonce32.ofBytesAt? at hn ⊢
  simp only [hle, ↓reduceIte, Nonce32.toBytes_size, Nat.zero_add, Nat.le_refl] at hn ⊢
  have hw : ∀ m, m + 8 ≤ 32 → word64 b (off + m) = word64 n.toBytes m := fun m hm => by
    unfold word64
    have h0 := heq (m + 0) (by omega)
    have h1 := heq (m + 1) (by omega)
    have h2 := heq (m + 2) (by omega)
    have h3 := heq (m + 3) (by omega)
    have h4 := heq (m + 4) (by omega)
    have h5 := heq (m + 5) (by omega)
    have h6 := heq (m + 6) (by omega)
    have h7 := heq (m + 7) (by omega)
    simp only [Nat.add_zero, ← Nat.add_assoc] at h0 h1 h2 h3 h4 h5 h6 h7
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
  have hw0 := hw 0 (by omega)
  have hw1 := hw 8 (by omega)
  have hw2 := hw 16 (by omega)
  have hw3 := hw 24 (by omega)
  simp only [Nat.add_zero] at hw0
  rw [hw0, hw1, hw2, hw3]
  exact hn

private theorem receiptHeaderBytes_size (v : IxVersion) :
    (receiptHeaderBytes v).size = 4 := by
  have hdef : receiptHeaderBytes v = TagRegistry.ObjectTag.softReceipt.toByteArray ++ v.toBytes := rfl
  have h1 : TagRegistry.ObjectTag.softReceipt.toByteArray.size = 2 := rfl
  rw [hdef, ByteArray.size_append, h1, IxVersion.toBytes_size]

private theorem receiptHeaderBytes_bytes (v : IxVersion) :
    byteOrZero (receiptHeaderBytes v) 0 = 0xEA ∧
    byteOrZero (receiptHeaderBytes v) 1 = 0x06 ∧
    byteOrZero (receiptHeaderBytes v) 2 = v.major ∧
    byteOrZero (receiptHeaderBytes v) 3 = v.minor := by
  cases v with
  | mk maj min =>
    have hdef : receiptHeaderBytes ⟨maj, min⟩ =
        TagRegistry.ObjectTag.softReceipt.toByteArray ++ IxVersion.toBytes ⟨maj, min⟩ := rfl
    have hsz1 : TagRegistry.ObjectTag.softReceipt.toByteArray.size = 2 := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hdef, byteOrZero_append_left _ _ 0 (by omega)]; rfl
    · rw [hdef, byteOrZero_append_left _ _ 1 (by omega)]; rfl
    · rw [hdef, byteOrZero_append_right _ _ 2 (by omega), hsz1]
      change byteOrZero (((ByteArray.emptyWithCapacity 2).push maj).push min) 0 = maj
      rw [byteOrZero_push_lt _ _ 0 (by simp [ByteArray.size_push])]
      exact byteOrZero_push_eq (ByteArray.emptyWithCapacity 2) maj
    · rw [hdef, byteOrZero_append_right _ _ 3 (by omega), hsz1]
      change byteOrZero (((ByteArray.emptyWithCapacity 2).push maj).push min) 1 = min
      have h1 : ((ByteArray.emptyWithCapacity 2).push maj).size = 1 := rfl
      rw [← h1]
      exact byteOrZero_push_eq ((ByteArray.emptyWithCapacity 2).push maj) min

/-- Every `encodeUnsigned` produces exact `362` bytes. -/
theorem encodeUnsigned_size (r : IxInferenceReceipt) :
    r.encodeUnsigned.size = receiptUnsignedSize := by
  unfold IxInferenceReceipt.encodeUnsigned receiptUnsignedSize
  simp only [ByteArray.size_append, ByteArray.size_push, pushWord32_size,
    receiptHeaderBytes_size, Digest64.toBytes_size, Nonce32.toBytes_size]

/-- Every `encodeRaw` produces exact `364 + r.sig.size` bytes. -/
theorem encodeRaw_size (r : IxInferenceReceipt) :
    r.encodeRaw.size = receiptHeaderAndMetaSize + r.sig.size := by
  unfold IxInferenceReceipt.encodeRaw receiptHeaderAndMetaSize
  rw [ByteArray.size_append, pushWord16_size, encodeUnsigned_size]
  rfl

/-- Compact receipt wire size proof: with a canonical 64-byte compact MAC/sig,
`encode` produces exact `428` bytes (`< 595` B target class). -/
theorem receipt_wire_size_compact (r : IxInferenceReceipt) (bs : ByteArray)
    (hsig : r.sig.size = minSigBytes)
    (henc : r.encode = .ok bs) :
    bs.size = compactReceiptWireSize ∧ bs.size = 428 ∧ bs.size < 595 := by
  unfold IxInferenceReceipt.encode at henc
  cases hval : r.validate with
  | error e => simp [hval] at henc
  | ok _ =>
    simp only [hval, Except.ok.injEq] at henc
    subst henc
    rw [encodeRaw_size, hsig]
    exact ⟨rfl, rfl, by decide⟩

private theorem extract_append_right_exact (a b : ByteArray) :
    (a ++ b).extract a.size (a.size + b.size) = b := by
  have hsz_ab : (a ++ b).size = a.size + b.size := ByteArray.size_append
  have hsz_ex : ((a ++ b).extract a.size (a.size + b.size)).size = b.size := by
    rw [ByteArray.size_extract, hsz_ab]; omega
  apply ByteArray.ext_getElem hsz_ex
  intro i hi1 hi2
  rw [ByteArray.getElem_extract, ByteArray.getElem_append_right (by omega)]
  simp

private theorem validateProduction_eq_current {v v' : IxVersion}
    (h : IxVersion.validateProduction v = .ok v') :
    v = IxVersion.current ∧ v' = IxVersion.current := by
  cases v with
  | mk maj min =>
    unfold IxVersion.validateProduction at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · next _ h2 h3 =>
          have hmaj : maj = 0x00 := by
            simp [IxVersion.MAJOR_CURRENT] at h2
            exact h2
          have hmin : min = 0x06 := by
            simp [IxVersion.MAJOR_CURRENT, IxVersion.MINOR_CURRENT] at h3
            exact h3
          subst hmaj; subst hmin
          simp only [Except.ok.injEq] at h
          exact ⟨rfl, h.symm⟩

private theorem peekHeader_softReceipt_prefix (bs : ByteArray)
    (hsz : 4 ≤ bs.size)
    (h0 : byteOrZero bs 0 = 0xEA)
    (h1 : byteOrZero bs 1 = 0x06)
    (h2 : byteOrZero bs 2 = 0x00)
    (h3 : byteOrZero bs 3 = 0x06) :
    TagRegistry.peekHeader bs (allowTestOnly := false) (maxMinor? := none) =
      .ok ⟨.softReceipt, some IxVersion.current, 4, none⟩ := by
  have g0 : bs[0]'(by omega) = 0xEA := by rwa [← byteOrZero_eq_get]
  have g1 : bs[1]'(by omega) = 0x06 := by rwa [← byteOrZero_eq_get]
  have g2 : bs[2]'(by omega) = 0x00 := by rwa [← byteOrZero_eq_get]
  have g3 : bs[3]'(by omega) = 0x06 := by rwa [← byteOrZero_eq_get]
  unfold TagRegistry.peekHeader
  have hlt0 : 0 < bs.size := by omega
  have hlt1 : 1 < bs.size := by omega
  simp only [hlt0, ↓reduceDIte, g0, TagRegistry.isFrozenCoreNibble, hlt1, g1]
  have hver : IxVersion.ofBytesAt? bs 2 = .ok IxVersion.current := by
    unfold IxVersion.ofBytesAt?
    have hlt3 : 2 + 1 < bs.size := by omega
    simp only [hlt3, ↓reduceDIte, g2, g3]
    rfl
  simp [TagRegistry.decodeEA?, TagRegistry.ObjectTag.isTestOnly,
    TagRegistry.ObjectTag.carriesIxVersion, TagRegistry.ObjectTag.bank,
    TagRegistry.ObjectTag.securityLevel?, TagRegistry.ObjectTag.toCryptoPayloadTag?,
    hver, IxVersion.validateProduction, IxVersion.MAJOR_DEV, IxVersion.MAJOR_CURRENT,
    IxVersion.MINOR_CURRENT, IxVersion.current]

private theorem encodeRaw_fields (r : IxInferenceReceipt) (extra : ByteArray) :
    let wire := r.encodeRaw ++ extra
    byteOrZero wire 0 = 0xEA ∧
    byteOrZero wire 1 = 0x06 ∧
    byteOrZero wire 2 = r.version.major ∧
    byteOrZero wire 3 = r.version.minor ∧
    byteOrZero wire 4 = r.tier.code ∧
    byteOrZero wire 5 = flagExactDeterministic ∧
    (∀ k < 64, byteOrZero wire (6 + k) = byteOrZero r.modelCommitId.toBytes k) ∧
    (∀ k < 64, byteOrZero wire (70 + k) = byteOrZero r.configHash.toBytes k) ∧
    (∀ k < 64, byteOrZero wire (134 + k) = byteOrZero r.inputHash.toBytes k) ∧
    (∀ k < 64, byteOrZero wire (198 + k) = byteOrZero r.outputHash.toBytes k) ∧
    readU32LE wire 262 = r.numLayers ∧
    (∀ k < 64, byteOrZero wire (266 + k) = byteOrZero r.layerMerkleRoot.toBytes k) ∧
    (∀ k < 32, byteOrZero wire (330 + k) = byteOrZero r.nonce.toBytes k) ∧
    readU16LE wire 362 = r.sig.size.toUInt16 := by
  let b0 := receiptHeaderBytes r.version
  have hb0 : b0.size = 4 := receiptHeaderBytes_size r.version
  let b1a := b0.push r.tier.code
  have hb1a : b1a.size = 5 := by simp [b1a, ByteArray.size_push, hb0]
  let b1 := b1a.push flagExactDeterministic
  have hb1 : b1.size = 6 := by simp [b1, ByteArray.size_push, hb1a]
  let b2 := b1 ++ r.modelCommitId.toBytes
  have hb2 : b2.size = 70 := by simp [b2, ByteArray.size_append, hb1, Digest64.toBytes_size]
  let b3 := b2 ++ r.configHash.toBytes
  have hb3 : b3.size = 134 := by simp [b3, ByteArray.size_append, hb2, Digest64.toBytes_size]
  let b4 := b3 ++ r.inputHash.toBytes
  have hb4 : b4.size = 198 := by simp [b4, ByteArray.size_append, hb3, Digest64.toBytes_size]
  let b5 := b4 ++ r.outputHash.toBytes
  have hb5 : b5.size = 262 := by simp [b5, ByteArray.size_append, hb4, Digest64.toBytes_size]
  let b6 := pushWord32 b5 r.numLayers
  have hb6 : b6.size = 266 := by simp [b6, pushWord32_size, hb5]
  let b7 := b6 ++ r.layerMerkleRoot.toBytes
  have hb7 : b7.size = 330 := by simp [b7, ByteArray.size_append, hb6, Digest64.toBytes_size]
  let bu := b7 ++ r.nonce.toBytes
  have hbu : bu.size = 362 := by simp [bu, ByteArray.size_append, hb7, Nonce32.toBytes_size]
  let bm := pushWord16 bu r.sig.size.toUInt16
  have hbm : bm.size = 364 := by simp [bm, pushWord16_size, hbu]
  let wire := (bm ++ r.sig) ++ extra
  have hwire_bm : ∀ i < 364, byteOrZero wire i = byteOrZero bm i := fun i hi => by
    rw [byteOrZero_append_left (bm ++ r.sig) extra i (by rw [ByteArray.size_append]; omega)]
    exact byteOrZero_append_left bm r.sig i (by omega)
  have hwire_bu : ∀ i < 362, byteOrZero wire i = byteOrZero bu i := fun i hi => by
    rw [hwire_bm i (by omega)]
    exact byteOrZero_pushWord16_lt bu _ i (by omega)
  have hbu_b7 : ∀ i < 330, byteOrZero bu i = byteOrZero b7 i := fun i hi =>
    byteOrZero_append_left b7 _ i (by omega)
  have hb7_b6 : ∀ i < 266, byteOrZero b7 i = byteOrZero b6 i := fun i hi =>
    byteOrZero_append_left b6 _ i (by omega)
  have hb6_b5 : ∀ i < 262, byteOrZero b6 i = byteOrZero b5 i := fun i hi =>
    byteOrZero_pushWord32_lt b5 _ i (by omega)
  have hb5_b4 : ∀ i < 198, byteOrZero b5 i = byteOrZero b4 i := fun i hi =>
    byteOrZero_append_left b4 _ i (by omega)
  have hb4_b3 : ∀ i < 134, byteOrZero b4 i = byteOrZero b3 i := fun i hi =>
    byteOrZero_append_left b3 _ i (by omega)
  have hb3_b2 : ∀ i < 70, byteOrZero b3 i = byteOrZero b2 i := fun i hi =>
    byteOrZero_append_left b2 _ i (by omega)
  have hb2_b1 : ∀ i < 6, byteOrZero b2 i = byteOrZero b1 i := fun i hi =>
    byteOrZero_append_left b1 _ i (by omega)
  have hwire_b1 : ∀ i < 6, byteOrZero wire i = byteOrZero b1 i := fun i hi => by
    rw [hwire_bu i (by omega), hbu_b7 i (by omega), hb7_b6 i (by omega),
        hb6_b5 i (by omega), hb5_b4 i (by omega), hb4_b3 i (by omega),
        hb3_b2 i (by omega), hb2_b1 i hi]
  have hwire_b0 : ∀ i < 4, byteOrZero wire i = byteOrZero b0 i := fun i hi => by
    rw [hwire_b1 i (by omega)]
    rw [byteOrZero_push_lt b1a _ i (by omega), byteOrZero_push_lt b0 _ i (by omega)]
  obtain ⟨hh0, hh1, hh2, hh3⟩ := receiptHeaderBytes_bytes r.version
  change byteOrZero wire 0 = 0xEA ∧ byteOrZero wire 1 = 0x06 ∧
    byteOrZero wire 2 = r.version.major ∧ byteOrZero wire 3 = r.version.minor ∧
    byteOrZero wire 4 = r.tier.code ∧ byteOrZero wire 5 = flagExactDeterministic ∧
    (∀ k < 64, byteOrZero wire (6 + k) = byteOrZero r.modelCommitId.toBytes k) ∧
    (∀ k < 64, byteOrZero wire (70 + k) = byteOrZero r.configHash.toBytes k) ∧
    (∀ k < 64, byteOrZero wire (134 + k) = byteOrZero r.inputHash.toBytes k) ∧
    (∀ k < 64, byteOrZero wire (198 + k) = byteOrZero r.outputHash.toBytes k) ∧
    readU32LE wire 262 = r.numLayers ∧
    (∀ k < 64, byteOrZero wire (266 + k) = byteOrZero r.layerMerkleRoot.toBytes k) ∧
    (∀ k < 32, byteOrZero wire (330 + k) = byteOrZero r.nonce.toBytes k) ∧
    readU16LE wire 362 = r.sig.size.toUInt16
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hwire_b0 0 (by omega)]; exact hh0
  · rw [hwire_b0 1 (by omega)]; exact hh1
  · rw [hwire_b0 2 (by omega)]; exact hh2
  · rw [hwire_b0 3 (by omega)]; exact hh3
  · rw [hwire_b1 4 (by omega), byteOrZero_push_lt b1a _ 4 (by omega)]
    have : (4 : Nat) = b0.size := hb0.symm
    rw [this]; exact byteOrZero_push_eq b0 r.tier.code
  · rw [hwire_b1 5 (by omega)]
    have : (5 : Nat) = b1a.size := hb1a.symm
    rw [this]; exact byteOrZero_push_eq b1a flagExactDeterministic
  · intro k hk
    rw [hwire_bu (6 + k) (by omega), hbu_b7 _ (by omega), hb7_b6 _ (by omega),
        hb6_b5 _ (by omega), hb5_b4 _ (by omega), hb4_b3 _ (by omega), hb3_b2 _ (by omega)]
    rw [byteOrZero_append_right b1 _ _ (by omega)]
    simp [hb1]
  · intro k hk
    rw [hwire_bu (70 + k) (by omega), hbu_b7 _ (by omega), hb7_b6 _ (by omega),
        hb6_b5 _ (by omega), hb5_b4 _ (by omega), hb4_b3 _ (by omega)]
    rw [byteOrZero_append_right b2 _ _ (by omega)]
    simp [hb2]
  · intro k hk
    rw [hwire_bu (134 + k) (by omega), hbu_b7 _ (by omega), hb7_b6 _ (by omega),
        hb6_b5 _ (by omega), hb5_b4 _ (by omega)]
    rw [byteOrZero_append_right b3 _ _ (by omega)]
    simp [hb3]
  · intro k hk
    rw [hwire_bu (198 + k) (by omega), hbu_b7 _ (by omega), hb7_b6 _ (by omega),
        hb6_b5 _ (by omega)]
    rw [byteOrZero_append_right b4 _ _ (by omega)]
    simp [hb4]
  · have hcong : readU32LE wire 262 = readU32LE b6 262 :=
      readU32LE_congr wire b6 262 fun k hk => by
        rw [hwire_bu (262 + k) (by omega), hbu_b7 _ (by omega), hb7_b6 _ (by omega)]
    rw [hcong, ← hb5]
    exact readU32LE_pushWord32 b5 r.numLayers
  · intro k hk
    rw [hwire_bu (266 + k) (by omega), hbu_b7 _ (by omega)]
    rw [byteOrZero_append_right b6 _ _ (by omega)]
    simp [hb6]
  · intro k hk
    rw [hwire_bu (330 + k) (by omega)]
    rw [byteOrZero_append_right b7 _ _ (by omega)]
    simp [hb7]
  · have hcong : readU16LE wire 362 = readU16LE bm 362 :=
      readU16LE_congr wire bm 362 fun k hk => hwire_bm (362 + k) (by omega)
    rw [hcong, ← hbu]
    exact readU16LE_pushWord16 bu r.sig.size.toUInt16

private theorem validate_ok_extract {r : IxInferenceReceipt} (hval : r.validate = .ok ()) :
    r.version = IxVersion.current ∧
    r.numLayers.toNat ≠ 0 ∧
    r.numLayers.toNat ≤ maxLayers ∧
    minSigBytes ≤ r.sig.size ∧
    r.sig.size ≤ maxSigBytes := by
  unfold IxInferenceReceipt.validate at hval
  cases hv : IxVersion.validateProduction r.version with
  | error e => simp [hv] at hval
  | ok v' =>
    have ⟨hver, _⟩ := validateProduction_eq_current hv
    simp only [hv] at hval
    by_cases h0 : r.numLayers.toNat = 0
    · simp [h0] at hval
    · by_cases hmax : r.numLayers.toNat > maxLayers
      · simp [h0, hmax] at hval
      · by_cases hmin : r.sig.size < minSigBytes
        · simp [h0, hmax, hmin] at hval
        · by_cases hsigMax : r.sig.size > maxSigBytes
          · simp [h0, hmax, hmin, hsigMax] at hval
          · exact ⟨hver, h0, by omega, by omega, by omega⟩

/-! ## Core Wire Codec Soundness & Fail-Closed Theorems -/

/-- Exact canonical wire round-trip: every receipt accepted by `encode` decodes back
bit-for-bit identically via `decode` (zero trailing bytes, zero field drift). -/
theorem receipt_ser_deser_roundtrip (r : IxInferenceReceipt) (bs : ByteArray)
    (henc : r.encode = .ok bs) :
    IxInferenceReceipt.decode bs = .ok r := by
  unfold IxInferenceReceipt.encode at henc
  cases hval : r.validate with
  | error _ => simp [hval] at henc
  | ok _ =>
    simp only [hval, Except.ok.injEq] at henc
    subst henc
    obtain ⟨hver, hnz, hleMax, hgeMin, hleSig⟩ := validate_ok_extract hval
    have hraw_eq : r.encodeRaw = r.encodeRaw ++ ByteArray.empty := by
      apply ByteArray.ext_getElem (by simp)
      intro i hi1 _
      rw [ByteArray.getElem_append_left hi1]
    have hf := encodeRaw_fields r ByteArray.empty
    rw [← hraw_eq] at hf
    obtain ⟨hb0, hb1, hb2, hb3, htier, hflag, hm, hc, hi, ho, hl, hr, hn, hsl⟩ := hf
    rw [hver] at hb2 hb3
    have hsz : r.encodeRaw.size = receiptHeaderAndMetaSize + r.sig.size := encodeRaw_size r
    have hsig_u16 : r.sig.size.toUInt16.toNat = r.sig.size := by
      unfold maxSigBytes at hleSig
      simp only [Nat.toUInt16, UInt16.toNat, UInt16.ofNat, BitVec.toNat_ofNat]
      omega
    have hpeek := peekHeader_softReceipt_prefix r.encodeRaw
      (by unfold receiptHeaderAndMetaSize at hsz; omega) hb0 hb1 hb2 hb3
    have hdm := digest64_ofBytesAt_slice r.encodeRaw 6 r.modelCommitId
      (by unfold receiptHeaderAndMetaSize at hsz; omega) hm
    have hdc := digest64_ofBytesAt_slice r.encodeRaw 70 r.configHash
      (by unfold receiptHeaderAndMetaSize at hsz; omega) hc
    have hdi := digest64_ofBytesAt_slice r.encodeRaw 134 r.inputHash
      (by unfold receiptHeaderAndMetaSize at hsz; omega) hi
    have hdo := digest64_ofBytesAt_slice r.encodeRaw 198 r.outputHash
      (by unfold receiptHeaderAndMetaSize at hsz; omega) ho
    have hdr := digest64_ofBytesAt_slice r.encodeRaw 266 r.layerMerkleRoot
      (by unfold receiptHeaderAndMetaSize at hsz; omega) hr
    have hdn := nonce32_ofBytesAt_slice r.encodeRaw 330 r.nonce
      (by unfold receiptHeaderAndMetaSize at hsz; omega) hn
    have hextract : r.encodeRaw.extract receiptHeaderAndMetaSize (receiptHeaderAndMetaSize + r.sig.size) = r.sig := by
      have hpre : (pushWord16 r.encodeUnsigned r.sig.size.toUInt16).size = receiptHeaderAndMetaSize := by
        rw [pushWord16_size, encodeUnsigned_size]; rfl
      have h := extract_append_right_exact (pushWord16 r.encodeUnsigned r.sig.size.toUInt16) r.sig
      rwa [hpre] at h
    have hnot4 : ¬ (r.encodeRaw.size < 4) := by unfold receiptHeaderAndMetaSize at hsz; omega
    have hnotMeta : ¬ (r.encodeRaw.size < receiptHeaderAndMetaSize) := by omega
    have hnotgtMax : ¬ (r.numLayers.toNat > maxLayers) := by omega
    have hnotltMin : ¬ (r.sig.size < minSigBytes) := by omega
    have hnotgtSig : ¬ (r.sig.size > maxSigBytes) := by omega
    have hnotltTot : ¬ (r.encodeRaw.size < receiptHeaderAndMetaSize + r.sig.size) := by omega
    have hnotgtTot : ¬ (r.encodeRaw.size > receiptHeaderAndMetaSize + r.sig.size) := by omega
    have hflagRes : ¬ ((flagExactDeterministic &&& flagReservedMask) ≠ 0) := by decide
    have hflagDet : ¬ ((flagExactDeterministic &&& flagExactDeterministic) = 0) := by decide
    unfold IxInferenceReceipt.decode
    simp only [hnot4, ↓reduceIte, hpeek, ne_eq, not_true_eq_false, hnotMeta, Option.getD_some,
      htier, VerificationTier.ofCode?_code, hflag, hflagRes, hflagDet,
      hdm, hdc, hdi, hdo, hdr, hdn, hl, hnz, hnotgtMax, hsl, hsig_u16,
      hnotltMin, hnotgtSig, hnotltTot, hnotgtTot, hextract]
    cases r with
    | mk ver tier mc cfg ih oh nl lmr nc sig =>
      simp only [Except.ok.injEq, IxInferenceReceipt.mk.injEq] at hver ⊢
      exact ⟨hver.symm, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

/-- Fail-closed trailing-bytes rejection: appending any non-empty `extra` suffix to a valid
encoded receipt is unconditionally rejected with `ReceiptError.trailingBytes`. -/
theorem receipt_decode_rejects_trailing_bytes (r : IxInferenceReceipt) (bs extra : ByteArray)
    (henc : r.encode = .ok bs) (hextra : 0 < extra.size) :
    IxInferenceReceipt.decode (bs ++ extra) =
      .error (.trailingBytes bs.size (bs.size + extra.size)) := by
  unfold IxInferenceReceipt.encode at henc
  cases hval : r.validate with
  | error _ => simp [hval] at henc
  | ok _ =>
    simp only [hval, Except.ok.injEq] at henc
    subst henc
    obtain ⟨hver, hnz, hleMax, hgeMin, hleSig⟩ := validate_ok_extract hval
    obtain ⟨hb0, hb1, hb2, hb3, htier, hflag, hm, hc, hi, ho, hl, hr, hn, hsl⟩ :=
      encodeRaw_fields r extra
    rw [hver] at hb2 hb3
    have hsz0 : r.encodeRaw.size = receiptHeaderAndMetaSize + r.sig.size := encodeRaw_size r
    have hsz : (r.encodeRaw ++ extra).size = receiptHeaderAndMetaSize + r.sig.size + extra.size := by
      rw [ByteArray.size_append, hsz0]
    have hsig_u16 : r.sig.size.toUInt16.toNat = r.sig.size := by
      unfold maxSigBytes at hleSig
      simp only [Nat.toUInt16, UInt16.toNat, UInt16.ofNat, BitVec.toNat_ofNat]
      omega
    have hpeek := peekHeader_softReceipt_prefix (r.encodeRaw ++ extra)
      (by unfold receiptHeaderAndMetaSize at hsz; omega) hb0 hb1 hb2 hb3
    have hdm := digest64_ofBytesAt_slice (r.encodeRaw ++ extra) 6 r.modelCommitId
      (by unfold receiptHeaderAndMetaSize at hsz; omega) hm
    have hdc := digest64_ofBytesAt_slice (r.encodeRaw ++ extra) 70 r.configHash
      (by unfold receiptHeaderAndMetaSize at hsz; omega) hc
    have hdi := digest64_ofBytesAt_slice (r.encodeRaw ++ extra) 134 r.inputHash
      (by unfold receiptHeaderAndMetaSize at hsz; omega) hi
    have hdo := digest64_ofBytesAt_slice (r.encodeRaw ++ extra) 198 r.outputHash
      (by unfold receiptHeaderAndMetaSize at hsz; omega) ho
    have hdr := digest64_ofBytesAt_slice (r.encodeRaw ++ extra) 266 r.layerMerkleRoot
      (by unfold receiptHeaderAndMetaSize at hsz; omega) hr
    have hdn := nonce32_ofBytesAt_slice (r.encodeRaw ++ extra) 330 r.nonce
      (by unfold receiptHeaderAndMetaSize at hsz; omega) hn
    have hnot4 : ¬ ((r.encodeRaw ++ extra).size < 4) := by unfold receiptHeaderAndMetaSize at hsz; omega
    have hnotMeta : ¬ ((r.encodeRaw ++ extra).size < receiptHeaderAndMetaSize) := by omega
    have hnotgtMax : ¬ (r.numLayers.toNat > maxLayers) := by omega
    have hnotltMin : ¬ (r.sig.size < minSigBytes) := by omega
    have hnotgtSig : ¬ (r.sig.size > maxSigBytes) := by omega
    have hnotltTot : ¬ ((r.encodeRaw ++ extra).size < receiptHeaderAndMetaSize + r.sig.size) := by omega
    have hgtTot : (r.encodeRaw ++ extra).size > receiptHeaderAndMetaSize + r.sig.size := by omega
    have hflagRes : ¬ ((flagExactDeterministic &&& flagReservedMask) ≠ 0) := by decide
    have hflagDet : ¬ ((flagExactDeterministic &&& flagExactDeterministic) = 0) := by decide
    unfold IxInferenceReceipt.decode
    simp only [hnot4, ↓reduceIte, hpeek, ne_eq, not_true_eq_false, hnotMeta,
      htier, VerificationTier.ofCode?_code, hflag, hflagRes, hflagDet,
      hdm, hdc, hdi, hdo, hdr, hdn, hl, hnz, hnotgtMax, hsl, hsig_u16,
      hnotltMin, hnotgtSig, hnotltTot, hgtTot]
    rw [hsz0, hsz]

/-- Fail-closed truncation rejection: any buffer strictly shorter than `receiptHeaderAndMetaSize`
(`364` bytes) is unconditionally rejected by `decode`. -/
theorem receipt_decode_rejects_short (bytes : ByteArray)
    (hshort : bytes.size < receiptHeaderAndMetaSize) :
    (IxInferenceReceipt.decode bytes).isOk = false := by
  unfold IxInferenceReceipt.decode
  by_cases h4 : bytes.size < 4
  · simp [h4, Except.isOk, Except.toBool]
  · simp only [h4, ↓reduceIte]
    cases TagRegistry.peekHeader bytes (allowTestOnly := false) (maxMinor? := none) with
    | error _ => rfl
    | ok h =>
      by_cases htag : h.tag ≠ .softReceipt
      · simp [htag, Except.isOk, Except.toBool]
      · simp [htag, hshort, Except.isOk, Except.toBool]

/-- Fail-closed dev-version rejection: any buffer starting with `[0xEA, 0x06, 0xFF, min]`
is unconditionally rejected with `VersionError.devVersionRejected`. -/
theorem receipt_decode_rejects_dev_version (min : UInt8) (rest : ByteArray) :
    IxInferenceReceipt.decode (ByteArray.mk #[0xEA, 0x06, 0xFF, min] ++ rest) =
      .error (.headerError (.versionError (.devVersionRejected ⟨0xFF, min⟩))) := by
  let hdr := ByteArray.mk #[0xEA, 0x06, 0xFF, min]
  have hhdr : hdr.size = 4 := rfl
  have hsz : 4 ≤ (hdr ++ rest).size := by rw [ByteArray.size_append, hhdr]; omega
  have g0 : (hdr ++ rest)[0]'(by omega) = 0xEA := ByteArray.getElem_append_left (by rw [hhdr]; omega)
  have g1 : (hdr ++ rest)[1]'(by omega) = 0x06 := ByteArray.getElem_append_left (by rw [hhdr]; omega)
  have g2 : (hdr ++ rest)[2]'(by omega) = 0xFF := ByteArray.getElem_append_left (by rw [hhdr]; omega)
  have g3 : (hdr ++ rest)[3]'(by omega) = min := ByteArray.getElem_append_left (by rw [hhdr]; omega)
  have hnot4 : ¬ ((hdr ++ rest).size < 4) := by omega
  have hver : IxVersion.ofBytesAt? (hdr ++ rest) 2 = .ok ⟨0xFF, min⟩ := by
    unfold IxVersion.ofBytesAt?
    have hlt3 : 2 + 1 < (hdr ++ rest).size := by omega
    simp only [hlt3, ↓reduceDIte, g2, g3]
  have hpeek : TagRegistry.peekHeader (hdr ++ rest) (allowTestOnly := false) (maxMinor? := none) =
      .error (.versionError (.devVersionRejected ⟨0xFF, min⟩)) := by
    unfold TagRegistry.peekHeader
    have hlt0 : 0 < (hdr ++ rest).size := by omega
    have hlt1 : 1 < (hdr ++ rest).size := by omega
    simp only [hlt0, ↓reduceDIte, g0, TagRegistry.isFrozenCoreNibble, hlt1, g1]
    simp [TagRegistry.decodeEA?, TagRegistry.ObjectTag.isTestOnly,
      TagRegistry.ObjectTag.carriesIxVersion, TagRegistry.ObjectTag.bank,
      hver, IxVersion.dev_always_rejected]
  change IxInferenceReceipt.decode (hdr ++ rest) = _
  unfold IxInferenceReceipt.decode
  simp only [hnot4, ↓reduceIte, hpeek]

/-- Fail-closed unknown-tier rejection: any tier byte outside `{0x01, 0x02, 0x03}` fails closed. -/
theorem receipt_decode_rejects_unknown_tier (tierCode : UInt8) (rest : ByteArray)
    (hbad : tierCode ≠ 0x01 ∧ tierCode ≠ 0x02 ∧ tierCode ≠ 0x03)
    (hlen : receiptHeaderAndMetaSize ≤ 5 + rest.size) :
    IxInferenceReceipt.decode (ByteArray.mk #[0xEA, 0x06, 0x00, 0x06, tierCode] ++ rest) =
      .error (.unknownTier tierCode) := by
  let pfx := ByteArray.mk #[0xEA, 0x06, 0x00, 0x06, tierCode]
  have hpfx : pfx.size = 5 := rfl
  have hsz : (pfx ++ rest).size = 5 + rest.size := by rw [ByteArray.size_append, hpfx]
  have hb0 : byteOrZero (pfx ++ rest) 0 = 0xEA := by
    rw [byteOrZero_append_left pfx rest 0 (by rw [hpfx]; omega)]; rfl
  have hb1 : byteOrZero (pfx ++ rest) 1 = 0x06 := by
    rw [byteOrZero_append_left pfx rest 1 (by rw [hpfx]; omega)]; rfl
  have hb2 : byteOrZero (pfx ++ rest) 2 = 0x00 := by
    rw [byteOrZero_append_left pfx rest 2 (by rw [hpfx]; omega)]; rfl
  have hb3 : byteOrZero (pfx ++ rest) 3 = 0x06 := by
    rw [byteOrZero_append_left pfx rest 3 (by rw [hpfx]; omega)]; rfl
  have hb4 : byteOrZero (pfx ++ rest) 4 = tierCode := by
    rw [byteOrZero_append_left pfx rest 4 (by rw [hpfx]; omega)]; rfl
  have hpeek := peekHeader_softReceipt_prefix (pfx ++ rest)
    (by unfold receiptHeaderAndMetaSize at hlen; omega) hb0 hb1 hb2 hb3
  have hnone : VerificationTier.ofCode? tierCode = none := by
    unfold VerificationTier.ofCode?
    split
    · exact absurd rfl hbad.1
    · exact absurd rfl hbad.2.1
    · exact absurd rfl hbad.2.2
    · rfl
  have hnot4 : ¬ ((pfx ++ rest).size < 4) := by unfold receiptHeaderAndMetaSize at hlen; omega
  have hnotM : ¬ ((pfx ++ rest).size < receiptHeaderAndMetaSize) := by omega
  change IxInferenceReceipt.decode (pfx ++ rest) = _
  unfold IxInferenceReceipt.decode
  simp only [hnot4, ↓reduceIte, hpeek, ne_eq, not_true_eq_false, hnotM, hb4, hnone]

/-- Fail-closed rejection of relaxed / clipped-gap `DiFR` flags: any `flags != 0x01`
(either bit 0 cleared OR any reserved bit 1..7 set) is rejected fail-closed. -/
theorem receipt_decode_rejects_relaxed_flags (tier : VerificationTier) (flags : UInt8)
    (rest : ByteArray) (hbad : flags ≠ flagExactDeterministic)
    (hlen : receiptHeaderAndMetaSize ≤ 6 + rest.size) :
    (IxInferenceReceipt.decode
      (ByteArray.mk #[0xEA, 0x06, 0x00, 0x06, tier.code, flags] ++ rest)).isOk = false := by
  let pfx := ByteArray.mk #[0xEA, 0x06, 0x00, 0x06, tier.code, flags]
  have hpfx : pfx.size = 6 := rfl
  have hsz : (pfx ++ rest).size = 6 + rest.size := by rw [ByteArray.size_append, hpfx]
  have hb0 : byteOrZero (pfx ++ rest) 0 = 0xEA := by
    rw [byteOrZero_append_left pfx rest 0 (by rw [hpfx]; omega)]; rfl
  have hb1 : byteOrZero (pfx ++ rest) 1 = 0x06 := by
    rw [byteOrZero_append_left pfx rest 1 (by rw [hpfx]; omega)]; rfl
  have hb2 : byteOrZero (pfx ++ rest) 2 = 0x00 := by
    rw [byteOrZero_append_left pfx rest 2 (by rw [hpfx]; omega)]; rfl
  have hb3 : byteOrZero (pfx ++ rest) 3 = 0x06 := by
    rw [byteOrZero_append_left pfx rest 3 (by rw [hpfx]; omega)]; rfl
  have hb4 : byteOrZero (pfx ++ rest) 4 = tier.code := by
    rw [byteOrZero_append_left pfx rest 4 (by rw [hpfx]; omega)]; rfl
  have hb5 : byteOrZero (pfx ++ rest) 5 = flags := by
    rw [byteOrZero_append_left pfx rest 5 (by rw [hpfx]; omega)]; rfl
  have hpeek := peekHeader_softReceipt_prefix (pfx ++ rest)
    (by unfold receiptHeaderAndMetaSize at hlen; omega) hb0 hb1 hb2 hb3
  have hnot4 : ¬ ((pfx ++ rest).size < 4) := by unfold receiptHeaderAndMetaSize at hlen; omega
  have hnotM : ¬ ((pfx ++ rest).size < receiptHeaderAndMetaSize) := by omega
  have hdisj : (flags &&& flagReservedMask) ≠ 0 ∨ (flags &&& flagExactDeterministic) = 0 := by
    have hall : ∀ b : UInt8, b ≠ 0x01 → (b &&& 0xFE) ≠ 0 ∨ (b &&& 0x01) = 0 := by decide
    exact hall flags hbad
  change (IxInferenceReceipt.decode (pfx ++ rest)).isOk = false
  unfold IxInferenceReceipt.decode
  simp only [hnot4, ↓reduceIte, hpeek, ne_eq, not_true_eq_false, hnotM,
    hb4, VerificationTier.ofCode?_code, hb5]
  rcases hdisj with hres | hdet
  · simp [hres, Except.isOk, Except.toBool]
  · by_cases hres : (flags &&& flagReservedMask) ≠ 0
    · simp [hres, Except.isOk, Except.toBool]
    · simp [hres, hdet, Except.isOk, Except.toBool]

/-- Distinct tiers always produce distinct unsigned canonical wire bytes. -/
theorem receipt_unsigned_tier_disjoint (r1 r2 : IxInferenceReceipt)
    (hne : r1.tier ≠ r2.tier) :
    r1.encodeUnsigned ≠ r2.encodeUnsigned := by
  intro heq
  have hb4 : ∀ r : IxInferenceReceipt, byteOrZero r.encodeUnsigned 4 = r.tier.code := fun r => by
    have hsz : r.encodeUnsigned.size = 362 := encodeUnsigned_size r
    have hbm : (pushWord16 r.encodeUnsigned r.sig.size.toUInt16).size = 364 := by
      rw [pushWord16_size, hsz]
    have hraw := (encodeRaw_fields r ByteArray.empty).2.2.2.2.1
    rw [byteOrZero_append_left _ _ 4 (by rw [encodeRaw_size]; unfold receiptHeaderAndMetaSize; omega)] at hraw
    unfold IxInferenceReceipt.encodeRaw at hraw
    rw [byteOrZero_append_left _ _ 4 (by omega)] at hraw
    rw [byteOrZero_pushWord16_lt _ _ 4 (by omega)] at hraw
    exact hraw
  have hcode : r1.tier.code = r2.tier.code := by
    rw [← hb4 r1, ← hb4 r2, heq]
  exact hne (VerificationTier.code_injective hcode)

/-- `IxSlpAudit` receipts are strictly rejected in any `FullZk` verification context. -/
theorem fullZk_rejects_slpAudit (r : IxInferenceReceipt) (htier : r.tier = .ixSlpAudit) :
    admitReceipt .fullZkOnly r =
      .error (.tierNotAllowedForContext .ixSlpAudit .fullZkOnly) := by
  unfold admitReceipt
  rw [htier]

/-- `IxBisect` receipts are strictly rejected in any `FullZk` verification context. -/
theorem fullZk_rejects_ixBisect (r : IxInferenceReceipt) (htier : r.tier = .ixBisect) :
    admitReceipt .fullZkOnly r =
      .error (.tierNotAllowedForContext .ixBisect .fullZkOnly) := by
  unfold admitReceipt
  rw [htier]

/-- `FullZk` verification context admits a receipt iff its tier is `.fullZk`. -/
theorem fullZk_context_iff (r : IxInferenceReceipt) :
    admitReceipt .fullZkOnly r = .ok () ↔ r.tier = .fullZk := by
  cases ht : r.tier <;> simp [admitReceipt, ht]

end Ix.Zkml
