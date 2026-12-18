import Ix.Cert.MultiStark.OuterCompiledPinned

/-! # Shared Endpoint 1 Claim Statement Function (`Ix.Cert.MultiStark.Ep1Claim`)

Self-contained, Mathlib-free, IxCC-compilable computation of the expected `ix_aggr`
statement bytes (`ep1Statement`, 160 bytes) and canonical 1-hop outer claim bytes
(`ep1OuterClaims`, 160 bytes) for the shipped `ixvm-c` + `aggregation-c` pipeline.

## Wire format and frame reuse
- **Identity blob (`ep1Allowed`, 80 bytes):**
  `ixvmCVkDigest (32 B) ‖ ixvmCEntry (u64 LE, 8 B) ‖ aggrCVkDigest (32 B) ‖ aggrCEntry (u64 LE, 8 B)`,
  matching `Aggr.allowedOfDigests` on the `ixvm-c` and `aggregation-c` lines of
  `tools/formal-aiur.keys`.
- **Inner aggregation statement (`ep1StatementWith h allowed aggrIdx claimBytes`, 160 bytes):**
  bincode `Vec<Vec<Val>>` of the single 18-word claim
  `[1, aggrIdx] ++ digestWords (h allowed) ++ digestWords (h claimBytes)`,
  matching `MultiStark.serializeClaims #[Aiur.buildClaim aggrIdx (Aggr.pubInput allowed claimBytes) #[]]`
  (with `h = CertiFri.P3.blake3` in `ep1Statement` and each `u32` word zero-extended to `u64` LE).
- **1-hop outer claims (`ep1OuterClaims claimBytes`, 160 bytes):**
  bincode `Vec<Vec<Val>>` of the single 18-word claim
  `[1, ep1RecursionEntryIndex] ++ digestWords pinnedAggrCVkDigest.toBytes ++ digestWords (CertiFri.P3.blake3 (ep1Statement claimBytes))`,
  matching the entry-index-pinned wide recursion layout (`OuterCompact.outerClaimOkWideWithEntry 0`).
- **Frame layout:** claim-binding Endpoint 1 verifiers reuse `OuterCompiled.decodeEp1Frame`
  unchanged (`[u32 LE vkLen][vkBytes][u32 LE claimLen][claimBytes][u32 LE compactLen][compactBytes]`
  with exact EOF), placing the raw `Ix.Claim.ser` bytes in the middle field instead of
  prover-supplied outer claims.

## Grounded-compile discipline
This module stays Mathlib-free (importing only `Ix.Cert.MultiStark.OuterCompiledPinned`).
All `*32` executable definitions (`ep1Allowed32`, `ep1Statement32`, `ep1OuterClaims32`, and
their helpers) reuse `OuterCompiled.pushU32W`, `OuterCompiled.pushU64Nat`,
`OuterCompiled.pushDigest`, and `OuterCompiled.blake3KeyDigest32` with straight-line byte
assembly — zero `String` literals, zero closures, zero `List.map`, zero typeclass
dictionaries, zero `WellFounded.fix`, zero `Id.run do`, and zero `Nat ≥ 2^63` in heap values.
Exact equality against the reference specifications is proved in `ep1Allowed32_eq`,
`ep1Statement32_eq`, and `ep1OuterClaims32_eq`. -/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.Ep1Claim

open CertiFri.P3
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.OuterCompiled

/-! ## Section 1: Compiled-In Pinned Constants (`tools/formal-aiur.keys`) -/

/-- Pinned 32-byte plain BLAKE3 verifying-key digest for `ixvm-c` from `tools/formal-aiur.keys`.
Hex: `01c2e01701a71d4749b8f9682d47535cade7684b1428f4a49c5bb84553545370`. -/
def pinnedIxvmCVkDigest : Digest :=
  ⟨0x17e0c201, 0x471da701, 0x68f9b849, 0x5c53472d,
   0x4b68e7ad, 0xa4f42814, 0x45b85b9c, 0x70535453⟩

/-- Pinned entry function index for `ixvm-c` from `tools/formal-aiur.keys`. -/
def pinnedIxvmCEntry : Nat := 0

/-- Pinned 32-byte plain BLAKE3 verifying-key digest for `aggregation-c` from
`tools/formal-aiur.keys`.
Hex: `ca239dd4e6eab14bab8d8364ee075b1c10a1a33c16d6ebb4c8677e222f4e7d26`. -/
def pinnedAggrCVkDigest : Digest :=
  ⟨0xd49d23ca, 0x4bb1eae6, 0x64838dab, 0x1c5b07ee,
   0x3ca3a110, 0xb4ebd616, 0x227e67c8, 0x267d4e2f⟩

/-- Pinned entry function index for `aggregation-c` from `tools/formal-aiur.keys`. -/
def pinnedAggrCEntry : Nat := 0

/-- Pinned entry function index of the 1-hop recursive verifier circuit (equals
`Ix.Cert.ProgramBridge.recursionEntryIndex` definitionally without importing
`Ix.Cert.ProgramBridge`). -/
def ep1RecursionEntryIndex : Nat := 0

/-! ## Section 2: Reference Specification Functions -/

/-- The 32 little-endian bytes of a `Digest`'s eight `u32` words. -/
def digestBytes (d : Digest) : ByteArray :=
  d.toBytes

/-- Little-endian 8-byte encoding of `n` modulo `2^64` (matching `MultiStark.u64le`). -/
def u64leBytes (n : Nat) : ByteArray :=
  ⟨(Array.range 8).map fun i => UInt8.ofNat ((n >>> (8 * i)) % 256)⟩

/-- Pinned 80-byte `Aggr.allowedOfDigests` identity blob for `ixvm-c` and `aggregation-c`. -/
def ep1Allowed : ByteArray :=
  digestBytes pinnedIxvmCVkDigest ++ u64leBytes pinnedIxvmCEntry ++
  digestBytes pinnedAggrCVkDigest ++ u64leBytes pinnedAggrCEntry

/-- Inner `ix_aggr` statement bytes (160 bytes) for serialized output claim bytes `claimBytes`,
parametric in the hash function `h`, identity blob `allowed`, and aggregation entry index
`aggrIdx`. `VerifyContext.statementBytesForRaw` is this function at the Rust BLAKE3 hash. -/
def ep1StatementWith (h : ByteArray → ByteArray) (allowed : ByteArray) (aggrIdx : Nat)
    (claimBytes : ByteArray) : ByteArray :=
  serializeSingleClaimWords ([1, aggrIdx] ++ digestWords (h allowed) ++ digestWords (h claimBytes))

/-- Inner `ix_aggr` statement bytes (160 bytes) for `claimBytes` under the pinned `ixvm-c` /
`aggregation-c` identity blob and pure-Lean BLAKE3 (`CertiFri.P3.blake3`). -/
def ep1Statement (claimBytes : ByteArray) : ByteArray :=
  ep1StatementWith CertiFri.P3.blake3 ep1Allowed pinnedAggrCEntry claimBytes

/-- Canonical 1-hop outer claim bytes (160 bytes) for `MultiStark::verify_multi_stark_proof`
at `ep1RecursionEntryIndex`, binding the pinned `aggregation-c` verifying-key digest and
`CertiFri.P3.blake3 (ep1Statement claimBytes)`. -/
def ep1OuterClaims (claimBytes : ByteArray) : ByteArray :=
  serializeSingleClaimWords ([1, ep1RecursionEntryIndex]
    ++ digestWords (digestBytes pinnedAggrCVkDigest)
    ++ digestWords (CertiFri.P3.blake3 (ep1Statement claimBytes)))

/-! ## Section 3: Grounded-Compile Executable Twins (`*32`) -/

/-- Append one `UInt32` word zero-extended to a little-endian `u64` (8 bytes). -/
@[inline] def pushU32AsU64 (buf : ByteArray) (w : UInt32) : ByteArray :=
  pushU32W (pushU32W buf w) 0

/-- Append the eight little-endian `u32` words of `d`, each zero-extended to a little-endian
`u64` (64 bytes total), using only grounded `ByteArray` operations. -/
def pushDigestWordsU64 (buf : ByteArray) (d : Digest) : ByteArray :=
  pushU32AsU64 (pushU32AsU64 (pushU32AsU64 (pushU32AsU64
    (pushU32AsU64 (pushU32AsU64 (pushU32AsU64 (pushU32AsU64 buf d.w0) d.w1) d.w2) d.w3)
    d.w4) d.w5) d.w6) d.w7

/-- Serialize a single 18-word claim `[1, entry] ++ digestWords d0.toBytes ++ digestWords d1.toBytes`
to 160 bincode `Vec<Vec<Val>>` bytes using only grounded `ByteArray` primitives
(`entry < 2^63` at runtime; zero closures, zero `String`, zero typeclass dictionaries). -/
def encodeDigestPairClaim32 (entry : Nat) (d0 d1 : Digest) : ByteArray :=
  let b := pushU64Nat (pushU64Nat (ByteArray.emptyWithCapacity 160) 1) 18
  let b := pushU64Nat (pushU64Nat b 1) entry
  pushDigestWordsU64 (pushDigestWordsU64 b d0) d1

/-- Grounded-compile twin of `ep1Allowed` (80 bytes). -/
def ep1Allowed32 : ByteArray :=
  let b := pushDigest (ByteArray.emptyWithCapacity 80) pinnedIxvmCVkDigest
  let b := pushU64Nat b pinnedIxvmCEntry
  let b := pushDigest b pinnedAggrCVkDigest
  pushU64Nat b pinnedAggrCEntry

/-- Grounded-compile twin of `ep1Statement` (160 bytes), using `OuterCompiled.blake3KeyDigest32`. -/
def ep1Statement32 (claimBytes : ByteArray) : ByteArray :=
  let allowedDigest := blake3KeyDigest32 ep1Allowed32
  let claimDigest := blake3KeyDigest32 claimBytes
  encodeDigestPairClaim32 pinnedAggrCEntry allowedDigest claimDigest

/-- Grounded-compile twin of `ep1OuterClaims` (160 bytes), using `OuterCompiled.blake3KeyDigest32`. -/
def ep1OuterClaims32 (claimBytes : ByteArray) : ByteArray :=
  let stmtDigest := blake3KeyDigest32 (ep1Statement32 claimBytes)
  encodeDigestPairClaim32 ep1RecursionEntryIndex pinnedAggrCVkDigest stmtDigest

/-! ## Section 4: Structural & Semantic Equality Proofs -/

section Proofs

private theorem byteArray_ext_toList {a b : ByteArray} (h : a.data.toList = b.data.toList) :
    a = b :=
  ByteArray.ext (Array.toList_inj.mp h)

private theorem pushU32W_toList (buf : ByteArray) (w : UInt32) :
    (pushU32W buf w).data.toList =
      buf.data.toList ++ [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8] := by
  simp [pushU32W, ByteArray.push, List.append_assoc]

private theorem uint8_ofNat_toNat_eq (n : Nat) : (UInt8.ofNat n).toNat = n % 256 := by
  simp [UInt8.ofNat, UInt8.toNat_ofNat]

private theorem uint32_ofNat_toNat_eq (n : Nat) : (UInt32.ofNat n).toNat = n % 2 ^ 32 := by
  simp [UInt32.ofNat, UInt32.toNat_ofNat]

private theorem u32_shift_toUInt8_toNat (w : UInt32) (k : Nat) (hk : k < 32) :
    (w >>> UInt32.ofNat k).toUInt8.toNat = (w.toNat / 2 ^ k) % 256 := by
  rw [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, uint32_ofNat_toNat_eq,
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 32), Nat.mod_eq_of_lt hk, Nat.shiftRight_eq_div_pow]

private theorem u32_ofNat_shift_toUInt8 (n k : Nat) (hk : k + 8 ≤ 32) :
    (UInt32.ofNat n >>> UInt32.ofNat k).toUInt8 = UInt8.ofNat ((n >>> k) % 256) := by
  apply UInt8.toNat_inj.mp
  rw [u32_shift_toUInt8_toNat _ k (by omega), uint32_ofNat_toNat_eq, uint8_ofNat_toNat_eq,
    Nat.shiftRight_eq_div_pow, Nat.mod_mod]
  have hpow : 2 ^ 32 = 2 ^ k * (256 * 2 ^ (24 - k)) := by
    have : (256 : Nat) = 2 ^ 8 := rfl
    rw [this, ← Nat.pow_add, ← Nat.pow_add]
    congr 1; omega
  rw [hpow, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]

private theorem u32_ofNat_toUInt8 (n : Nat) :
    (UInt32.ofNat n).toUInt8 = UInt8.ofNat ((n >>> 0) % 256) := by
  apply UInt8.toNat_inj.mp
  rw [UInt32.toNat_toUInt8, uint32_ofNat_toNat_eq, uint8_ofNat_toNat_eq, Nat.shiftRight_zero,
    Nat.mod_mod]
  have : (2 ^ 32 : Nat) = 256 * 2 ^ 24 := by decide
  change n % 2 ^ 32 % 256 = n % 256
  rw [this, Nat.mod_mul_right_mod]

private theorem shiftRight_add_eq (n a b : Nat) : (n >>> a) >>> b = n >>> (a + b) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul, Nat.pow_add]

private theorem u64leBytes_toList (n : Nat) :
    (u64leBytes n).data.toList =
      [UInt8.ofNat ((n >>> 0) % 256), UInt8.ofNat ((n >>> 8) % 256),
       UInt8.ofNat ((n >>> 16) % 256), UInt8.ofNat ((n >>> 24) % 256),
       UInt8.ofNat ((n >>> 32) % 256), UInt8.ofNat ((n >>> 40) % 256),
       UInt8.ofNat ((n >>> 48) % 256), UInt8.ofNat ((n >>> 56) % 256)] := by
  simp [u64leBytes, List.range_succ]

private theorem emptyWithCapacity_append (c : Nat) (b : ByteArray) :
    ByteArray.emptyWithCapacity c ++ b = b := by
  apply byteArray_ext_toList
  rw [ByteArray.toList_data_append]
  rfl

private theorem pushU64Nat_eq_append (buf : ByteArray) (n : Nat) :
    pushU64Nat buf n = buf ++ u64leBytes n := by
  apply byteArray_ext_toList
  rw [ByteArray.toList_data_append, u64leBytes_toList]
  unfold pushU64Nat
  rw [pushU32W_toList, pushU32W_toList, List.append_assoc]
  rw [u32_ofNat_toUInt8 n, u32_ofNat_toUInt8 (n >>> 32)]
  change buf.data.toList ++
    ([UInt8.ofNat ((n >>> 0) % 256),
      (UInt32.ofNat n >>> UInt32.ofNat 8).toUInt8,
      (UInt32.ofNat n >>> UInt32.ofNat 16).toUInt8,
      (UInt32.ofNat n >>> UInt32.ofNat 24).toUInt8] ++
     [UInt8.ofNat (((n >>> 32) >>> 0) % 256),
      (UInt32.ofNat (n >>> 32) >>> UInt32.ofNat 8).toUInt8,
      (UInt32.ofNat (n >>> 32) >>> UInt32.ofNat 16).toUInt8,
      (UInt32.ofNat (n >>> 32) >>> UInt32.ofNat 24).toUInt8]) = _
  rw [u32_ofNat_shift_toUInt8 n 8 (by omega),
      u32_ofNat_shift_toUInt8 n 16 (by omega),
      u32_ofNat_shift_toUInt8 n 24 (by omega),
      u32_ofNat_shift_toUInt8 (n >>> 32) 8 (by omega),
      u32_ofNat_shift_toUInt8 (n >>> 32) 16 (by omega),
      u32_ofNat_shift_toUInt8 (n >>> 32) 24 (by omega)]
  simp only [shiftRight_add_eq, List.cons_append, List.nil_append]

private theorem pushU32AsU64_eq_append (buf : ByteArray) (w : UInt32) :
    pushU32AsU64 buf w = buf ++ u64leBytes w.toNat := by
  have h : pushU32AsU64 buf w = pushU64Nat buf w.toNat := by
    unfold pushU32AsU64 pushU64Nat
    have hhi : w.toNat >>> 32 = 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt w.toNat_lt
    rw [UInt32.ofNat_toNat, hhi]
    rfl
  rw [h, pushU64Nat_eq_append]

private theorem pushWord32_toList (buf : ByteArray) (w : UInt32) :
    (LittleEndian.pushWord32 buf w).data.toList =
      buf.data.toList ++ [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8] := by
  simp [LittleEndian.pushWord32, ByteArray.push, List.append_assoc]

private theorem digestBytes_toList (d : Digest) :
    (digestBytes d).data.toList =
      [d.w0.toUInt8, (d.w0 >>> 8).toUInt8, (d.w0 >>> 16).toUInt8, (d.w0 >>> 24).toUInt8,
       d.w1.toUInt8, (d.w1 >>> 8).toUInt8, (d.w1 >>> 16).toUInt8, (d.w1 >>> 24).toUInt8,
       d.w2.toUInt8, (d.w2 >>> 8).toUInt8, (d.w2 >>> 16).toUInt8, (d.w2 >>> 24).toUInt8,
       d.w3.toUInt8, (d.w3 >>> 8).toUInt8, (d.w3 >>> 16).toUInt8, (d.w3 >>> 24).toUInt8,
       d.w4.toUInt8, (d.w4 >>> 8).toUInt8, (d.w4 >>> 16).toUInt8, (d.w4 >>> 24).toUInt8,
       d.w5.toUInt8, (d.w5 >>> 8).toUInt8, (d.w5 >>> 16).toUInt8, (d.w5 >>> 24).toUInt8,
       d.w6.toUInt8, (d.w6 >>> 8).toUInt8, (d.w6 >>> 16).toUInt8, (d.w6 >>> 24).toUInt8,
       d.w7.toUInt8, (d.w7 >>> 8).toUInt8, (d.w7 >>> 16).toUInt8, (d.w7 >>> 24).toUInt8] := by
  unfold digestBytes Digest.toBytes
  simp only [List.foldl_cons, List.foldl_nil, pushWord32_toList, List.append_assoc,
    List.cons_append, List.nil_append]
  rfl

private theorem pushDigest_eq_append (buf : ByteArray) (d : Digest) :
    pushDigest buf d = buf ++ digestBytes d := by
  apply byteArray_ext_toList
  rw [ByteArray.toList_data_append, digestBytes_toList]
  unfold pushDigest
  simp only [pushU32W_toList, List.append_assoc, List.cons_append, List.nil_append]

private theorem u32_of_le_bytes (w : UInt32) :
    (((0 * 256 + (w >>> 24).toUInt8.toNat) * 256 + (w >>> 16).toUInt8.toNat) * 256 +
      (w >>> 8).toUInt8.toNat) * 256 + w.toUInt8.toNat = w.toNat := by
  have hlt : w.toNat < 2 ^ 32 := w.toNat_lt
  have h0 : w.toUInt8.toNat = w.toNat % 256 := UInt32.toNat_toUInt8 w
  have h1 : (w >>> 8).toUInt8.toNat = (w.toNat / 256) % 256 :=
    u32_shift_toUInt8_toNat w 8 (by omega)
  have h2 : (w >>> 16).toUInt8.toNat = (w.toNat / 65536) % 256 :=
    u32_shift_toUInt8_toNat w 16 (by omega)
  have h3 : (w >>> 24).toUInt8.toNat = (w.toNat / 16777216) % 256 :=
    u32_shift_toUInt8_toNat w 24 (by omega)
  omega

private theorem serializeSingleClaimWords_eq_u64le (words : List Nat) :
    serializeSingleClaimWords words =
      words.foldl (fun acc w => acc ++ u64leBytes w) (u64leBytes 1 ++ u64leBytes words.length) := by
  rfl

private theorem foldl_append_u64le_size (init : ByteArray) (ws : List Nat) :
    (ws.foldl (fun acc w => acc ++ u64leBytes w) init).size = init.size + 8 * ws.length := by
  induction ws generalizing init with
  | nil => simp
  | cons w ws ih =>
    simp only [List.foldl_cons, ih, ByteArray.size_append, List.length_cons]
    have h8 : (u64leBytes w).size = 8 := by
      change (u64leBytes w).data.toList.length = 8
      rw [u64leBytes_toList]; rfl
    omega

end Proofs

/-- `digestBytes d` is always exactly 32 bytes. -/
theorem digestBytes_size (d : Digest) : (digestBytes d).size = 32 := by
  change (digestBytes d).data.toList.length = 32
  rw [digestBytes_toList]; rfl

/-- `OuterCompiled.digestToBytes` is definitionally equal to `digestBytes`. -/
theorem digestToBytes_eq_digestBytes (d : Digest) : digestToBytes d = digestBytes d := rfl

/-- The pinned `ixvm-c` verifying-key digest serializes to exactly 32 bytes. -/
theorem pinnedIxvmCVkDigest_size : pinnedIxvmCVkDigest.toBytes.size = 32 :=
  digestBytes_size pinnedIxvmCVkDigest

/-- The pinned `aggregation-c` verifying-key digest serializes to exactly 32 bytes. -/
theorem pinnedAggrCVkDigest_size : pinnedAggrCVkDigest.toBytes.size = 32 :=
  digestBytes_size pinnedAggrCVkDigest

/-- The pinned `ixvm-c` and `aggregation-c` verifying-key digests are distinct. -/
theorem pinnedIxvmCVkDigest_ne_pinnedAggrCVkDigest :
    pinnedIxvmCVkDigest ≠ pinnedAggrCVkDigest := by
  decide

/-- `u64leBytes n` is always exactly 8 bytes. -/
theorem u64leBytes_size (n : Nat) : (u64leBytes n).size = 8 := by
  change (u64leBytes n).data.toList.length = 8
  rw [u64leBytes_toList]; rfl

/-- `ep1Allowed` is always exactly 80 bytes. -/
theorem ep1Allowed_size : ep1Allowed.size = 80 := by
  unfold ep1Allowed
  simp only [ByteArray.size_append, digestBytes_size, u64leBytes_size]

/-- `OuterCompact.digestWords` on `d.toBytes` unpacks `d`'s eight `UInt32` limbs in order. -/
theorem digestWords_toBytes (d : Digest) :
    digestWords d.toBytes =
      [d.w0.toNat, d.w1.toNat, d.w2.toNat, d.w3.toNat,
       d.w4.toNat, d.w5.toNat, d.w6.toNat, d.w7.toNat] := by
  unfold digestWords
  have hget : ∀ k, (d.toBytes.get! k) = d.toBytes.data.toList.getD k 0 := by
    intro k
    simp [ByteArray.get!, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]
    rfl
  change [
    (((0 * 256 + (d.toBytes.get! 3).toNat) * 256 + (d.toBytes.get! 2).toNat) * 256 +
      (d.toBytes.get! 1).toNat) * 256 + (d.toBytes.get! 0).toNat,
    (((0 * 256 + (d.toBytes.get! 7).toNat) * 256 + (d.toBytes.get! 6).toNat) * 256 +
      (d.toBytes.get! 5).toNat) * 256 + (d.toBytes.get! 4).toNat,
    (((0 * 256 + (d.toBytes.get! 11).toNat) * 256 + (d.toBytes.get! 10).toNat) * 256 +
      (d.toBytes.get! 9).toNat) * 256 + (d.toBytes.get! 8).toNat,
    (((0 * 256 + (d.toBytes.get! 15).toNat) * 256 + (d.toBytes.get! 14).toNat) * 256 +
      (d.toBytes.get! 13).toNat) * 256 + (d.toBytes.get! 12).toNat,
    (((0 * 256 + (d.toBytes.get! 19).toNat) * 256 + (d.toBytes.get! 18).toNat) * 256 +
      (d.toBytes.get! 17).toNat) * 256 + (d.toBytes.get! 16).toNat,
    (((0 * 256 + (d.toBytes.get! 23).toNat) * 256 + (d.toBytes.get! 22).toNat) * 256 +
      (d.toBytes.get! 21).toNat) * 256 + (d.toBytes.get! 20).toNat,
    (((0 * 256 + (d.toBytes.get! 27).toNat) * 256 + (d.toBytes.get! 26).toNat) * 256 +
      (d.toBytes.get! 25).toNat) * 256 + (d.toBytes.get! 24).toNat,
    (((0 * 256 + (d.toBytes.get! 31).toNat) * 256 + (d.toBytes.get! 30).toNat) * 256 +
      (d.toBytes.get! 29).toNat) * 256 + (d.toBytes.get! 28).toNat] = _
  simp only [hget]
  change [
    (((0 * 256 + ((digestBytes d).data.toList.getD 3 0).toNat) * 256 +
      ((digestBytes d).data.toList.getD 2 0).toNat) * 256 +
      ((digestBytes d).data.toList.getD 1 0).toNat) * 256 +
      ((digestBytes d).data.toList.getD 0 0).toNat,
    (((0 * 256 + ((digestBytes d).data.toList.getD 7 0).toNat) * 256 +
      ((digestBytes d).data.toList.getD 6 0).toNat) * 256 +
      ((digestBytes d).data.toList.getD 5 0).toNat) * 256 +
      ((digestBytes d).data.toList.getD 4 0).toNat,
    (((0 * 256 + ((digestBytes d).data.toList.getD 11 0).toNat) * 256 +
      ((digestBytes d).data.toList.getD 10 0).toNat) * 256 +
      ((digestBytes d).data.toList.getD 9 0).toNat) * 256 +
      ((digestBytes d).data.toList.getD 8 0).toNat,
    (((0 * 256 + ((digestBytes d).data.toList.getD 15 0).toNat) * 256 +
      ((digestBytes d).data.toList.getD 14 0).toNat) * 256 +
      ((digestBytes d).data.toList.getD 13 0).toNat) * 256 +
      ((digestBytes d).data.toList.getD 12 0).toNat,
    (((0 * 256 + ((digestBytes d).data.toList.getD 19 0).toNat) * 256 +
      ((digestBytes d).data.toList.getD 18 0).toNat) * 256 +
      ((digestBytes d).data.toList.getD 17 0).toNat) * 256 +
      ((digestBytes d).data.toList.getD 16 0).toNat,
    (((0 * 256 + ((digestBytes d).data.toList.getD 23 0).toNat) * 256 +
      ((digestBytes d).data.toList.getD 22 0).toNat) * 256 +
      ((digestBytes d).data.toList.getD 21 0).toNat) * 256 +
      ((digestBytes d).data.toList.getD 20 0).toNat,
    (((0 * 256 + ((digestBytes d).data.toList.getD 27 0).toNat) * 256 +
      ((digestBytes d).data.toList.getD 26 0).toNat) * 256 +
      ((digestBytes d).data.toList.getD 25 0).toNat) * 256 +
      ((digestBytes d).data.toList.getD 24 0).toNat,
    (((0 * 256 + ((digestBytes d).data.toList.getD 31 0).toNat) * 256 +
      ((digestBytes d).data.toList.getD 30 0).toNat) * 256 +
      ((digestBytes d).data.toList.getD 29 0).toNat) * 256 +
      ((digestBytes d).data.toList.getD 28 0).toNat] = _
  rw [digestBytes_toList]
  dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  simp only [u32_of_le_bytes]

/-- Exact equality of `encodeDigestPairClaim32` against `OuterCompact.serializeSingleClaimWords`. -/
theorem encodeDigestPairClaim32_eq (entry : Nat) (d0 d1 : Digest) :
    encodeDigestPairClaim32 entry d0 d1 =
      serializeSingleClaimWords ([1, entry] ++ digestWords d0.toBytes ++ digestWords d1.toBytes) := by
  rw [digestWords_toBytes d0, digestWords_toBytes d1, serializeSingleClaimWords_eq_u64le]
  unfold encodeDigestPairClaim32 pushDigestWordsU64
  simp only [pushU32AsU64_eq_append, pushU64Nat_eq_append, emptyWithCapacity_append]
  rfl

/-- `ep1StatementWith` always emits exactly 160 bytes. -/
theorem ep1StatementWith_size (h : ByteArray → ByteArray) (allowed : ByteArray) (aggrIdx : Nat)
    (claimBytes : ByteArray) :
    (ep1StatementWith h allowed aggrIdx claimBytes).size = 160 := by
  unfold ep1StatementWith
  rw [serializeSingleClaimWords_eq_u64le, foldl_append_u64le_size]
  simp only [ByteArray.size_append, u64leBytes_size, List.length_append, List.length_cons,
    List.length_nil, digestWords_length]

/-- Exact equality of `ep1Allowed32` against `ep1Allowed`. -/
theorem ep1Allowed32_eq : ep1Allowed32 = ep1Allowed := by
  unfold ep1Allowed32 ep1Allowed
  simp only [pushDigest_eq_append, pushU64Nat_eq_append, emptyWithCapacity_append]

/-- Exact equality of `ep1Statement32` against `ep1Statement`. -/
theorem ep1Statement32_eq (claimBytes : ByteArray) :
    ep1Statement32 claimBytes = ep1Statement claimBytes := by
  unfold ep1Statement32 ep1Statement ep1StatementWith
  rw [encodeDigestPairClaim32_eq, ep1Allowed32_eq, blake3KeyDigest32_eq, blake3KeyDigest32_eq]
  rfl

/-- Exact equality of `ep1OuterClaims32` against `ep1OuterClaims`. -/
theorem ep1OuterClaims32_eq (claimBytes : ByteArray) :
    ep1OuterClaims32 claimBytes = ep1OuterClaims claimBytes := by
  unfold ep1OuterClaims32 ep1OuterClaims
  rw [encodeDigestPairClaim32_eq, ep1Statement32_eq, blake3KeyDigest32_eq]
  rfl

/-- `ep1Statement` always emits exactly 160 bytes. -/
theorem ep1Statement_size (claimBytes : ByteArray) : (ep1Statement claimBytes).size = 160 :=
  ep1StatementWith_size CertiFri.P3.blake3 ep1Allowed pinnedAggrCEntry claimBytes

/-- `ep1OuterClaims` always emits exactly 160 bytes. -/
theorem ep1OuterClaims_size (claimBytes : ByteArray) : (ep1OuterClaims claimBytes).size = 160 := by
  unfold ep1OuterClaims
  rw [serializeSingleClaimWords_eq_u64le, foldl_append_u64le_size]
  simp only [ByteArray.size_append, u64leBytes_size, List.length_append, List.length_cons,
    List.length_nil, digestWords_length]

/-- `ep1Allowed32` always emits exactly 80 bytes. -/
theorem ep1Allowed32_size : ep1Allowed32.size = 80 := by
  rw [ep1Allowed32_eq]
  exact ep1Allowed_size

/-- `ep1Statement32` always emits exactly 160 bytes. -/
theorem ep1Statement32_size (claimBytes : ByteArray) :
    (ep1Statement32 claimBytes).size = 160 := by
  rw [ep1Statement32_eq]
  exact ep1Statement_size claimBytes

/-- `ep1OuterClaims32` always emits exactly 160 bytes. -/
theorem ep1OuterClaims32_size (claimBytes : ByteArray) :
    (ep1OuterClaims32 claimBytes).size = 160 := by
  rw [ep1OuterClaims32_eq]
  exact ep1OuterClaims_size claimBytes

/-! ## Axiom Guards -/

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.digestBytes_size' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms digestBytes_size

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.digestToBytes_eq_digestBytes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms digestToBytes_eq_digestBytes

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.pinnedIxvmCVkDigest_size' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms pinnedIxvmCVkDigest_size

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.pinnedAggrCVkDigest_size' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms pinnedAggrCVkDigest_size

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.pinnedIxvmCVkDigest_ne_pinnedAggrCVkDigest' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms pinnedIxvmCVkDigest_ne_pinnedAggrCVkDigest

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.u64leBytes_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms u64leBytes_size

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.ep1Allowed_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1Allowed_size

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.digestWords_toBytes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms digestWords_toBytes

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.encodeDigestPairClaim32_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms encodeDigestPairClaim32_eq

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.ep1StatementWith_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1StatementWith_size

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.ep1Allowed32_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1Allowed32_eq

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.ep1Statement32_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1Statement32_eq

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.ep1OuterClaims32_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1OuterClaims32_eq

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.ep1Statement_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1Statement_size

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.ep1OuterClaims_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1OuterClaims_size

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.ep1Allowed32_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1Allowed32_size

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.ep1Statement32_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1Statement32_size

/-- info: 'Ix.Cert.MultiStark.Ep1Claim.ep1OuterClaims32_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1OuterClaims32_size

end Ix.Cert.MultiStark.Ep1Claim
