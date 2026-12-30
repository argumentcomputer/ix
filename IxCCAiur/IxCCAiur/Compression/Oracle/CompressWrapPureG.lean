import IxCCAiur.Compression.CompressWrapCoreSpec
import IxCCAiur.Compression.RecursionEntryPure
import CryptixProofs.CertiFRI.P3.EncodingInjective

/-! # Oracle-Parameterized Pure Mirror of the Protocol `v6` Verifier (`CompressWrapPureG`)

Parameterizes the exact subset of production definitions in `StarkWire`, `CompressWrapPure`, and
`RecursionEntryPure` that transitively invoke the three Protocol `v6` keyed BLAKE3 primitives by
an arbitrary byte-level oracle
`G : Cryptix.CertiFRI.P3.DomainSep.KeyedInput → Cryptix.CertiFRI.P3.Digest`, without modifying any compiled circuit
target or `@[circuit_*]` definition:

1. **Oracle-parameterized primitives (3):**
   - `v6TranscriptBatchHashG` (`DomainSep.v6Batch.transcriptInput`),
   - `v6MerkleLeafHashCheckedG` (`DomainSep.v6Batch.leafInput`, preserving `flattenRowsChecked`'s
     exact canonical-word `< p_GL` check and failure flag `ok`),
   - `v6MerkleCompressG` (`DomainSep.v6Batch.nodeInput`).

   Plain `StarkWire.blake3HashBytes` (used by `computeStatementDigest`,
   `verifyMultiStarkProofWithFloorG`, and `aggrVerifyChildBytesG`) and the verifying-key context
   `StarkWire.v6VkCv` (used by `readSystem` via `vkDigestOfMaterial`) remain concrete, matching
   `Cryptix.CertiFRI.P3.Wire.decodeKey` and `Cryptix.CertiFRI.P3.ByteOracle`.

   Because `StarkWire.blake3HashBytesWithCv` reads `Nat` entries of `ByteList` via `u32OfBytes`
   (without reducing modulo `256`) and sets the root flag on `ctrLo == 0 && ctrHi == 0` (which
   wraps past `2 ^ 64` chunks), `v6TranscriptBatchHashG` and `v6MerkleLeafHashCheckedG` dispatch to
   `G` when `validBlake3Input` holds (every byte `< 256` and length `≤ 1024 * 2 ^ 64`, matching
   `CompressWrapSpec.ChallengerRel` and `WireBridge.v6MerkleLeafHashChecked_eq`) and fall back to
   `StarkWire.blake3HashBytesWithCv` otherwise. `v6MerkleCompressG` requires no guard because
   `StarkWire.v6MerkleCompress` reads its arguments strictly through `digestBytesToP3` as a single
   64-byte block.

2. **Hash-tainted verifier mirror (34 definitions):**
   - 30 definitions from `CompressWrapPure` (7 transcript, 7 MMCS, 6 PCS/FRI covering unified
     multi-arity `log_arity ∈ {1, 2, 3}`, 10 pinned/batch/shard/root including `verifyRootBytesG`),
   - 4 entry definitions from `RecursionEntryPure` (`verifyBatchBytesCoreG`,
     `verifyMultiStarkProofWithFloorG`, `verifyMultiStarkProofPureG`, `aggrVerifyChildBytesG`).
   All hash-free definitions are reused directly from `StarkWire`, `CompressWrapPure`, and
   `RecursionEntryPure`.

3. **Specialization & domain agreement:**
   - Unconditional `*_keyedDigest` equality lemmas at `G = Cryptix.CertiFRI.P3.Encoding.keyedDigest` for
     all 3 primitives and all 34 mirrored definitions.
   - `AgreeOnV6Batch` congruence lemmas (`*_congr`) showing none of the 37 definitions queries any
     keyed input outside `DomainSep.v6Batch`'s three domains.

4. **Primitive query-log combinators:**
   - `OracleTrace`, `TraceConsistent`, `TracksQueries` (with `pure`, `bind`, `map`, `congr`,
     `ite`, and `val_agree`), and the three logging primitives `v6TranscriptBatchHashGWithLog`,
     `v6MerkleLeafHashCheckedGWithLog`, and `v6MerkleCompressGWithLog`.

Zero `sorry`, zero `axiom`, zero `native_decide`, zero `bv_decide`, zero `partial`/`unsafe`;
standard axioms `[propext, Classical.choice, Quot.sound]` only. -/

set_option autoImplicit false

namespace CompressWrapPureG

open StarkWire CompressWrapPure CompressWrapSpec RecursionEntryPure

/-! ## Section 1: Oracle Type, Domain Predicates, and the Three Primitives -/

/-- A byte-level oracle mapping BLAKE3 keyed inputs to 32-byte digests. -/
abbrev ByteOracleFn : Type :=
  Cryptix.CertiFRI.P3.DomainSep.KeyedInput → Cryptix.CertiFRI.P3.Digest

/-- Convert a `Cryptix.CertiFRI.P3.Digest` to a `StarkWire.Digest32`. -/
def digestToDigest32 (d : Cryptix.CertiFRI.P3.Digest) : Digest32 :=
  ⟨d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7⟩

/-- Boolean check that every entry of a `ByteList` is strictly below `256`. -/
def validBytesBool : ByteList → Bool
  | .nil => true
  | .cons b rest => decide (b < 256) && validBytesBool rest
termination_by structural xs => xs

/-- Boolean check that `xs` lies in the exact domain where `StarkWire.blake3HashBytesWithCv`
matches `Cryptix.CertiFRI.P3.Blake3`: every byte `< 256` and total length `≤ 1024 * 2 ^ 64`. -/
def validBlake3Input (xs : ByteList) : Bool :=
  validBytesBool xs && decide (byteListLen xs ≤ 1024 * 2 ^ 64)

theorem validBytesBool_eq_true_iff (xs : ByteList) :
    validBytesBool xs = true ↔ ValidBytes xs := by
  induction xs with
  | nil => simp [validBytesBool, ValidBytes]
  | cons b rest ih =>
    simp [validBytesBool, ValidBytes, ih]

theorem validBlake3Input_eq_true_iff (xs : ByteList) :
    validBlake3Input xs = true ↔ ValidBytes xs ∧ byteListLen xs ≤ 1024 * 2 ^ 64 := by
  simp [validBlake3Input, validBytesBool_eq_true_iff]

theorem digest32ToP3_digestToDigest32 (d : Cryptix.CertiFRI.P3.Digest) :
    digest32ToP3 (digestToDigest32 d) = d := rfl

theorem digestToDigest32_digest32ToP3 (d : Digest32) :
    digestToDigest32 (digest32ToP3 d) = d := rfl

theorem digest32ToCV_injective {a b : Digest32} (h : digest32ToCV a = digest32ToCV b) : a = b := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := a
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := b
  have hL := congrArg Vector.toList h
  simp only [digest32ToCV, Vector.toList_mk, List.cons.injEq, and_true] at hL
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hL
  rfl

/-- Oracle-parameterized Protocol `v6` keyed transcript batch hash.
Queries `G` on `DomainSep.v6Batch.transcriptInput (byteListToByteArray bytes)` whenever
`validBlake3Input bytes = true`, and falls back to `StarkWire.v6TranscriptBatchHash` otherwise. -/
def v6TranscriptBatchHashG (G : ByteOracleFn) (bytes : ByteList) : Digest32 :=
  if validBlake3Input bytes then
    digestToDigest32
      (G (Cryptix.CertiFRI.P3.DomainSep.v6Batch.transcriptInput (byteListToByteArray bytes)))
  else
    v6TranscriptBatchHash bytes

/-- Oracle-parameterized Protocol `v6` MMCS leaf hash with canonical `< p_GL` word checks.
Queries `G` on `DomainSep.v6Batch.leafInput (byteListToByteArray flat.bytes)` whenever
`validBlake3Input flat.bytes = true`, preserving `flat.ok` identically to
`StarkWire.v6MerkleLeafHashChecked`. -/
def v6MerkleLeafHashCheckedG (G : ByteOracleFn) (rows : U64ListList) : LeafHashResult :=
  let flat := flattenRowsChecked rows
  let h :=
    if validBlake3Input flat.bytes then
      digestToDigest32
        (G (Cryptix.CertiFRI.P3.DomainSep.v6Batch.leafInput (byteListToByteArray flat.bytes)))
    else
      blake3HashBytesWithCv v6MerkleLeafCv (u32Lit 64) flat.bytes
  { ok := flat.ok, digest := digest32ToDigestBytes h }

/-- Oracle-parameterized Protocol `v6` MMCS 2-to-1 compression.
Queries `G` unconditionally on
`DomainSep.v6Batch.nodeInput (digestBytesToP3 a) (digestBytesToP3 b)`. -/
def v6MerkleCompressG (G : ByteOracleFn) (a b : DigestBytes) : DigestBytes :=
  digest32ToDigestBytes
    (digestToDigest32
      (G (Cryptix.CertiFRI.P3.DomainSep.v6Batch.nodeInput (digestBytesToP3 a) (digestBytesToP3 b))))

private theorem v6TranscriptBatchKey_eq_cv :
    Ix.Cert.MultiStark.digestToCV Cryptix.CertiFRI.P3.DomainSep.v6Batch.transcriptKey =
      digest32ToCV v6TranscriptBatchCv := by
  decide +kernel

private theorem v6MerkleLeafKey_eq_cv :
    Ix.Cert.MultiStark.digestToCV Cryptix.CertiFRI.P3.DomainSep.v6Batch.leafKey =
      digest32ToCV v6MerkleLeafCv := by
  decide +kernel

theorem v6TranscriptBatchHashG_keyedDigest (bytes : ByteList) :
    v6TranscriptBatchHashG Cryptix.CertiFRI.P3.Encoding.keyedDigest bytes =
      v6TranscriptBatchHash bytes := by
  unfold v6TranscriptBatchHashG
  cases hv : validBlake3Input bytes with
  | false => rfl
  | true =>
    obtain ⟨hvb, hlen⟩ := (validBlake3Input_eq_true_iff bytes).mp hv
    simp only [↓reduceIte]
    apply digest32ToCV_injective
    change Ix.Cert.MultiStark.digestToCV
        (Cryptix.CertiFRI.P3.Encoding.keyedDigest
          (Cryptix.CertiFRI.P3.DomainSep.v6Batch.transcriptInput (byteListToByteArray bytes))) = _
    unfold Cryptix.CertiFRI.P3.Encoding.keyedDigest Cryptix.CertiFRI.P3.DomainSep.transcriptInput
    rw [Ix.Cert.MultiStark.hashBlocksWith_bytesBlock_eq_digestCVWith, v6TranscriptBatchKey_eq_cv]
    symm
    unfold v6TranscriptBatchHash
    have hlit64 : ∀ h, u32Lit 64 h = (64 : UInt32) := fun _ => rfl
    rw [show Cryptix.CertiFRI.P3.Blake3.flagDeriveKeyMaterial = (64 : UInt32) from rfl]
    simpa only [hlit64, byteListToByteArray, List.toList_toArray] using
      blake3HashBytesWithCv_eq_multiStarkDigestCVWith v6TranscriptBatchCv 64
        ⟨by decide, by decide⟩ hvb hlen

theorem v6MerkleLeafHashCheckedG_keyedDigest (rows : U64ListList) :
    v6MerkleLeafHashCheckedG Cryptix.CertiFRI.P3.Encoding.keyedDigest rows =
      v6MerkleLeafHashChecked rows := by
  unfold v6MerkleLeafHashCheckedG v6MerkleLeafHashChecked
  dsimp only
  cases hv : validBlake3Input (flattenRowsChecked rows).bytes with
  | false => rfl
  | true =>
    obtain ⟨hvb, hlen⟩ := (validBlake3Input_eq_true_iff _).mp hv
    simp only [↓reduceIte, LeafHashResult.mk.injEq, true_and]
    apply congrArg digest32ToDigestBytes
    apply digest32ToCV_injective
    change Ix.Cert.MultiStark.digestToCV
        (Cryptix.CertiFRI.P3.Encoding.keyedDigest
          (Cryptix.CertiFRI.P3.DomainSep.v6Batch.leafInput
            (byteListToByteArray (flattenRowsChecked rows).bytes))) = _
    unfold Cryptix.CertiFRI.P3.Encoding.keyedDigest Cryptix.CertiFRI.P3.DomainSep.leafInput
    rw [Ix.Cert.MultiStark.hashBlocksWith_bytesBlock_eq_digestCVWith, v6MerkleLeafKey_eq_cv]
    symm
    have hlit64 : ∀ h, u32Lit 64 h = (64 : UInt32) := fun _ => rfl
    rw [show Cryptix.CertiFRI.P3.Blake3.flagDeriveKeyMaterial = (64 : UInt32) from rfl]
    simpa only [hlit64, byteListToByteArray, List.toList_toArray] using
      blake3HashBytesWithCv_eq_multiStarkDigestCVWith v6MerkleLeafCv 64
        ⟨by decide, by decide⟩ hvb hlen

private theorem u32OfBytes_of_toNat (w : UInt32) :
    u32OfBytes (w.toNat % 256) (w.toNat / 256 % 256) (w.toNat / 256 / 256 % 256)
      (w.toNat / 256 / 256 / 256) = w := by
  have hw := w.toNat_lt
  apply UInt32.toNat_inj.mp
  simp only [u32OfBytes, u32OfNatMod_eq, UInt32.toNat_ofNat']
  omega

private theorem digestBytesToP3_digest32ToDigestBytes (d : Cryptix.CertiFRI.P3.Digest) :
    digestBytesToP3 (digest32ToDigestBytes (digestToDigest32 d)) = d := by
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩ := d
  simp only [digestBytesToP3, digest32ToDigestBytes, digestToDigest32, u64LoU32, u64HiU32,
    u64OfTwoU32, u32OfBytes_of_toNat]

private theorem u64Bytes_eq_of_u8List {a b : U64Bytes} (ha : ValidU64Bytes a) (hb : ValidU64Bytes b)
    (h : [UInt8.ofNat a.b0, UInt8.ofNat a.b1, UInt8.ofNat a.b2, UInt8.ofNat a.b3,
          UInt8.ofNat a.b4, UInt8.ofNat a.b5, UInt8.ofNat a.b6, UInt8.ofNat a.b7] =
         [UInt8.ofNat b.b0, UInt8.ofNat b.b1, UInt8.ofNat b.b2, UInt8.ofNat b.b3,
          UInt8.ofNat b.b4, UInt8.ofNat b.b5, UInt8.ofNat b.b6, UInt8.ofNat b.b7]) :
    a = b := by
  have hbyte : ∀ {x y : Nat}, x < 256 → y < 256 → UInt8.ofNat x = UInt8.ofNat y → x = y := by
    intro x y hx hy heq
    have := congrArg UInt8.toNat heq
    simp only [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
    exact this
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := a
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := b
  obtain ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩ := ha
  obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := hb
  simp only [List.cons.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  simp only [U64Bytes.mk.injEq]
  exact ⟨hbyte ha0 hb0 h0, hbyte ha1 hb1 h1, hbyte ha2 hb2 h2, hbyte ha3 hb3 h3,
         hbyte ha4 hb4 h4, hbyte ha5 hb5 h5, hbyte ha6 hb6 h6, hbyte ha7 hb7 h7⟩

private theorem digestBytes_eq_of_u8List {a b : DigestBytes}
    (ha : ValidDigestBytes a) (hb : ValidDigestBytes b)
    (h : digestBytesToUInt8List a = digestBytesToUInt8List b) : a = b := by
  obtain ⟨ad0, ad1, ad2, ad3⟩ := a
  obtain ⟨bd0, bd1, bd2, bd3⟩ := b
  simp only [digestBytesToUInt8List, digestBytesOnto, u64BytesOnto, byteListToUInt8List,
    List.cons.injEq, and_true] at h
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7,
          c8, c9, c10, c11, c12, c13, c14, c15,
          c16, c17, c18, c19, c20, c21, c22, c23,
          c24, c25, c26, c27, c28, c29, c30, c31⟩ := h
  simp only [DigestBytes.mk.injEq]
  refine ⟨u64Bytes_eq_of_u8List ha.1 hb.1 (by simp [c0, c1, c2, c3, c4, c5, c6, c7]),
          u64Bytes_eq_of_u8List ha.2.1 hb.2.1 (by simp [c8, c9, c10, c11, c12, c13, c14, c15]),
          u64Bytes_eq_of_u8List ha.2.2.1 hb.2.2.1 (by simp [c16, c17, c18, c19, c20, c21, c22, c23]),
          u64Bytes_eq_of_u8List ha.2.2.2 hb.2.2.2 (by simp [c24, c25, c26, c27, c28, c29, c30, c31])⟩

private theorem v6MerkleCompress_eq_canon (a b : DigestBytes) :
    v6MerkleCompress a b =
      v6MerkleCompress
        (digest32ToDigestBytes (digestToDigest32 (digestBytesToP3 a)))
        (digest32ToDigestBytes (digestToDigest32 (digestBytesToP3 b))) := by
  have hlo (x : DigestBytes) :
      u64LoU32 (digest32ToDigestBytes (digestToDigest32 (digestBytesToP3 x))).d0 = u64LoU32 x.d0 ∧
      u64HiU32 (digest32ToDigestBytes (digestToDigest32 (digestBytesToP3 x))).d0 = u64HiU32 x.d0 ∧
      u64LoU32 (digest32ToDigestBytes (digestToDigest32 (digestBytesToP3 x))).d1 = u64LoU32 x.d1 ∧
      u64HiU32 (digest32ToDigestBytes (digestToDigest32 (digestBytesToP3 x))).d1 = u64HiU32 x.d1 ∧
      u64LoU32 (digest32ToDigestBytes (digestToDigest32 (digestBytesToP3 x))).d2 = u64LoU32 x.d2 ∧
      u64HiU32 (digest32ToDigestBytes (digestToDigest32 (digestBytesToP3 x))).d2 = u64HiU32 x.d2 ∧
      u64LoU32 (digest32ToDigestBytes (digestToDigest32 (digestBytesToP3 x))).d3 = u64LoU32 x.d3 ∧
      u64HiU32 (digest32ToDigestBytes (digestToDigest32 (digestBytesToP3 x))).d3 = u64HiU32 x.d3 := by
    have h := digestBytesToP3_digest32ToDigestBytes (digestBytesToP3 x)
    simp only [digestBytesToP3, Cryptix.CertiFRI.P3.Digest.mk.injEq] at h
    exact h
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := hlo a
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := hlo b
  unfold v6MerkleCompress
  rw [a0, a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, b4, b5, b6, b7]

theorem v6MerkleCompressG_keyedDigest (a b : DigestBytes) :
    v6MerkleCompressG Cryptix.CertiFRI.P3.Encoding.keyedDigest a b = v6MerkleCompress a b := by
  rw [v6MerkleCompress_eq_canon a b]
  set ca := digest32ToDigestBytes (digestToDigest32 (digestBytesToP3 a))
  set cb := digest32ToDigestBytes (digestToDigest32 (digestBytesToP3 b))
  have hva : ValidDigestBytes ca := validDigestBytes_digest32ToDigestBytes _
  have hvb : ValidDigestBytes cb := validDigestBytes_digest32ToDigestBytes _
  obtain ⟨hvc, -, hbytes⟩ := v6MerkleCompress_eq_p3 hva hvb
  rw [digestBytesToP3_digest32ToDigestBytes, digestBytesToP3_digest32ToDigestBytes] at hbytes
  unfold v6MerkleCompressG
  rw [← Cryptix.CertiFRI.P3.Encoding.baseHasherSep_compress .v6Batch]
  apply digestBytes_eq_of_u8List (validDigestBytes_digest32ToDigestBytes _) hvc
  rw [hbytes]
  unfold digestBytesToUInt8List
  rw [digest32ToDigestBytes_toUInt8List, byteListToUInt8List, List.append_nil,
      Ix.Cert.MultiStark.digest_toBytes_eq_cvBytes]
  rfl

/-- A keyed input lies in one of the three Protocol `v6` batch-proof domains. -/
def IsV6BatchQuery (k : Cryptix.CertiFRI.P3.DomainSep.KeyedInput) : Prop :=
  (∃ p, k = Cryptix.CertiFRI.P3.DomainSep.v6Batch.transcriptInput p) ∨
  (∃ p, k = Cryptix.CertiFRI.P3.DomainSep.v6Batch.leafInput p) ∨
  (∃ a b, k = Cryptix.CertiFRI.P3.DomainSep.v6Batch.nodeInput a b)

/-- Two byte-level oracles agree on every Protocol `v6` batch-proof keyed input. -/
def AgreeOnV6Batch (G₁ G₂ : ByteOracleFn) : Prop :=
  ∀ k, IsV6BatchQuery k → G₁ k = G₂ k

theorem v6TranscriptBatchHashG_agree {G₁ G₂ : ByteOracleFn} {bytes : ByteList}
    (h : validBlake3Input bytes = true →
      G₁ (Cryptix.CertiFRI.P3.DomainSep.v6Batch.transcriptInput (byteListToByteArray bytes)) =
      G₂ (Cryptix.CertiFRI.P3.DomainSep.v6Batch.transcriptInput (byteListToByteArray bytes))) :
    v6TranscriptBatchHashG G₁ bytes = v6TranscriptBatchHashG G₂ bytes := by
  unfold v6TranscriptBatchHashG
  cases hv : validBlake3Input bytes with
  | false => rfl
  | true => simp only [↓reduceIte, h hv]

theorem v6MerkleLeafHashCheckedG_agree {G₁ G₂ : ByteOracleFn} {rows : U64ListList}
    (h : validBlake3Input (flattenRowsChecked rows).bytes = true →
      G₁ (Cryptix.CertiFRI.P3.DomainSep.v6Batch.leafInput
            (byteListToByteArray (flattenRowsChecked rows).bytes)) =
      G₂ (Cryptix.CertiFRI.P3.DomainSep.v6Batch.leafInput
            (byteListToByteArray (flattenRowsChecked rows).bytes))) :
    v6MerkleLeafHashCheckedG G₁ rows = v6MerkleLeafHashCheckedG G₂ rows := by
  unfold v6MerkleLeafHashCheckedG
  dsimp only
  cases hv : validBlake3Input (flattenRowsChecked rows).bytes with
  | false => rfl
  | true => simp only [↓reduceIte, h hv]

theorem v6MerkleCompressG_agree {G₁ G₂ : ByteOracleFn} {a b : DigestBytes}
    (h : G₁ (Cryptix.CertiFRI.P3.DomainSep.v6Batch.nodeInput (digestBytesToP3 a) (digestBytesToP3 b)) =
         G₂ (Cryptix.CertiFRI.P3.DomainSep.v6Batch.nodeInput (digestBytesToP3 a) (digestBytesToP3 b))) :
    v6MerkleCompressG G₁ a b = v6MerkleCompressG G₂ a b := by
  unfold v6MerkleCompressG
  rw [h]

theorem v6TranscriptBatchHashG_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂)
    (bytes : ByteList) :
    v6TranscriptBatchHashG G₁ bytes = v6TranscriptBatchHashG G₂ bytes :=
  v6TranscriptBatchHashG_agree fun _ => hG _ (Or.inl ⟨_, rfl⟩)

theorem v6MerkleLeafHashCheckedG_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂)
    (rows : U64ListList) :
    v6MerkleLeafHashCheckedG G₁ rows = v6MerkleLeafHashCheckedG G₂ rows :=
  v6MerkleLeafHashCheckedG_agree fun _ => hG _ (Or.inr (Or.inl ⟨_, rfl⟩))

theorem v6MerkleCompressG_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂)
    (a b : DigestBytes) :
    v6MerkleCompressG G₁ a b = v6MerkleCompressG G₂ a b :=
  v6MerkleCompressG_agree (hG _ (Or.inr (Or.inr ⟨_, _, rfl⟩)))

/-! ## Section 2: Transcript Mirror (`CompressWrapPure`, 7 definitions) -/

/-- Oracle-parameterized `CompressWrapPure.chSample8`. -/
def chSample8G (G : ByteOracleFn) (st : ChallengerState) : SampleU64Out :=
  match st.output with
  | .nil =>
    let h := v6TranscriptBatchHashG G st.input
    let fwd := digest32Onto h .nil
    let rev := byteListRevOnto fwd .nil
    let popped := pop8Bytes rev
    { word := popped.word, state := { input := fwd, output := popped.state.output } }
  | .cons _ _ =>
    let popped := pop8Bytes st.output
    { word := popped.word, state := { input := st.input, output := popped.state.output } }

/-- Oracle-parameterized `CompressWrapPure.chSampleGlFuel`. -/
def chSampleGlFuelG (G : ByteOracleFn) (fuel : Nat) (st : ChallengerState) : SampleGlOut :=
  match fuel with
  | 0 => { ok := 0, raw := u64Zero, val := 0, state := st }
  | fuel' + 1 =>
    let s := chSample8G G st
    if glLtPBytes s.word == 1 then
      { ok := 1, raw := s.word, val := glValBytes s.word, state := s.state }
    else
      chSampleGlFuelG G fuel' s.state
termination_by structural fuel

/-- Oracle-parameterized `CompressWrapPure.chSampleGl`. -/
def chSampleGlG (G : ByteOracleFn) (st : ChallengerState) : SampleGlOut :=
  chSampleGlFuelG G 64 st

/-- Oracle-parameterized `CompressWrapPure.chSampleExt`. -/
def chSampleExtG (G : ByteOracleFn) (st : ChallengerState) : SampleExtOut :=
  let s0 := chSampleGlG G st
  if s0.ok == 0 then { ok := 0, r0 := u64Zero, r1 := u64Zero, r2 := u64Zero, val := extZero, state := st }
  else
    let s1 := chSampleGlG G s0.state
    if s1.ok == 0 then { ok := 0, r0 := u64Zero, r1 := u64Zero, r2 := u64Zero, val := extZero, state := st }
    else
      let s2 := chSampleGlG G s1.state
      if s2.ok == 0 then { ok := 0, r0 := u64Zero, r1 := u64Zero, r2 := u64Zero, val := extZero, state := st }
      else
        { ok := 1
          r0 := s0.raw, r1 := s1.raw, r2 := s2.raw
          val := { c0 := s0.val, c1 := s1.val, c2 := s2.val }
          state := s2.state }

/-- Oracle-parameterized `CompressWrapPure.chSampleBits`. -/
def chSampleBitsG (G : ByteOracleFn) (st : ChallengerState) (n : Nat) : SampleBitsOut :=
  let s := chSample8G G st
  let bits :=
    byteBitsOnto s.word.b0
      (byteBitsOnto s.word.b1
        (byteBitsOnto s.word.b2
          (byteBitsOnto s.word.b3 .nil)))
  { bits := takeBits bits n, state := s.state }

/-- Oracle-parameterized `CompressWrapPure.batchFiatShamir`. -/
def batchFiatShamirG (G : ByteOracleFn) (tlimbs : U64List) (prep : DigestBytesList)
    (headers : ShardHeaderList) (messages : BatchMessageList) : BatchFsOut :=
  let inp0 := messagesOnto messages .nil
  let inp1 := headersOnto headers inp0
  let inp2 := countOnto (shardHeaderListLen headers) inp1
  let inp3 := capOnto prep inp2
  let inp4 := u64ListOnto tlimbs inp3
  let inp5 := v6SeedTagOnto inp4
  let sl := chSampleExtG G { input := inp5, output := .nil }
  if sl.ok == 0 then { ok := 0, lch := extZero, fch := extZero, input := .nil }
  else
    let inp6 := byteListAppend sl.state.input
      (u64BytesOnto sl.r0 (u64BytesOnto sl.r1 (u64BytesOnto sl.r2 .nil)))
    let sf := chSampleExtG G { input := inp6, output := .nil }
    if sf.ok == 0 then { ok := 0, lch := extZero, fch := extZero, input := .nil }
    else
      let inp7 := byteListAppend sf.state.input
        (u64BytesOnto sf.r0 (u64BytesOnto sf.r1 (u64BytesOnto sf.r2 .nil)))
      { ok := 1, lch := sl.val, fch := sf.val, input := inp7 }

/-- Oracle-parameterized `CompressWrapPure.shardFiatShamir`. -/
def shardFiatShamirG (G : ByteOracleFn) (input : ByteList) (shard : Nat) (s2 q : DigestBytesList)
    (accs : ExtGlList) : ShardFsOut :=
  let inp1 := snocU64 input (u64BytesOfU32 shard)
  let inp2 := snocCap inp1 s2
  let inp3 := byteListAppend inp2 (accsOnto accs .nil)
  let sa := chSampleExtG G { input := inp3, output := .nil }
  if sa.ok == 0 then { ok := 0, alpha := extZero, zeta := extZero, postZetaInput := .nil }
  else
    let inp4 := snocCap sa.state.input q
    let sz := chSampleExtG G { input := inp4, output := .nil }
    if sz.ok == 0 then { ok := 0, alpha := extZero, zeta := extZero, postZetaInput := .nil }
    else
      { ok := 1, alpha := sa.val, zeta := sz.val, postZetaInput := sz.state.input }

theorem chSample8G_keyedDigest (st : ChallengerState) :
    chSample8G Cryptix.CertiFRI.P3.Encoding.keyedDigest st = chSample8 st := by
  unfold chSample8G chSample8
  cases st.output with
  | nil => simp only [v6TranscriptBatchHashG_keyedDigest]
  | cons _ _ => rfl

theorem chSample8G_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂)
    (st : ChallengerState) :
    chSample8G G₁ st = chSample8G G₂ st := by
  unfold chSample8G
  cases st.output with
  | nil => simp only [v6TranscriptBatchHashG_congr hG]
  | cons _ _ => rfl

theorem chSampleGlFuelG_keyedDigest (fuel : Nat) (st : ChallengerState) :
    chSampleGlFuelG Cryptix.CertiFRI.P3.Encoding.keyedDigest fuel st = chSampleGlFuel fuel st := by
  induction fuel generalizing st with
  | zero => rfl
  | succ fuel' ih =>
    unfold chSampleGlFuelG chSampleGlFuel
    simp only [chSample8G_keyedDigest, ih]

theorem chSampleGlFuelG_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂)
    (fuel : Nat) (st : ChallengerState) :
    chSampleGlFuelG G₁ fuel st = chSampleGlFuelG G₂ fuel st := by
  induction fuel generalizing st with
  | zero => rfl
  | succ fuel' ih =>
    unfold chSampleGlFuelG
    simp only [chSample8G_congr hG, ih]

theorem chSampleGlG_keyedDigest (st : ChallengerState) :
    chSampleGlG Cryptix.CertiFRI.P3.Encoding.keyedDigest st = chSampleGl st :=
  chSampleGlFuelG_keyedDigest 64 st

theorem chSampleGlG_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂)
    (st : ChallengerState) :
    chSampleGlG G₁ st = chSampleGlG G₂ st :=
  chSampleGlFuelG_congr hG 64 st

theorem chSampleExtG_keyedDigest (st : ChallengerState) :
    chSampleExtG Cryptix.CertiFRI.P3.Encoding.keyedDigest st = chSampleExt st := by
  unfold chSampleExtG chSampleExt
  simp only [chSampleGlG_keyedDigest]

theorem chSampleExtG_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂)
    (st : ChallengerState) :
    chSampleExtG G₁ st = chSampleExtG G₂ st := by
  unfold chSampleExtG
  simp only [chSampleGlG_congr hG]

theorem chSampleBitsG_keyedDigest (st : ChallengerState) (n : Nat) :
    chSampleBitsG Cryptix.CertiFRI.P3.Encoding.keyedDigest st n = chSampleBits st n := by
  unfold chSampleBitsG chSampleBits
  simp only [chSample8G_keyedDigest]

theorem chSampleBitsG_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂)
    (st : ChallengerState) (n : Nat) :
    chSampleBitsG G₁ st n = chSampleBitsG G₂ st n := by
  unfold chSampleBitsG
  simp only [chSample8G_congr hG]

theorem batchFiatShamirG_keyedDigest (tlimbs : U64List) (prep : DigestBytesList)
    (headers : ShardHeaderList) (messages : BatchMessageList) :
    batchFiatShamirG Cryptix.CertiFRI.P3.Encoding.keyedDigest tlimbs prep headers messages =
      batchFiatShamir tlimbs prep headers messages := by
  unfold batchFiatShamirG batchFiatShamir
  simp only [chSampleExtG_keyedDigest]

theorem batchFiatShamirG_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂)
    (tlimbs : U64List) (prep : DigestBytesList)
    (headers : ShardHeaderList) (messages : BatchMessageList) :
    batchFiatShamirG G₁ tlimbs prep headers messages =
      batchFiatShamirG G₂ tlimbs prep headers messages := by
  unfold batchFiatShamirG
  simp only [chSampleExtG_congr hG]

theorem shardFiatShamirG_keyedDigest (input : ByteList) (shard : Nat) (s2 q : DigestBytesList)
    (accs : ExtGlList) :
    shardFiatShamirG Cryptix.CertiFRI.P3.Encoding.keyedDigest input shard s2 q accs =
      shardFiatShamir input shard s2 q accs := by
  unfold shardFiatShamirG shardFiatShamir
  simp only [chSampleExtG_keyedDigest]

theorem shardFiatShamirG_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂)
    (input : ByteList) (shard : Nat) (s2 q : DigestBytesList) (accs : ExtGlList) :
    shardFiatShamirG G₁ input shard s2 q accs =
      shardFiatShamirG G₂ input shard s2 q accs := by
  unfold shardFiatShamirG
  simp only [chSampleExtG_congr hG]

/-! ## Section 3: Batched MMCS Mirror (`CompressWrapPure`, 7 definitions) -/

/-- Oracle-parameterized `CompressWrapPure.compressOrdered`. -/
def compressOrderedG (G : ByteOracleFn) (bit : Nat) (d s : DigestBytes) : DigestBytes :=
  if bit == 0 then v6MerkleCompressG G d s else v6MerkleCompressG G s d

/-- Oracle-parameterized `CompressWrapPure.leafHashAt`. -/
def leafHashAtG (G : ByteOracleFn) (rows : U64ListList) (lhs : NatList) (target : Nat) :
    LeafHashResult :=
  v6MerkleLeafHashCheckedG G (selectRows rows lhs target)

/-- Oracle-parameterized `CompressWrapPure.injectMaybe`. -/
def injectMaybeG (G : ByteOracleFn) (rows : U64ListList) (lhs : NatList) (lh : Nat)
    (d : DigestBytes) : LeafHashResult :=
  if hasHeight lhs lh == 0 then { ok := 1, digest := d }
  else
    let lhRes := leafHashAtG G rows lhs lh
    { ok := lhRes.ok, digest := v6MerkleCompressG G d lhRes.digest }

/-- Oracle-parameterized `CompressWrapPure.frontierLeaves`. -/
def frontierLeavesG (G : ByteOracleFn) (indices : BitListList) (rows : U64List3) (lhs : NatList)
    (logMax : Nat) : FrontierMergeRes :=
  match indices with
  | .nil =>
    match rows with
    | .nil => { ok := 1, nodes := .nil }
    | .cons _ _ => { ok := 0, nodes := .nil }
  | .cons bits irest =>
    match rows with
    | .nil => { ok := 0, nodes := .nil }
    | .cons r rrest =>
      let d := leafHashAtG G r lhs logMax
      let tail := frontierLeavesG G irest rrest lhs logMax
      let ok := if d.ok == 1 && tail.ok == 1 then 1 else 0
      { ok := ok
        nodes := .cons { idx := bitsToNum bits, bits := bits, rows := r, digest := d.digest } tail.nodes }
termination_by structural indices

/-- Oracle-parameterized `CompressWrapPure.frontierLevelFuel`. -/
def frontierLevelFuelG (G : ByteOracleFn) (fuel : Nat) (nodes : FrontierList)
    (proof : DigestBytesList) (lhs : NatList) (nextLh : Nat) : FrontierFoldRes :=
  match fuel with
  | 0 => { ok := 0, nodes := nodes, proof := proof }
  | fuel' + 1 =>
    match nodes with
    | .nil => { ok := 1, nodes := .nil, proof := proof }
    | .cons a rest =>
      match a.bits with
      | .nil => { ok := 0, nodes := .nil, proof := proof }
      | .cons abit aParentBits =>
        let aParent := bitsToNum aParentBits
        match rest with
        | .cons b brest =>
          match b.bits with
          | .nil => { ok := 0, nodes := .nil, proof := proof }
          | .cons _ bParentBits =>
            let bParent := bitsToNum bParentBits
            if aParent == bParent then
              let sameOk := assertSameClaims (selectRowsLe a.rows lhs nextLh) (selectRowsLe b.rows lhs nextLh)
              let merged := injectMaybeG G a.rows lhs nextLh (v6MerkleCompressG G a.digest b.digest)
              let tail := frontierLevelFuelG G fuel' brest proof lhs nextLh
              let ok := if sameOk == 1 && merged.ok == 1 && tail.ok == 1 then 1 else 0
              { ok := ok
                nodes := .cons { idx := aParent, bits := aParentBits, rows := a.rows, digest := merged.digest } tail.nodes
                proof := tail.proof }
            else
              match proof with
              | .nil => { ok := 0, nodes := .nil, proof := .nil }
              | .cons sib prest =>
                let merged := injectMaybeG G a.rows lhs nextLh (compressOrderedG G abit a.digest sib)
                let tail := frontierLevelFuelG G fuel' rest prest lhs nextLh
                let ok := if merged.ok == 1 && tail.ok == 1 then 1 else 0
                { ok := ok
                  nodes := .cons { idx := aParent, bits := aParentBits, rows := a.rows, digest := merged.digest } tail.nodes
                  proof := tail.proof }
        | .nil =>
          match proof with
          | .nil => { ok := 0, nodes := .nil, proof := .nil }
          | .cons sib prest =>
            let merged := injectMaybeG G a.rows lhs nextLh (compressOrderedG G abit a.digest sib)
            { ok := merged.ok
              nodes := .cons { idx := aParent, bits := aParentBits, rows := a.rows, digest := merged.digest } .nil
              proof := prest }
termination_by structural fuel

/-- Oracle-parameterized `CompressWrapPure.frontierFold`. -/
def frontierFoldG (G : ByteOracleFn) (nodes : FrontierList) (proof : DigestBytesList)
    (lhs : NatList) : Nat → FrontierFoldRes
  | 0 => { ok := 1, nodes := nodes, proof := proof }
  | levels + 1 =>
    let step := frontierLevelFuelG G (frontierLen nodes + 1) nodes proof lhs levels
    if step.ok == 0 then { ok := 0, nodes := .nil, proof := .nil }
    else frontierFoldG G step.nodes step.proof lhs levels
termination_by structural levels => levels

/-- Oracle-parameterized `CompressWrapPure.mmcsVerifyMulti`. -/
def mmcsVerifyMultiG (G : ByteOracleFn) (cap : DigestBytesList) (rows : U64List3) (lhs : NatList)
    (indices : BitListList) (proof : DigestBytesList) (logMax : Nat) : Nat :=
  if u64List3Len rows != bitListListLen indices then 0
  else
    let leavesRes := frontierLeavesG G indices rows lhs logMax
    if leavesRes.ok == 0 then 0
    else
      let sortedRes := frontierSortFuel (frontierLen leavesRes.nodes + 2) leavesRes.nodes
      if sortedRes.ok == 0 then 0
      else
        let foldRes := frontierFoldG G sortedRes.nodes proof lhs logMax
        if foldRes.ok == 0 then 0
        else
          match foldRes.proof with
          | .cons _ _ => 0
          | .nil =>
            match foldRes.nodes with
            | .nil => 0
            | .cons root noMore =>
              match noMore with
              | .cons _ _ => 0
              | .nil =>
                if root.idx != 0 then 0
                else
                  match cap with
                  | .nil => 0
                  | .cons expected capRest =>
                    match capRest with
                    | .cons _ _ => 0
                    | .nil => digestBytesEq expected root.digest

theorem compressOrderedG_keyedDigest (bit : Nat) (d s : DigestBytes) :
    compressOrderedG Cryptix.CertiFRI.P3.Encoding.keyedDigest bit d s = compressOrdered bit d s := by
  unfold compressOrderedG compressOrdered
  simp only [v6MerkleCompressG_keyedDigest]

theorem compressOrderedG_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂)
    (bit : Nat) (d s : DigestBytes) :
    compressOrderedG G₁ bit d s = compressOrderedG G₂ bit d s := by
  unfold compressOrderedG
  simp only [v6MerkleCompressG_congr hG]

theorem leafHashAtG_keyedDigest (rows : U64ListList) (lhs : NatList) (target : Nat) :
    leafHashAtG Cryptix.CertiFRI.P3.Encoding.keyedDigest rows lhs target = leafHashAt rows lhs target :=
  v6MerkleLeafHashCheckedG_keyedDigest (selectRows rows lhs target)

theorem leafHashAtG_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂)
    (rows : U64ListList) (lhs : NatList) (target : Nat) :
    leafHashAtG G₁ rows lhs target = leafHashAtG G₂ rows lhs target :=
  v6MerkleLeafHashCheckedG_congr hG (selectRows rows lhs target)

theorem injectMaybeG_keyedDigest (rows : U64ListList) (lhs : NatList) (lh : Nat)
    (d : DigestBytes) :
    injectMaybeG Cryptix.CertiFRI.P3.Encoding.keyedDigest rows lhs lh d = injectMaybe rows lhs lh d := by
  unfold injectMaybeG injectMaybe
  simp only [leafHashAtG_keyedDigest, v6MerkleCompressG_keyedDigest]

theorem injectMaybeG_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂)
    (rows : U64ListList) (lhs : NatList) (lh : Nat) (d : DigestBytes) :
    injectMaybeG G₁ rows lhs lh d = injectMaybeG G₂ rows lhs lh d := by
  unfold injectMaybeG
  simp only [leafHashAtG_congr hG, v6MerkleCompressG_congr hG]

theorem frontierLeavesG_keyedDigest (indices : BitListList) (rows : U64List3) (lhs : NatList)
    (logMax : Nat) :
    frontierLeavesG Cryptix.CertiFRI.P3.Encoding.keyedDigest indices rows lhs logMax =
      frontierLeaves indices rows lhs logMax := by
  induction indices generalizing rows with
  | nil => rfl
  | cons bits irest ih =>
    cases rows with
    | nil => rfl
    | cons r rrest =>
      unfold frontierLeavesG frontierLeaves
      simp only [leafHashAtG_keyedDigest, ih]

theorem frontierLeavesG_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂)
    (indices : BitListList) (rows : U64List3) (lhs : NatList) (logMax : Nat) :
    frontierLeavesG G₁ indices rows lhs logMax = frontierLeavesG G₂ indices rows lhs logMax := by
  induction indices generalizing rows with
  | nil => rfl
  | cons bits irest ih =>
    cases rows with
    | nil => rfl
    | cons r rrest =>
      unfold frontierLeavesG
      simp only [leafHashAtG_congr hG, ih]

theorem frontierLevelFuelG_keyedDigest (fuel : Nat) (nodes : FrontierList)
    (proof : DigestBytesList) (lhs : NatList) (nextLh : Nat) :
    frontierLevelFuelG Cryptix.CertiFRI.P3.Encoding.keyedDigest fuel nodes proof lhs nextLh =
      frontierLevelFuel fuel nodes proof lhs nextLh := by
  induction fuel generalizing nodes proof with
  | zero => rfl
  | succ fuel' ih =>
    cases nodes with
    | nil => rfl
    | cons a rest =>
      cases hab : a.bits with
      | nil => simp [frontierLevelFuelG, frontierLevelFuel, hab]
      | cons abit aParentBits =>
        cases rest with
        | nil =>
          cases proof <;> simp only [frontierLevelFuelG, frontierLevelFuel, hab,
            compressOrderedG_keyedDigest, injectMaybeG_keyedDigest]
        | cons b brest =>
          cases hbb : b.bits with
          | nil => simp [frontierLevelFuelG, frontierLevelFuel, hab, hbb]
          | cons bbit bParentBits =>
            cases proof <;> simp only [frontierLevelFuelG, frontierLevelFuel, hab, hbb,
              v6MerkleCompressG_keyedDigest, compressOrderedG_keyedDigest,
              injectMaybeG_keyedDigest, ih]

theorem frontierLevelFuelG_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂)
    (fuel : Nat) (nodes : FrontierList) (proof : DigestBytesList) (lhs : NatList) (nextLh : Nat) :
    frontierLevelFuelG G₁ fuel nodes proof lhs nextLh =
      frontierLevelFuelG G₂ fuel nodes proof lhs nextLh := by
  induction fuel generalizing nodes proof with
  | zero => rfl
  | succ fuel' ih =>
    cases nodes with
    | nil => rfl
    | cons a rest =>
      unfold frontierLevelFuelG
      simp only [v6MerkleCompressG_congr hG, compressOrderedG_congr hG,
        injectMaybeG_congr hG, ih]

theorem frontierFoldG_keyedDigest (nodes : FrontierList) (proof : DigestBytesList)
    (lhs : NatList) (levels : Nat) :
    frontierFoldG Cryptix.CertiFRI.P3.Encoding.keyedDigest nodes proof lhs levels =
      frontierFold nodes proof lhs levels := by
  induction levels generalizing nodes proof with
  | zero => rfl
  | succ levels' ih =>
    unfold frontierFoldG frontierFold
    simp only [frontierLevelFuelG_keyedDigest, ih]

theorem frontierFoldG_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂)
    (nodes : FrontierList) (proof : DigestBytesList) (lhs : NatList) (levels : Nat) :
    frontierFoldG G₁ nodes proof lhs levels = frontierFoldG G₂ nodes proof lhs levels := by
  induction levels generalizing nodes proof with
  | zero => rfl
  | succ levels' ih =>
    unfold frontierFoldG
    simp only [frontierLevelFuelG_congr hG, ih]

theorem mmcsVerifyMultiG_keyedDigest (cap : DigestBytesList) (rows : U64List3) (lhs : NatList)
    (indices : BitListList) (proof : DigestBytesList) (logMax : Nat) :
    mmcsVerifyMultiG Cryptix.CertiFRI.P3.Encoding.keyedDigest cap rows lhs indices proof logMax =
      mmcsVerifyMulti cap rows lhs indices proof logMax := by
  unfold mmcsVerifyMultiG mmcsVerifyMulti
  simp only [frontierLeavesG_keyedDigest, frontierFoldG_keyedDigest]
  rfl

theorem mmcsVerifyMultiG_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂)
    (cap : DigestBytesList) (rows : U64List3) (lhs : NatList)
    (indices : BitListList) (proof : DigestBytesList) (logMax : Nat) :
    mmcsVerifyMultiG G₁ cap rows lhs indices proof logMax =
      mmcsVerifyMultiG G₂ cap rows lhs indices proof logMax := by
  unfold mmcsVerifyMultiG
  simp only [frontierLeavesG_congr hG, frontierFoldG_congr hG]

/-! ## Section 4: PCS / Multi-Arity FRI Mirror (`CompressWrapPure`, 6 definitions) -/

/-- Oracle-parameterized `CompressWrapPure.sampleExtN`. -/
def sampleExtNG (G : ByteOracleFn) (st : ChallengerState) : Nat → SampleExtNOut
  | 0 => { ok := 1, vals := .nil, state := st }
  | n + 1 =>
    let s := chSampleExtG G st
    if s.ok == 0 then { ok := 0, vals := .nil, state := st }
    else
      let t := sampleExtNG G s.state n
      { ok := t.ok, vals := .cons s.val t.vals, state := t.state }
termination_by structural n => n

/-- Oracle-parameterized `CompressWrapPure.pcsCheckWitness`. -/
def pcsCheckWitnessG (G : ByteOracleFn) (input : ByteList) (witness : U64Bytes) (bits : Nat) :
    PowCheckOut :=
  if glLtPBytes witness == 0 then { ok := 0, state := { input := .nil, output := .nil } }
  else if bits == 0 then
    if u64BytesEq witness u64Zero == 0 then { ok := 0, state := { input := .nil, output := .nil } }
    else { ok := 1, state := { input := input, output := .nil } }
  else
    let s := chSampleBitsG G { input := snocU64 input witness, output := .nil } bits
    let ok := if bitsToNum s.bits == 0 then 1 else 0
    { ok := ok, state := s.state }

/-- Oracle-parameterized `CompressWrapPure.pcsBetas`. -/
def pcsBetasG (G : ByteOracleFn) (input : ByteList) (comms : MerkleCapList) (witnesses : U64List)
    (bits : Nat) : SampleExtNOut :=
  match comms with
  | .nil =>
    match witnesses with
    | .nil => { ok := 1, vals := .nil, state := { input := input, output := .nil } }
    | .cons _ _ => { ok := 0, vals := .nil, state := { input := .nil, output := .nil } }
  | .cons c rest =>
    match witnesses with
    | .nil => { ok := 0, vals := .nil, state := { input := .nil, output := .nil } }
    | .cons w wrest =>
      let pw := pcsCheckWitnessG G (snocCap input c) w bits
      if pw.ok == 0 then { ok := 0, vals := .nil, state := { input := .nil, output := .nil } }
      else
        let sb := chSampleExtG G pw.state
        if sb.ok == 0 then { ok := 0, vals := .nil, state := { input := .nil, output := .nil } }
        else
          let tail := pcsBetasG G sb.state.input rest wrest bits
          { ok := tail.ok, vals := .cons sb.val tail.vals, state := tail.state }
termination_by structural comms

/-- Oracle-parameterized `CompressWrapPure.sampleQueryIndices`. -/
def sampleQueryIndicesG (G : ByteOracleFn) (st : ChallengerState) (n logGmax : Nat) :
    BitListList :=
  match n with
  | 0 => .nil
  | n' + 1 =>
    let s := chSampleBitsG G st logGmax
    .cons s.bits (sampleQueryIndicesG G s.state n' logGmax)
termination_by structural n

/-- Oracle-parameterized `CompressWrapPure.verifyCommitMulti`. -/
def verifyCommitMultiG (G : ByteOracleFn) (steps : CommitPhaseMultiStepList)
    (comms : MerkleCapList) (allRows : U64List3) (indices : BitListList)
    (logCur maxLogArity : Nat) : Nat :=
  match steps with
  | .nil => match comms with | .nil => 1 | .cons _ _ => 0
  | .cons st srest =>
    match comms with
    | .nil => 0
    | .cons c crest =>
      let la := st.logArity
      if la == 0 || la > maxLogArity || logCur < la then 0
      else if extGlListListLen st.siblingValues != bitListListLen indices then 0
      else
        let nextIndices := dropIndexBits indices la
        let lh := logCur - la
        let peeled := peelRoundRows allRows
        if peeled.ok == 0 then 0
        else if mmcsVerifyMultiG G c peeled.roundRows (.cons lh .nil) nextIndices st.openingProof lh == 0 then 0
        else verifyCommitMultiG G srest crest peeled.remRows nextIndices lh maxLogArity
termination_by structural steps

/-- Oracle-parameterized `CompressWrapPure.pcsFriVerify` (covers both binary and multi-arity
`maxLogArity ∈ {1, 2, 3}`, arbitrary `logFinalPolyLen`, and pinned/unpinned modes). -/
def pcsFriVerifyG (G : ByteOracleFn) (postZetaInput : ByteList) (stage1 stage2 qOpened : OpenedRound)
    (prepOpt : PreprocessedOpt) (opening : FriProof)
    (s1c s2c qc prepCommit : DigestBytesList) (prepIndices : OptIdxList)
    (logDegrees : NatList) (zeta : ExtGl)
    (logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits : Nat)
    (pinning : Nat) (z0 : ExtGl) : Nat :=
  let numRounds := merkleCapListLen opening.commitPhaseCommits
  let prepCnt := match prepOpt with | .noPreprocessed => 0 | .somePreprocessed _ => 1
  if u64ListLen opening.commitPowWitnesses != numRounds then 0
  else if batchOpeningListLen opening.inputOpenings != 3 + prepCnt then 0
  else if commitStepListLen opening.commitPhaseOpenings != numRounds then 0
  else if extGlListLen opening.finalPoly != pow2NatSmall logFinalPolyLen then 0
  else
    let obs := roundOnto stage1 (roundOnto stage2 (roundOnto qOpened (prepOnto prepOpt .nil)))
    let inp0 := byteListAppend postZetaInput obs
    let distinctHs := collectHeightsDesc logDegrees logBlowup .nil
    let maxW0 := roundMaxWidth stage1 0
    let maxW1 := roundMaxWidth stage2 maxW0
    let maxW2 := roundMaxWidth qOpened maxW1
    let maxW := match prepOpt with
      | .noPreprocessed => maxW2
      | .somePreprocessed pr => roundMaxWidth pr maxW2
    let maxOpen := maxOpeningsAcrossHeights distinctHs logBlowup logDegrees prepOpt prepIndices pinning 0
    let kCol := tensorNumChallenges maxW
    let kOpen := tensorNumChallenges maxOpen
    if kCol + kOpen ≥ 33 then 0 else
    let colRes := sampleExtNG G { input := inp0, output := .nil } kCol
    if colRes.ok == 0 then 0 else
    let openRes := sampleExtNG G colRes.state kOpen
    if openRes.ok == 0 then 0 else
    let colWeights := tensorWeights colRes.vals maxW
    let openWeights := tensorWeights openRes.vals maxOpen
    let betaRes := pcsBetasG G openRes.state.input opening.commitPhaseCommits opening.commitPowWitnesses commitPowBits
    if betaRes.ok == 0 then 0 else
    let inp1 := byteListAppend betaRes.state.input (extRowOnto opening.finalPoly .nil)
    let inp2 := obsLogArities inp1 opening.commitPhaseOpenings
    let qpwRes := pcsCheckWitnessG G inp2 opening.queryPowWitness queryPowBits
    if qpwRes.ok == 0 then 0 else
    let arities := extractStepArities opening.commitPhaseOpenings
    let logFinal := logBlowup + logFinalPolyLen
    let logGmax := sumNatList arities + logFinal
    if logGmax ≥ 33 then 0
    else if heightsFit logDegrees logBlowup logGmax == 0 then 0
    else
      let indices := sampleQueryIndicesG G qpwRes.state numQueries logGmax
      match opening.inputOpenings with
      | .cons boS1 (.cons boS2 (.cons boQ io3)) =>
        let hall := heightsAll logDegrees logBlowup
        if mmcsVerifyMultiG G s1c boS1.openedValues hall indices boS1.openingProof logGmax == 0 then 0
        else if mmcsVerifyMultiG G s2c boS2.openedValues hall indices boS2.openingProof logGmax == 0 then 0
        else if mmcsVerifyMultiG G qc boQ.openedValues hall indices boQ.openingProof logGmax == 0 then 0
        else
          let pCheck : PrepBatchCheckOut := match prepOpt with
            | .noPreprocessed =>
              match io3 with
              | .nil => { ok := 1, rows := .nil }
              | .cons _ _ => { ok := 0, rows := .nil }
            | .somePreprocessed _ =>
              match io3 with
              | .cons boP .nil =>
                let ph := heightsPrep logDegrees logBlowup prepIndices
                let lp := heightsMax ph
                let pIndices := dropIndexBits indices (logGmax - lp)
                let ok := mmcsVerifyMultiG G prepCommit boP.openedValues ph pIndices boP.openingProof lp
                { ok := ok, rows := boP.openedValues }
              | _ => { ok := 0, rows := .nil }
          if pCheck.ok == 0 then 0
          else
            let initBuckets := buildInitBuckets distinctHs openWeights
            let heightInfos := buildHeightInfos distinctHs logBlowup zeta
            let stepSibs := extractStepSibs opening.commitPhaseOpenings
            let qLoop := queryLoop indices boS1.openedValues boS2.openedValues boQ.openedValues pCheck.rows
              stepSibs arities initBuckets heightInfos colWeights stage1 stage2 qOpened prepOpt
              prepIndices logDegrees zeta logBlowup logGmax logFinal maxLogArity betaRes.vals opening.finalPoly
              pinning z0
            if qLoop.ok == 0 then 0
            else verifyCommitMultiG G opening.commitPhaseOpenings opening.commitPhaseCommits qLoop.allRows
              indices logGmax maxLogArity
      | _ => 0

theorem sampleExtNG_keyedDigest (st : ChallengerState) (n : Nat) :
    sampleExtNG Cryptix.CertiFRI.P3.Encoding.keyedDigest st n = sampleExtN st n := by
  induction n generalizing st with
  | zero => rfl
  | succ n' ih =>
    unfold sampleExtNG sampleExtN
    simp only [chSampleExtG_keyedDigest, ih]

theorem sampleExtNG_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂)
    (st : ChallengerState) (n : Nat) :
    sampleExtNG G₁ st n = sampleExtNG G₂ st n := by
  induction n generalizing st with
  | zero => rfl
  | succ n' ih =>
    unfold sampleExtNG
    simp only [chSampleExtG_congr hG, ih]

theorem pcsCheckWitnessG_keyedDigest (input : ByteList) (witness : U64Bytes) (bits : Nat) :
    pcsCheckWitnessG Cryptix.CertiFRI.P3.Encoding.keyedDigest input witness bits =
      pcsCheckWitness input witness bits := by
  unfold pcsCheckWitnessG pcsCheckWitness
  simp only [chSampleBitsG_keyedDigest]

theorem pcsCheckWitnessG_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂)
    (input : ByteList) (witness : U64Bytes) (bits : Nat) :
    pcsCheckWitnessG G₁ input witness bits = pcsCheckWitnessG G₂ input witness bits := by
  unfold pcsCheckWitnessG
  simp only [chSampleBitsG_congr hG]

theorem pcsBetasG_keyedDigest (input : ByteList) (comms : MerkleCapList) (witnesses : U64List)
    (bits : Nat) :
    pcsBetasG Cryptix.CertiFRI.P3.Encoding.keyedDigest input comms witnesses bits =
      pcsBetas input comms witnesses bits := by
  induction comms generalizing input witnesses with
  | nil => rfl
  | cons c rest ih =>
    cases witnesses with
    | nil => rfl
    | cons w wrest =>
      unfold pcsBetasG pcsBetas
      simp only [pcsCheckWitnessG_keyedDigest, chSampleExtG_keyedDigest, ih]

theorem pcsBetasG_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂)
    (input : ByteList) (comms : MerkleCapList) (witnesses : U64List) (bits : Nat) :
    pcsBetasG G₁ input comms witnesses bits = pcsBetasG G₂ input comms witnesses bits := by
  induction comms generalizing input witnesses with
  | nil => rfl
  | cons c rest ih =>
    cases witnesses with
    | nil => rfl
    | cons w wrest =>
      unfold pcsBetasG
      simp only [pcsCheckWitnessG_congr hG, chSampleExtG_congr hG, ih]

theorem sampleQueryIndicesG_keyedDigest (st : ChallengerState) (n logGmax : Nat) :
    sampleQueryIndicesG Cryptix.CertiFRI.P3.Encoding.keyedDigest st n logGmax =
      sampleQueryIndices st n logGmax := by
  induction n generalizing st with
  | zero => rfl
  | succ n' ih =>
    unfold sampleQueryIndicesG sampleQueryIndices
    simp only [chSampleBitsG_keyedDigest, ih]

theorem sampleQueryIndicesG_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂)
    (st : ChallengerState) (n logGmax : Nat) :
    sampleQueryIndicesG G₁ st n logGmax = sampleQueryIndicesG G₂ st n logGmax := by
  induction n generalizing st with
  | zero => rfl
  | succ n' ih =>
    unfold sampleQueryIndicesG
    simp only [chSampleBitsG_congr hG, ih]

theorem verifyCommitMultiG_keyedDigest (steps : CommitPhaseMultiStepList)
    (comms : MerkleCapList) (allRows : U64List3) (indices : BitListList)
    (logCur maxLogArity : Nat) :
    verifyCommitMultiG Cryptix.CertiFRI.P3.Encoding.keyedDigest steps comms allRows indices
        logCur maxLogArity =
      verifyCommitMulti steps comms allRows indices logCur maxLogArity := by
  induction steps generalizing comms allRows indices logCur with
  | nil => rfl
  | cons st srest ih =>
    cases comms with
    | nil => rfl
    | cons c crest =>
      unfold verifyCommitMultiG verifyCommitMulti
      simp only [mmcsVerifyMultiG_keyedDigest, ih]

theorem verifyCommitMultiG_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂)
    (steps : CommitPhaseMultiStepList) (comms : MerkleCapList) (allRows : U64List3)
    (indices : BitListList) (logCur maxLogArity : Nat) :
    verifyCommitMultiG G₁ steps comms allRows indices logCur maxLogArity =
      verifyCommitMultiG G₂ steps comms allRows indices logCur maxLogArity := by
  induction steps generalizing comms allRows indices logCur with
  | nil => rfl
  | cons st srest ih =>
    cases comms with
    | nil => rfl
    | cons c crest =>
      unfold verifyCommitMultiG
      simp only [mmcsVerifyMultiG_congr hG, ih]

theorem pcsFriVerifyG_keyedDigest (postZetaInput : ByteList)
    (stage1 stage2 qOpened : OpenedRound) (prepOpt : PreprocessedOpt) (opening : FriProof)
    (s1c s2c qc prepCommit : DigestBytesList) (prepIndices : OptIdxList)
    (logDegrees : NatList) (zeta : ExtGl)
    (logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits : Nat)
    (pinning : Nat) (z0 : ExtGl) :
    pcsFriVerifyG Cryptix.CertiFRI.P3.Encoding.keyedDigest postZetaInput stage1 stage2 qOpened prepOpt
        opening s1c s2c qc prepCommit prepIndices logDegrees zeta logBlowup logFinalPolyLen
        maxLogArity numQueries commitPowBits queryPowBits pinning z0 =
      pcsFriVerify postZetaInput stage1 stage2 qOpened prepOpt opening s1c s2c qc prepCommit
        prepIndices logDegrees zeta logBlowup logFinalPolyLen maxLogArity numQueries
        commitPowBits queryPowBits pinning z0 := by
  unfold pcsFriVerifyG pcsFriVerify
  simp only [sampleExtNG_keyedDigest, pcsBetasG_keyedDigest, pcsCheckWitnessG_keyedDigest,
    sampleQueryIndicesG_keyedDigest, mmcsVerifyMultiG_keyedDigest,
    verifyCommitMultiG_keyedDigest]
  cases prepOpt <;> cases hio : opening.inputOpenings with
  | nil => simp only
  | cons _ r1 =>
    cases r1 with
    | nil => simp only
    | cons _ r2 =>
      cases r2 with
      | nil => simp only
      | cons _ r3 =>
        rcases r3 with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp only

theorem pcsFriVerifyG_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂)
    (postZetaInput : ByteList) (stage1 stage2 qOpened : OpenedRound) (prepOpt : PreprocessedOpt)
    (opening : FriProof) (s1c s2c qc prepCommit : DigestBytesList) (prepIndices : OptIdxList)
    (logDegrees : NatList) (zeta : ExtGl)
    (logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits : Nat)
    (pinning : Nat) (z0 : ExtGl) :
    pcsFriVerifyG G₁ postZetaInput stage1 stage2 qOpened prepOpt opening s1c s2c qc prepCommit
        prepIndices logDegrees zeta logBlowup logFinalPolyLen maxLogArity numQueries
        commitPowBits queryPowBits pinning z0 =
      pcsFriVerifyG G₂ postZetaInput stage1 stage2 qOpened prepOpt opening s1c s2c qc prepCommit
        prepIndices logDegrees zeta logBlowup logFinalPolyLen maxLogArity numQueries
        commitPowBits queryPowBits pinning z0 := by
  unfold pcsFriVerifyG
  simp only [sampleExtNG_congr hG, pcsBetasG_congr hG, pcsCheckWitnessG_congr hG,
    sampleQueryIndicesG_congr hG, mmcsVerifyMultiG_congr hG, verifyCommitMultiG_congr hG]

/-! ## Section 5: Pinned, Shard, Batch, and Root Mirror (`CompressWrapPure`, 10 definitions) -/

/-- Oracle-parameterized `CompressWrapPure.pinnedFiatShamir`. -/
def pinnedFiatShamirG (G : ByteOracleFn) (tlimbs : U64List) (prep : DigestBytesList)
    (headers : ShardHeaderList) (messages : BatchMessageList) (pinned : OpenedRound) :
    BatchChOut :=
  let bad : BatchChOut := { ok := 0, z0 := extZero, lch := extZero, fch := extZero, input := .nil }
  let inp0 := messagesOnto messages .nil
  let inp1 := headersOnto headers inp0
  let inp2 := countOnto (shardHeaderListLen headers) inp1
  let inp3 := capOnto prep inp2
  let inp4 := u64ListOnto tlimbs inp3
  let inp5 := v6SeedTagOnto inp4
  let sz := chSampleExtG G { input := inp5, output := .nil }
  if sz.ok == 0 then bad
  else
    let pins := roundOnto pinned .nil
    let st : ChallengerState := match pins with
      | .nil => sz.state
      | .cons _ _ => { input := byteListAppend sz.state.input pins, output := .nil }
    let sl := chSampleExtG G st
    if sl.ok == 0 then bad
    else
      let inp6 := byteListAppend sl.state.input
        (u64BytesOnto sl.r0 (u64BytesOnto sl.r1 (u64BytesOnto sl.r2 .nil)))
      let sf := chSampleExtG G { input := inp6, output := .nil }
      if sf.ok == 0 then bad
      else
        let inp7 := byteListAppend sf.state.input
          (u64BytesOnto sf.r0 (u64BytesOnto sf.r1 (u64BytesOnto sf.r2 .nil)))
        { ok := 1, z0 := sz.val, lch := sl.val, fch := sf.val, input := inp7 }

/-- Oracle-parameterized `CompressWrapPure.batchChallenges`. -/
def batchChallengesG (G : ByteOracleFn) (sys : SysKey) (headers : ShardHeaderList)
    (messages : BatchMessageList) (pinned : OpenedRound) : BatchChOut :=
  let bad : BatchChOut := { ok := 0, z0 := extZero, lch := extZero, fch := extZero, input := .nil }
  let prepCap := optCommitCap sys.prepCommit
  if sys.params.pinning == 1 then
    if pinsOk sys.circuits sys.prepIndices headers pinned == 0 then bad
    else pinnedFiatShamirG G sys.transcriptLimbs prepCap headers messages pinned
  else
    match pinned with
    | .cons _ _ => bad
    | .nil =>
      let bfs := batchFiatShamirG G sys.transcriptLimbs prepCap headers messages
      { ok := bfs.ok, z0 := extZero, lch := bfs.lch, fch := bfs.fch, input := bfs.input }

/-- Oracle-parameterized `CompressWrapPure.verifyShardWithFloor`. -/
def verifyShardWithFloorG (G : ByteOracleFn) (enforceFloor : Nat) (sys : SysKey)
    (header : ShardHeader) (shard : Nat) (proof : ShardProof) (input : ByteList)
    (lch fch z0 : ExtGl) (pins : ExtGlListList) : VerifyShardOut :=
  let bad : VerifyShardOut := { ok := 0, lastAcc := extZero }
  let p := sys.params
  if p.capHeight != 0 then bad
  else if p.maxLogArity == 0 || p.maxLogArity > 3 then bad
  else if p.logBlowup < 1 || p.numQueries < 1 || p.commitPowBits > 32 || p.queryPowBits > 32 then bad
  else if enforceFloor != 0 && checkSecurityFloor p == 0 then bad
  else
    let numCircuits := extGlListLen proof.intermediateAccs
    if numCircuits == 0 then bad
    else if openedRoundLen proof.stage1Opened != numCircuits then bad
    else if openedRoundLen proof.stage2Opened != numCircuits then bad
    else if openedRoundLen proof.quotientOpened != numCircuits then bad
    else if assertBits proof.active == 0 then bad
    else if natListLen proof.active != sysCircuitListLen sys.circuits then bad
    else
      let ac := selectActiveCircuits sys.circuits proof.active
      let ap := selectActivePrep sys.prepIndices proof.active
      if ac.ok == 0 || ap.ok == 0 then bad
      else if sysCircuitListLen ac.circuits != numCircuits then bad
      else if assertSameNatList header.active proof.active == 0 then bad
      else if assertSameCap header.stage1 proof.commitments.stage1 == 0 then bad
      else if assertSameNatList header.logDegrees proof.logDegrees == 0 then bad
      else if assertLogDegreesOk proof.logDegrees == 0 then bad
      else if countOnes proof.active != natListLen proof.logDegrees then bad
      else
        let prepMatch := match sys.prepCommit, proof.preprocessedOpened with
          | .noCommit, .noPreprocessed => 1
          | .someCommit _, .somePreprocessed _ => 1
          | _, _ => 0
        if prepMatch == 0 then bad
        else
          let fs := shardFiatShamirG G input shard proof.commitments.stage2 proof.commitments.quotient proof.intermediateAccs
          if fs.ok == 0 || extIsZero fs.zeta == 1 then bad
          else
            let acc0Res := claimsAcc extZero header.claims lch fch
            if acc0Res.ok == 0 then bad
            else if oodLoop ac.circuits ap.prepIndices proof.logDegrees proof.intermediateAccs
              proof.stage1Opened proof.stage2Opened proof.preprocessedOpened proof.quotientOpened
              acc0Res.lastAcc lch fch fs.alpha fs.zeta == 0 then bad
            else
              let po := pinnedOpenings p.pinning z0 proof.logDegrees p.logBlowup ac.circuits
                ap.prepIndices pins proof.stage1Opened proof.preprocessedOpened
              if po.ok == 0 then bad
              else if pcsFriVerifyG G fs.postZetaInput po.stage1 proof.stage2Opened
                proof.quotientOpened po.prepOpt proof.openingProof
                proof.commitments.stage1 proof.commitments.stage2 proof.commitments.quotient
                (optCommitCap sys.prepCommit) ap.prepIndices proof.logDegrees fs.zeta
                p.logBlowup p.logFinalPolyLen p.maxLogArity p.numQueries
                p.commitPowBits p.queryPowBits p.pinning z0 == 0 then bad
              else { ok := 1, lastAcc := lastAcc proof.intermediateAccs }

/-- Oracle-parameterized `CompressWrapPure.verifyShard`. -/
def verifyShardG (G : ByteOracleFn) (sys : SysKey) (header : ShardHeader) (shard : Nat)
    (proof : ShardProof) (input : ByteList) (lch fch z0 : ExtGl) (pins : ExtGlListList) :
    VerifyShardOut :=
  verifyShardWithFloorG G 1 sys header shard proof input lch fch z0 pins

/-- Oracle-parameterized `CompressWrapPure.verifyShardsWithFloor`. -/
def verifyShardsWithFloorG (G : ByteOracleFn) (enforceFloor : Nat) (sys : SysKey)
    (headers : ShardHeaderList) (proofs : ShardProofList) (pinned : OpenedRound) (shard : Nat)
    (input : ByteList) (lch fch z0 acc : ExtGl) : VerifyShardOut :=
  match headers with
  | .nil =>
    match proofs with
    | .nil => { ok := 1, lastAcc := acc }
    | .cons _ _ => { ok := 0, lastAcc := extZero }
  | .cons h hrest =>
    match proofs with
    | .nil => { ok := 0, lastAcc := extZero }
    | .cons p prest =>
      let r := verifyShardWithFloorG G enforceFloor sys h shard p input lch fch z0 (nextPins pinned)
      if r.ok == 0 then { ok := 0, lastAcc := extZero }
      else verifyShardsWithFloorG G enforceFloor sys hrest prest (restPins pinned) (shard + 1) input
        lch fch z0 (extAdd acc r.lastAcc)
termination_by structural headers

/-- Oracle-parameterized `CompressWrapPure.verifyShards`. -/
def verifyShardsG (G : ByteOracleFn) (sys : SysKey) (headers : ShardHeaderList)
    (proofs : ShardProofList) (pinned : OpenedRound) (shard : Nat) (input : ByteList)
    (lch fch z0 acc : ExtGl) : VerifyShardOut :=
  verifyShardsWithFloorG G 1 sys headers proofs pinned shard input lch fch z0 acc

/-- Oracle-parameterized `CompressWrapPure.verifyBatchWithFloor`. -/
def verifyBatchWithFloorG (G : ByteOracleFn) (enforceFloor : Nat) (sys : SysKey)
    (batch : BatchProof) : VerifyBatchOut :=
  let bad : VerifyBatchOut := { ok := 0, claims := .nil }
  let numShards := shardHeaderListLen batch.headers
  if numShards == 0 || numShards > 65536 then bad
  else if shardProofListLen batch.proofs != numShards then bad
  else if lookupsCountOk sys.circuits == 0 then bad
  else if circuitCallPullsOk sys.circuits == 0 then bad
  else if batchRowsOk (circuitRowWeights sys.circuits) batch.headers 0 == 0 then bad
  else if rowBudgetOkWithFloor enforceFloor sys batch.headers == 0 then bad
  else if assertClosurePairs batch.messages u64Zero u64Zero 0 == 0 then bad
  else if assertNoForbiddenMemseg sys.circuits == 0 then bad
  else
    let romWidths := systemRomWidths sys.circuits
    let cw := assertClosureWidthsLoop batch.messages romWidths 0
    if cw.fst == 0 || cw.snd > numShards * natListLen romWidths then bad
    else if assertUnsegmentedRomShardsOk sys.circuits batch.headers == 0 then bad
    else
      let bch := batchChallengesG G sys batch.headers batch.messages batch.pinned
      if bch.ok == 0 then bad
      else
        let mAcc := messagesAcc extZero batch.messages bch.lch bch.fch
        if mAcc.ok == 0 then bad
        else
          let total := verifyShardsWithFloorG G enforceFloor sys batch.headers batch.proofs
            batch.pinned 0 bch.input bch.lch bch.fch bch.z0 mAcc.lastAcc
          if total.ok == 0 || extIsZero total.lastAcc == 0 then bad
          else { ok := 1, claims := batchClaims batch.headers }

/-- Oracle-parameterized `CompressWrapPure.verifyBatch`. -/
def verifyBatchG (G : ByteOracleFn) (sys : SysKey) (batch : BatchProof) : VerifyBatchOut :=
  verifyBatchWithFloorG G 1 sys batch

/-- Oracle-parameterized `CompressWrapPure.verifyRootBytesWithFloor`.
Keeps `computeStatementDigest` (plain BLAKE3) and `readSystem` (including `v6VkCv`) concrete. -/
def verifyRootBytesWithFloorG (G : ByteOracleFn) (enforceFloor : Nat)
    (r0 r1 r2 r3 r4 r5 r6 r7 : Nat)
    (s0 s1 s2 s3 s4 s5 s6 s7 : Nat)
    (keyBytes claimsBytes proofBytes : ByteList) : Nat :=
  if r0 != 0 || r1 != 0 || r2 != 0 || r3 != 0 ||
     r4 != 0 || r5 != 0 || r6 != 0 || r7 != 0 then 0
  else
    let stmt := computeStatementDigest keyBytes claimsBytes
    if stmt.w0 != s0 || stmt.w1 != s1 || stmt.w2 != s2 || stmt.w3 != s3 ||
       stmt.w4 != s4 || stmt.w5 != s5 || stmt.w6 != s6 || stmt.w7 != s7 then 0
    else
      let pSys := readSystem keyBytes
      if pSys.ok == 0 then 0
      else
        let pClaims := readClaims claimsBytes
        if pClaims.ok == 0 then 0
        else
          let pBatch := readBatchProof pSys.val.params.pinning proofBytes
          if pBatch.ok == 0 then 0
          else
            let vb := verifyBatchWithFloorG G enforceFloor pSys.val pBatch.val
            if vb.ok == 0 then 0
            else assertSameClaims vb.claims pClaims.val

/-- Oracle-parameterized `CompressWrapPure.verifyRootBytes`. -/
def verifyRootBytesG (G : ByteOracleFn)
    (r0 r1 r2 r3 r4 r5 r6 r7 : Nat)
    (s0 s1 s2 s3 s4 s5 s6 s7 : Nat)
    (keyBytes claimsBytes proofBytes : ByteList) : Nat :=
  verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
    keyBytes claimsBytes proofBytes

theorem pinnedFiatShamirG_keyedDigest (tlimbs : U64List) (prep : DigestBytesList)
    (headers : ShardHeaderList) (messages : BatchMessageList) (pinned : OpenedRound) :
    pinnedFiatShamirG Cryptix.CertiFRI.P3.Encoding.keyedDigest tlimbs prep headers messages pinned =
      pinnedFiatShamir tlimbs prep headers messages pinned := by
  unfold pinnedFiatShamirG pinnedFiatShamir
  simp only [chSampleExtG_keyedDigest]
  cases roundOnto pinned .nil <;> rfl

theorem pinnedFiatShamirG_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂)
    (tlimbs : U64List) (prep : DigestBytesList) (headers : ShardHeaderList)
    (messages : BatchMessageList) (pinned : OpenedRound) :
    pinnedFiatShamirG G₁ tlimbs prep headers messages pinned =
      pinnedFiatShamirG G₂ tlimbs prep headers messages pinned := by
  unfold pinnedFiatShamirG
  simp only [chSampleExtG_congr hG]

theorem batchChallengesG_keyedDigest (sys : SysKey) (headers : ShardHeaderList)
    (messages : BatchMessageList) (pinned : OpenedRound) :
    batchChallengesG Cryptix.CertiFRI.P3.Encoding.keyedDigest sys headers messages pinned =
      batchChallenges sys headers messages pinned := by
  unfold batchChallengesG batchChallenges
  simp only [pinnedFiatShamirG_keyedDigest, batchFiatShamirG_keyedDigest]
  cases pinned <;> rfl

theorem batchChallengesG_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂)
    (sys : SysKey) (headers : ShardHeaderList) (messages : BatchMessageList)
    (pinned : OpenedRound) :
    batchChallengesG G₁ sys headers messages pinned =
      batchChallengesG G₂ sys headers messages pinned := by
  unfold batchChallengesG
  simp only [pinnedFiatShamirG_congr hG, batchFiatShamirG_congr hG]

theorem verifyShardWithFloorG_keyedDigest (enforceFloor : Nat) (sys : SysKey)
    (header : ShardHeader) (shard : Nat) (proof : ShardProof) (input : ByteList)
    (lch fch z0 : ExtGl) (pins : ExtGlListList) :
    verifyShardWithFloorG Cryptix.CertiFRI.P3.Encoding.keyedDigest enforceFloor sys header shard proof
        input lch fch z0 pins =
      verifyShardWithFloor enforceFloor sys header shard proof input lch fch z0 pins := by
  unfold verifyShardWithFloorG verifyShardWithFloor
  simp only [shardFiatShamirG_keyedDigest, pcsFriVerifyG_keyedDigest]
  cases sys.prepCommit <;> cases proof.preprocessedOpened <;> rfl

theorem verifyShardWithFloorG_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂)
    (enforceFloor : Nat) (sys : SysKey) (header : ShardHeader) (shard : Nat)
    (proof : ShardProof) (input : ByteList) (lch fch z0 : ExtGl) (pins : ExtGlListList) :
    verifyShardWithFloorG G₁ enforceFloor sys header shard proof input lch fch z0 pins =
      verifyShardWithFloorG G₂ enforceFloor sys header shard proof input lch fch z0 pins := by
  unfold verifyShardWithFloorG
  simp only [shardFiatShamirG_congr hG, pcsFriVerifyG_congr hG]

theorem verifyShardG_keyedDigest (sys : SysKey) (header : ShardHeader) (shard : Nat)
    (proof : ShardProof) (input : ByteList) (lch fch z0 : ExtGl) (pins : ExtGlListList) :
    verifyShardG Cryptix.CertiFRI.P3.Encoding.keyedDigest sys header shard proof input lch fch z0 pins =
      verifyShard sys header shard proof input lch fch z0 pins :=
  verifyShardWithFloorG_keyedDigest 1 sys header shard proof input lch fch z0 pins

theorem verifyShardG_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂)
    (sys : SysKey) (header : ShardHeader) (shard : Nat) (proof : ShardProof) (input : ByteList)
    (lch fch z0 : ExtGl) (pins : ExtGlListList) :
    verifyShardG G₁ sys header shard proof input lch fch z0 pins =
      verifyShardG G₂ sys header shard proof input lch fch z0 pins :=
  verifyShardWithFloorG_congr hG 1 sys header shard proof input lch fch z0 pins

theorem verifyShardsWithFloorG_keyedDigest (enforceFloor : Nat) (sys : SysKey)
    (headers : ShardHeaderList) (proofs : ShardProofList) (pinned : OpenedRound) (shard : Nat)
    (input : ByteList) (lch fch z0 acc : ExtGl) :
    verifyShardsWithFloorG Cryptix.CertiFRI.P3.Encoding.keyedDigest enforceFloor sys headers proofs pinned
        shard input lch fch z0 acc =
      verifyShardsWithFloor enforceFloor sys headers proofs pinned shard input lch fch z0 acc := by
  induction headers generalizing proofs pinned shard acc with
  | nil => rfl
  | cons h hrest ih =>
    cases proofs with
    | nil => rfl
    | cons p prest =>
      unfold verifyShardsWithFloorG verifyShardsWithFloor
      simp only [verifyShardWithFloorG_keyedDigest, ih]

theorem verifyShardsWithFloorG_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂)
    (enforceFloor : Nat) (sys : SysKey) (headers : ShardHeaderList) (proofs : ShardProofList)
    (pinned : OpenedRound) (shard : Nat) (input : ByteList) (lch fch z0 acc : ExtGl) :
    verifyShardsWithFloorG G₁ enforceFloor sys headers proofs pinned shard input lch fch z0 acc =
      verifyShardsWithFloorG G₂ enforceFloor sys headers proofs pinned shard input lch fch z0 acc := by
  induction headers generalizing proofs pinned shard acc with
  | nil => rfl
  | cons h hrest ih =>
    cases proofs with
    | nil => rfl
    | cons p prest =>
      unfold verifyShardsWithFloorG
      simp only [verifyShardWithFloorG_congr hG, ih]

theorem verifyShardsG_keyedDigest (sys : SysKey) (headers : ShardHeaderList)
    (proofs : ShardProofList) (pinned : OpenedRound) (shard : Nat) (input : ByteList)
    (lch fch z0 acc : ExtGl) :
    verifyShardsG Cryptix.CertiFRI.P3.Encoding.keyedDigest sys headers proofs pinned shard input lch fch
        z0 acc =
      verifyShards sys headers proofs pinned shard input lch fch z0 acc :=
  verifyShardsWithFloorG_keyedDigest 1 sys headers proofs pinned shard input lch fch z0 acc

theorem verifyShardsG_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂)
    (sys : SysKey) (headers : ShardHeaderList) (proofs : ShardProofList) (pinned : OpenedRound)
    (shard : Nat) (input : ByteList) (lch fch z0 acc : ExtGl) :
    verifyShardsG G₁ sys headers proofs pinned shard input lch fch z0 acc =
      verifyShardsG G₂ sys headers proofs pinned shard input lch fch z0 acc :=
  verifyShardsWithFloorG_congr hG 1 sys headers proofs pinned shard input lch fch z0 acc

theorem verifyBatchWithFloorG_keyedDigest (enforceFloor : Nat) (sys : SysKey)
    (batch : BatchProof) :
    verifyBatchWithFloorG Cryptix.CertiFRI.P3.Encoding.keyedDigest enforceFloor sys batch =
      verifyBatchWithFloor enforceFloor sys batch := by
  unfold verifyBatchWithFloorG verifyBatchWithFloor
  simp only [batchChallengesG_keyedDigest, verifyShardsWithFloorG_keyedDigest]

theorem verifyBatchWithFloorG_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂)
    (enforceFloor : Nat) (sys : SysKey) (batch : BatchProof) :
    verifyBatchWithFloorG G₁ enforceFloor sys batch =
      verifyBatchWithFloorG G₂ enforceFloor sys batch := by
  unfold verifyBatchWithFloorG
  simp only [batchChallengesG_congr hG, verifyShardsWithFloorG_congr hG]

theorem verifyBatchG_keyedDigest (sys : SysKey) (batch : BatchProof) :
    verifyBatchG Cryptix.CertiFRI.P3.Encoding.keyedDigest sys batch = verifyBatch sys batch :=
  verifyBatchWithFloorG_keyedDigest 1 sys batch

theorem verifyBatchG_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂)
    (sys : SysKey) (batch : BatchProof) :
    verifyBatchG G₁ sys batch = verifyBatchG G₂ sys batch :=
  verifyBatchWithFloorG_congr hG 1 sys batch

theorem verifyRootBytesWithFloorG_keyedDigest (enforceFloor : Nat)
    (r0 r1 r2 r3 r4 r5 r6 r7 : Nat) (s0 s1 s2 s3 s4 s5 s6 s7 : Nat)
    (keyBytes claimsBytes proofBytes : ByteList) :
    verifyRootBytesWithFloorG Cryptix.CertiFRI.P3.Encoding.keyedDigest enforceFloor
        r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 keyBytes claimsBytes proofBytes =
      verifyRootBytesWithFloor enforceFloor
        r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 keyBytes claimsBytes proofBytes := by
  unfold verifyRootBytesWithFloorG verifyRootBytesWithFloor
  simp only [verifyBatchWithFloorG_keyedDigest]

theorem verifyRootBytesWithFloorG_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂)
    (enforceFloor : Nat) (r0 r1 r2 r3 r4 r5 r6 r7 : Nat) (s0 s1 s2 s3 s4 s5 s6 s7 : Nat)
    (keyBytes claimsBytes proofBytes : ByteList) :
    verifyRootBytesWithFloorG G₁ enforceFloor
        r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 keyBytes claimsBytes proofBytes =
      verifyRootBytesWithFloorG G₂ enforceFloor
        r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 keyBytes claimsBytes proofBytes := by
  unfold verifyRootBytesWithFloorG
  simp only [verifyBatchWithFloorG_congr hG]

/-- Specialization of `verifyRootBytesG` at `Cryptix.CertiFRI.P3.Encoding.keyedDigest`. -/
theorem verifyRootBytesG_keyedDigest
    (r0 r1 r2 r3 r4 r5 r6 r7 : Nat) (s0 s1 s2 s3 s4 s5 s6 s7 : Nat)
    (keyBytes claimsBytes proofBytes : ByteList) :
    verifyRootBytesG Cryptix.CertiFRI.P3.Encoding.keyedDigest
        r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 keyBytes claimsBytes proofBytes =
      verifyRootBytes
        r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 keyBytes claimsBytes proofBytes :=
  verifyRootBytesWithFloorG_keyedDigest 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
    keyBytes claimsBytes proofBytes

theorem verifyRootBytesG_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂)
    (r0 r1 r2 r3 r4 r5 r6 r7 : Nat) (s0 s1 s2 s3 s4 s5 s6 s7 : Nat)
    (keyBytes claimsBytes proofBytes : ByteList) :
    verifyRootBytesG G₁
        r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 keyBytes claimsBytes proofBytes =
      verifyRootBytesG G₂
        r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 keyBytes claimsBytes proofBytes :=
  verifyRootBytesWithFloorG_congr hG 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
    keyBytes claimsBytes proofBytes

/-! ## Section 6: Recursion Entry Mirror (`RecursionEntryPure`, 4 definitions) -/

/-- Oracle-parameterized `RecursionEntryPure.verifyBatchBytesCore`.
Keeps `readSystem` (including `v6VkCv`), `readClaims`, and `readBatchProof` concrete. -/
def verifyBatchBytesCoreG (G : ByteOracleFn) (enforceFloor : Nat)
    (keyBytes claimsBytes proofBytes : ByteList) : Nat :=
  let pSys := readSystem keyBytes
  if pSys.ok == 0 then 0
  else
    let pClaims := readClaims claimsBytes
    if pClaims.ok == 0 then 0
    else
      let pBatch := readBatchProof pSys.val.params.pinning proofBytes
      if pBatch.ok == 0 then 0
      else
        let vb := verifyBatchWithFloorG G enforceFloor pSys.val pBatch.val
        if vb.ok == 0 then 0
        else assertSameClaims vb.claims pClaims.val

/-- Oracle-parameterized `RecursionEntryPure.verifyMultiStarkProofWithFloor`.
Keeps the two outer plain `blake3HashBytes` checks on `sysBytes` and `claimsBytes` concrete. -/
def verifyMultiStarkProofWithFloorG (G : ByteOracleFn) (enforceFloor : Nat)
    (systemDigest claimsDigest : Digest32Words)
    (sysBytes claimsBytes proofBytes : ByteList) : Nat :=
  if digestWordsEqNat (packDigest (blake3HashBytes sysBytes)) systemDigest == 0 then 0
  else if digestWordsEqNat (packDigest (blake3HashBytes claimsBytes)) claimsDigest == 0 then 0
  else verifyBatchBytesCoreG G enforceFloor sysBytes claimsBytes proofBytes

/-- Oracle-parameterized `RecursionEntryPure.verifyMultiStarkProofPure`. -/
def verifyMultiStarkProofPureG (G : ByteOracleFn)
    (systemDigest claimsDigest : Digest32Words)
    (sysBytes claimsBytes proofBytes : ByteList) : Nat :=
  verifyMultiStarkProofWithFloorG G 1 systemDigest claimsDigest sysBytes claimsBytes proofBytes

/-- Oracle-parameterized `RecursionEntryPure.aggrVerifyChildBytes`.
Keeps the outer plain `blake3HashBytes` check on `sysBytes` concrete. -/
def aggrVerifyChildBytesG (G : ByteOracleFn) (kind : Nat)
    (ixvmVkDigest selfVkDigest : Digest32Words)
    (sysBytes claimsBytes proofBytes : ByteList) : Nat :=
  let expected := if kind == 0 then ixvmVkDigest else selfVkDigest
  if digestWordsEqNat (packDigest (blake3HashBytes sysBytes)) expected == 0 then 0
  else verifyBatchBytesCoreG G 1 sysBytes claimsBytes proofBytes

theorem verifyBatchBytesCoreG_keyedDigest (enforceFloor : Nat)
    (keyBytes claimsBytes proofBytes : ByteList) :
    verifyBatchBytesCoreG Cryptix.CertiFRI.P3.Encoding.keyedDigest enforceFloor
        keyBytes claimsBytes proofBytes =
      verifyBatchBytesCore enforceFloor keyBytes claimsBytes proofBytes := by
  unfold verifyBatchBytesCoreG verifyBatchBytesCore
  simp only [verifyBatchWithFloorG_keyedDigest]

theorem verifyBatchBytesCoreG_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂)
    (enforceFloor : Nat) (keyBytes claimsBytes proofBytes : ByteList) :
    verifyBatchBytesCoreG G₁ enforceFloor keyBytes claimsBytes proofBytes =
      verifyBatchBytesCoreG G₂ enforceFloor keyBytes claimsBytes proofBytes := by
  unfold verifyBatchBytesCoreG
  simp only [verifyBatchWithFloorG_congr hG]

theorem verifyMultiStarkProofWithFloorG_keyedDigest (enforceFloor : Nat)
    (systemDigest claimsDigest : Digest32Words)
    (sysBytes claimsBytes proofBytes : ByteList) :
    verifyMultiStarkProofWithFloorG Cryptix.CertiFRI.P3.Encoding.keyedDigest enforceFloor
        systemDigest claimsDigest sysBytes claimsBytes proofBytes =
      verifyMultiStarkProofWithFloor enforceFloor
        systemDigest claimsDigest sysBytes claimsBytes proofBytes := by
  unfold verifyMultiStarkProofWithFloorG verifyMultiStarkProofWithFloor
  simp only [verifyBatchBytesCoreG_keyedDigest]

theorem verifyMultiStarkProofWithFloorG_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂)
    (enforceFloor : Nat) (systemDigest claimsDigest : Digest32Words)
    (sysBytes claimsBytes proofBytes : ByteList) :
    verifyMultiStarkProofWithFloorG G₁ enforceFloor
        systemDigest claimsDigest sysBytes claimsBytes proofBytes =
      verifyMultiStarkProofWithFloorG G₂ enforceFloor
        systemDigest claimsDigest sysBytes claimsBytes proofBytes := by
  unfold verifyMultiStarkProofWithFloorG
  simp only [verifyBatchBytesCoreG_congr hG]

/-- Specialization of `verifyMultiStarkProofPureG` at `Cryptix.CertiFRI.P3.Encoding.keyedDigest`. -/
theorem verifyMultiStarkProofPureG_keyedDigest (systemDigest claimsDigest : Digest32Words)
    (sysBytes claimsBytes proofBytes : ByteList) :
    verifyMultiStarkProofPureG Cryptix.CertiFRI.P3.Encoding.keyedDigest
        systemDigest claimsDigest sysBytes claimsBytes proofBytes =
      verifyMultiStarkProofPure systemDigest claimsDigest sysBytes claimsBytes proofBytes :=
  verifyMultiStarkProofWithFloorG_keyedDigest 1 systemDigest claimsDigest
    sysBytes claimsBytes proofBytes

theorem verifyMultiStarkProofPureG_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂)
    (systemDigest claimsDigest : Digest32Words)
    (sysBytes claimsBytes proofBytes : ByteList) :
    verifyMultiStarkProofPureG G₁ systemDigest claimsDigest sysBytes claimsBytes proofBytes =
      verifyMultiStarkProofPureG G₂ systemDigest claimsDigest sysBytes claimsBytes proofBytes :=
  verifyMultiStarkProofWithFloorG_congr hG 1 systemDigest claimsDigest
    sysBytes claimsBytes proofBytes

/-- Specialization of `aggrVerifyChildBytesG` at `Cryptix.CertiFRI.P3.Encoding.keyedDigest`. -/
theorem aggrVerifyChildBytesG_keyedDigest (kind : Nat)
    (ixvmVkDigest selfVkDigest : Digest32Words)
    (sysBytes claimsBytes proofBytes : ByteList) :
    aggrVerifyChildBytesG Cryptix.CertiFRI.P3.Encoding.keyedDigest kind ixvmVkDigest selfVkDigest
        sysBytes claimsBytes proofBytes =
      aggrVerifyChildBytes kind ixvmVkDigest selfVkDigest sysBytes claimsBytes proofBytes := by
  unfold aggrVerifyChildBytesG aggrVerifyChildBytes
  simp only [verifyBatchBytesCoreG_keyedDigest]

theorem aggrVerifyChildBytesG_congr {G₁ G₂ : ByteOracleFn} (hG : AgreeOnV6Batch G₁ G₂)
    (kind : Nat) (ixvmVkDigest selfVkDigest : Digest32Words)
    (sysBytes claimsBytes proofBytes : ByteList) :
    aggrVerifyChildBytesG G₁ kind ixvmVkDigest selfVkDigest sysBytes claimsBytes proofBytes =
      aggrVerifyChildBytesG G₂ kind ixvmVkDigest selfVkDigest sysBytes claimsBytes proofBytes := by
  unfold aggrVerifyChildBytesG
  simp only [verifyBatchBytesCoreG_congr hG]

/-! ## Section 7: Primitive Oracle-Query Trace Collectors & Combinators -/

/-- Ordered log of `(input, answer)` pairs recorded during oracle-parameterized execution. -/
abbrev OracleTrace : Type :=
  List (Cryptix.CertiFRI.P3.DomainSep.KeyedInput × Cryptix.CertiFRI.P3.Digest)

/-- `G` returns the recorded digest on every entry in `trace`. -/
def TraceConsistent (G : ByteOracleFn) (trace : OracleTrace) : Prop :=
  ∀ e ∈ trace, G e.1 = e.2

/-- Every entry in `trace` lies in `DomainSep.v6Batch`'s three domains. -/
def AllV6BatchQueries (trace : OracleTrace) : Prop :=
  ∀ e ∈ trace, IsV6BatchQuery e.1

/-- Return a value with an empty query trace. -/
def logPure {α : Type} (a : α) : α × OracleTrace :=
  (a, [])

/-- Sequence two query-logging computations, concatenating their traces in order. -/
def logBind {α β : Type} (ma : α × OracleTrace) (f : α → β × OracleTrace) : β × OracleTrace :=
  let mb := f ma.1
  (mb.1, ma.2 ++ mb.2)

/-- Map a pure function over a query-logging computation's result without altering its trace. -/
def logMap {α β : Type} (g : α → β) (ma : α × OracleTrace) : β × OracleTrace :=
  (g ma.1, ma.2)

/-- `run` soundly tracks every oracle query made by `f`: its value equals `f G`, every recorded
entry is answered by `G`, and any oracle `G₂` agreeing with `G₁` on every logged input yields the
same result and the same trace. -/
structure TracksQueries {α : Type} (f : ByteOracleFn → α)
    (run : ByteOracleFn → α × OracleTrace) : Prop where
  val_eq : ∀ G, (run G).1 = f G
  consistent : ∀ G, TraceConsistent G (run G).2
  agree : ∀ {G₁ G₂ : ByteOracleFn}, (∀ e ∈ (run G₁).2, G₁ e.1 = G₂ e.1) → run G₁ = run G₂

theorem TracksQueries.val_agree {α : Type} {f : ByteOracleFn → α}
    {run : ByteOracleFn → α × OracleTrace} (h : TracksQueries f run)
    {G₁ G₂ : ByteOracleFn} (ha : ∀ e ∈ (run G₁).2, G₁ e.1 = G₂ e.1) :
    f G₁ = f G₂ := by
  rw [← h.val_eq G₁, ← h.val_eq G₂, h.agree ha]

theorem TracksQueries.val_agree_of_consistent {α : Type} {f : ByteOracleFn → α}
    {run : ByteOracleFn → α × OracleTrace} (h : TracksQueries f run)
    {G₁ G₂ : ByteOracleFn} (hc : TraceConsistent G₂ (run G₁).2) :
    f G₁ = f G₂ :=
  h.val_agree fun e he => (h.consistent G₁ e he).trans (hc e he).symm

theorem TracksQueries.pure {α : Type} (a : α) :
    TracksQueries (fun _ => a) (fun _ => logPure a) where
  val_eq _ := rfl
  consistent _ _ he := by cases he
  agree _ := rfl

theorem TracksQueries.bind {α β : Type}
    {f : ByteOracleFn → α} {runF : ByteOracleFn → α × OracleTrace}
    {g : α → ByteOracleFn → β} {runG : α → ByteOracleFn → β × OracleTrace}
    (hf : TracksQueries f runF) (hg : ∀ a, TracksQueries (g a) (runG a)) :
    TracksQueries (fun G => g (f G) G) (fun G => logBind (runF G) (fun a => runG a G)) where
  val_eq G := by
    simp only [logBind, (hg _).val_eq, hf.val_eq]
  consistent G e he := by
    simp only [logBind, List.mem_append] at he
    rcases he with he | he
    · exact hf.consistent G e he
    · exact (hg _).consistent G e he
  agree := @fun G₁ G₂ ha => by
    have hF : runF G₁ = runF G₂ := hf.agree fun e he => ha e (by simp [logBind, he])
    have hG : runG (runF G₁).1 G₁ = runG (runF G₁).1 G₂ :=
      (hg (runF G₁).1).agree fun e he => ha e (by simp [logBind, he])
    simp only [logBind, ← hF, hG]

theorem TracksQueries.map {α β : Type} {f : ByteOracleFn → α}
    {run : ByteOracleFn → α × OracleTrace} (g : α → β) (h : TracksQueries f run) :
    TracksQueries (fun G => g (f G)) (fun G => logMap g (run G)) where
  val_eq G := by simp only [logMap, h.val_eq]
  consistent G := h.consistent G
  agree ha := by simp only [logMap, h.agree ha]

theorem TracksQueries.congr {α : Type} {f f' : ByteOracleFn → α}
    {run : ByteOracleFn → α × OracleTrace} (h : TracksQueries f run)
    (heq : ∀ G, f G = f' G) :
    TracksQueries f' run where
  val_eq G := (h.val_eq G).trans (heq G)
  consistent := h.consistent
  agree := h.agree

/-- Query-logging variant of `v6TranscriptBatchHashG`. -/
def v6TranscriptBatchHashGWithLog (G : ByteOracleFn) (bytes : ByteList) :
    Digest32 × OracleTrace :=
  if validBlake3Input bytes then
    let k := Cryptix.CertiFRI.P3.DomainSep.v6Batch.transcriptInput (byteListToByteArray bytes)
    let d := G k
    (digestToDigest32 d, [(k, d)])
  else
    (v6TranscriptBatchHash bytes, [])

/-- Query-logging variant of `v6MerkleLeafHashCheckedG`. -/
def v6MerkleLeafHashCheckedGWithLog (G : ByteOracleFn) (rows : U64ListList) :
    LeafHashResult × OracleTrace :=
  let flat := flattenRowsChecked rows
  if validBlake3Input flat.bytes then
    let k := Cryptix.CertiFRI.P3.DomainSep.v6Batch.leafInput (byteListToByteArray flat.bytes)
    let d := G k
    ({ ok := flat.ok, digest := digest32ToDigestBytes (digestToDigest32 d) }, [(k, d)])
  else
    ({ ok := flat.ok
       digest := digest32ToDigestBytes (blake3HashBytesWithCv v6MerkleLeafCv (u32Lit 64) flat.bytes) },
     [])

/-- Query-logging variant of `v6MerkleCompressG`. -/
def v6MerkleCompressGWithLog (G : ByteOracleFn) (a b : DigestBytes) :
    DigestBytes × OracleTrace :=
  let k := Cryptix.CertiFRI.P3.DomainSep.v6Batch.nodeInput (digestBytesToP3 a) (digestBytesToP3 b)
  let d := G k
  (digest32ToDigestBytes (digestToDigest32 d), [(k, d)])

theorem v6TranscriptBatchHashGWithLog_tracks (bytes : ByteList) :
    TracksQueries (fun G => v6TranscriptBatchHashG G bytes)
      (fun G => v6TranscriptBatchHashGWithLog G bytes) where
  val_eq G := by
    unfold v6TranscriptBatchHashGWithLog v6TranscriptBatchHashG
    cases validBlake3Input bytes <;> rfl
  consistent G e he := by
    unfold v6TranscriptBatchHashGWithLog at he
    cases hv : validBlake3Input bytes with
    | false => simp [hv] at he
    | true =>
      simp only [hv, ↓reduceIte, List.mem_singleton] at he
      subst he; rfl
  agree ha := by
    unfold v6TranscriptBatchHashGWithLog at ha ⊢
    cases hv : validBlake3Input bytes with
    | false => rfl
    | true =>
      simp only [hv, ↓reduceIte, List.mem_singleton, forall_eq] at ha ⊢
      rw [ha]

theorem v6MerkleLeafHashCheckedGWithLog_tracks (rows : U64ListList) :
    TracksQueries (fun G => v6MerkleLeafHashCheckedG G rows)
      (fun G => v6MerkleLeafHashCheckedGWithLog G rows) where
  val_eq G := by
    unfold v6MerkleLeafHashCheckedGWithLog v6MerkleLeafHashCheckedG
    dsimp only
    cases validBlake3Input (flattenRowsChecked rows).bytes <;> rfl
  consistent G e he := by
    unfold v6MerkleLeafHashCheckedGWithLog at he
    dsimp only at he
    cases hv : validBlake3Input (flattenRowsChecked rows).bytes with
    | false => simp [hv] at he
    | true =>
      simp only [hv, ↓reduceIte, List.mem_singleton] at he
      subst he; rfl
  agree ha := by
    unfold v6MerkleLeafHashCheckedGWithLog at ha ⊢
    dsimp only at ha ⊢
    cases hv : validBlake3Input (flattenRowsChecked rows).bytes with
    | false => rfl
    | true =>
      simp only [hv, ↓reduceIte, List.mem_singleton, forall_eq] at ha ⊢
      rw [ha]

theorem v6MerkleCompressGWithLog_tracks (a b : DigestBytes) :
    TracksQueries (fun G => v6MerkleCompressG G a b)
      (fun G => v6MerkleCompressGWithLog G a b) where
  val_eq _ := rfl
  consistent G e he := by
    unfold v6MerkleCompressGWithLog at he
    simp only [List.mem_singleton] at he
    subst he; rfl
  agree ha := by
    unfold v6MerkleCompressGWithLog at ha ⊢
    simp only [List.mem_singleton, forall_eq] at ha ⊢
    rw [ha]

theorem v6TranscriptBatchHashGWithLog_allV6Batch (G : ByteOracleFn) (bytes : ByteList) :
    AllV6BatchQueries (v6TranscriptBatchHashGWithLog G bytes).2 := by
  intro e he
  unfold v6TranscriptBatchHashGWithLog at he
  cases hv : validBlake3Input bytes with
  | false => simp [hv] at he
  | true =>
    simp only [hv, ↓reduceIte, List.mem_singleton] at he
    subst he
    exact Or.inl ⟨_, rfl⟩

theorem v6MerkleLeafHashCheckedGWithLog_allV6Batch (G : ByteOracleFn) (rows : U64ListList) :
    AllV6BatchQueries (v6MerkleLeafHashCheckedGWithLog G rows).2 := by
  intro e he
  unfold v6MerkleLeafHashCheckedGWithLog at he
  dsimp only at he
  cases hv : validBlake3Input (flattenRowsChecked rows).bytes with
  | false => simp [hv] at he
  | true =>
    simp only [hv, ↓reduceIte, List.mem_singleton] at he
    subst he
    exact Or.inr (Or.inl ⟨_, rfl⟩)

theorem v6MerkleCompressGWithLog_allV6Batch (G : ByteOracleFn) (a b : DigestBytes) :
    AllV6BatchQueries (v6MerkleCompressGWithLog G a b).2 := by
  intro e he
  unfold v6MerkleCompressGWithLog at he
  simp only [List.mem_singleton] at he
  subst he
  exact Or.inr (Or.inr ⟨_, _, rfl⟩)

end CompressWrapPureG
