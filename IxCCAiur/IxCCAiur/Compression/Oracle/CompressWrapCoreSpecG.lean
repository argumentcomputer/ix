import IxCCAiur.Compression.Oracle.CompressWrapPureG
import IxCCAiur.Compression.WireBridge.MmcsHash
import IxCCAiur.Compression.WireBridge.MmcsExt3
import IxCCAiur.Compression.WireBridge.Transcript
import CryptixProofs.CertiFRI.P3.ByteOracle

/-! # Core Hash and Challenger Bridges for Arbitrary Byte Oracles (`CompressWrapCoreSpecG`)

Lifts the core hash and Fiat–Shamir challenger bridge lemmas from `CompressWrapCoreSpec`,
`WireBridge.MmcsHash`, `WireBridge.MmcsExt3`, `WireBridge.Transcript`, and
`WireBridge.PcsTranscript` from concrete keyed BLAKE3 to an arbitrary byte-level oracle
`G : Cryptix.CertiFRI.P3.DomainSep.KeyedInput → Cryptix.CertiFRI.P3.Digest`, reusing
`CompressWrapSpec.ChallengerRel` unchanged:

1. **Digest conversions:** `digest32ToDigestBytes_digestToDigest32`,
   `digest32Onto_digestToDigest32`.
2. **Protocol `v6` hash bridges (arbitrary `G`):**
   - `v6TranscriptBatchHashG_eq_oracle`, `v6TranscriptBatchHashG_eq` (matching
     `Cryptix.CertiFRI.P3.ByteOracle.transcriptOf .v6Batch G` and
     `G ((HashCall.transcript ...).input .v6Batch)`),
   - `v6MerkleLeafHashCheckedG_eq_raw`, `v6MerkleLeafHashCheckedG_eq` (matching
     `Cryptix.CertiFRI.P3.ByteOracle.baseHasherOf .v6Batch G`),
     `v6MerkleLeafHashCheckedG_eq_ext3` (matching `Cryptix.CertiFRI.P3.ByteOracle.ext3HasherOf .v6Batch G`),
   - `v6MerkleCompressG_eq`, `v6MerkleCompressG_eq_ext3`, `v6MerkleCompressG_digestBytesOf`,
     `compressOrderedG_eq` (matching `baseHasherOf .v6Batch G` / `ext3HasherOf .v6Batch G`),
   - `hashRows_flatOf`, `groupDigest_flatOf`, `verifyOpenings_ext3Of` (lifting
     `WireBridge.MmcsExt3` to `baseHasherOf sep G` / `ext3HasherOf sep G`).
3. **Fiat–Shamir challenger bridges (arbitrary `G`):**
   - `challengerOf_observe`, `challengerOf_observeAll_eq`, `challengerOf_observeAll_ne_nil`,
     `challengerOf_ok`,
   - `chSample8G_eq_sampleWord`, `chSample8G_len`,
   - `chSampleGlFuelG_eq_sampleBaseStrict`, `chSampleFieldG_eq` (and
     `chSampleGlG_eq_sampleBaseStrict`),
   - `chSampleExtG_eq_sampleExtStrict`, `chSampleExtG_raw`, `chSampleExtG_spec`,
     `chSampleExtG_eq` (driving `(ByteOracle.challengerOf .v6Batch G).sampleExt`),
   - `chSampleBitsG_eq_sampleBits`, `chSampleBitsG_eq`,
   - `pcsCheckWitnessG_sound`, `pcsCheckWitnessG_ok01`, `pcsCheckWitnessG_bridge`,
     `chCheckWitnessG_eq` (driving `(ByteOracle.challengerOf .v6Batch G).checkWitness`).

Zero `sorry`, zero `axiom`, zero `native_decide`, zero `bv_decide`, zero `partial`/`unsafe`;
standard axioms `[propext, Classical.choice, Quot.sound]` only. -/

set_option autoImplicit false

namespace CompressWrapCoreSpecG

open StarkWire CompressWrapPure CompressWrapSpec CompressWrapPureG WireBridge
open Cryptix.CertiFRI Cryptix.CertiFRI.P3

/-! ## Section 1: Digest Conversions -/

private theorem u64OfTwoU32_eq_u64BytesOfPair (lo hi : UInt32) :
    u64OfTwoU32 lo hi = u64BytesOfPair lo.toNat hi.toNat := by
  have hlo : lo.toNat < 2 ^ 32 := lo.toNat_lt
  have hhi : hi.toNat < 2 ^ 32 := hi.toNat_lt
  simp only [u64OfTwoU32, u64BytesOfPair, u64BytesOfU32, U64Bytes.mk.injEq]
  refine ⟨trivial, trivial, trivial, ?_, trivial, trivial, trivial, ?_⟩ <;> omega

theorem digest32ToDigestBytes_digestToDigest32 (d : Digest) :
    digest32ToDigestBytes (digestToDigest32 d) = digestBytesOf d := by
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩ := d
  simp only [digest32ToDigestBytes, digestToDigest32, digestBytesOf, u64OfTwoU32_eq_u64BytesOfPair]

theorem digest32Onto_digestToDigest32 (d : Digest) :
    byteListToByteArray (digest32Onto (digestToDigest32 d) .nil) = d.toBytes := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  change byteListToUInt8List (digest32Onto (digestToDigest32 d) .nil) = d.toBytes.data.toList
  rw [digest32Onto_toUInt8List, byteListToUInt8List, List.append_nil,
      Ix.Cert.MultiStark.digest_toBytes_eq_cvBytes]
  have hcv : digest32ToCV (digestToDigest32 d) = Ix.Cert.MultiStark.digestToCV d := rfl
  rw [hcv]
  exact Vector.toList_toArray.symm

theorem digest32ToBytes_digestToDigest32 (d : Digest) :
    (digest32ToBytes (digestToDigest32 d)).toList = d.toBytes.data.toList := by
  rw [Ix.Cert.MultiStark.digest_toBytes_eq_cvBytes]
  rfl

/-! ## Section 2: Protocol `v6` Transcript and MMCS Hash Bridges -/

/-- Exact oracle output of `v6TranscriptBatchHashG` on valid inputs within BLAKE3's chunk-counter
range. -/
theorem v6TranscriptBatchHashG_eq_oracle (G : ByteOracleFn) {bytes : ByteList}
    (hv : ValidBytes bytes) (hlen : byteListLen bytes ≤ 1024 * 2 ^ 64) :
    v6TranscriptBatchHashG G bytes =
      digestToDigest32
        (G ((Encoding.HashCall.transcript (byteListToByteArray bytes)).input .v6Batch)) := by
  have hok : validBlake3Input bytes = true := (validBlake3Input_eq_true_iff bytes).mpr ⟨hv, hlen⟩
  simp only [v6TranscriptBatchHashG, hok, ↓reduceIte, Encoding.HashCall.input]

/-- **Transcript hash equivalence (arbitrary `G`)**: on valid bytes of length `≤ 1024 * 2 ^ 64`,
the 32 flattened output bytes of `v6TranscriptBatchHashG G bytes` equal
`ByteOracle.transcriptOf .v6Batch G (byteListToByteArray bytes)`. -/
theorem v6TranscriptBatchHashG_eq (G : ByteOracleFn) {bytes : ByteList}
    (hv : ValidBytes bytes) (hlen : byteListLen bytes ≤ 1024 * 2 ^ 64) :
    byteListToByteArray (digest32Onto (v6TranscriptBatchHashG G bytes) .nil) =
      ByteOracle.transcriptOf .v6Batch G (byteListToByteArray bytes) := by
  rw [v6TranscriptBatchHashG_eq_oracle G hv hlen, digest32Onto_digestToDigest32]
  rfl

theorem v6MerkleLeafHashCheckedG_ok (G : ByteOracleFn) (rows : U64ListList) :
    (v6MerkleLeafHashCheckedG G rows).ok = (flattenRowsChecked rows).ok := rfl

theorem v6MerkleLeafHashCheckedG_valid (G : ByteOracleFn) (rows : U64ListList) :
    ValidDigestBytes (v6MerkleLeafHashCheckedG G rows).digest :=
  validDigestBytes_digest32ToDigestBytes _

/-- **Raw leaf hash equivalence (arbitrary `G`)**: preserves canonical `< p_GL` acceptance and
returns the `DomainSep.v6Batch.leafInput` oracle digest on valid flattened bytes within
`1024 * 2 ^ 64` bytes. -/
theorem v6MerkleLeafHashCheckedG_eq_raw (G : ByteOracleFn) {rows : U64ListList}
    (hv : ValidU64ListListBytes rows)
    (hlen : byteListLen (flattenRowsChecked rows).bytes ≤ 1024 * 2 ^ 64) :
    ((v6MerkleLeafHashCheckedG G rows).ok = 1 ↔ ValidCanonicalU64ListList rows) ∧
    ValidDigestBytes (v6MerkleLeafHashCheckedG G rows).digest ∧
    (v6MerkleLeafHashCheckedG G rows).digest =
      digestBytesOf
        (G (DomainSep.v6Batch.leafInput (byteListToByteArray (flattenRowsChecked rows).bytes))) := by
  obtain ⟨hvFlat, hokFlat⟩ := flattenRowsChecked_sound rows hv
  have hok : validBlake3Input (flattenRowsChecked rows).bytes = true :=
    (validBlake3Input_eq_true_iff _).mpr ⟨hvFlat, hlen⟩
  refine ⟨hokFlat, v6MerkleLeafHashCheckedG_valid G rows, ?_⟩
  simp only [v6MerkleLeafHashCheckedG, hok, ↓reduceIte, digest32ToDigestBytes_digestToDigest32]

/-- **Base-row leaf hash equivalence (arbitrary `G`)**: mirrors `WireBridge.v6MerkleLeafHashChecked_eq`
against `ByteOracle.baseHasherOf .v6Batch G`. -/
theorem v6MerkleLeafHashCheckedG_eq (G : ByteOracleFn) {rows : U64ListList} {xs : List Goldilocks}
    (hrel : LRel WRel (flatWords rows) xs) (hlen : 8 * xs.length ≤ 1024 * 2 ^ 64) :
    (v6MerkleLeafHashCheckedG G rows).ok = 1 ∧
      (v6MerkleLeafHashCheckedG G rows).digest =
        digestBytesOf ((ByteOracle.baseHasherOf .v6Batch G).hashRows xs.toArray) := by
  have hvalid := validU64ListListBytes_of (LRel.forall_left (fun _ _ h => h.1) hrel)
  have hcan := validCanonicalU64ListList_of (LRel.forall_left (fun x a h =>
    ⟨h.1, by rw [show u64BytesToNat x = u64Val x from rfl, h.2]; exact a.toNat_lt_order⟩) hrel)
  have hbytes : byteListToUInt8List (flattenRowsChecked rows).bytes =
      (Hashers.rowBytes xs.toArray).data.toList := by
    rw [byteListToUInt8List_flattenRowsChecked, flatMap_wordU8s hrel, Encoding.rowBytes_toList]
  have hblen : byteListLen (flattenRowsChecked rows).bytes ≤ 1024 * 2 ^ 64 := by
    rw [← length_byteListToUInt8List, hbytes, Encoding.rowBytes_toList, List.length_flatMap]
    simp only [Encoding.elemBytes_length, List.map_const', List.sum_replicate, smul_eq_mul]
    omega
  obtain ⟨hok, -, hdig⟩ := v6MerkleLeafHashCheckedG_eq_raw G hvalid hblen
  refine ⟨hok.mpr hcan, ?_⟩
  rw [hdig]
  have hba : byteListToByteArray (flattenRowsChecked rows).bytes = Hashers.rowBytes xs.toArray :=
    Encoding.bytes_eq_of_toList (by simpa [byteListToByteArray] using hbytes)
  rw [hba]
  rfl

/-- **Extension-row leaf hash equivalence (arbitrary `G`)**: on rows matching the flattened base
coordinates `coords3 xs`, `v6MerkleLeafHashCheckedG G rows` agrees with
`ByteOracle.ext3HasherOf .v6Batch G`. -/
theorem v6MerkleLeafHashCheckedG_eq_ext3 (G : ByteOracleFn) {rows : U64ListList}
    {xs : List GoldilocksExt3}
    (hrel : LRel WRel (flatWords rows) (coords3 xs)) (hlen : 24 * xs.length ≤ 1024 * 2 ^ 64) :
    (v6MerkleLeafHashCheckedG G rows).ok = 1 ∧
      (v6MerkleLeafHashCheckedG G rows).digest =
        digestBytesOf ((ByteOracle.ext3HasherOf .v6Batch G).hashRows xs.toArray) := by
  have hclen : (coords3 xs).length = 3 * xs.length := by
    simp only [coords3, List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
      List.sum_replicate, smul_eq_mul]
    omega
  obtain ⟨hok, hdig⟩ := v6MerkleLeafHashCheckedG_eq G hrel (by omega)
  refine ⟨hok, ?_⟩
  rw [hdig]
  congr 1
  simp only [ByteOracle.baseHasherOf, ByteOracle.ext3HasherOf]
  congr 3
  apply Array.toList_inj.mp
  rw [Encoding.flatten3_toList]
  rfl

/-- **Node compression equivalence (arbitrary `G`)**: mirrors `WireBridge.v6MerkleCompress_eq`
unconditionally against `ByteOracle.baseHasherOf .v6Batch G`. -/
theorem v6MerkleCompressG_eq (G : ByteOracleFn) (a b : DigestBytes) :
    v6MerkleCompressG G a b =
      digestBytesOf
        ((ByteOracle.baseHasherOf .v6Batch G).compress (digestBytesToP3 a) (digestBytesToP3 b)) := by
  unfold v6MerkleCompressG
  rw [digest32ToDigestBytes_digestToDigest32]
  rfl

/-- Node compression equivalence against `ByteOracle.ext3HasherOf .v6Batch G`. -/
theorem v6MerkleCompressG_eq_ext3 (G : ByteOracleFn) (a b : DigestBytes) :
    v6MerkleCompressG G a b =
      digestBytesOf
        ((ByteOracle.ext3HasherOf .v6Batch G).compress (digestBytesToP3 a) (digestBytesToP3 b)) :=
  v6MerkleCompressG_eq G a b

theorem v6MerkleCompressG_digestBytesOf (G : ByteOracleFn) (a b : Digest) :
    v6MerkleCompressG G (digestBytesOf a) (digestBytesOf b) =
      digestBytesOf ((ByteOracle.baseHasherOf .v6Batch G).compress a b) := by
  rw [v6MerkleCompressG_eq, digestBytesToP3_digestBytesOf, digestBytesToP3_digestBytesOf]

theorem v6MerkleCompressG_valid (G : ByteOracleFn) (a b : DigestBytes) :
    ValidDigestBytes (v6MerkleCompressG G a b) :=
  validDigestBytes_digest32ToDigestBytes _

theorem v6MerkleCompressG_toP3 (G : ByteOracleFn) (a b : DigestBytes) :
    digestBytesToP3 (v6MerkleCompressG G a b) =
      (ByteOracle.baseHasherOf .v6Batch G).compress (digestBytesToP3 a) (digestBytesToP3 b) := by
  rw [v6MerkleCompressG_eq, digestBytesToP3_digestBytesOf]

theorem compressOrderedG_eq (G : ByteOracleFn) (bit : Nat) (a b : DigestBytes) :
    compressOrderedG G bit a b =
      if bit == 0 then
        digestBytesOf
          ((ByteOracle.baseHasherOf .v6Batch G).compress (digestBytesToP3 a) (digestBytesToP3 b))
      else
        digestBytesOf
          ((ByteOracle.baseHasherOf .v6Batch G).compress (digestBytesToP3 b) (digestBytesToP3 a)) := by
  unfold compressOrderedG
  rw [v6MerkleCompressG_eq, v6MerkleCompressG_eq]

theorem hashRows_flatOf (sep : DomainSep) (G : ByteOracleFn) (xs : List GoldilocksExt3) :
    (ByteOracle.ext3HasherOf sep G).hashRows xs.toArray =
      (ByteOracle.baseHasherOf sep G).hashRows (coords3 xs).toArray := by
  simp only [ByteOracle.ext3HasherOf, ByteOracle.baseHasherOf]
  congr 3
  apply Array.toList_inj.mp
  rw [Encoding.flatten3_toList]
  rfl

theorem groupDigest_flatOf (sep : DomainSep) (G : ByteOracleFn) (dims : List Dimensions)
    (rows : List (Array GoldilocksExt3)) (h : Nat) :
    Merkle.groupDigest (ByteOracle.ext3HasherOf sep G) dims rows h =
      Merkle.groupDigest (ByteOracle.baseHasherOf sep G) (flatDims dims) (flatRows rows) h := by
  unfold Merkle.groupDigest
  rw [groupRows_flat, hashRows_flatOf]

theorem climb_flatOf (sep : DomainSep) (G : ByteOracleFn) (dims : List Dimensions)
    (rows : List (Array GoldilocksExt3)) :
    ∀ (h index : Nat) (digest : Digest) (path : List Digest),
      Merkle.climb (ByteOracle.ext3HasherOf sep G) dims rows h index digest path =
        Merkle.climb (ByteOracle.baseHasherOf sep G) (flatDims dims) (flatRows rows)
          h index digest path
  | _, _, _, [] => rfl
  | h, index, digest, sibling :: path => by
    simp only [Merkle.climb]
    rw [climb_flatOf sep G dims rows]
    congr 1
    simp only [Merkle.inject, Merkle.parent, hasHeight_flat, groupDigest_flatOf]
    rfl

theorem verifyOpening_flatOf (sep : DomainSep) (G : ByteOracleFn) (root : Digest)
    (dims : Array Dimensions) (index : Nat) (rows : Array (Array GoldilocksExt3))
    (path : List Digest) :
    Merkle.verifyOpening (ByteOracle.ext3HasherOf sep G) root dims index rows path =
      Merkle.verifyOpening (ByteOracle.baseHasherOf sep G) root (flatDims dims.toList).toArray
        index (flatRows rows.toList).toArray path := by
  unfold Merkle.verifyOpening
  have hs : (flatDims dims.toList).toArray.size = dims.size := by simp [flatDims]
  simp only [hs, maxLogHeight_flat, widthsMatch_flat, climb_flatOf, groupDigest_flatOf]

/-- Lifts `WireBridge.verifyOpenings_ext3` to arbitrary `G` under `ByteOracle.ext3HasherOf` /
`ByteOracle.baseHasherOf`. -/
theorem verifyOpenings_ext3Of (sep : DomainSep) (G : ByteOracleFn) (root : Digest)
    (dims : Array Dimensions) (indices : Array Nat) (opened : Array (Array (Array GoldilocksExt3)))
    (paths : Array (List Digest)) :
    Merkle.verifyOpenings (ByteOracle.ext3HasherOf sep G) root dims indices opened paths =
      Merkle.verifyOpenings (ByteOracle.baseHasherOf sep G) root (flatDims dims.toList).toArray
        indices (opened.map fun r => (flatRows r.toList).toArray) paths := by
  unfold Merkle.verifyOpenings
  simp only [Array.size_map]
  congr 1
  apply List.all_congr rfl
  intro t
  rw [Array.getElem?_map]
  cases indices[t]? <;> cases opened[t]? <;> cases paths[t]? <;> simp [verifyOpening_flatOf]

/-! ## Section 3: Fiat–Shamir Challenger Bridges (reusing `CompressWrapSpec.ChallengerRel`) -/

theorem challengerOf_observe (G : ByteOracleFn) (s : Cryptix.CertiFRI.P3.ChallengerState)
    (o : Observation Goldilocks GoldilocksExt3 Digest) :
    (ByteOracle.challengerOf .v6Batch G).observe s o = s.observeBytes (Encoding.obs3Bytes o) :=
  observe_v6 s o

theorem challengerOf_observeAll_eq (G : ByteOracleFn) (s : Cryptix.CertiFRI.P3.ChallengerState)
    (l : List (Observation Goldilocks GoldilocksExt3 Digest)) :
    (ByteOracle.challengerOf .v6Batch G).observeAll s l = challenger3V6Batch.observeAll s l := by
  have aux (C₁ C₂ : Challenger Cryptix.CertiFRI.P3.ChallengerState Goldilocks GoldilocksExt3 Digest)
      (hobs : ∀ s' o, C₁.observe s' o = C₂.observe s' o)
      (os : List (Observation Goldilocks GoldilocksExt3 Digest)) :
      ∀ s', C₁.observeAll s' os = C₂.observeAll s' os := by
    induction os with
    | nil => intro _; rfl
    | cons o os ih =>
      intro s'
      simp only [Challenger.observeAll, List.foldl_cons] at ih ⊢
      rw [hobs s' o]
      exact ih (C₂.observe s' o)
  exact aux _ _ (fun s' o => by rw [challengerOf_observe, observe_v6]) l s

theorem challengerOf_observeAll_ne_nil (G : ByteOracleFn) (s : Cryptix.CertiFRI.P3.ChallengerState)
    (l : List (Observation Goldilocks GoldilocksExt3 Digest)) (hl : l ≠ []) :
    (ByteOracle.challengerOf .v6Batch G).observeAll s l =
      s.observeBytes (Encoding.obs3ListBytes l) := by
  rw [challengerOf_observeAll_eq]
  exact observeAll_ne_nil s l hl

theorem challengerOf_ok (G : ByteOracleFn) (s : Cryptix.CertiFRI.P3.ChallengerState) :
    (ByteOracle.challengerOf .v6Batch G).ok s = !s.exhausted := rfl

private theorem pack_le_u64 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    ((((((((0 : UInt64) ||| (b0.toUInt64 <<< 0)) ||| (b1.toUInt64 <<< 8)) |||
      (b2.toUInt64 <<< 16)) ||| (b3.toUInt64 <<< 24)) ||| (b4.toUInt64 <<< 32)) |||
      (b5.toUInt64 <<< 40)) ||| (b6.toUInt64 <<< 48)) ||| (b7.toUInt64 <<< 56) =
    UInt64.ofNat
      ((b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat) +
        4294967296 * (b4.toNat + 256 * b5.toNat + 65536 * b6.toNat + 16777216 * b7.toNat)) := by
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  have h4 := b4.toNat_lt; have h5 := b5.toNat_lt; have h6 := b6.toNat_lt; have h7 := b7.toNat_lt
  have hsum :
      (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat) +
        4294967296 * (b4.toNat + 256 * b5.toNat + 65536 * b6.toNat + 16777216 * b7.toNat) < 2 ^ 64 := by
    omega
  have lor_mul_pow : ∀ (a b k : Nat), a < 2 ^ k → (a ||| (b * 2 ^ k)) = a + b * 2 ^ k := by
    intro a b k ha
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or, Nat.testBit_mul_two_pow]
    have hbit : (a + b * 2 ^ k).testBit i = if i < k then a.testBit i else b.testBit (i - k) := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      split_ifs with hi
      · have hpow : 2 ^ k = 2 ^ (k - i) * 2 ^ i := by
          rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
        have hstep : 2 ^ (k - i) = 2 ^ (k - i - 1) * 2 := by
          conv => lhs; rw [show k - i = (k - i - 1) + 1 by omega, Nat.pow_succ]
        rw [hpow, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i), hstep,
            ← Nat.mul_assoc, Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod]
        have hmod : (a / 2 ^ i + b * 2 ^ (k - i - 1) * 2) % 2 = (a / 2 ^ i) % 2 := by omega
        rw [hmod]
      · have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by
          rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
        rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k),
            Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [hbit]
    by_cases hi : i < k
    · have : ¬ k ≤ i := by omega
      simp [hi, this]
    · have ha_lt : a < 2 ^ i :=
        lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega))
      have : a.testBit i = false := by
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt ha_lt]; rfl
      have hge : k ≤ i := by omega
      simp [hi, hge, this]
  have hsh (x : UInt8) (k : Nat) (hk : k ≤ 56) :
      (x.toUInt64 <<< UInt64.ofNat k).toNat = x.toNat * 2 ^ k := by
    rw [UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64]
    have hmod : (UInt64.ofNat k).toNat % 64 = k := by
      rw [UInt64.toNat_ofNat']; omega
    rw [hmod, Nat.shiftLeft_eq]
    have hx := x.toNat_lt
    have hpow : 2 ^ k ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hk
    have hmul : x.toNat * 2 ^ k < 2 ^ 64 := by
      have : x.toNat * 2 ^ k ≤ 255 * 2 ^ 56 := Nat.mul_le_mul (by omega) hpow
      omega
    exact Nat.mod_eq_of_lt hmul
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hsum]
  simp only [UInt64.toNat_or, UInt64.toNat_zero, Nat.zero_or]
  rw [show (0 : UInt64) = UInt64.ofNat 0 from rfl, hsh b0 0 (by decide),
      show (8 : UInt64) = UInt64.ofNat 8 from rfl, hsh b1 8 (by decide),
      show (16 : UInt64) = UInt64.ofNat 16 from rfl, hsh b2 16 (by decide),
      show (24 : UInt64) = UInt64.ofNat 24 from rfl, hsh b3 24 (by decide),
      show (32 : UInt64) = UInt64.ofNat 32 from rfl, hsh b4 32 (by decide),
      show (40 : UInt64) = UInt64.ofNat 40 from rfl, hsh b5 40 (by decide),
      show (48 : UInt64) = UInt64.ofNat 48 from rfl, hsh b6 48 (by decide),
      show (56 : UInt64) = UInt64.ofNat 56 from rfl, hsh b7 56 (by decide)]
  rw [Nat.pow_zero, Nat.mul_one,
      lor_mul_pow b0.toNat b1.toNat 8 h0,
      lor_mul_pow _ b2.toNat 16 (by omega),
      lor_mul_pow _ b3.toNat 24 (by omega),
      lor_mul_pow _ b4.toNat 32 (by omega),
      lor_mul_pow _ b5.toNat 40 (by omega),
      lor_mul_pow _ b6.toNat 48 (by omega),
      lor_mul_pow _ b7.toNat 56 (by omega)]
  omega

private theorem pop8Bytes_sound (out : ByteList) (hv : ValidBytes out) (hlen : 8 ≤ byteListLen out) :
    let p := pop8Bytes out
    ValidU64Bytes p.word ∧
    ValidBytes p.state.output ∧
    byteListLen p.state.output = byteListLen out - 8 ∧
    byteListToUInt8List out =
      [UInt8.ofNat p.word.b0, UInt8.ofNat p.word.b1, UInt8.ofNat p.word.b2, UInt8.ofNat p.word.b3,
       UInt8.ofNat p.word.b4, UInt8.ofNat p.word.b5, UInt8.ofNat p.word.b6, UInt8.ofNat p.word.b7] ++
      byteListToUInt8List p.state.output := by
  rcases out with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, rest⟩⟩⟩⟩⟩⟩⟩⟩
  · simp [byteListLen] at hlen
  · simp [byteListLen] at hlen
  · simp [byteListLen] at hlen
  · simp [byteListLen] at hlen
  · simp [byteListLen] at hlen
  · simp [byteListLen] at hlen
  · simp [byteListLen] at hlen
  · simp [byteListLen] at hlen
  · rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, hrest⟩
    have hr (b : Nat) (hb : b < 256) (s : ByteList) :
        readU8 (.cons b s) = { ok := 1, val := b, rest := s } := by
      simp [readU8, hb]
    unfold pop8Bytes
    simp only [hr b0 h0, hr b1 h1, hr b2 h2, hr b3 h3, hr b4 h4, hr b5 h5, hr b6 h6, hr b7 h7]
    exact ⟨⟨h0, h1, h2, h3, h4, h5, h6, h7⟩, hrest, by simp [byteListLen]; omega, rfl⟩

private theorem sampleWord_of_output_cons8 (hash : ByteArray → ByteArray)
    (inp : ByteArray) (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) (rest : List UInt8) (exh : Bool) :
    Cryptix.CertiFRI.P3.ChallengerState.sampleWord hash
      { input := inp, output := b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, exhausted := exh } =
    (UInt64.ofNat
      ((b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat) +
        4294967296 * (b4.toNat + 256 * b5.toNat + 65536 * b6.toNat + 16777216 * b7.toNat)),
      { input := inp, output := rest, exhausted := exh }) := by
  unfold Cryptix.CertiFRI.P3.ChallengerState.sampleWord Cryptix.CertiFRI.P3.ChallengerState.sampleBytes
    Cryptix.CertiFRI.P3.ChallengerState.sampleByte
  dsimp only
  exact Prod.ext (pack_le_u64 b0 b1 b2 b3 b4 b5 b6 b7) rfl

private theorem byteArray_toList_loop_eq (bs : ByteArray) :
    ∀ (k i : Nat) (r : List UInt8), bs.size - i = k →
      ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i
  | 0, i, r, hk => by
    have hge : ¬ i < bs.size := by omega
    have hlen : bs.data.toList.length ≤ i := by
      have : bs.data.toList.length = bs.size := Array.length_toList
      omega
    rw [ByteArray.toList.loop, ite_eq_right hge, List.drop_eq_nil_of_le hlen, List.append_nil]
  | k + 1, i, r, hk => by
    have hlt : i < bs.size := by omega
    have hltL : i < bs.data.toList.length := by
      have : bs.data.toList.length = bs.size := Array.length_toList
      omega
    rw [ByteArray.toList.loop, ite_eq_left hlt, byteArray_toList_loop_eq bs k (i + 1) _ (by omega)]
    have hget : bs.get! i = bs.data.toList[i]'hltL := by
      simp [ByteArray.get!, hlt]
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, hget, List.getElem_cons_drop]

private theorem byteArray_toList_eq_data_toList (bs : ByteArray) :
    bs.toList = bs.data.toList := by
  simpa [ByteArray.toList] using byteArray_toList_loop_eq bs bs.size 0 [] (by omega)

/-- **Challenger `sampleWord` equivalence (arbitrary `G`)**: mirrors
`CompressWrapSpec.chSample8_eq_sampleWord` with `ByteOracle.transcriptOf .v6Batch G`, reusing
`CompressWrapSpec.ChallengerRel` unchanged. -/
theorem chSample8G_eq_sampleWord (G : ByteOracleFn) {st : CompressWrapPure.ChallengerState}
    {s : Cryptix.CertiFRI.P3.ChallengerState} (hrel : ChallengerRel st s) :
    let out := chSample8G G st
    let p3 := Cryptix.CertiFRI.P3.ChallengerState.sampleWord (ByteOracle.transcriptOf .v6Batch G) s
    ValidU64Bytes out.word ∧
    UInt64.ofNat (u64BytesToNat out.word) = p3.1 ∧
    ChallengerRel out.state p3.2 := by
  rcases hrel with ⟨hvI, hvO, hbdI, hmod8, hinpEq, houtEq, hexh⟩
  cases hstOut : st.output with
  | nil =>
    have hsOut : s.output = [] := by rw [houtEq, hstOut]; rfl
    set h := v6TranscriptBatchHashG G st.input
    set fwd := digest32Onto h .nil
    set rev := byteListRevOnto fwd .nil
    have hvfwd : ValidBytes fwd := validBytes_digest32Onto h trivial
    have hlfwd : byteListLen fwd = 32 := by
      simp [fwd, byteListLen_digest32Onto, byteListLen]
    have hvrev : ValidBytes rev := validBytes_revOnto hvfwd trivial
    have hlrev : byteListLen rev = 32 := by
      rw [← byteListToUInt8List_length, byteListRevOnto_toUInt8List, byteListToUInt8List,
          List.append_nil, List.length_reverse, byteListToUInt8List_length, hlfwd]
    have hpop := pop8Bytes_sound rev hvrev (by omega)
    have hdigEq : ByteOracle.transcriptOf .v6Batch G s.input = byteListToByteArray fwd := by
      rw [hinpEq]
      exact (v6TranscriptBatchHashG_eq G hvI hbdI).symm
    have hrevList : (ByteOracle.transcriptOf .v6Batch G s.input).toList.reverse =
        byteListToUInt8List rev := by
      rw [hdigEq, byteListRevOnto_toUInt8List, byteListToUInt8List, List.append_nil,
          byteArray_toList_eq_data_toList]
      simp only [byteListToByteArray, List.toList_toArray]
    have hpopBytes := hpop.2.2.2
    have hvW := hpop.1
    have hbn (k : Nat) (hk : k < 256) : (UInt8.ofNat k).toNat = k := by
      rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hk]
    have hs1 : Cryptix.CertiFRI.P3.ChallengerState.sampleWord (ByteOracle.transcriptOf .v6Batch G) s =
        (UInt64.ofNat (u64BytesToNat (pop8Bytes rev).word),
         { input := byteListToByteArray fwd
           output := byteListToUInt8List (pop8Bytes rev).state.output
           exhausted := false }) := by
      unfold Cryptix.CertiFRI.P3.ChallengerState.sampleWord Cryptix.CertiFRI.P3.ChallengerState.sampleBytes
      have hfirst : Cryptix.CertiFRI.P3.ChallengerState.sampleByte (ByteOracle.transcriptOf .v6Batch G) s =
          (UInt8.ofNat (pop8Bytes rev).word.b0,
           { input := byteListToByteArray fwd
             output := UInt8.ofNat (pop8Bytes rev).word.b1 :: UInt8.ofNat (pop8Bytes rev).word.b2 ::
               UInt8.ofNat (pop8Bytes rev).word.b3 :: UInt8.ofNat (pop8Bytes rev).word.b4 ::
               UInt8.ofNat (pop8Bytes rev).word.b5 :: UInt8.ofNat (pop8Bytes rev).word.b6 ::
               UInt8.ofNat (pop8Bytes rev).word.b7 :: byteListToUInt8List (pop8Bytes rev).state.output
             exhausted := false }) := by
        unfold Cryptix.CertiFRI.P3.ChallengerState.sampleByte
        rw [hsOut]; dsimp only
        rw [hrevList, hpopBytes, hdigEq]
        rfl
      rw [hfirst]
      dsimp only [Cryptix.CertiFRI.P3.ChallengerState.sampleBytes, Cryptix.CertiFRI.P3.ChallengerState.sampleByte]
      refine Prod.ext ?_ rfl
      change ((((((((0 : UInt64) ||| ((UInt8.ofNat (pop8Bytes rev).word.b0).toUInt64 <<< 0)) |||
        ((UInt8.ofNat (pop8Bytes rev).word.b1).toUInt64 <<< 8)) |||
        ((UInt8.ofNat (pop8Bytes rev).word.b2).toUInt64 <<< 16)) |||
        ((UInt8.ofNat (pop8Bytes rev).word.b3).toUInt64 <<< 24)) |||
        ((UInt8.ofNat (pop8Bytes rev).word.b4).toUInt64 <<< 32)) |||
        ((UInt8.ofNat (pop8Bytes rev).word.b5).toUInt64 <<< 40)) |||
        ((UInt8.ofNat (pop8Bytes rev).word.b6).toUInt64 <<< 48)) |||
        ((UInt8.ofNat (pop8Bytes rev).word.b7).toUInt64 <<< 56) = _
      rw [pack_le_u64,
          hbn _ hvW.1, hbn _ hvW.2.1, hbn _ hvW.2.2.1, hbn _ hvW.2.2.2.1,
          hbn _ hvW.2.2.2.2.1, hbn _ hvW.2.2.2.2.2.1, hbn _ hvW.2.2.2.2.2.2.1,
          hbn _ hvW.2.2.2.2.2.2.2]
      rfl
    unfold chSample8G
    rw [hstOut]
    change ValidU64Bytes (pop8Bytes rev).word ∧ _ ∧ _
    rw [hs1]
    exact ⟨hvW, rfl, ⟨hvfwd, hpop.2.1, by rw [hlfwd]; decide, by rw [hpop.2.2.1, hlrev],
      rfl, rfl, rfl⟩⟩
  | cons b rest =>
    have hge8 : 8 ≤ byteListLen (.cons b rest) := by
      rw [hstOut] at hmod8
      have hpos : 1 ≤ byteListLen (.cons b rest) := by simp [byteListLen]
      omega
    rw [hstOut] at hvO houtEq hmod8
    have hpop := pop8Bytes_sound (.cons b rest) hvO hge8
    have hvW := hpop.1
    have hbn (k : Nat) (hk : k < 256) : (UInt8.ofNat k).toNat = k := by
      rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hk]
    have hsEq : s = { input := byteListToByteArray st.input
                      output := UInt8.ofNat (pop8Bytes (.cons b rest)).word.b0 ::
                        UInt8.ofNat (pop8Bytes (.cons b rest)).word.b1 ::
                        UInt8.ofNat (pop8Bytes (.cons b rest)).word.b2 ::
                        UInt8.ofNat (pop8Bytes (.cons b rest)).word.b3 ::
                        UInt8.ofNat (pop8Bytes (.cons b rest)).word.b4 ::
                        UInt8.ofNat (pop8Bytes (.cons b rest)).word.b5 ::
                        UInt8.ofNat (pop8Bytes (.cons b rest)).word.b6 ::
                        UInt8.ofNat (pop8Bytes (.cons b rest)).word.b7 ::
                        byteListToUInt8List (pop8Bytes (.cons b rest)).state.output
                      exhausted := false } := by
      cases s; simp only [Cryptix.CertiFRI.P3.ChallengerState.mk.injEq] at hinpEq houtEq hexh ⊢
      exact ⟨hinpEq, houtEq.trans hpop.2.2.2, hexh⟩
    have hsw : Cryptix.CertiFRI.P3.ChallengerState.sampleWord (ByteOracle.transcriptOf .v6Batch G) s =
        (UInt64.ofNat (u64BytesToNat (pop8Bytes (.cons b rest)).word),
         { input := byteListToByteArray st.input
           output := byteListToUInt8List (pop8Bytes (.cons b rest)).state.output
           exhausted := false }) := by
      rw [hsEq, sampleWord_of_output_cons8]
      refine Prod.ext ?_ rfl
      rw [hbn _ hvW.1, hbn _ hvW.2.1, hbn _ hvW.2.2.1, hbn _ hvW.2.2.2.1,
          hbn _ hvW.2.2.2.2.1, hbn _ hvW.2.2.2.2.2.1, hbn _ hvW.2.2.2.2.2.2.1,
          hbn _ hvW.2.2.2.2.2.2.2]
      rfl
    unfold chSample8G
    rw [hstOut]
    dsimp only
    rw [hsw]
    exact ⟨hvW, rfl, ⟨hvI, hpop.2.1, hbdI, by rw [hpop.2.2.1]; omega, rfl, rfl, rfl⟩⟩

theorem chSample8G_eq_nonempty (G : ByteOracleFn) (st : CompressWrapPure.ChallengerState)
    (b : Nat) (rest : ByteList) (ho : st.output = .cons b rest) :
    chSample8G G st = chSample8 st := by
  unfold chSample8G chSample8
  rw [ho]

theorem chSample8G_len (G : ByteOracleFn) (st : CompressWrapPure.ChallengerState)
    (h : st.output = .nil ∨ byteListLen st.input = 32) :
    byteListLen (chSample8G G st).state.input = 32 := by
  cases ho : st.output with
  | nil => simp only [chSample8G, ho, byteListLen_digest32Onto, byteListLen]
  | cons _ _ =>
    simp only [chSample8G, ho]
    rcases h with h | h
    · rw [ho] at h; cases h
    · exact h

theorem chSampleGlFuelG_ok01 (G : ByteOracleFn) :
    ∀ (k : Nat) (st : CompressWrapPure.ChallengerState),
      (chSampleGlFuelG G k st).ok = 0 ∨ (chSampleGlFuelG G k st).ok = 1
  | 0, _ => Or.inl rfl
  | k + 1, st => by
    unfold chSampleGlFuelG
    dsimp only
    split
    · exact Or.inr rfl
    · exact chSampleGlFuelG_ok01 G k _

theorem chSampleGlG_ok01 (G : ByteOracleFn) (st : CompressWrapPure.ChallengerState) :
    (chSampleGlG G st).ok = 0 ∨ (chSampleGlG G st).ok = 1 :=
  chSampleGlFuelG_ok01 G 64 st

theorem chSampleExtG_ok01 (G : ByteOracleFn) (st : CompressWrapPure.ChallengerState) :
    (chSampleExtG G st).ok = 0 ∨ (chSampleExtG G st).ok = 1 := by
  unfold chSampleExtG
  dsimp only
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  exact Or.inr rfl

theorem chSampleGlFuelG_len (G : ByteOracleFn) :
    ∀ (k : Nat) (st : CompressWrapPure.ChallengerState),
      (st.output = .nil ∨ byteListLen st.input = 32) → (chSampleGlFuelG G k st).ok = 1 →
      byteListLen (chSampleGlFuelG G k st).state.input = 32
  | 0, _, _, hok => by simp [chSampleGlFuelG] at hok
  | k + 1, st, h, hok => by
    unfold chSampleGlFuelG at hok ⊢
    dsimp only at hok ⊢
    have h8 := chSample8G_len G st h
    split
    · exact h8
    · rename_i hc
      rw [ite_eq_right hc] at hok
      exact chSampleGlFuelG_len G k _ (Or.inr h8) hok

theorem chSampleExtG_len (G : ByteOracleFn) (st : CompressWrapPure.ChallengerState)
    (h : st.output = .nil ∨ byteListLen st.input = 32) (hok : (chSampleExtG G st).ok = 1) :
    byteListLen (chSampleExtG G st).state.input = 32 := by
  unfold chSampleExtG at hok ⊢
  dsimp only at hok ⊢
  by_cases h0 : ((chSampleGlG G st).ok == 0) = true
  · rw [ite_eq_left h0] at hok; simp at hok
  rw [ite_eq_right h0] at hok ⊢
  have o0 : (chSampleGlG G st).ok = 1 := by
    have := chSampleGlG_ok01 G st; simp at h0; omega
  have l0 := chSampleGlFuelG_len G 64 st h o0
  by_cases h1 : ((chSampleGlG G (chSampleGlG G st).state).ok == 0) = true
  · rw [ite_eq_left h1] at hok; simp at hok
  rw [ite_eq_right h1] at hok ⊢
  have o1 : (chSampleGlG G (chSampleGlG G st).state).ok = 1 := by
    have := chSampleGlG_ok01 G (chSampleGlG G st).state; simp at h1; omega
  have l1 := chSampleGlFuelG_len G 64 _ (Or.inr l0) o1
  by_cases h2 : ((chSampleGlG G (chSampleGlG G (chSampleGlG G st).state).state).ok == 0) = true
  · rw [ite_eq_left h2] at hok; simp at hok
  rw [ite_eq_right h2]
  have o2 : (chSampleGlG G (chSampleGlG G (chSampleGlG G st).state).state).ok = 1 := by
    have := chSampleGlG_ok01 G (chSampleGlG G (chSampleGlG G st).state).state; simp at h2; omega
  exact chSampleGlFuelG_len G 64 _ (Or.inr l1) o2

theorem chSampleGlFuelG_eq_sampleBaseStrict (G : ByteOracleFn) :
    ∀ (k fuel : Nat) {st : CompressWrapPure.ChallengerState} {s : Cryptix.CertiFRI.P3.ChallengerState},
      k ≤ fuel →
      ChallengerRel st s →
      (chSampleGlFuelG G k st).ok = 1 →
      ∃ (a : Goldilocks) (s' : Cryptix.CertiFRI.P3.ChallengerState),
        Cryptix.CertiFRI.P3.ChallengerState.sampleBaseWith (ByteOracle.transcriptOf .v6Batch G) fuel s =
          some (a, s') ∧
        ValidU64Bytes (chSampleGlFuelG G k st).raw ∧
        (chSampleGlFuelG G k st).val = u64BytesToNat (chSampleGlFuelG G k st).raw ∧
        (chSampleGlFuelG G k st).val < glPrime ∧
        a.val.toNat = (chSampleGlFuelG G k st).val ∧
        ChallengerRel (chSampleGlFuelG G k st).state s'
  | 0, _, _, _, _, _, hok => by simp [chSampleGlFuelG] at hok
  | k + 1, fuel, st, s, hle, hrel, hok => by
    obtain ⟨fuel', rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨hvW, hwEq, hrel'⟩ := chSample8G_eq_sampleWord G hrel
    have hlt64 : u64BytesToNat (chSample8G G st).word < 2 ^ 64 := u64BytesToNat_lt _ hvW
    have hp3_toNat :
        (Cryptix.CertiFRI.P3.ChallengerState.sampleWord (ByteOracle.transcriptOf .v6Batch G) s).1.toNat =
          u64BytesToNat (chSample8G G st).word := by
      rw [← hwEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt64]
    unfold chSampleGlFuelG at hok ⊢
    unfold Cryptix.CertiFRI.P3.ChallengerState.sampleBaseWith
    simp only [hrel.notExhausted, Bool.false_eq_true, ↓reduceIte]
    by_cases hltP : glLtPBytes (chSample8G G st).word = 1
    · have hltNat : u64BytesToNat (chSample8G G st).word < glPrime :=
        (glLtPBytes_eq_one_iff hvW).mp hltP
      have hltU64 : (Cryptix.CertiFRI.P3.ChallengerState.sampleWord (ByteOracle.transcriptOf .v6Batch G) s).1 <
          (18446744069414584321 : UInt64) := by
        rw [UInt64.lt_iff_toNat_lt, hp3_toNat]
        exact hltNat
      have hofCan :
          Goldilocks.ofCanonical?
            (Cryptix.CertiFRI.P3.ChallengerState.sampleWord (ByteOracle.transcriptOf .v6Batch G) s).1 =
          some ⟨(Cryptix.CertiFRI.P3.ChallengerState.sampleWord (ByteOracle.transcriptOf .v6Batch G) s).1,
            hltU64⟩ := by
        unfold Goldilocks.ofCanonical?
        rw [dite_eq_left hltU64]
      simp only [hltP, beq_self_eq_true, ↓reduceIte]
      rw [hofCan]
      obtain ⟨hgv, hglt⟩ := glValBytes_of_ltP hvW hltP
      exact ⟨_, _, rfl, hvW, hgv, hglt, by rw [hp3_toNat, hgv], hrel'⟩
    · have hbf : (glLtPBytes (chSample8G G st).word == 1) = false := beq_false_of_ne hltP
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      have hgeP : ¬ u64BytesToNat (chSample8G G st).word < glPrime :=
        fun h => hltP ((glLtPBytes_eq_one_iff hvW).mpr h)
      have hgeU64 : ¬ (Cryptix.CertiFRI.P3.ChallengerState.sampleWord (ByteOracle.transcriptOf .v6Batch G) s).1 <
          (18446744069414584321 : UInt64) := by
        rw [UInt64.lt_iff_toNat_lt, hp3_toNat]
        exact hgeP
      have hofCan :
          Goldilocks.ofCanonical?
            (Cryptix.CertiFRI.P3.ChallengerState.sampleWord (ByteOracle.transcriptOf .v6Batch G) s).1 =
          none := by
        unfold Goldilocks.ofCanonical?
        rw [dite_eq_right hgeU64]
      rw [hofCan]
      exact chSampleGlFuelG_eq_sampleBaseStrict G k fuel' (by omega) hrel' hok

/-- **Base-field rejection sampling equivalence (arbitrary `G`)**: mirrors
`CompressWrapSpec.chSampleGl_eq_sampleBaseStrict` against
`ByteOracle.transcriptOf .v6Batch G`. -/
theorem chSampleFieldG_eq (G : ByteOracleFn) {st : CompressWrapPure.ChallengerState}
    {s : Cryptix.CertiFRI.P3.ChallengerState} (hrel : ChallengerRel st s)
    (hok : (chSampleGlG G st).ok = 1) :
    ∃ (a : Goldilocks) (s' : Cryptix.CertiFRI.P3.ChallengerState),
      Cryptix.CertiFRI.P3.ChallengerState.sampleBase (ByteOracle.transcriptOf .v6Batch G) s =
        some (a, s') ∧
      ValidU64Bytes (chSampleGlG G st).raw ∧
      (chSampleGlG G st).val = u64BytesToNat (chSampleGlG G st).raw ∧
      (chSampleGlG G st).val < glPrime ∧
      a.val.toNat = (chSampleGlG G st).val ∧
      ChallengerRel (chSampleGlG G st).state s' :=
  chSampleGlFuelG_eq_sampleBaseStrict G 64 Cryptix.CertiFRI.P3.ChallengerState.rejectionFuel
    (by decide) hrel hok

theorem chSampleGlG_eq_sampleBaseStrict (G : ByteOracleFn) {st : CompressWrapPure.ChallengerState}
    {s : Cryptix.CertiFRI.P3.ChallengerState} (hrel : ChallengerRel st s)
    (hok : (chSampleGlG G st).ok = 1) :
    ∃ (a : Goldilocks) (s' : Cryptix.CertiFRI.P3.ChallengerState),
      Cryptix.CertiFRI.P3.ChallengerState.sampleBase (ByteOracle.transcriptOf .v6Batch G) s =
        some (a, s') ∧
      ValidU64Bytes (chSampleGlG G st).raw ∧
      (chSampleGlG G st).val = u64BytesToNat (chSampleGlG G st).raw ∧
      (chSampleGlG G st).val < glPrime ∧
      a.val.toNat = (chSampleGlG G st).val ∧
      ChallengerRel (chSampleGlG G st).state s' :=
  chSampleFieldG_eq G hrel hok

/-- **Cubic-extension strict sampling equivalence (arbitrary `G`)**: mirrors
`CompressWrapSpec.chSampleExt_eq_sampleExtStrict` against
`Cryptix.CertiFRI.P3.ChallengerState.sampleExt3? (ByteOracle.transcriptOf .v6Batch G)`. -/
theorem chSampleExtG_eq_sampleExtStrict (G : ByteOracleFn) {st : CompressWrapPure.ChallengerState}
    {s : Cryptix.CertiFRI.P3.ChallengerState} (hrel : ChallengerRel st s)
    (hok : (chSampleExtG G st).ok = 1) :
    ∃ (e : GoldilocksExt3) (s' : Cryptix.CertiFRI.P3.ChallengerState),
      Cryptix.CertiFRI.P3.ChallengerState.sampleExt3? (ByteOracle.transcriptOf .v6Batch G) s =
        some (e, s') ∧
      e.c0.val.toNat = (chSampleExtG G st).val.c0 ∧
      e.c1.val.toNat = (chSampleExtG G st).val.c1 ∧
      e.c2.val.toNat = (chSampleExtG G st).val.c2 ∧
      (chSampleExtG G st).val.c0 < glPrime ∧
      (chSampleExtG G st).val.c1 < glPrime ∧
      (chSampleExtG G st).val.c2 < glPrime ∧
      ChallengerRel (chSampleExtG G st).state s' := by
  unfold chSampleExtG at hok ⊢
  generalize hs0 : chSampleGlG G st = s0 at hok ⊢
  rcases chSampleGlG_ok01 G st with h0 | h0
  · rw [hs0] at h0; simp [h0] at hok
  · rw [hs0] at h0
    have h0ne : (s0.ok == 0) = false := by rw [h0]; rfl
    simp only [h0ne, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    generalize hs1 : chSampleGlG G s0.state = s1 at hok ⊢
    rcases chSampleGlG_ok01 G s0.state with h1 | h1
    · rw [hs1] at h1; simp [h1] at hok
    · rw [hs1] at h1
      have h1ne : (s1.ok == 0) = false := by rw [h1]; rfl
      simp only [h1ne, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      generalize hs2 : chSampleGlG G s1.state = s2 at hok ⊢
      rcases chSampleGlG_ok01 G s1.state with h2 | h2
      · rw [hs2] at h2; simp [h2] at hok
      · rw [hs2] at h2
        have h2ne : (s2.ok == 0) = false := by rw [h2]; rfl
        simp only [h2ne, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        obtain ⟨a0, st1, he0, _, _, hlt0, hv0, hrel1⟩ :=
          chSampleFieldG_eq G hrel (hs0.symm ▸ h0)
        rw [hs0] at hv0 hlt0 hrel1
        obtain ⟨a1, st2, he1, _, _, hlt1, hv1, hrel2⟩ :=
          chSampleFieldG_eq G hrel1 (hs1.symm ▸ h1)
        rw [hs1] at hv1 hlt1 hrel2
        obtain ⟨a2, st3, he2, _, _, hlt2, hv2, hrel3⟩ :=
          chSampleFieldG_eq G hrel2 (hs2.symm ▸ h2)
        rw [hs2] at hv2 hlt2 hrel3
        refine ⟨⟨a0, a1, a2⟩, st3, ?_, hv0, hv1, hv2, hlt0, hlt1, hlt2, hrel3⟩
        unfold Cryptix.CertiFRI.P3.ChallengerState.sampleExt3?
        simp only [he0, he1, he2]

theorem chSampleExtG_raw (G : ByteOracleFn) {st : CompressWrapPure.ChallengerState}
    {s : Cryptix.CertiFRI.P3.ChallengerState} (hrel : ChallengerRel st s)
    (hok : (chSampleExtG G st).ok = 1) :
    ValidU64Bytes (chSampleExtG G st).r0 ∧
      u64BytesToNat (chSampleExtG G st).r0 = (chSampleExtG G st).val.c0 ∧
    ValidU64Bytes (chSampleExtG G st).r1 ∧
      u64BytesToNat (chSampleExtG G st).r1 = (chSampleExtG G st).val.c1 ∧
    ValidU64Bytes (chSampleExtG G st).r2 ∧
      u64BytesToNat (chSampleExtG G st).r2 = (chSampleExtG G st).val.c2 := by
  unfold chSampleExtG at hok ⊢
  dsimp only at hok ⊢
  by_cases h0 : ((chSampleGlG G st).ok == 0) = true
  · rw [ite_eq_left h0] at hok; simp at hok
  rw [ite_eq_right h0] at hok ⊢
  have o0 : (chSampleGlG G st).ok = 1 := by
    have := chSampleGlG_ok01 G st; simp at h0; omega
  obtain ⟨_, _, _, v0, e0, _, _, r1⟩ := chSampleFieldG_eq G hrel o0
  by_cases h1 : ((chSampleGlG G (chSampleGlG G st).state).ok == 0) = true
  · rw [ite_eq_left h1] at hok; simp at hok
  rw [ite_eq_right h1] at hok ⊢
  have o1 : (chSampleGlG G (chSampleGlG G st).state).ok = 1 := by
    have := chSampleGlG_ok01 G (chSampleGlG G st).state; simp at h1; omega
  obtain ⟨_, _, _, v1, e1, _, _, r2⟩ := chSampleFieldG_eq G r1 o1
  by_cases h2 : ((chSampleGlG G (chSampleGlG G (chSampleGlG G st).state).state).ok == 0) = true
  · rw [ite_eq_left h2] at hok; simp at hok
  rw [ite_eq_right h2]
  have o2 : (chSampleGlG G (chSampleGlG G (chSampleGlG G st).state).state).ok = 1 := by
    have := chSampleGlG_ok01 G (chSampleGlG G (chSampleGlG G st).state).state; simp at h2; omega
  obtain ⟨_, _, _, v2, e2, _, _, _⟩ := chSampleFieldG_eq G r2 o2
  exact ⟨v0, e0.symm, v1, e1.symm, v2, e2.symm⟩

/-- **Cubic-extension challenger squeeze equivalence (arbitrary `G`)**: mirrors
`WireBridge.chSampleExt_spec` against `(ByteOracle.challengerOf .v6Batch G).sampleExt`. -/
theorem chSampleExtG_eq (G : ByteOracleFn) {st : CompressWrapPure.ChallengerState}
    {s : Cryptix.CertiFRI.P3.ChallengerState} (hrel : ChallengerRel st s)
    (hok : (chSampleExtG G st).ok = 1) :
    ∃ (e : GoldilocksExt3) (s' : Cryptix.CertiFRI.P3.ChallengerState),
      (ByteOracle.challengerOf .v6Batch G).sampleExt s = (e, s') ∧
      (chSampleExtG G st).val = extGlOf e ∧
      (∀ L : List UInt8, u64BytesOnto (chSampleExtG G st).r0 (u64BytesOnto (chSampleExtG G st).r1
        (u64BytesOnto (chSampleExtG G st).r2 (ofUInt8List L))) =
          ofUInt8List ((Encoding.obs3Bytes (.ext e :
            Observation Goldilocks GoldilocksExt3 Digest)).data.toList ++ L)) ∧
      ChallengerRel (chSampleExtG G st).state s' := by
  obtain ⟨e, s', he, hc0, hc1, hc2, -, -, -, hrel'⟩ := chSampleExtG_eq_sampleExtStrict G hrel hok
  obtain ⟨v0, n0, v1, n1, v2, n2⟩ := chSampleExtG_raw G hrel hok
  refine ⟨e, s', ?_, ?_, ?_, hrel'⟩
  · show Cryptix.CertiFRI.P3.ChallengerState.sampleExt3 (ByteOracle.transcriptOf .v6Batch G) s = (e, s')
    simp only [Cryptix.CertiFRI.P3.ChallengerState.sampleExt3, he]
  · have hx : ∀ x : ExtGl, x = ⟨x.c0, x.c1, x.c2⟩ := fun _ => rfl
    rw [hx (chSampleExtG G st).val]
    simp only [extGlOf, Goldilocks.toNat, hc0, hc1, hc2]
  · intro L
    rw [onto_w8 v2, onto_w8 v1, onto_w8 v0, w8_of_valid v0, w8_of_valid v1, w8_of_valid v2,
      obs3Bytes_ext, n0, n1, n2, ← hc0, ← hc1, ← hc2]
    simp only [Goldilocks.toNat, List.append_assoc]

theorem chSampleExtG_spec (G : ByteOracleFn) {st : CompressWrapPure.ChallengerState}
    {s : Cryptix.CertiFRI.P3.ChallengerState} (hrel : ChallengerRel st s)
    (hok : (chSampleExtG G st).ok = 1) :
    ∃ (e : GoldilocksExt3) (s' : Cryptix.CertiFRI.P3.ChallengerState),
      (ByteOracle.challengerOf .v6Batch G).sampleExt s = (e, s') ∧
      (chSampleExtG G st).val = extGlOf e ∧
      (∀ L : List UInt8, u64BytesOnto (chSampleExtG G st).r0 (u64BytesOnto (chSampleExtG G st).r1
        (u64BytesOnto (chSampleExtG G st).r2 (ofUInt8List L))) =
          ofUInt8List ((Encoding.obs3Bytes (.ext e :
            Observation Goldilocks GoldilocksExt3 Digest)).data.toList ++ L)) ∧
      ChallengerRel (chSampleExtG G st).state s' :=
  chSampleExtG_eq G hrel hok

private theorem bitsToNum_byteBitsOnto {b : Nat} (hb : b < 256) (tail : BitList) :
    bitsToNum (byteBitsOnto b tail) = b + 256 * bitsToNum tail := by
  unfold byteBitsOnto
  simp only [bitsToNum]
  omega

private theorem validBits_byteBitsOnto (b : Nat) {tail : BitList} (ht : ValidBits tail) :
    ValidBits (byteBitsOnto b tail) := by
  unfold byteBitsOnto
  simp only [ValidBits]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ht⟩

private theorem bitListLen_byteBitsOnto (b : Nat) (tail : BitList) :
    bitListLen (byteBitsOnto b tail) = 8 + bitListLen tail := by
  unfold byteBitsOnto
  simp only [bitListLen]; omega

private theorem takeBits_spec :
    ∀ (n : Nat) (bits : BitList),
      ValidBits bits →
      n ≤ bitListLen bits →
      bitListLen (takeBits bits n) = n ∧
      ValidBits (takeBits bits n) ∧
      bitsToNum (takeBits bits n) = bitsToNum bits % 2 ^ n
  | 0, bits, _, _ => ⟨rfl, trivial, by simp [takeBits, bitsToNum, Nat.mod_one]⟩
  | n + 1, .nil, _, hle => by simp [bitListLen] at hle
  | n + 1, .cons b rest, ⟨hb, hrest⟩, hle => by
    have ih := takeBits_spec n rest hrest (by simp [bitListLen] at hle; omega)
    simp only [takeBits, bitListLen, ValidBits, bitsToNum]
    refine ⟨by rw [ih.1]; omega, ⟨hb, ih.2.1⟩, ?_⟩
    rw [ih.2.2, Nat.pow_succ]
    have hdm : 2 ^ n * (bitsToNum rest / 2 ^ n) + bitsToNum rest % 2 ^ n = bitsToNum rest :=
      Nat.div_add_mod (bitsToNum rest) (2 ^ n)
    have hlt : b + 2 * (bitsToNum rest % 2 ^ n) < 2 ^ n * 2 := by
      have := Nat.mod_lt (bitsToNum rest) (Nat.two_pow_pos n)
      rcases hb with rfl | rfl <;> omega
    have hmul : b + bitsToNum rest + bitsToNum rest =
        (b + 2 * (bitsToNum rest % 2 ^ n)) + (2 ^ n * 2) * (bitsToNum rest / 2 ^ n) := by
      have : bitsToNum rest + bitsToNum rest =
          2 * (bitsToNum rest % 2 ^ n) + (2 ^ n * 2) * (bitsToNum rest / 2 ^ n) := by
        calc bitsToNum rest + bitsToNum rest
            = 2 * (2 ^ n * (bitsToNum rest / 2 ^ n) + bitsToNum rest % 2 ^ n) := by rw [hdm]; ring
          _ = 2 * (bitsToNum rest % 2 ^ n) + (2 ^ n * 2) * (bitsToNum rest / 2 ^ n) := by ring
      omega
    have h2 : b + bitsToNum rest % 2 ^ n + bitsToNum rest % 2 ^ n =
        b + 2 * (bitsToNum rest % 2 ^ n) := by omega
    rw [hmul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt, h2]

/-- **Bit-sampling equivalence (arbitrary `G`)**: mirrors
`CompressWrapSpec.chSampleBits_eq_sampleBits` against
`Cryptix.CertiFRI.P3.ChallengerState.sampleBits (ByteOracle.transcriptOf .v6Batch G)`. -/
theorem chSampleBitsG_eq_sampleBits (G : ByteOracleFn) {st : CompressWrapPure.ChallengerState}
    {s : Cryptix.CertiFRI.P3.ChallengerState} (hrel : ChallengerRel st s) {n : Nat} (hn : n ≤ 32) :
    let out := chSampleBitsG G st n
    let p3 := Cryptix.CertiFRI.P3.ChallengerState.sampleBits (ByteOracle.transcriptOf .v6Batch G) s n
    bitListLen out.bits = n ∧
    ValidBits out.bits ∧
    bitsToNum out.bits = p3.1 ∧
    ChallengerRel out.state p3.2 := by
  obtain ⟨hvW, hwEq, hrel'⟩ := chSample8G_eq_sampleWord G hrel
  set w := (chSample8G G st).word
  set b32 := byteBitsOnto w.b0 (byteBitsOnto w.b1 (byteBitsOnto w.b2 (byteBitsOnto w.b3 .nil)))
  have hvb32 : ValidBits b32 :=
    validBits_byteBitsOnto _ (validBits_byteBitsOnto _ (validBits_byteBitsOnto _
      (validBits_byteBitsOnto _ trivial)))
  have hlb32 : bitListLen b32 = 32 := by
    simp only [b32, bitListLen_byteBitsOnto, bitListLen]
  have hnum32 : bitsToNum b32 = w.b0 + 256 * w.b1 + 65536 * w.b2 + 16777216 * w.b3 := by
    simp only [b32, bitsToNum_byteBitsOnto hvW.1, bitsToNum_byteBitsOnto hvW.2.1,
      bitsToNum_byteBitsOnto hvW.2.2.1, bitsToNum_byteBitsOnto hvW.2.2.2.1, bitsToNum]
    omega
  obtain ⟨hlen, hvb, hnum⟩ := takeBits_spec n b32 hvb32 (by omega)
  unfold chSampleBitsG Cryptix.CertiFRI.P3.ChallengerState.sampleBits
  dsimp only
  refine ⟨hlen, hvb, ?_, hrel'⟩
  rw [hnum, hnum32, ← hwEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (u64BytesToNat_lt w hvW)]
  unfold u64BytesToNat
  obtain ⟨k, hk⟩ : 2 ^ n ∣ 4294967296 := by
    rw [show (4294967296 : Nat) = 2 ^ 32 by decide]
    exact Nat.pow_dvd_pow 2 hn
  rw [hk, Nat.mul_assoc, Nat.add_mul_mod_self_left]

/-- **Challenger bit-sampling equivalence (arbitrary `G`)** against
`(ByteOracle.challengerOf .v6Batch G).sampleBits`. -/
theorem chSampleBitsG_eq (G : ByteOracleFn) {st : CompressWrapPure.ChallengerState}
    {s : Cryptix.CertiFRI.P3.ChallengerState} (hrel : ChallengerRel st s) {n : Nat} (hn : n ≤ 32) :
    let out := chSampleBitsG G st n
    let p3 := (ByteOracle.challengerOf .v6Batch G).sampleBits s n
    bitListLen out.bits = n ∧
    ValidBits out.bits ∧
    bitsToNum out.bits = p3.1 ∧
    ChallengerRel out.state p3.2 :=
  chSampleBitsG_eq_sampleBits G hrel hn

theorem pcsCheckWitnessG_ok01 (G : ByteOracleFn) (input : ByteList) (witness : U64Bytes)
    (bits : Nat) :
    (pcsCheckWitnessG G input witness bits).ok = 0 ∨
      (pcsCheckWitnessG G input witness bits).ok = 1 := by
  unfold pcsCheckWitnessG
  dsimp only
  split
  · exact Or.inl rfl
  split
  · split
    · exact Or.inl rfl
    · exact Or.inr rfl
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem pcsCheckWitnessG_sound (G : ByteOracleFn) {input : ByteList} {witness : U64Bytes}
    {bits : Nat}
    (hok : (pcsCheckWitnessG G input witness bits).ok = 1) :
    glLtPBytes witness = 1 ∧
    (bits = 0 → witness = u64Zero ∧
      (pcsCheckWitnessG G input witness 0).state = { input := input, output := .nil }) ∧
    (bits ≠ 0 →
      let s := chSampleBitsG G { input := snocU64 input witness, output := .nil } bits
      bitsToNum s.bits = 0 ∧ (pcsCheckWitnessG G input witness bits).state = s.state) := by
  have hlt1 : glLtPBytes witness = 1 := by
    unfold pcsCheckWitnessG at hok
    by_cases h0 : glLtPBytes witness = 0
    · simp [h0] at hok
    · exact (CompressWrapSpec.glLtPBytes_zero_or_one witness).resolve_left h0
  have hlt0 : (glLtPBytes witness == 0) = false := by rw [hlt1]; rfl
  refine ⟨hlt1, ?_, ?_⟩
  · intro hb0; subst hb0
    unfold pcsCheckWitnessG at hok ⊢
    simp only [hlt0, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hok ⊢
    by_cases heq0 : u64BytesEq witness u64Zero = 0
    · simp [heq0] at hok
    · have heq1 : u64BytesEq witness u64Zero = 1 := by
        unfold u64BytesEq at heq0 ⊢
        split at heq0 <;> simp_all
      have hne0 : (u64BytesEq witness u64Zero == 0) = false := by rw [heq1]; rfl
      exact ⟨(u64BytesEq_eq_one_iff witness u64Zero).mp heq1,
        by simp only [hne0, Bool.false_eq_true, ↓reduceIte]⟩
  · intro hne
    have hbf : (bits == 0) = false := beq_false_of_ne hne
    unfold pcsCheckWitnessG at hok ⊢
    simp only [hlt0, hbf, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    constructor
    · by_contra hnz
      simp [hnz] at hok
    · trivial

/-- **Proof-of-work witness check equivalence (arbitrary `G`)**: mirrors
`WireBridge.pcsCheckWitness_bridge` against `(ByteOracle.challengerOf .v6Batch G).checkWitness`. -/
theorem chCheckWitnessG_eq (G : ByteOracleFn) {input : ByteList} {s : Cryptix.CertiFRI.P3.ChallengerState}
    (hrel : ChallengerRel { input := input, output := .nil } s) {bits : Nat} (hbits : bits ≤ 32)
    {w : U64Bytes} {g : Goldilocks} (hw : U64Rel w g) (hv : ValidU64Bytes w)
    (hsz : s.input.size + 8 ≤ 1024 * 2 ^ 64)
    (hok : (pcsCheckWitnessG G input w bits).ok = 1) :
    ((ByteOracle.challengerOf .v6Batch G).checkWitness s bits g).1 = true ∧
      ChallengerRel (pcsCheckWitnessG G input w bits).state
        ((ByteOracle.challengerOf .v6Batch G).checkWitness s bits g).2 ∧
      ((pcsCheckWitnessG G input w bits).state.output = .nil ∨
        byteListLen (pcsCheckWitnessG G input w bits).state.input = 32) ∧
      byteListLen (pcsCheckWitnessG G input w bits).state.input ≤ byteListLen input + 32 := by
  have hex : s.exhausted = false := hrel.notExhausted
  obtain ⟨hlt, h0case, hnecase⟩ := pcsCheckWitnessG_sound G hok
  have hk : (ByteOracle.challengerOf .v6Batch G).ok s = true := by
    show (!s.exhausted) = true
    rw [hex]; rfl
  by_cases hb0 : bits = 0
  · subst hb0
    have hst : (pcsCheckWitnessG G input w 0).state = { input := input, output := .nil } :=
      (h0case rfl).2
    have hck : (ByteOracle.challengerOf .v6Batch G).checkWitness s 0 g = (true, s) := by
      unfold Challenger.checkWitness
      rw [hk]
      rfl
    rw [hck, hst]
    exact ⟨rfl, hrel, Or.inl rfl, Nat.le_add_right _ _⟩
  · have hY : u64BytesOnto w .nil = ofUInt8List (Encoding.obs3Bytes (.base g :
        Observation Goldilocks GoldilocksExt3 Digest)).data.toList := by
      rw [show (ByteList.nil) = ofUInt8List [] from rfl, onto_w8 hv, w8_of_valid hv,
        obs3Bytes_base, List.append_nil]
      congr 2
    have hrel1 := challengerRel_absorb hrel (Encoding.obs3Bytes (.base g :
      Observation Goldilocks GoldilocksExt3 Digest)) (by
        rw [observeBytes_size, Encoding.obs3Bytes_size]
        simpa [Encoding.obs3Width] using hsz)
    rw [← hY] at hrel1
    obtain ⟨-, -, hnum, hrel2⟩ := chSampleBitsG_eq_sampleBits G hrel1 hbits
    obtain ⟨hz, hst⟩ := hnecase hb0
    have hck : (ByteOracle.challengerOf .v6Batch G).checkWitness s bits g =
        (!(Cryptix.CertiFRI.P3.ChallengerState.sampleBits (ByteOracle.transcriptOf .v6Batch G)
            (s.observeBytes (Encoding.obs3Bytes (.base g))) bits).2.exhausted &&
          ((Cryptix.CertiFRI.P3.ChallengerState.sampleBits (ByteOracle.transcriptOf .v6Batch G)
            (s.observeBytes (Encoding.obs3Bytes (.base g))) bits).1 == 0),
          (Cryptix.CertiFRI.P3.ChallengerState.sampleBits (ByteOracle.transcriptOf .v6Batch G)
            (s.observeBytes (Encoding.obs3Bytes (.base g))) bits).2) := by
      unfold Challenger.checkWitness
      rw [hk]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hb0]
      rfl
    rw [hck, hst]
    unfold snocU64 at hz ⊢
    refine ⟨?_, hrel2, Or.inr ?_, ?_⟩
    · rw [hrel2.notExhausted, ← hnum]
      simp [hz]
    · have := chSample8G_len G { input := byteListAppend input (u64BytesOnto w .nil), output := .nil }
        (Or.inl rfl)
      simpa [chSampleBitsG] using this
    · have := chSample8G_len G { input := byteListAppend input (u64BytesOnto w .nil), output := .nil }
        (Or.inl rfl)
      simp only [chSampleBitsG] at this ⊢
      omega

theorem pcsCheckWitnessG_bridge (G : ByteOracleFn) {input : ByteList}
    {s : Cryptix.CertiFRI.P3.ChallengerState}
    (hrel : ChallengerRel { input := input, output := .nil } s) {bits : Nat} (hbits : bits ≤ 32)
    {w : U64Bytes} {g : Goldilocks} (hw : U64Rel w g) (hv : ValidU64Bytes w)
    (hsz : s.input.size + 8 ≤ 1024 * 2 ^ 64)
    (hok : (pcsCheckWitnessG G input w bits).ok = 1) :
    ((ByteOracle.challengerOf .v6Batch G).checkWitness s bits g).1 = true ∧
      ChallengerRel (pcsCheckWitnessG G input w bits).state
        ((ByteOracle.challengerOf .v6Batch G).checkWitness s bits g).2 ∧
      ((pcsCheckWitnessG G input w bits).state.output = .nil ∨
        byteListLen (pcsCheckWitnessG G input w bits).state.input = 32) ∧
      byteListLen (pcsCheckWitnessG G input w bits).state.input ≤ byteListLen input + 32 :=
  chCheckWitnessG_eq G hrel hbits hw hv hsz hok

end CompressWrapCoreSpecG
