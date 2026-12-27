import IxOS.Blake3
import IxOS.ObjectStoreCodec
import IxOS.FsCore
import IxOS.ObjectStore

/-!
# `IxOS.ObjectStoreProof` — End-to-End §2.7 `StoreCap`, BLAKE3, Path Confinement & Cache Proofs

Machine-checked end-to-end soundness, content-addressed path confinement, executed actor handler
fail-closed invariants, typed-object cache deduplication/capacity proofs, and kernel-checked
non-vacuity witness suite proved directly about the executed pure-Ix definitions in `IxOS.Blake3`,
`IxOS.ObjectStoreCodec`, `IxOS.FsCore`, and `IxOS.ObjectStore`, using exclusively standard axioms
(`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`, zero `bv_decide`,
zero custom axioms).
-/

set_option autoImplicit false

namespace IxOS.ObjectStoreProof

open IxOS.Fs IxOS.Abi IxOS.FsAbi IxOS.Blake3 IxOS.ObjectStoreCodec IxOS.FsCore IxOS.ObjectStore

/-! ## 1. BLAKE3-Instantiated `StoreCap` Soundness Theorems -/

/-- Every 32-bit lane of `blake3Bytes input` satisfies `Hash256.WellBounded` (`< 2^32`). -/
theorem blake3Bytes_wellBounded (input : List UInt8) :
    Hash256.WellBounded (blake3Bytes input) :=
  blake3Bytes_lanes_lt_2p32 input

/-- Honest acceptance for BLAKE3-instantiated `verifyEnvelopeWith`: any well-bounded
`typeAddr` and payload of at most `maxBlobPayload` (4,049) bytes roundtrips through
`encodeEnvelopeBytes` and verifies cleanly under its own BLAKE3-256 digest. -/
theorem verifyEnvelope_blake3_accepts_honest (ta : Hash256) (payload : List UInt8)
    (hta : Hash256.WellBounded ta) (hlen : payload.length ≤ maxBlobPayload.toNat) :
    let raw := encodeEnvelopeBytes ta payload
    verifyEnvelopeWith blake3Bytes (blake3Bytes raw) ta raw = Except.ok payload :=
  verifyEnvelopeWith_accepts_honest blake3Bytes ta payload hta hlen

/-- Bit-flip / tampering rejection for BLAKE3-instantiated `verifyEnvelopeWith`: any raw blob
whose BLAKE3-256 digest disagrees with `expectedHash` fails closed with `errCorrupt` (`74`). -/
theorem verifyEnvelope_blake3_rejects_bitflip (expectedHash expectedType : Hash256)
    (raw : List UInt8) (hbad : blake3Bytes raw ≠ expectedHash) :
    verifyEnvelopeWith blake3Bytes expectedHash expectedType raw = Except.error errCorrupt :=
  verifyEnvelopeWith_rejects_bad_hash blake3Bytes expectedHash expectedType raw hbad

/-- Schema mismatch rejection for BLAKE3-instantiated `verifyEnvelopeWith`: any hash-valid
decoded envelope whose `typeAddr` differs from `expectedType` fails closed with
`errTypeMismatch` (`71`). -/
theorem verifyEnvelope_blake3_rejects_type_mismatch (expectedHash expectedType : Hash256)
    (raw : List UInt8) (env : BlobEnvelope)
    (hhash : blake3Bytes raw = expectedHash)
    (hdec : decodeEnvelopeBytes raw = some env)
    (hbadType : env.typeAddr ≠ expectedType) :
    verifyEnvelopeWith blake3Bytes expectedHash expectedType raw = Except.error errTypeMismatch :=
  verifyEnvelopeWith_rejects_bad_type blake3Bytes expectedHash expectedType raw env
    hhash hdec hbadType

/-- Accept-means-fidelity for BLAKE3-instantiated `verifyEnvelopeWith`: accepting `payload`
unconditionally guarantees that `blake3Bytes raw = expectedHash`, `decodeEnvelopeBytes raw`
yields `{ typeAddr := expectedType, payload := payload }`, and
`payload.length ≤ maxBlobPayload.toNat` (zero `UInt64` wraparound). -/
theorem verifyEnvelope_blake3_ok_implies_authentic (expectedHash expectedType : Hash256)
    (raw payload : List UInt8)
    (h : verifyEnvelopeWith blake3Bytes expectedHash expectedType raw = Except.ok payload) :
    blake3Bytes raw = expectedHash ∧
    decodeEnvelopeBytes raw = some { typeAddr := expectedType, payload := payload } ∧
    payload.length ≤ maxBlobPayload.toNat := by
  rcases verifyEnvelopeWith_ok_implies blake3Bytes expectedHash expectedType raw payload h with
    ⟨hhash, hdec⟩
  exact ⟨hhash, hdec, decodeEnvelopeBytes_payload_le raw _ hdec⟩

/-! ## 2. Content-Addressed Filename Confinement Theorems -/

/-- Every nibble formatted by `hexNibble` is a lowercase ASCII hex digit (`'0'..'9'` or `'a'..'f'`). -/
theorem hexNibble_is_hex_ascii (n : UInt64) :
    let b := hexNibble n
    (48 ≤ b.toNat ∧ b.toNat ≤ 57) ∨ (97 ≤ b.toNat ∧ b.toNat ≤ 102) := by
  dsimp only [hexNibble]
  have hv_le : (n &&& 0xF).toNat ≤ 15 := by
    rw [UInt64.toNat_and]
    have hle : n.toNat &&& (0xF : UInt64).toNat ≤ (0xF : UInt64).toNat := Nat.and_le_right
    have hf : (0xF : UInt64).toNat = 15 := by decide
    omega
  rw [u64Lt_eq_decide (by omega) (by decide)]
  have h10 : (10 : UInt64).toNat = 10 := by decide
  by_cases hlt : (n &&& 0xF).toNat < (10 : UInt64).toNat
  · left
    simp only [hlt, decide_true, ↓reduceIte]
    rw [UInt64.toNat_toUInt8, UInt64.toNat_add]
    have h48 : (48 : UInt64).toNat = 48 := by decide
    rw [h48, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · right
    simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [UInt64.toNat_toUInt8, UInt64.toNat_add]
    have h87 : (87 : UInt64).toNat = 87 := by decide
    rw [h87, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

private theorem isAllowedPathByte_of_bounds (b : UInt8)
    (hlo : 32 ≤ b.toNat) (hhi : b.toNat < 128) (hbs : b.toNat ≠ 92) :
    isAllowedPathByte b = true := by
  unfold isAllowedPathByte
  have h64 : b.toUInt64.toNat = b.toNat := UInt8.toNat_toUInt64 b
  rw [u64Lt_eq_decide (by omega) (by decide), u64Lt_eq_decide (by omega) (by decide)]
  have hne : u8Eq b 0x5C = false := by
    cases h : u8Eq b 0x5C
    · rfl
    · exfalso
      have heq := (u8Eq_iff b 0x5C).mp h
      have hnat := congrArg UInt8.toNat heq
      have h5c : (0x5C : UInt8).toNat = 92 := by decide
      omega
  have h20 : (0x20 : UInt64).toNat = 32 := by decide
  have h128 : (128 : UInt64).toNat = 128 := by decide
  simp [hne, h64, h20, h128, hhi]
  exact hlo

/-- Every hex nibble byte is an allowed path byte under `FsCore.isAllowedPathByte`. -/
theorem hexNibble_isAllowedPathByte (n : UInt64) :
    isAllowedPathByte (hexNibble n) = true := by
  rcases hexNibble_is_hex_ascii n with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact isAllowedPathByte_of_bounds _ (by omega) (by omega) (by omega)
  · exact isAllowedPathByte_of_bounds _ (by omega) (by omega) (by omega)

/-- No hex nibble byte is `'.'` (`46`). -/
theorem hexNibble_ne_dot (n : UInt64) : hexNibble n ≠ 46 := by
  intro heq
  have hnat := congrArg UInt8.toNat heq
  have h46 : (46 : UInt8).toNat = 46 := by decide
  rcases hexNibble_is_hex_ascii n with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- No hex nibble byte is `'/'` (`47`). -/
theorem hexNibble_ne_slash (n : UInt64) : hexNibble n ≠ 47 := by
  intro heq
  have hnat := congrArg UInt8.toNat heq
  have h47 : (47 : UInt8).toNat = 47 := by decide
  rcases hexNibble_is_hex_ascii n with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

private theorem hexNibble_lt_128 (n : UInt64) : (hexNibble n).toNat < 128 := by
  rcases hexNibble_is_hex_ascii n with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega

private theorem hash256ToHexBytes_eq_list (h : Hash256) :
    hash256ToHexBytes h =
      [ hexNibble (h.h0 >>> 28), hexNibble (h.h0 >>> 24),
        hexNibble (h.h0 >>> 20), hexNibble (h.h0 >>> 16),
        hexNibble (h.h0 >>> 12), hexNibble (h.h0 >>> 8),
        hexNibble (h.h0 >>> 4),  hexNibble h.h0,
        hexNibble (h.h1 >>> 28), hexNibble (h.h1 >>> 24),
        hexNibble (h.h1 >>> 20), hexNibble (h.h1 >>> 16),
        hexNibble (h.h1 >>> 12), hexNibble (h.h1 >>> 8),
        hexNibble (h.h1 >>> 4),  hexNibble h.h1,
        hexNibble (h.h2 >>> 28), hexNibble (h.h2 >>> 24),
        hexNibble (h.h2 >>> 20), hexNibble (h.h2 >>> 16),
        hexNibble (h.h2 >>> 12), hexNibble (h.h2 >>> 8),
        hexNibble (h.h2 >>> 4),  hexNibble h.h2,
        hexNibble (h.h3 >>> 28), hexNibble (h.h3 >>> 24),
        hexNibble (h.h3 >>> 20), hexNibble (h.h3 >>> 16),
        hexNibble (h.h3 >>> 12), hexNibble (h.h3 >>> 8),
        hexNibble (h.h3 >>> 4),  hexNibble h.h3,
        hexNibble (h.h4 >>> 28), hexNibble (h.h4 >>> 24),
        hexNibble (h.h4 >>> 20), hexNibble (h.h4 >>> 16),
        hexNibble (h.h4 >>> 12), hexNibble (h.h4 >>> 8),
        hexNibble (h.h4 >>> 4),  hexNibble h.h4,
        hexNibble (h.h5 >>> 28), hexNibble (h.h5 >>> 24),
        hexNibble (h.h5 >>> 20), hexNibble (h.h5 >>> 16),
        hexNibble (h.h5 >>> 12), hexNibble (h.h5 >>> 8),
        hexNibble (h.h5 >>> 4),  hexNibble h.h5,
        hexNibble (h.h6 >>> 28), hexNibble (h.h6 >>> 24),
        hexNibble (h.h6 >>> 20), hexNibble (h.h6 >>> 16),
        hexNibble (h.h6 >>> 12), hexNibble (h.h6 >>> 8),
        hexNibble (h.h6 >>> 4),  hexNibble h.h6,
        hexNibble (h.h7 >>> 28), hexNibble (h.h7 >>> 24),
        hexNibble (h.h7 >>> 20), hexNibble (h.h7 >>> 16),
        hexNibble (h.h7 >>> 12), hexNibble (h.h7 >>> 8),
        hexNibble (h.h7 >>> 4),  hexNibble h.h7 ] := rfl

/-- `hash256ToHexBytes h` always produces exactly 64 hex bytes. -/
theorem hash256ToHexBytes_length (h : Hash256) :
    (hash256ToHexBytes h).length = 64 := rfl

/-- `blobFileNameBytes h` (`"<hex64>.ixob"`) always has exact length 69. -/
theorem blobFileNameBytes_length (h : Hash256) :
    (blobFileNameBytes h).length = 69 := by
  unfold blobFileNameBytes
  rw [listApp_eq, List.length_append, hash256ToHexBytes_length]
  rfl

private theorem hash256ToHexBytes_mem_nibble (h : Hash256) (b : UInt8)
    (hb : b ∈ hash256ToHexBytes h) : ∃ n : UInt64, b = hexNibble n := by
  rw [hash256ToHexBytes_eq_list] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨_, rfl⟩

private theorem blobFileNameBytes_props (h : Hash256) (b : UInt8)
    (hb : b ∈ blobFileNameBytes h) :
    isAllowedPathByte b = true ∧ b ≠ 47 ∧ b.toNat < 128 := by
  unfold blobFileNameBytes at hb
  rw [listApp_eq, List.mem_append] at hb
  rcases hb with hhex | hsuf
  · rcases hash256ToHexBytes_mem_nibble h b hhex with ⟨n, rfl⟩
    exact ⟨hexNibble_isAllowedPathByte n, hexNibble_ne_slash n, hexNibble_lt_128 n⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsuf
    rcases hsuf with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem isValidRelBytesGo_noSlash (len : UInt64) (compRev xs : List UInt8)
    (hlen : len.toNat + xs.length ≤ 250)
    (hcomp : 3 ≤ compRev.length + xs.length)
    (hbytes : ∀ b ∈ xs, isAllowedPathByte b = true ∧ b ≠ 47) :
    isValidRelBytesGo len compRev xs = true := by
  induction xs generalizing len compRev with
  | nil =>
    unfold isValidRelBytesGo checkCompBytes
    match compRev, hcomp with
    | _ :: _ :: _ :: _, _ => rfl
  | cons b rest ih =>
    unfold isValidRelBytesGo
    have hb := hbytes b (List.mem_cons_self ..)
    have h250 : (250 : UInt64).toNat = 250 := by decide
    have hlt : u64Lt len 250 = true := by
      rw [u64Lt_eq_decide (by simp at hlen; omega) (by decide)]
      exact decide_eq_true (by simp at hlen; omega)
    have hns : u8Eq b 47 = false := by
      cases h : u8Eq b 47
      · rfl
      · exact absurd ((u8Eq_iff b 47).mp h) hb.2
    simp only [hlt, hb.1, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hns]
    have hlen1 : (len + 1).toNat = len.toNat + 1 := by
      rw [UInt64.toNat_add]
      have h1 : (1 : UInt64).toNat = 1 := by decide
      rw [h1, Nat.mod_eq_of_lt (by simp at hlen; omega)]
    apply ih (len + 1) (b :: compRev)
    · simp only [List.length_cons] at hlen; omega
    · simp only [List.length_cons] at hcomp ⊢; omega
    · intro x hx; exact hbytes x (List.mem_cons_of_mem b hx)

/-- Every content-addressed filename `<hex64>.ixob` is unconditionally a valid relative path
under `FsCore.isValidRelBytes` (zero `'/'`, zero `".."`, zero control/non-ASCII bytes). -/
theorem blobFileNameBytes_isValidRel (h : Hash256) :
    isValidRelBytes (blobFileNameBytes h) = true := by
  unfold isValidRelBytes
  apply isValidRelBytesGo_noSlash 0 [] (blobFileNameBytes h)
  · rw [blobFileNameBytes_length]; decide
  · rw [blobFileNameBytes_length]; decide
  · intro b hb
    have hp := blobFileNameBytes_props h b hb
    exact ⟨hp.1, hp.2.1⟩

private theorem bytesOfStr_blobFileName (h : Hash256) :
    bytesOfStr (blobFileName h) = blobFileNameBytes h := by
  unfold blobFileName
  exact bytesOfStr_strOfBytes_ascii _ (fun b hb => (blobFileNameBytes_props h b hb).2.2)

private theorem blobFileNameBytes_not_emptyOrDot (h : Hash256) :
    isEmptyOrDotBytes (blobFileNameBytes h) = false := by
  have hlen := blobFileNameBytes_length h
  match hb : blobFileNameBytes h with
  | [] => rw [hb] at hlen; cases hlen
  | [_] => rw [hb] at hlen; cases hlen
  | _ :: _ :: _ => rfl

/-- Under the root prefix `""`, every `blobFileName h` resolves verbatim to `some (blobFileName h)`. -/
theorem blobFileName_resolves_under_empty (h : Hash256) :
    resolveUnderPrefix "" (blobFileName h) = some (blobFileName h) := by
  unfold resolveUnderPrefix resolveUnderPrefixBytes
  have hempty : bytesOfStr "" = [] := by decide
  simp only [hempty, bytesOfStr_blobFileName h, blobFileNameBytes_not_emptyOrDot h,
    blobFileNameBytes_isValidRel h, Bool.false_eq_true, ↓reduceIte, Bool.not_true]
  rw [listLenU64_eq, blobFileNameBytes_length h]
  have hlt : u64Lt (69 : UInt64) 256 = true := by decide
  simp [hlt, blobFileName]

/-- Under any non-empty capability prefix `pfx` with `(bytesOfStr pfx).length + 70 < 256`,
every `blobFileName h` succeeds `resolveUnderPrefix` (strictly confined beneath `pfx`). -/
theorem blobFileName_resolves_under_prefix (h : Hash256) (pfx : String)
    (hne : pfx ≠ "") (hlen : (bytesOfStr pfx).length + 70 < 256) :
    (resolveUnderPrefix pfx (blobFileName h)).isSome := by
  unfold resolveUnderPrefix resolveUnderPrefixBytes
  rw [bytesOfStr_blobFileName h, blobFileNameBytes_not_emptyOrDot h,
      blobFileNameBytes_isValidRel h]
  cases hp : bytesOfStr pfx with
  | nil =>
    exfalso
    apply hne
    have hba : pfx.toByteArray = "".toByteArray := by
      apply ByteArray.ext
      apply Array.ext'
      exact hp
    exact String.toByteArray_inj.mp hba
  | cons p0 prest =>
    have hplen_eq : (p0 :: prest).length = (bytesOfStr pfx).length := by rw [hp]
    have hplenU : (listLenU64 (p0 :: prest)).toNat = (bytesOfStr pfx).length := by
      rw [listLenU64_eq, hplen_eq]
      simp [Nat.mod_eq_of_lt (by omega : (bytesOfStr pfx).length < 2 ^ 64)]
    have hrlenU : (listLenU64 (blobFileNameBytes h)).toNat = 69 := by
      rw [listLenU64_eq, blobFileNameBytes_length h]
      decide
    have hsumU : (listLenU64 (p0 :: prest) + 1 + listLenU64 (blobFileNameBytes h)).toNat =
        (bytesOfStr pfx).length + 70 := by
      rw [UInt64.toNat_add, UInt64.toNat_add, hplenU, hrlenU]
      have h1 : (1 : UInt64).toNat = 1 := by decide
      rw [h1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have h256 : (256 : UInt64).toNat = 256 := by decide
    have hlt1 : u64Lt (listLenU64 (p0 :: prest)) 256 = true := by
      rw [u64Lt_eq_decide (by omega) (by decide), hplenU]
      exact decide_eq_true (by omega)
    have hlt2 : u64Lt (listLenU64 (p0 :: prest) + 1 + listLenU64 (blobFileNameBytes h)) 256 = true := by
      rw [u64Lt_eq_decide (by omega) (by decide), hsumU]
      exact decide_eq_true (by omega)
    simp [hlt1, hlt2]

/-! ## 3. Concrete Kernel-Checked Non-Vacuity Witnesses -/

/-- Concrete schema hash A for non-vacuity witnesses. -/
def witnessTypeA : Hash256 :=
  Hash256.mk8 0x11112222 0x33334444 0x55556666 0x77778888
              0x9999aaaa 0xbbbbcccc 0xddddeeee 0xffff0001

/-- Concrete schema hash B (distinct from `witnessTypeA`) for schema-mismatch witnesses. -/
def witnessTypeB : Hash256 :=
  Hash256.mk8 0x11112222 0x33334444 0x55556666 0x77778888
              0x9999aaaa 0xbbbbcccc 0xddddeeee 0xffff0002

/-- Concrete witness payload bytes (`"Certified typed blob v1!"`). -/
def witnessPayload : List UInt8 :=
  bytesOfStr "Certified typed blob v1!"

/-- Concrete encoded `IXOB` v1 wire envelope for `(witnessTypeA, witnessPayload)`. -/
def witnessRaw : List UInt8 :=
  encodeEnvelopeBytes witnessTypeA witnessPayload

/-- Concrete BLAKE3-256 content hash of `witnessRaw`. -/
def witnessHash : Hash256 :=
  blake3Bytes witnessRaw

/-- Flip bit 0 (`^^^ 1`) on the last byte of a byte list (simulating a single-bit disk corruption). -/
def flipLastBit : List UInt8 → List UInt8
  | [] => []
  | [b] => [b ^^^ 1]
  | b :: rest => b :: flipLastBit rest

private theorem witnessPayload_eq_bytes :
    witnessPayload =
      [0x43, 0x65, 0x72, 0x74, 0x69, 0x66, 0x69, 0x65,
       0x64, 0x20, 0x74, 0x79, 0x70, 0x65, 0x64, 0x20,
       0x62, 0x6c, 0x6f, 0x62, 0x20, 0x76, 0x31, 0x21] := by
  decide

private theorem witnessTypeA_wellBounded : Hash256.WellBounded witnessTypeA := by
  unfold Hash256.WellBounded witnessTypeA Hash256.mk8
  decide

private theorem witnessPayload_len_le : witnessPayload.length ≤ maxBlobPayload.toNat := by
  rw [witnessPayload_eq_bytes]
  decide

/-- Concrete non-vacuity witness: honest `(witnessTypeA, witnessPayload)` roundtrips and
verifies under `verifyEnvelopeWith blake3Bytes`. -/
theorem witness_honest_roundtrip :
    verifyEnvelopeWith blake3Bytes witnessHash witnessTypeA witnessRaw =
      Except.ok witnessPayload :=
  verifyEnvelope_blake3_accepts_honest witnessTypeA witnessPayload
    witnessTypeA_wellBounded witnessPayload_len_le

/-- Concrete non-vacuity witness: flipping bit 0 of the last byte of `witnessRaw` changes its
BLAKE3-256 digest and is rejected with `errCorrupt` (`74`). -/
theorem witness_bitflip_rejected :
    verifyEnvelopeWith blake3Bytes witnessHash witnessTypeA (flipLastBit witnessRaw) =
      Except.error errCorrupt := by
  apply verifyEnvelope_blake3_rejects_bitflip
  intro heq
  have hbeq : Hash256.eq (blake3Bytes (flipLastBit witnessRaw)) witnessHash = true :=
    (hash256_eq_iff _ _).mpr heq
  have hfalse : Hash256.eq (blake3Bytes (flipLastBit witnessRaw)) witnessHash = false := by
    unfold witnessHash witnessRaw
    rw [witnessPayload_eq_bytes]
    decide +kernel
  rw [hfalse] at hbeq
  cases hbeq

/-- Concrete non-vacuity witness: presenting valid `witnessRaw` against distinct schema
`witnessTypeB` is rejected with `errTypeMismatch` (`71`). -/
theorem witness_schema_mismatch_rejected :
    verifyEnvelopeWith blake3Bytes witnessHash witnessTypeB witnessRaw =
      Except.error errTypeMismatch := by
  apply verifyEnvelope_blake3_rejects_type_mismatch witnessHash witnessTypeB witnessRaw
    { typeAddr := witnessTypeA, payload := witnessPayload }
  · rfl
  · exact decodeEnvelopeBytes_encodeEnvelopeBytes witnessTypeA witnessPayload
      witnessTypeA_wellBounded witnessPayload_len_le
  · intro heq
    have hbeq : Hash256.eq witnessTypeA witnessTypeB = true := (hash256_eq_iff _ _).mpr heq
    have hfalse : Hash256.eq witnessTypeA witnessTypeB = false := by decide
    rw [hfalse] at hbeq
    cases hbeq

/-- Concrete cached `StoreResp` for `witness_cache_hit_and_evict`. -/
def witnessResp : StoreResp :=
  StoreResp.okBlob witnessHash witnessTypeA (byteArrayOfList witnessPayload)

/-- Concrete `StoreCacheEntry` for `witness_cache_hit_and_evict`. -/
def witnessEntry : StoreCacheEntry :=
  { blobHash := witnessHash
    typeAddr := witnessTypeA
    size     := listLenU64 witnessPayload
    resp     := witnessResp }

/-- Concrete non-vacuity witness: inserting `witnessEntry` into the typed-object cache hits
on `(witnessHash, witnessTypeA)`, misses on mismatched schema `(witnessHash, witnessTypeB)`,
and misses after `evictStoreCache`. -/
theorem witness_cache_hit_and_evict :
    let cache := insertStoreCache maxStoreCache [] witnessEntry
    lookupStoreCache cache witnessHash witnessTypeA = some witnessResp ∧
    lookupStoreCache cache witnessHash witnessTypeB = none ∧
    lookupStoreCache (evictStoreCache cache) witnessHash witnessTypeA = none := by
  have hcache : insertStoreCache maxStoreCache [] witnessEntry = [witnessEntry] := rfl
  have hhEq : Hash256.eq witnessHash witnessHash = true := (hash256_eq_iff _ _).mpr rfl
  have htaEq : Hash256.eq witnessTypeA witnessTypeA = true := (hash256_eq_iff _ _).mpr rfl
  have htabNe : Hash256.eq witnessTypeA witnessTypeB = false := by decide
  dsimp only
  refine ⟨?_, ?_, rfl⟩
  · rw [hcache]
    simp [lookupStoreCache, witnessEntry, hhEq, htaEq]
  · rw [hcache]
    simp [lookupStoreCache, witnessEntry, hhEq, htabNe]

/-! ## 4. Executed `ObjectStore` Handler & Cache Deduplication Proofs -/

/-- **Unbounded `typeAddr` refusal theorem:** `handleObjStoreReq` rejects any `StoreReq.putBlob`
whose `typeAddr` fails `Hash256.WellBounded` (upper 32 bits non-zero), replying with
`StoreResp.err errInval`, issuing zero backing disk writes, and preserving `ctx` (and `ctx.cache`)
unchanged. -/
theorem handleObjStoreReq_putBlob_rejects_unbounded_typeAddr
    (ctx : ObjStoreCtx) (typeAddr : Hash256) (payload : ByteArray)
    (hunb : ¬ Hash256.WellBounded typeAddr) :
    handleObjStoreReq ctx (StoreReq.putBlob typeAddr payload) =
      FsServerStep.sendChan ctx.storeRespCid storeRespHash (StoreResp.err errInval)
        (ObjStoreState.waitSendReply ctx false 0) := by
  have hfalse : Hash256.isWellBounded typeAddr = false := by
    cases hb : Hash256.isWellBounded typeAddr
    · rfl
    · exact absurd ((Hash256.isWellBounded_iff typeAddr).mp hb) hunb
  simp [handleObjStoreReq, storeReply, hfalse]

/-- `runObjectStoreActor` in `waitReq` state rejects `putBlob` with a non-`WellBounded` `typeAddr`
fail-closed with `errInval`, zero disk I/O, and unchanged `ctx`. -/
theorem runObjectStoreActor_putBlob_rejects_unbounded_typeAddr
    (ctx : ObjStoreCtx) (typeAddr : Hash256) (payload : ByteArray) (info : UInt64)
    (hunb : ¬ Hash256.WellBounded typeAddr) :
    runObjectStoreActor (ObjStoreState.waitReq ctx)
        (FsServerEvent.okObj (StoreReq.putBlob typeAddr payload) info) =
      FsServerStep.sendChan ctx.storeRespCid storeRespHash (StoreResp.err errInval)
        (ObjStoreState.waitSendReply ctx false 0) :=
  handleObjStoreReq_putBlob_rejects_unbounded_typeAddr ctx typeAddr payload hunb

/-- **Trailing-bytes / size-mismatch refusal theorem:** `runObjectStoreActor` in `getWaitFsResp`
fails closed with `StoreResp.err errCorrupt` (and zero cache mutation) whenever the backing FS
reports `totalSize.toNat ≠ (listOfByteArray rawBA).length` (including trailing bytes appended
past the `4,093`-byte chunk boundary on disk, with zero `UInt64` wraparound escape). -/
theorem getWaitFsResp_rejects_trailing_bytes
    (ctx : ObjStoreCtx) (blobHash expectedType : Hash256)
    (totalSize mtime info : UInt64) (rawBA : ByteArray)
    (hmismatch : totalSize.toNat ≠ (listOfByteArray rawBA).length) :
    runObjectStoreActor (ObjStoreState.getWaitFsResp ctx blobHash expectedType)
        (FsServerEvent.okAux (FsResp.okBytes totalSize mtime rawBA) info) =
      FsServerStep.sendChan ctx.storeRespCid storeRespHash (StoreResp.err errCorrupt)
        (ObjStoreState.waitSendReply ctx false 0) := by
  unfold runObjectStoreActor
  dsimp only
  cases heq : u64Eq totalSize (listLenU64 (listOfByteArray rawBA))
  · simp [storeReply]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hts : totalSize = listLenU64 (listOfByteArray rawBA) := (u64Eq_iff _ _).mp heq
    have hbig : 2 ^ 64 ≤ (listOfByteArray rawBA).length := by
      apply Nat.le_of_not_lt
      intro hfit
      have hnat := congrArg UInt64.toNat hts
      rw [listLenU64_eq] at hnat
      simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hfit] at hnat
      exact hmismatch hnat
    have hnone : decodeEnvelopeBytes (listOfByteArray rawBA) = none := by
      cases hdec : decodeEnvelopeBytes (listOfByteArray rawBA) with
      | none => rfl
      | some env =>
        exfalso
        have hrawEq := encodeEnvelopeBytes_decodeEnvelopeBytes _ _ hdec
        have hlenEq : (listOfByteArray rawBA).length =
            envelopeHeaderBytes.toNat + env.payload.length := by
          rw [← hrawEq, encodeEnvelopeBytes_length]
        have hple := decodeEnvelopeBytes_payload_le _ _ hdec
        have hhdr : envelopeHeaderBytes.toNat = 44 := by decide
        have hmax : maxBlobPayload.toNat = 4049 := by decide
        omega
    unfold verifyEnvelope verifyEnvelopeWith
    cases hh : Hash256.eq (blake3Bytes (listOfByteArray rawBA)) blobHash
    · simp [storeReply]
    · simp [hnone, storeReply]

/-- **Short-write refusal theorem:** `runObjectStoreActor` in `putWaitFsResp` fails closed with
`StoreResp.err errInval` without freezing or mutating `ctx.cache` whenever the backing FS reports
`written ≠ envelopeHeaderBytes + sz`. -/
theorem putWaitFsResp_rejects_short_write
    (ctx : ObjStoreCtx) (blobHash typeAddr : Hash256) (payload : ByteArray)
    (sz written info : UInt64)
    (hshort : written ≠ envelopeHeaderBytes + sz) :
    runObjectStoreActor (ObjStoreState.putWaitFsResp ctx blobHash typeAddr payload sz)
        (FsServerEvent.okAux (FsResp.okWrite written) info) =
      FsServerStep.sendChan ctx.storeRespCid storeRespHash (StoreResp.err errInval)
        (ObjStoreState.waitSendReply ctx false 0) := by
  have hne : u64Eq written (envelopeHeaderBytes + sz) = false := by
    cases heq : u64Eq written (envelopeHeaderBytes + sz)
    · rfl
    · exact absurd ((u64Eq_iff _ _).mp heq) hshort
  simp [runObjectStoreActor, storeReply, hne]

/-- **Read-only backing-FS error theorem:** `FsResp.err errAcces` in `putWaitFsResp` returns
`StoreResp.err errAcces` directly without freezing or mutating `ctx.cache`. -/
theorem putWaitFsResp_ro_err_preserves_cache
    (ctx : ObjStoreCtx) (blobHash typeAddr : Hash256) (payload : ByteArray)
    (sz info : UInt64) :
    runObjectStoreActor (ObjStoreState.putWaitFsResp ctx blobHash typeAddr payload sz)
        (FsServerEvent.okAux (FsResp.err errAcces) info) =
      FsServerStep.sendChan ctx.storeRespCid storeRespHash (StoreResp.err errAcces)
        (ObjStoreState.waitSendReply ctx false 0) := rfl

/-- Any backing `FsResp.err e` in `putWaitFsResp` forwards `StoreResp.err e` without freezing
or mutating `ctx.cache`. -/
theorem putWaitFsResp_err_preserves_cache
    (ctx : ObjStoreCtx) (blobHash typeAddr : Hash256) (payload : ByteArray)
    (sz e info : UInt64) :
    runObjectStoreActor (ObjStoreState.putWaitFsResp ctx blobHash typeAddr payload sz)
        (FsServerEvent.okAux (FsResp.err e) info) =
      FsServerStep.sendChan ctx.storeRespCid storeRespHash (StoreResp.err e)
        (ObjStoreState.waitSendReply ctx false 0) := rfl

/-- **Committed-write resilience theorem:** if `freezeVal` fails (`FsServerEvent.err e`) in
`putWaitFreeze` after `writeAtomicReq` already committed the full blob to disk,
`runObjectStoreActor` still returns `StoreResp.okPut blobHash sz` uncached (`ctx.cache` unchanged). -/
theorem putWaitFreeze_err_returns_okPut_uncached
    (ctx : ObjStoreCtx) (blobHash typeAddr : Hash256) (sz e : UInt64) :
    runObjectStoreActor (ObjStoreState.putWaitFreeze ctx blobHash typeAddr sz)
        (FsServerEvent.err e) =
      FsServerStep.sendChan ctx.storeRespCid storeRespHash (StoreResp.okPut blobHash sz)
        (ObjStoreState.waitSendReply ctx false 0) := rfl

/-- **Cache deduplication invariant:** `insertStoreCache` preserves uniqueness of cached
`blobHash` keys across insertions (updating/moving an existing `blobHash` to the front instead
of consuming duplicate slots). -/
theorem insertStoreCache_nodup (maxCap : UInt64) (cache : List StoreCacheEntry)
    (entry : StoreCacheEntry)
    (hnodup : (cache.map (·.blobHash)).Nodup) :
    ((insertStoreCache maxCap cache entry).map (·.blobHash)).Nodup := by
  unfold insertStoreCache
  rw [takeStoreU64_eq_take]
  have hremSub : ((removeStoreCacheHash entry.blobHash cache).map (·.blobHash)).Sublist
      (cache.map (·.blobHash)) :=
    (removeStoreCacheHash_sublist entry.blobHash cache).map (·.blobHash)
  have hremNodup : ((removeStoreCacheHash entry.blobHash cache).map (·.blobHash)).Nodup :=
    hnodup.sublist hremSub
  have hnotMem : entry.blobHash ∉ (removeStoreCacheHash entry.blobHash cache).map (·.blobHash) := by
    intro hmem
    rcases List.mem_map.mp hmem with ⟨e, heMem, heEq⟩
    exact removeStoreCacheHash_not_mem entry.blobHash cache e heMem heEq
  have hconsNodup : ((entry :: removeStoreCacheHash entry.blobHash cache).map (·.blobHash)).Nodup := by
    rw [List.map_cons, List.nodup_cons]
    exact ⟨hnotMem, hremNodup⟩
  exact hconsNodup.sublist
    ((List.take_sublist maxCap.toNat (entry :: removeStoreCacheHash entry.blobHash cache)).map
      StoreCacheEntry.blobHash)

/-- **Cache capacity bound invariant:** `insertStoreCache` never exceeds `maxCap` entries and
never grows beyond `cache.length + 1`. -/
theorem insertStoreCache_size_le (maxCap : UInt64) (cache : List StoreCacheEntry)
    (entry : StoreCacheEntry) :
    (insertStoreCache maxCap cache entry).length ≤ maxCap.toNat ∧
    (insertStoreCache maxCap cache entry).length ≤ cache.length + 1 := by
  refine ⟨insertStoreCache_bounded maxCap cache entry, ?_⟩
  unfold insertStoreCache
  rw [takeStoreU64_eq_take, List.length_take]
  have hle : (entry :: removeStoreCacheHash entry.blobHash cache).length ≤ cache.length + 1 := by
    simp only [List.length_cons]
    exact Nat.succ_le_succ (removeStoreCacheHash_length_le entry.blobHash cache)
  exact Nat.le_trans (Nat.min_le_right _ _) hle

/-- Re-inserting a `blobHash` already present in `cache` does not increase cache occupancy. -/
theorem insertStoreCache_dedup_same_hash (maxCap : UInt64) (cache : List StoreCacheEntry)
    (entry prev : StoreCacheEntry) (hmem : prev ∈ cache) (hbh : prev.blobHash = entry.blobHash) :
    (insertStoreCache maxCap cache entry).length ≤ cache.length := by
  unfold insertStoreCache
  rw [takeStoreU64_eq_take, List.length_take]
  have hlt := removeStoreCacheHash_length_lt_of_mem entry.blobHash cache prev hmem hbh
  have hle : (entry :: removeStoreCacheHash entry.blobHash cache).length ≤ cache.length := by
    simp only [List.length_cons]
    omega
  exact Nat.le_trans (Nat.min_le_right _ _) hle

/-! ## 5. Additional Concrete Non-Vacuity Witnesses for Executed Handler Invariants -/

/-- Concrete `ObjStoreCtx` for executed handler non-vacuity witnesses. -/
def witnessCtx : ObjStoreCtx :=
  { storeReqCid := 10, storeRespCid := 11, fsReqCid := 12, fsRespCid := 13, cache := [] }

/-- Concrete malformed `typeAddr` with bit 32 set in `h0` (`¬ Hash256.WellBounded`). -/
def witnessUnboundedType : Hash256 :=
  Hash256.mk8 0x0000000111112222 0x33334444 0x55556666 0x77778888
              0x9999aaaa 0xbbbbcccc 0xddddeeee 0xffff0001

/-- Concrete non-vacuity witness: `handleObjStoreReq` rejects `putBlob` carrying non-`WellBounded`
`witnessUnboundedType` with `errInval`, zero disk write, and unchanged `witnessCtx`. -/
theorem witness_putBlob_rejects_unbounded_typeAddr :
    handleObjStoreReq witnessCtx
        (StoreReq.putBlob witnessUnboundedType (byteArrayOfList witnessPayload)) =
      FsServerStep.sendChan witnessCtx.storeRespCid storeRespHash (StoreResp.err errInval)
        (ObjStoreState.waitSendReply witnessCtx false 0) := by
  apply handleObjStoreReq_putBlob_rejects_unbounded_typeAddr
  intro hwb
  have h0 : witnessUnboundedType.h0.toNat < 2 ^ 32 := hwb.1
  have hval : witnessUnboundedType.h0.toNat = 0x111112222 := by decide
  omega

/-- Concrete non-vacuity witness: even when `rawBA` carries the honest hash-valid `witnessRaw`
(`68` bytes), `getWaitFsResp` rejects a backing `FsResp.okBytes` reporting `totalSize = 69`
(`1` trailing byte on disk) with `errCorrupt` (`74`) and unchanged `witnessCtx`. -/
theorem witness_getWaitFsResp_rejects_trailing_bytes :
    runObjectStoreActor (ObjStoreState.getWaitFsResp witnessCtx witnessHash witnessTypeA)
        (FsServerEvent.okAux (FsResp.okBytes 69 1 (byteArrayOfList witnessRaw)) 0) =
      FsServerStep.sendChan witnessCtx.storeRespCid storeRespHash (StoreResp.err errCorrupt)
        (ObjStoreState.waitSendReply witnessCtx false 0) := by
  apply getWaitFsResp_rejects_trailing_bytes
  have hraw : (listOfByteArray (byteArrayOfList witnessRaw)).length = 68 := by
    have heq : listOfByteArray (byteArrayOfList witnessRaw) = witnessRaw := by
      simp [listOfByteArray, byteArrayOfList]
    rw [heq]
    unfold witnessRaw
    rw [encodeEnvelopeBytes_length, witnessPayload_eq_bytes]
    decide
  rw [hraw]
  decide

/-- Concrete non-vacuity witness: `putWaitFsResp` rejects a short write (`67 ≠ 44 + 24`) with
`errInval` without freezing or mutating `witnessCtx.cache`. -/
theorem witness_putWaitFsResp_rejects_short_write :
    runObjectStoreActor
        (ObjStoreState.putWaitFsResp witnessCtx witnessHash witnessTypeA
          (byteArrayOfList witnessPayload) 24)
        (FsServerEvent.okAux (FsResp.okWrite 67) 0) =
      FsServerStep.sendChan witnessCtx.storeRespCid storeRespHash (StoreResp.err errInval)
        (ObjStoreState.waitSendReply witnessCtx false 0) := by
  apply putWaitFsResp_rejects_short_write
  decide

/-- Concrete non-vacuity witness: inserting `witnessEntry` twice into the warm cache deduplicates
by `blobHash`, retaining exact length `1` (no duplicate slot consumption). -/
theorem witness_insertStoreCache_dedup :
    let c1 := insertStoreCache maxStoreCache [] witnessEntry
    let c2 := insertStoreCache maxStoreCache c1 witnessEntry
    c2.length = 1 := by
  have h1 : insertStoreCache maxStoreCache [] witnessEntry = [witnessEntry] := rfl
  have hhEq : Hash256.eq witnessEntry.blobHash witnessEntry.blobHash = true :=
    (hash256_eq_iff _ _).mpr rfl
  dsimp only
  rw [h1]
  unfold insertStoreCache
  simp [removeStoreCacheHash, hhEq, takeStoreU64_eq_take, maxStoreCache]

end IxOS.ObjectStoreProof
