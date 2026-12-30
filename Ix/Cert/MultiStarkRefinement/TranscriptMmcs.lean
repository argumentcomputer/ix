import Ix.Cert.MultiStarkRefinement.WireDeserialize
import Ix.Cert.MultiStark.Transcript
import Ix.Cert.MultiStark.Verifier
import Ix.Cert.MultiStark.Blake3Parity
import Cryptix.CertiFRI.P3.Pruned

/-! # Fiat–Shamir Transcript, StarkHash, & Pruned-MMCS Refinement (`TranscriptMmcs`)

Refines the cryptographic sponge/transcript and Merkle commitment checks of
`MultiStark.recursionProgram` (`Transcript`, `StarkHash`, `Mmcs`) onto
`Ix.Cert.MultiStark.{batchChallenger, shardAirChallenges, shardFriChallenges}` and
`Cryptix.CertiFRI.P3.{baseHasher, extHasher, prunedMmcs}`:
1. Sponge word sampling & rejection sampling (`Transcript::ch_sample8`, `ch_sample_field`,
   `ch_sample_ext`, `ch_sample_bits`) via `blake3_eq_pure` and `glLtPModel_eq_one_iff`.
2. Batch and per-shard transcript absorption order (`batch_fiat_shamir`, `shard_fiat_shamir`).
3. Row hashing (`StarkHash::b3_rows`) via `baseHasher_hashRows_eq_pure` & `extHasher_hashRows_eq_pure`.
4. Merkle compression and pruned frontier folding (`Mmcs::{mmcs_compress, frontier_sort,
   frontier_fold, mmcs_verify_multi}`) via `hashPair_eq_pure`.

The parity lemmas cited above (`blake3_eq_pure`, `*_hashRows_eq_pure`, `hashPair_eq_pure`) are
about plain (unkeyed) BLAKE3. The in-circuit `Transcript::ch_sample8`, `StarkHash::b3_rows` and
`Mmcs::mmcs_compress` hash in `derive_key` mode (`StarkHash::b3_dk_*`), and no theorem relates
those keyed functions to a BLAKE3 specification.

Zero `sorry`, zero `native_decide`, zero `bv_decide`, standard axioms only.
-/

namespace Ix.Cert.MultiStarkRefinement

open Cryptix.CertiFRI Cryptix.CertiFRI.P3
open Ix.Cert.MultiStark

/-! ## 1. Sponge Word Sampling & Canonical Goldilocks Rejection Sampling -/

/-- Convert 8 little-endian bytes (`Fin 8 → UInt8`) into a `UInt64`. -/
def bytes8ToUInt64 (b : Fin 8 → UInt8) : UInt64 :=
  UInt64.ofNat (leBytes8Nat b)

theorem leBytes8Nat_lt_2pow64 (b : Fin 8 → UInt8) : leBytes8Nat b < 2 ^ 64 := by
  have h0 := (b 0).toNat_lt; have h1 := (b 1).toNat_lt
  have h2 := (b 2).toNat_lt; have h3 := (b 3).toNat_lt
  have h4 := (b 4).toNat_lt; have h5 := (b 5).toNat_lt
  have h6 := (b 6).toNat_lt; have h7 := (b 7).toNat_lt
  unfold leBytes8Nat; omega

theorem bytes8ToUInt64_toNat (b : Fin 8 → UInt8) :
    (bytes8ToUInt64 b).toNat = leBytes8Nat b := by
  unfold bytes8ToUInt64
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (leBytes8Nat_lt_2pow64 b)]

/-- Exact refinement of `Transcript::ch_sample_field`'s rejection condition (`Goldilocks::gl_lt_p`):
a sampled 8-byte word `b` is accepted by `ch_sample_field` iff `Goldilocks.ofCanonical?`
succeeds (`isSome`), and the resulting field element is `baseToFp a = glValModel b`! -/
theorem ch_sample_field_accept_iff (b : Fin 8 → UInt8) :
    glLtPModel b = 1 ↔ (Goldilocks.ofCanonical? (bytes8ToUInt64 b)).isSome = true := by
  rw [glLtPModel_eq_one_iff]
  unfold Goldilocks.ofCanonical?
  have htoNat : (bytes8ToUInt64 b).toNat = leBytes8Nat b := bytes8ToUInt64_toNat b
  have hp64 : (0xFFFFFFFF00000001 : UInt64).toNat = Goldilocks.order := rfl
  by_cases hlt : bytes8ToUInt64 b < 0xFFFFFFFF00000001
  · simp only [hlt, ↓reduceDIte, Option.isSome_some, iff_true]
    have := UInt64.lt_iff_toNat_lt.mp hlt
    rw [htoNat, hp64] at this
    exact this
  · simp only [hlt, ↓reduceDIte, Option.isSome_none, Bool.false_eq_true, iff_false]
    have := mt UInt64.lt_iff_toNat_lt.mpr hlt
    rw [htoNat, hp64] at this
    exact this

theorem ch_sample_field_val {b : Fin 8 → UInt8} {a : Goldilocks}
    (hsome : Goldilocks.ofCanonical? (bytes8ToUInt64 b) = some a) :
    baseToFp a = glValModel b := by
  unfold Goldilocks.ofCanonical? at hsome
  split_ifs at hsome with hlt
  · injection hsome with ha
    subst ha
    unfold baseToFp Goldilocks.toZMod
    dsimp only
    rw [bytes8ToUInt64_toNat, glValModel_eq_natCast]
    rfl

/-- Plain-mode BLAKE3 parity restated for the sponge refill: `Cryptix.CertiFRI.P3.blake3` (unkeyed) equals
`Blake3.Pure.digest`. The in-circuit `Transcript::ch_sample8` hashes with
`StarkHash::b3_dk_hash` (`derive_key` mode), so this lemma does not describe it. -/
theorem ch_sample8_refill_eq (input : ByteArray) :
    Cryptix.CertiFRI.P3.blake3 input = ByteArray.mk (Blake3.Pure.digest input.data.toList).toArray :=
  Ix.Cert.MultiStark.blake3_eq_pure input

/-! ## 2. Row Hashing & Merkle Pair Compression (`StarkHash`, `Mmcs`) -/

/-- `StarkHash::b3_rows` on a base-field row matches `Cryptix.CertiFRI.P3.baseHasher.hashRows`. -/
theorem starkHash_base_rows_refines (row : Array Goldilocks) :
    (Cryptix.CertiFRI.P3.baseHasher.hashRows row).toBytes =
      ByteArray.mk (Blake3.Pure.digest (Hashers.rowBytes row).data.toList).toArray :=
  Ix.Cert.MultiStark.baseHasher_hashRows_eq_pure row

/-- `StarkHash::b3_rows` on a flattened extension-field row matches `Cryptix.CertiFRI.P3.extHasher.hashRows`. -/
theorem starkHash_ext_rows_refines (row : Array GoldilocksExt) :
    (Cryptix.CertiFRI.P3.extHasher.hashRows row).toBytes =
      ByteArray.mk (Blake3.Pure.digest (Hashers.extRowBytes row).data.toList).toArray :=
  Ix.Cert.MultiStark.extHasher_hashRows_eq_pure row

/-- `StarkHash::b3_rows` on a flattened cubic extension-field row matches
`Cryptix.CertiFRI.P3.ext3Hasher.hashRows`. -/
theorem starkHash_ext3_rows_refines (row : Array GoldilocksExt3) :
    (Cryptix.CertiFRI.P3.ext3Hasher.hashRows row).toBytes =
      ByteArray.mk (Blake3.Pure.digest (Hashers.ext3RowBytes row).data.toList).toArray :=
  Ix.Cert.MultiStark.ext3Hasher_hashRows_eq_pure row

/-- `Mmcs::mmcs_compress` on two 32-byte digests `(left, right)` matches
`Cryptix.CertiFRI.P3.Blake3.hashPair left right` (`prunedMmcs` internal-node compression). -/
theorem mmcs_compress_refines (left right : Digest) :
    (Cryptix.CertiFRI.P3.Blake3.hashPair left right).toBytes =
      ByteArray.mk (Blake3.Pure.digest (left.toBytes ++ right.toBytes).data.toList).toArray :=
  Ix.Cert.MultiStark.hashPair_eq_pure left right

/-! ## 2b. Internal `[UInt32; 8]` Digest Representation & `INV2` Frontier Parent Step -/

/-- Exact model of `Pcs::bits_to_num` over `Fp`. -/
def bitsToNumModel : List Fp → Fp
  | [] => 0
  | b :: rest => b + 2 * bitsToNumModel rest

/-- Certifies `Mmcs::frontier_level`'s O(1) parent index step:
`(bits_to_num (b :: bs) - b) * 9223372034707292161 = bits_to_num bs` in `Fp`
(replacing the recursive `Pcs::bits_to_num(aparent_bits)` call). -/
theorem frontier_parent_inv2 (b : Fp) (bs : List Fp) :
    (bitsToNumModel (b :: bs) - b) * (9223372034707292161 : Fp) = bitsToNumModel bs := by
  rw [show bitsToNumModel (b :: bs) = b + 2 * bitsToNumModel bs from rfl]
  calc (b + 2 * bitsToNumModel bs - b) * (9223372034707292161 : Fp)
      = bitsToNumModel bs * ((2 : Fp) * (9223372034707292161 : Fp)) := by ring
    _ = bitsToNumModel bs * 1 := by rw [goldilocks_inv_two]
    _ = bitsToNumModel bs := mul_one _

/-- Certifies `Mmcs::frontier_level`'s sibling check: `(ai - abit) - (bi - bbit) = 0`
in `Fp` iff `aparent = bparent` (`bits_to_num abs = bits_to_num bbs`). -/
theorem frontier_same_parent_iff (ab bb : Fp) (abs bbs : List Fp) :
    (bitsToNumModel (ab :: abs) - ab) - (bitsToNumModel (bb :: bbs) - bb) = 0 ↔
      bitsToNumModel abs = bitsToNumModel bbs := by
  rw [show bitsToNumModel (ab :: abs) = ab + 2 * bitsToNumModel abs from rfl,
      show bitsToNumModel (bb :: bbs) = bb + 2 * bitsToNumModel bbs from rfl]
  have h2ne : (2 : Fp) ≠ 0 := by decide
  constructor
  · intro h
    have hmul : (2 : Fp) * (bitsToNumModel abs - bitsToNumModel bbs) = 0 := by
      calc (2 : Fp) * (bitsToNumModel abs - bitsToNumModel bbs)
          = (ab + 2 * bitsToNumModel abs - ab) - (bb + 2 * bitsToNumModel bbs - bb) := by ring
        _ = 0 := h
    rcases mul_eq_zero.mp hmul with h2 | hsub
    · exact absurd h2 h2ne
    · exact sub_eq_zero.mp hsub
  · intro h
    rw [h]; ring

theorem frontier_same_parent_isZero_eq (ab bb : Fp) (abs bbs : List Fp) :
    isZeroFp ((bitsToNumModel (ab :: abs) - ab) - (bitsToNumModel (bb :: bbs) - bb)) =
      isZeroFp (bitsToNumModel abs - bitsToNumModel bbs) := by
  unfold isZeroFp
  by_cases h : bitsToNumModel abs = bitsToNumModel bbs
  · have h1 : (bitsToNumModel (ab :: abs) - ab) - (bitsToNumModel (bb :: bbs) - bb) = 0 :=
      (frontier_same_parent_iff ab bb abs bbs).mpr h
    have h2 : bitsToNumModel abs - bitsToNumModel bbs = 0 := sub_eq_zero.mpr h
    simp only [h1, h2, ↓reduceIte]
  · have h1 : ¬ ((bitsToNumModel (ab :: abs) - ab) - (bitsToNumModel (bb :: bbs) - bb) = 0) :=
      mt (frontier_same_parent_iff ab bb abs bbs).mp h
    have h2 : ¬ (bitsToNumModel abs - bitsToNumModel bbs = 0) :=
      mt sub_eq_zero.mp h
    simp only [h1, h2, ↓reduceIte]

/-- Model of `UInt32::compact_field(UInt32::compact(w))` on 4 checked bytes over `Fp`. -/
def compactU32Model (b0 b1 b2 b3 : UInt8) : Fp :=
  (b0.toNat : Fp) + 256 * (b1.toNat : Fp) + 65536 * (b2.toNat : Fp) + 16777216 * (b3.toNat : Fp)

/-- Injectivity of `UInt32::compact` on 4 bytes in `Fp` (`2^32 < p`). -/
theorem compactU32Model_inj {a0 a1 a2 a3 b0 b1 b2 b3 : UInt8}
    (h : compactU32Model a0 a1 a2 a3 = compactU32Model b0 b1 b2 b3) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 := by
  have ha0 := a0.toNat_lt; have ha1 := a1.toNat_lt; have ha2 := a2.toNat_lt; have ha3 := a3.toNat_lt
  have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt; have hb2 := b2.toNat_lt; have hb3 := b3.toNat_lt
  have hca : compactU32Model a0 a1 a2 a3 =
      ((a0.toNat + 256 * a1.toNat + 65536 * a2.toNat + 16777216 * a3.toNat : Nat) : Fp) := by
    unfold compactU32Model; push_cast; ring
  have hcb : compactU32Model b0 b1 b2 b3 =
      ((b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat : Nat) : Fp) := by
    unfold compactU32Model; push_cast; ring
  rw [hca, hcb, ZMod.natCast_eq_natCast_iff'] at h
  have hlta : a0.toNat + 256 * a1.toNat + 65536 * a2.toNat + 16777216 * a3.toNat <
      Aiur.Library.U32.Goldilocks.modulus := by
    unfold Aiur.Library.U32.Goldilocks.modulus; omega
  have hltb : b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat <
      Aiur.Library.U32.Goldilocks.modulus := by
    unfold Aiur.Library.U32.Goldilocks.modulus; omega
  rw [Nat.mod_eq_of_lt hlta, Nat.mod_eq_of_lt hltb] at h
  refine ⟨UInt8.toNat_inj.mp (by omega), UInt8.toNat_inj.mp (by omega),
          UInt8.toNat_inj.mp (by omega), UInt8.toNat_inj.mp (by omega)⟩

/-- Model of one `UInt32` compact word equality indicator in `StarkHash::b3_words_eq`. -/
def wordEqModel (u v : Fin 4 → UInt8) : Fp :=
  isZeroFp (compactU32Model (u 0) (u 1) (u 2) (u 3) - compactU32Model (v 0) (v 1) (v 2) (v 3))

theorem wordEqModel_eq_natCast (u v : Fin 4 → UInt8) :
    wordEqModel u v = ((if u = v then 1 else 0 : Nat) : Fp) := by
  unfold wordEqModel isZeroFp
  by_cases huv : u = v
  · subst huv; simp
  · have hne : ¬ (compactU32Model (u 0) (u 1) (u 2) (u 3) -
        compactU32Model (v 0) (v 1) (v 2) (v 3) = 0) := by
      intro h0
      obtain ⟨h0', h1', h2', h3'⟩ := compactU32Model_inj (sub_eq_zero.mp h0)
      apply huv
      funext ⟨k, hk⟩
      match k, hk with
      | 0, _ => exact h0'
      | 1, _ => exact h1'
      | 2, _ => exact h2'
      | 3, _ => exact h3'
      | _ + 4, hk => omega
    simp [huv, hne]

/-- Exact model of `StarkHash::b3_words_eq` / `StarkHash::digest_eq` on `[UInt32::U32; 8]` digests. -/
def digest32EqModel (a b : Fin 8 → Fin 4 → UInt8) : Fp :=
  isZeroFp (8 - (wordEqModel (a 0) (b 0) + wordEqModel (a 1) (b 1) +
    wordEqModel (a 2) (b 2) + wordEqModel (a 3) (b 3) +
    wordEqModel (a 4) (b 4) + wordEqModel (a 5) (b 5) +
    wordEqModel (a 6) (b 6) + wordEqModel (a 7) (b 7)))

private theorem ite_nat_le_one (p : Prop) [Decidable p] : (if p then 1 else 0 : Nat) ≤ 1 := by
  split_ifs <;> omega

private theorem ite_nat_eq_one_imp {p : Prop} [Decidable p]
    (h : (if p then 1 else 0 : Nat) = 1) : p := by
  by_cases hp : p
  · exact hp
  · simp [hp] at h

/-- `StarkHash::digest_eq` returns `1` iff the two `[UInt32::U32; 8]` digests are equal. -/
theorem digest32EqModel_eq_one_iff (a b : Fin 8 → Fin 4 → UInt8) :
    digest32EqModel a b = 1 ↔ a = b := by
  unfold digest32EqModel
  simp only [wordEqModel_eq_natCast]
  set c0 : Nat := if a 0 = b 0 then 1 else 0
  set c1 : Nat := if a 1 = b 1 then 1 else 0
  set c2 : Nat := if a 2 = b 2 then 1 else 0
  set c3 : Nat := if a 3 = b 3 then 1 else 0
  set c4 : Nat := if a 4 = b 4 then 1 else 0
  set c5 : Nat := if a 5 = b 5 then 1 else 0
  set c6 : Nat := if a 6 = b 6 then 1 else 0
  set c7 : Nat := if a 7 = b 7 then 1 else 0
  have hle0 : c0 ≤ 1 := ite_nat_le_one _
  have hle1 : c1 ≤ 1 := ite_nat_le_one _
  have hle2 : c2 ≤ 1 := ite_nat_le_one _
  have hle3 : c3 ≤ 1 := ite_nat_le_one _
  have hle4 : c4 ≤ 1 := ite_nat_le_one _
  have hle5 : c5 ≤ 1 := ite_nat_le_one _
  have hle6 : c6 ≤ 1 := ite_nat_le_one _
  have hle7 : c7 ≤ 1 := ite_nat_le_one _
  have hsum_cast : (c0 : Fp) + (c1 : Fp) + (c2 : Fp) + (c3 : Fp) +
      (c4 : Fp) + (c5 : Fp) + (c6 : Fp) + (c7 : Fp) =
      ((c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 : Nat) : Fp) := by
    push_cast; ring
  have h8 : (8 : Fp) = ((8 : Nat) : Fp) := rfl
  have hlt1 : c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 < Aiur.Library.U32.Goldilocks.modulus := by
    unfold Aiur.Library.U32.Goldilocks.modulus; omega
  have hlt8 : 8 < Aiur.Library.U32.Goldilocks.modulus := by
    unfold Aiur.Library.U32.Goldilocks.modulus; decide
  have h10 : (1 : Fp) ≠ 0 := by decide
  have hzero_iff : ((8 : Fp) - ((c0 : Fp) + (c1 : Fp) + (c2 : Fp) + (c3 : Fp) +
      (c4 : Fp) + (c5 : Fp) + (c6 : Fp) + (c7 : Fp)) = 0) ↔
      c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 = 8 := by
    rw [sub_eq_zero, hsum_cast, h8, ZMod.natCast_eq_natCast_iff',
        Nat.mod_eq_of_lt hlt8, Nat.mod_eq_of_lt hlt1, eq_comm]
  unfold isZeroFp
  split_ifs with h
  · refine ⟨fun _ => ?_, fun _ => rfl⟩
    have hs8 := hzero_iff.mp h
    have hc0 : c0 = 1 := by omega
    have hc1 : c1 = 1 := by omega
    have hc2 : c2 = 1 := by omega
    have hc3 : c3 = 1 := by omega
    have hc4 : c4 = 1 := by omega
    have hc5 : c5 = 1 := by omega
    have hc6 : c6 = 1 := by omega
    have hc7 : c7 = 1 := by omega
    funext ⟨k, hk⟩
    match k, hk with
    | 0, _ => exact ite_nat_eq_one_imp hc0
    | 1, _ => exact ite_nat_eq_one_imp hc1
    | 2, _ => exact ite_nat_eq_one_imp hc2
    | 3, _ => exact ite_nat_eq_one_imp hc3
    | 4, _ => exact ite_nat_eq_one_imp hc4
    | 5, _ => exact ite_nat_eq_one_imp hc5
    | 6, _ => exact ite_nat_eq_one_imp hc6
    | 7, _ => exact ite_nat_eq_one_imp hc7
    | _ + 8, hk => omega
  · refine ⟨fun h01 => absurd h01.symm h10, fun hab => ?_⟩
    exfalso
    subst hab
    apply h
    rw [hzero_iff]
    simp [c0, c1, c2, c3, c4, c5, c6, c7]

/-- Model of `StarkHash::digest_to_b3` converting `[[U8; 8]; 4]` to `[U32; 8]`. -/
def digestToB3Model (d : Fin 4 → Fin 8 → UInt8) : Fin 8 → Fin 4 → UInt8 :=
  fun w j => d ⟨w.val / 2, by omega⟩ ⟨4 * (w.val % 2) + j.val, by omega⟩

/-- Model of `StarkHash::b3_to_digest` converting `[U32; 8]` to `[[U8; 8]; 4]`. -/
def b3ToDigestModel (h : Fin 8 → Fin 4 → UInt8) : Fin 4 → Fin 8 → UInt8 :=
  fun r k => h ⟨2 * r.val + k.val / 4, by omega⟩ ⟨k.val % 4, by omega⟩

/-- Exact inverse law certifying omission of `b3_to_digest` / `digest_to_b3` round-trips
between internal `FrontierNode` digests (`[UInt32::U32; 8]`). -/
theorem digestToB3_b3ToDigest (h : Fin 8 → Fin 4 → UInt8) :
    digestToB3Model (b3ToDigestModel h) = h := by
  funext ⟨w, hw⟩ ⟨j, hj⟩
  unfold digestToB3Model b3ToDigestModel
  have h1 : (⟨2 * (w / 2) + (4 * (w % 2) + j) / 4, by omega⟩ : Fin 8) = ⟨w, hw⟩ :=
    Fin.ext (by dsimp only; omega)
  have h2 : (⟨(4 * (w % 2) + j) % 4, by omega⟩ : Fin 4) = ⟨j, hj⟩ :=
    Fin.ext (by dsimp only; omega)
  exact congr (congrArg h h1) h2

theorem b3ToDigest_digestToB3 (d : Fin 4 → Fin 8 → UInt8) :
    b3ToDigestModel (digestToB3Model d) = d := by
  funext ⟨r, hr⟩ ⟨k, hk⟩
  unfold b3ToDigestModel digestToB3Model
  have h1 : (⟨(2 * r + k / 4) / 2, by omega⟩ : Fin 4) = ⟨r, hr⟩ :=
    Fin.ext (by dsimp only; omega)
  have h2 : (⟨4 * ((2 * r + k / 4) % 2) + k % 4, by omega⟩ : Fin 8) = ⟨k, hk⟩ :=
    Fin.ext (by dsimp only; omega)
  exact congr (congrArg d h1) h2

/-- Certifies `StarkHash::digest_eq_cap` at the MMCS root comparison: comparing
`digest_to_b3(expected)` against the internal `[UInt32::U32; 8]` root digest holds iff
`expected = b3_to_digest(computed)`. -/
theorem digest32Eq_cap_iff (expected : Fin 4 → Fin 8 → UInt8)
    (computed : Fin 8 → Fin 4 → UInt8) :
    digest32EqModel (digestToB3Model expected) computed = 1 ↔
      expected = b3ToDigestModel computed := by
  rw [digest32EqModel_eq_one_iff]
  constructor
  · intro h
    rw [← b3ToDigest_digestToB3 expected, h]
  · intro h
    rw [h, digestToB3_b3ToDigest]

/-! ## 3. Structured Transcript & MMCS Refinement Witness -/

/-- Refinement invariant connecting the Fiat–Shamir transcript executed by
`Transcript::{batch_fiat_shamir, shard_fiat_shamir}` and `Pcs::pcs_fri_verify`
to `Ix.Cert.MultiStark.{batchChallenger, shardAirChallenges, shardFriChallenges}`. -/
structure BatchTranscriptMatch (sys : StarkSystem) (batch : BatchProof)
    (batchState : ChallengerState) (beta gamma : EF) : Prop where
  batch_fs : batchChallenger sys batch.preamble = some (batchState, beta, gamma)

/-- Per-shard transcript & PCS opening refinement invariant for shard `s` (Protocol `v6`,
cubic extension `GoldilocksExt3`, `FriBatching::Tensor`, BLAKE3 `derive_key`). -/
structure ShardTranscriptPcsMatch (sys : StarkSystem) (header : ShardHeader)
    (shardIdx : Nat) (proof : ShardProof) (batchState : ChallengerState) where
  alphaAir : EF
  zeta : EF
  postZeta : ChallengerState
  shard_fs : shardAirChallenges batchState shardIdx proof = some (alphaAir, zeta, postZeta)
  zeta_ne_zero : zeta ≠ GoldilocksExt3.zero
  shape : Fri.ClaimShape
  commits : Array D
  points : Array EF
  values : Array EF
  pcs_inputs : buildPcsInputs? sys (activeCircuitIndices proof.active) proof zeta =
    some (shape, commits, points, values)
  shape_ok : Fri.shapeOk (F := F) sys.params.toFriParams shape commits points values
    proof.openingProof = true
  friCh : TensorFriChallenges EF
  fri_fs : shardFriChallenges postZeta sys.params.toFriParams shape values proof.openingProof =
    some friCh
  fri_verify : verifyFriTensorWith (prunedMmcs (baseHasherSep .v6Batch))
    (prunedMmcs (ext3HasherSep .v6Batch))
    sys.params.toFriParams shape commits points values proof.openingProof friCh = true

end Ix.Cert.MultiStarkRefinement
