import IxMP.Sig.Bls12381Sig
import IxMP.Hash.Sha2Proof
import IxMP.Pairing.KzgGroth16Proof

/-!
# Soundness & Security Proofs for HKDF-SHA256, `expand_message_xmd` & BLS12-381 Signatures

Formal correctness and security proofs for `IxMP.Sig.Bls12381Sig`:

- **RFC 5869 HKDF-SHA256**: `hkdfExtract_size`, `hkdfExpand_size`, `hkdfExpand_prefix`
  (XOF/OKM prefix consistency), and `hkdfExpand_take_eq`.
- **RFC 9380 `expand_message_xmd` & IETF BLS KeyGen**: `expandMessageXmd_size` and
  `blsKeyGen_lt_r`.
- **Canonicality preservation**: `blsSkToPk_canonical`, `hashToScalarG2_canonical`,
  `blsSign_canonical`, `blsAggregate_canonical`, `blsAggregatePk_canonical`.
- **Rogue-identity & empty-list rejection**: `blsVerify_rejects_identity_pk`,
  `blsVerifyMultiPairing_rejects_identity_pk`, `blsFastAggregateVerify_rejects_empty`,
  `blsFastAggregateVerify_rejects_identity_pk`, `blsAggregateVerify_rejects_empty`,
  `blsAggregateVerify_rejects_identity_pk`.
- **Algebraic aggregate completeness**: `bls_fast_aggregate_exponent_sound` and
  `bls_aggregate_exponent_sound`.
-/

set_option autoImplicit false

namespace IxMP.Sig.Bls12381Sig

open IxMP.Fixed
open IxMP.Hash.Sha2
open IxMP.Field.Bls12381
open IxMP.Curve.Bls12381
open IxMP.Pairing.Bls12381

/-! ## `ByteArray` Helpers -/

private theorem ba_size_push (bs : ByteArray) (b : UInt8) :
    (bs.push b).size = bs.size + 1 :=
  Array.size_push b

private theorem ba_get_push_lt (bs : ByteArray) (b : UInt8) {i : Nat}
    (h : i < bs.size) (h' : i < (bs.push b).size) :
    (bs.push b).data[i]'h' = bs.data[i]'h :=
  Array.getElem_push_lt h

private theorem ba_get_push_eq (bs : ByteArray) (b : UInt8)
    (h : bs.size < (bs.push b).size) :
    (bs.push b).data[bs.size]'h = b :=
  Array.getElem_push_eq

private theorem ba_ext {a b : ByteArray} (hsz : a.size = b.size)
    (hget : ∀ (i : Nat) (h1 : i < a.size) (h2 : i < b.size), a.data[i]'h1 = b.data[i]'h2) :
    a = b := by
  cases a with | mk da =>
  cases b with | mk db =>
  congr 1
  exact Array.ext hsz (fun i h1 h2 => hget i h1 h2)

private theorem pushBytesChunk_spec (src : ByteArray) :
    ∀ (rem j : Nat) (out : ByteArray),
      (pushBytesChunk src rem j out).size = out.size + rem ∧
      ∀ (i : Nat) (hi : i < (pushBytesChunk src rem j out).size),
        if h : i < out.size then
          (pushBytesChunk src rem j out).data[i]'hi = out.data[i]'h
        else
          (pushBytesChunk src rem j out).data[i]'hi =
            getByteD src (j + (i - out.size))
  | 0, j, out => by
    unfold pushBytesChunk
    refine ⟨by omega, fun i hi => ?_⟩
    rw [dite_eq_left hi]
  | rem + 1, j, out => by
    unfold pushBytesChunk
    let b := getByteD src j
    have ih := pushBytesChunk_spec src rem (j + 1) (out.push b)
    have hsz : (pushBytesChunk src rem (j + 1) (out.push b)).size = out.size + (rem + 1) := by
      rw [ih.1, ba_size_push]; omega
    refine ⟨hsz, fun i hi => ?_⟩
    have ihGet := ih.2 i hi
    by_cases hlt : i < out.size
    · rw [dite_eq_left hlt]
      have hlt' : i < (out.push b).size := by rw [ba_size_push]; omega
      rw [dite_eq_left hlt'] at ihGet
      exact ihGet.trans (ba_get_push_lt out b hlt hlt')
    · rw [dite_eq_right hlt]
      by_cases heq : i = out.size
      · subst i
        have hlt' : out.size < (out.push b).size := by rw [ba_size_push]; omega
        rw [dite_eq_left hlt'] at ihGet
        rw [ihGet, ba_get_push_eq out b hlt', Nat.sub_self, Nat.add_zero]
      · have hnot' : ¬ i < (out.push b).size := by rw [ba_size_push]; omega
        rw [dite_eq_right hnot'] at ihGet
        rw [ihGet, ba_size_push,
          show j + 1 + (i - (out.size + 1)) = j + (i - out.size) by omega]

/-! ## RFC 5869 HKDF-SHA256 Size & Prefix Consistency Proofs -/

theorem hkdfExtract_size (salt ikm : ByteArray) :
    (hkdfExtract salt ikm).size = 32 := by
  unfold hkdfExtract
  exact hmacSha256_size _ ikm

private theorem hkdfExpandBlocks_spec (prk info : ByteArray) (totalLen : Nat) :
    ∀ (rem blkIdx : Nat) (prevT out : ByteArray),
      prevT = (if blkIdx = 0 then ByteArray.empty else hkdfBlock prk info (blkIdx - 1)) →
      out.size = min (blkIdx * 32) totalLen →
      (∀ (i : Nat) (hi : i < out.size),
        out.data[i]'hi = getByteD (hkdfBlock prk info (i / 32)) (i % 32)) →
      (hkdfExpandBlocks prk info totalLen rem blkIdx prevT out).size =
        min ((blkIdx + rem) * 32) totalLen ∧
      ∀ (i : Nat) (hi : i < (hkdfExpandBlocks prk info totalLen rem blkIdx prevT out).size),
        (hkdfExpandBlocks prk info totalLen rem blkIdx prevT out).data[i]'hi =
          getByteD (hkdfBlock prk info (i / 32)) (i % 32)
  | 0, blkIdx, _, out, _, hout, hinv => by
    unfold hkdfExpandBlocks
    rw [Nat.add_zero]
    exact ⟨hout, hinv⟩
  | rem + 1, blkIdx, prevT, out, hprev, hout, hinv => by
    unfold hkdfExpandBlocks
    dsimp only
    let curT := hmacSha256 prk ((prevT ++ info).push (UInt8.ofNat (blkIdx + 1)))
    have hcurEq : curT = hkdfBlock prk info blkIdx := by
      dsimp only [curT]
      cases blkIdx with
      | zero =>
        rw [ite_eq_left rfl] at hprev
        rw [hprev]; rfl
      | succ k =>
        rw [ite_eq_right (Nat.succ_ne_zero k)] at hprev
        rw [hprev]; rfl
    let off := blkIdx * 32
    let chunk := min 32 (totalLen - off)
    let out' := pushBytesChunk curT chunk 0 out
    have hchk := pushBytesChunk_spec curT chunk 0 out
    have hout' : out'.size = min ((blkIdx + 1) * 32) totalLen := by
      dsimp only [out', chunk, off]
      rw [hchk.1, hout]
      omega
    have hinv' : ∀ (i : Nat) (hi : i < out'.size),
        out'.data[i]'hi = getByteD (hkdfBlock prk info (i / 32)) (i % 32) := by
      intro i hi
      have hget := hchk.2 i hi
      by_cases hlt : i < out.size
      · rw [dite_eq_left hlt] at hget
        exact hget.trans (hinv i hlt)
      · rw [dite_eq_right hlt] at hget
        have hpos : 0 < chunk := by rw [hchk.1] at hi; omega
        have hoffLt : off < totalLen := by dsimp only [chunk] at hpos; omega
        have houtEq : out.size = off := by rw [hout]; dsimp only [off]; omega
        have hremLt : i - out.size < 32 := by
          rw [hchk.1] at hi; dsimp only [chunk] at hi; omega
        have hdiv : i / 32 = blkIdx := by
          have : i = blkIdx * 32 + (i - out.size) := by omega
          rw [this, Nat.mul_comm blkIdx 32, Nat.mul_add_div (by decide : 0 < 32),
            Nat.div_eq_of_lt hremLt, Nat.add_zero]
        have hmod : i % 32 = i - out.size := by
          conv => lhs; rw [show i = 32 * blkIdx + (i - out.size) by omega]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hremLt]
        rw [hget, Nat.zero_add, hdiv, hmod, hcurEq]
    have hprev' : curT = (if blkIdx + 1 = 0 then ByteArray.empty
        else hkdfBlock prk info (blkIdx + 1 - 1)) := by
      rw [ite_eq_right (Nat.succ_ne_zero blkIdx), Nat.add_sub_cancel]
      exact hcurEq
    have ih := hkdfExpandBlocks_spec prk info totalLen rem (blkIdx + 1) curT out'
      hprev' hout' hinv'
    rw [show blkIdx + 1 + rem = blkIdx + (rem + 1) by omega] at ih
    exact ih

theorem hkdfExpand_size (prk info : ByteArray) (len : Nat) :
    (hkdfExpand prk info len).size = len := by
  unfold hkdfExpand
  have h0 : (ByteArray.emptyWithCapacity len).size = min (0 * 32) len := rfl
  have h := (hkdfExpandBlocks_spec prk info len ((len + 31) / 32) 0 ByteArray.empty
    (ByteArray.emptyWithCapacity len) rfl h0
    (fun _ hi => by rw [h0] at hi; simp at hi)).1
  rw [h, Nat.zero_add]
  omega

theorem hkdfExpand_get (prk info : ByteArray) (len : Nat)
    (i : Nat) (hi : i < (hkdfExpand prk info len).size) :
    (hkdfExpand prk info len).data[i]'hi = getByteD (hkdfBlock prk info (i / 32)) (i % 32) := by
  unfold hkdfExpand at hi ⊢
  have h0 : (ByteArray.emptyWithCapacity len).size = min (0 * 32) len := rfl
  exact (hkdfExpandBlocks_spec prk info len ((len + 31) / 32) 0 ByteArray.empty
    (ByteArray.emptyWithCapacity len) rfl h0
    (fun _ hi => by rw [h0] at hi; simp at hi)).2 i hi

/-- **HKDF-Expand prefix consistency (pointwise)**: for any `m ≤ n`, the first `m` bytes of
`hkdfExpand prk info n` agree byte-for-byte with `hkdfExpand prk info m`. -/
theorem hkdfExpand_prefix (prk info : ByteArray) {m n : Nat} (_hmn : m ≤ n)
    (i : Nat) (hm : i < (hkdfExpand prk info m).size) (hn : i < (hkdfExpand prk info n).size) :
    (hkdfExpand prk info n).data[i]'hn = (hkdfExpand prk info m).data[i]'hm := by
  rw [hkdfExpand_get, hkdfExpand_get]

/-- **HKDF-Expand prefix consistency (`ByteArray` equality)**: taking the first `m` bytes of
`hkdfExpand prk info n` (for `m ≤ n`) produces `hkdfExpand prk info m`. -/
theorem hkdfExpand_take_eq (prk info : ByteArray) {m n : Nat} (hmn : m ≤ n) :
    takeBytes (hkdfExpand prk info n) m = hkdfExpand prk info m := by
  have hspec := pushBytesChunk_spec (hkdfExpand prk info n) m 0 (ByteArray.emptyWithCapacity m)
  have hempty : (ByteArray.emptyWithCapacity m).size = 0 := rfl
  apply ba_ext
  · unfold takeBytes
    rw [hspec.1, hempty, Nat.zero_add, hkdfExpand_size]
  · intro i h1 h2
    have hget := hspec.2 i h1
    have hnot : ¬ i < (ByteArray.emptyWithCapacity m).size := by rw [hempty]; omega
    rw [dite_eq_right hnot] at hget
    have hiN : i < (hkdfExpand prk info n).size := by
      rw [hkdfExpand_size]; rw [hkdfExpand_size] at h2; omega
    have h1' : (takeBytes (hkdfExpand prk info n) m).data[i]'h1 =
        (hkdfExpand prk info n).data[i]'hiN := by
      unfold takeBytes
      rw [hget, hempty, Nat.sub_zero, Nat.zero_add]
      unfold getByteD
      rw [dite_eq_left hiN]
    exact h1'.trans (hkdfExpand_prefix prk info hmn i h2 hiN)

/-! ## RFC 9380 `expand_message_xmd` Size & IETF BLS KeyGen Range Proofs -/

private theorem xmdBlocksLoop_size (b0 dstPrime : ByteArray) (totalLen : Nat) :
    ∀ (rem blkIdx : Nat) (prevB out : ByteArray),
      out.size = min (blkIdx * 32) totalLen →
      (xmdBlocksLoop b0 dstPrime totalLen rem blkIdx prevB out).size =
        min ((blkIdx + rem) * 32) totalLen
  | 0, blkIdx, _, out, hout => by
    unfold xmdBlocksLoop; rw [Nat.add_zero]; exact hout
  | rem + 1, blkIdx, prevB, out, hout => by
    unfold xmdBlocksLoop; dsimp only
    let curB := sha256 ((xorBytes32 b0 prevB).push (UInt8.ofNat (blkIdx + 1)) ++ dstPrime)
    let out' := pushBytesChunk curB (min 32 (totalLen - blkIdx * 32)) 0 out
    have hout' : out'.size = min ((blkIdx + 1) * 32) totalLen := by
      dsimp only [out']
      rw [(pushBytesChunk_spec curB _ 0 out).1, hout]
      omega
    have ih := xmdBlocksLoop_size b0 dstPrime totalLen rem (blkIdx + 1) curB out' hout'
    rw [show blkIdx + 1 + rem = blkIdx + (rem + 1) by omega] at ih
    exact ih

/-- RFC 9380 `expand_message_xmd` returns exactly `lenInBytes` bytes. -/
theorem expandMessageXmd_size (msg dst : ByteArray) (lenInBytes : Nat) :
    (expandMessageXmd msg dst lenInBytes).size = lenInBytes := by
  unfold expandMessageXmd
  by_cases hz : lenInBytes = 0
  · subst hz; rfl
  · have hne : (lenInBytes == 0) = false := by
      cases h : (lenInBytes == 0) with
      | false => rfl
      | true => exact False.elim (hz (beq_iff_eq.mp h))
    rw [hne, ite_eq_right (by decide : false ≠ true)]
    dsimp only
    have hempty : (ByteArray.emptyWithCapacity lenInBytes).size = 0 := rfl
    have hout0 : (pushBytesChunk
        (sha256 ((sha256 ((pushBE16 (pushZeros 64 (ByteArray.emptyWithCapacity 64) ++ msg)
          lenInBytes).push 0 ++ xmdDstPrime dst)).push 1 ++ xmdDstPrime dst))
        (min 32 lenInBytes) 0 (ByteArray.emptyWithCapacity lenInBytes)).size =
        min (1 * 32) lenInBytes := by
      rw [(pushBytesChunk_spec _ _ 0 _).1, hempty, Nat.zero_add, Nat.one_mul]
    rw [xmdBlocksLoop_size _ _ lenInBytes ((lenInBytes + 31) / 32 - 1) 1 _ _ hout0]
    omega

private theorem r_pos_sig : 0 < bls12381OrderR := by decide

private theorem blsKeyGenLoop_lt_r (ikm keyInfo : ByteArray) :
    ∀ (fuel : Nat) (salt : ByteArray),
      blsKeyGenLoop ikm keyInfo fuel salt < bls12381OrderR
  | 0, _ => r_pos_sig
  | fuel + 1, salt => by
    unfold blsKeyGenLoop; dsimp only
    split
    · exact blsKeyGenLoop_lt_r ikm keyInfo fuel _
    · exact Nat.mod_lt _ r_pos_sig

/-- IETF BLS `KeyGen` always produces a canonical scalar strictly less than `r`. -/
theorem blsKeyGen_lt_r (ikm keyInfo : ByteArray) :
    blsKeyGen ikm keyInfo < bls12381OrderR :=
  blsKeyGenLoop_lt_r ikm keyInfo 16 blsKeyGenSalt

/-! ## BLS12-381 Canonicality Preservation Proofs -/

theorem blsSkToPk_canonical (sk : Nat) : (blsSkToPk sk).Canonical :=
  G1Proj.canonical_scalarMul (frToU256 sk) canonical_g1Generator

theorem hashToScalarG2_canonical (dst msg : ByteArray) :
    (hashToScalarG2 dst msg).Canonical :=
  G2Proj.canonical_scalarMul _ canonical_g2Generator

theorem blsSign_canonical (sk : Nat) (dst msg : ByteArray) :
    (blsSign sk dst msg).Canonical :=
  G2Proj.canonical_scalarMul _ (hashToScalarG2_canonical dst msg)

theorem blsAggregate_canonical :
    ∀ (sigs : List G2Proj), (∀ s ∈ sigs, s.Canonical) → (blsAggregate sigs).Canonical
  | [], _ => G2Proj.canonical_zero
  | s :: rest, hs =>
    G2Proj.canonical_add (hs s (List.Mem.head rest))
      (blsAggregate_canonical rest fun t ht => hs t (List.Mem.tail s ht))

theorem blsAggregatePk_canonical :
    ∀ (pks : List G1Proj), (∀ p ∈ pks, p.Canonical) → (blsAggregatePk pks).Canonical
  | [], _ => G1Proj.canonical_zero
  | p :: rest, hp =>
    G1Proj.canonical_add (hp p (List.Mem.head rest))
      (blsAggregatePk_canonical rest fun q hq => hp q (List.Mem.tail p hq))

/-! ## Rogue-Identity & Empty-List Verification Rejection Proofs -/

private theorem g1IsZero_of_z_eq_zero {pk : G1Proj} (hz : pk.z = Fq.zero) :
    g1IsZero pk = true := by
  unfold g1IsZero
  rw [hz]
  decide

theorem blsVerify_rejects_zero_z {pk : G1Proj} (hz : pk.z = Fq.zero)
    (dst msg : ByteArray) (sig : G2Proj) :
    blsVerify pk dst msg sig = false := by
  unfold blsVerify
  rw [g1IsZero_of_z_eq_zero hz]
  exact ite_eq_left rfl

/-- Rogue-identity rejection: `blsVerify` always rejects the point at infinity `G1Proj.zero`. -/
theorem blsVerify_rejects_identity_pk (dst msg : ByteArray) (sig : G2Proj) :
    blsVerify G1Proj.zero dst msg sig = false :=
  blsVerify_rejects_zero_z rfl dst msg sig

theorem blsVerifyMultiPairing_rejects_identity_pk (dst msg : ByteArray) (sig : G2Proj) :
    blsVerifyMultiPairing G1Proj.zero dst msg sig = false := by
  unfold blsVerifyMultiPairing
  rw [g1IsZero_of_z_eq_zero (rfl : G1Proj.zero.z = Fq.zero)]
  exact ite_eq_left rfl

theorem blsFastAggregateVerify_rejects_empty (dst msg : ByteArray) (aggSig : G2Proj) :
    blsFastAggregateVerify [] dst msg aggSig = false := rfl

private theorem anyG1Zero_of_mem :
    ∀ {pks : List G1Proj} {pk : G1Proj}, pk ∈ pks → pk.z = Fq.zero → anyG1Zero pks = true
  | _ :: _, _, List.Mem.head _, hz => by
    unfold anyG1Zero
    rw [g1IsZero_of_z_eq_zero hz, Bool.true_or]
  | _ :: rest, pk, List.Mem.tail _ hmem, hz => by
    unfold anyG1Zero
    rw [anyG1Zero_of_mem hmem hz, Bool.or_true]

/-- Rogue-identity rejection for `FastAggregateVerify`: if any signer's public key is the point
at infinity `G1Proj.zero`, `blsFastAggregateVerify` returns `false`. -/
theorem blsFastAggregateVerify_rejects_identity_pk {pks : List G1Proj}
    (hmem : G1Proj.zero ∈ pks) (dst msg : ByteArray) (aggSig : G2Proj) :
    blsFastAggregateVerify pks dst msg aggSig = false := by
  cases pks with
  | nil => exact nomatch hmem
  | cons p ps =>
    unfold blsFastAggregateVerify
    dsimp only
    rw [anyG1Zero_of_mem hmem rfl]
    exact ite_eq_left rfl

theorem blsAggregateVerify_rejects_empty (dst : ByteArray) (aggSig : G2Proj) :
    blsAggregateVerify [] dst aggSig = false := rfl

/-- Rogue-identity rejection for `AggregateVerify`: if any `(pk, msg)` pair has `pk = G1Proj.zero`,
`blsAggregateVerify` returns `false`. -/
theorem blsAggregateVerify_rejects_identity_pk {pairs : List (G1Proj × ByteArray)}
    {msg : ByteArray} (hmem : (G1Proj.zero, msg) ∈ pairs)
    (dst : ByteArray) (aggSig : G2Proj) :
    blsAggregateVerify pairs dst aggSig = false := by
  cases pairs with
  | nil => exact nomatch hmem
  | cons pm ps =>
    unfold blsAggregateVerify
    dsimp only
    have hmemPk : G1Proj.zero ∈ (pm :: ps).map Prod.fst :=
      List.mem_map.mpr ⟨(G1Proj.zero, msg), hmem, rfl⟩
    rw [anyG1Zero_of_mem hmemPk rfl]
    exact ite_eq_left rfl

/-! ## Algebraic Aggregate Completeness in `Fr = ℤ_r` -/

/-- **Same-message aggregate exponent soundness**: `(∑ skᵢ) · h ≡ ∑ (skᵢ · h) (mod r)` over
arbitrary signer key lists, certifying the exponent identity underlying `FastAggregateVerify`. -/
theorem bls_fast_aggregate_exponent_sound (sks : List Nat) (h : Nat) :
    frMul (frSum sks) h = frSum (sks.map (fun sk => frMul sk h)) := by
  induction sks with
  | nil =>
    unfold frSum frMul
    rw [List.map_nil, Nat.zero_mul, Nat.zero_mod]
  | cons sk rest ih =>
    unfold frSum List.map
    dsimp only
    unfold frMul at ih ⊢
    unfold frAdd
    rw [Nat.mod_mul_mod, Nat.add_mul, Nat.add_mod, ih]

/-- **Distinct-message aggregate exponent soundness**: over arbitrary signer/message scalar pairs
`(skᵢ, hᵢ)`, the aggregated signature exponent `∑ (skᵢ · hᵢ) mod r` equals the multi-pairing
verifier sum `∑ (hᵢ · skᵢ) mod r` and cancels identically against `-∑ (skᵢ · hᵢ) (mod r)`. -/
theorem bls_aggregate_exponent_sound (pairs : List (Nat × Nat)) :
    frSum (pairs.map (fun p => frMul p.1 p.2)) =
      frSum (pairs.map (fun p => frMul p.2 p.1)) ∧
    frAdd (frSum (pairs.map (fun p => frMul p.1 p.2)))
      (frNeg (frSum (pairs.map (fun p => frMul p.1 p.2)))) = 0 := by
  constructor
  · induction pairs with
    | nil => rfl
    | cons p rest ih =>
      unfold List.map frSum
      rw [ih]
      unfold frMul
      rw [Nat.mul_comm p.1 p.2]
  · let s := frSum (pairs.map (fun p => frMul p.1 p.2))
    show frAdd s (frNeg s) = 0
    unfold frAdd frNeg frSub
    have h0 : (0 : Nat) % bls12381OrderR = 0 := Nat.zero_mod _
    have hle : s % bls12381OrderR ≤ bls12381OrderR :=
      Nat.le_of_lt (Nat.mod_lt s r_pos_sig)
    rw [h0, Nat.zero_add, Nat.add_mod_mod, ← Nat.mod_add_mod,
      Nat.add_sub_of_le hle, Nat.mod_self]

end IxMP.Sig.Bls12381Sig
