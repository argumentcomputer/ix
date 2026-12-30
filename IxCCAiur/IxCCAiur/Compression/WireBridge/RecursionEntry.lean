import IxCCAiur.Compression.WireBridge.PcsBridge
import IxCCAiur.Compression.RecursionEntryPure
import Ix.Cert.MultiStarkRefinement.ProgramPin

/-! # The recursion entry's mirror against CertiFRI's verifier (`WireBridge.RecursionEntry`)

`RecursionEntryPure.verifyMultiStarkProofPure sd cd kb cb pb` mirrors
`MultiStark::verify_multi_stark_proof(system_digest, claims_digest)`, whose public inputs are the
packed BLAKE3 digests of the key bytes and of the claims bytes. The deployed
`CompressWrap::verify_root` checks its reserved words and its statement digest and then calls the
recursion entry on the packed digests it computed; on the mirror side:

* `verifyRootBytesWithFloor_stmt_eq_entry`: `verifyRootBytesWithFloor` with the reserved words
  zero and the statement words `computeStatementDigest kb cb` is the recursion entry at the
  packed digests of `kb` and `cb`. Its left side at `enforceFloor = 1` on `ofBytes` of three
  `ByteArray`s is `WireBridge.MirrorAccepts`.
* `verifyMultiStarkProofWithFloor_eq_one_iff`: the entry accepts iff the two digests are the
  packed BLAKE3 digests of the bytes and the decode/verify core accepts.
* `recursionEntry_mirrorAccepts`: an accepting entry run is an accepting root run at the
  statement digest of the same bytes, so `verifyBatchBytesPinned_of_checks` applies to it
  (`verifyBatchBytesPinned_of_recursionEntry`).
* `packDigest8_blake3Pure_eq`: the mirror's packed digest of `ofBytes b.data.toList` is
  `packDigest8 (Address.blake3Pure b)`, the public-input form of
  `MultiStark::verify_multi_stark_proof` on the digests of the bytes (`recursionEntry_digests`).
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec RecursionEntryPure
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Ix.Cert.MultiStarkRefinement (packDigest8V05)

/-! ## The digest comparison -/

theorem digestWordsEqNat_zero_or_one (a b : Digest32Words) :
    digestWordsEqNat a b = 0 ∨ digestWordsEqNat a b = 1 := by
  unfold digestWordsEqNat
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem digestWordsEqNat_self (a : Digest32Words) : digestWordsEqNat a a = 1 := by
  unfold digestWordsEqNat
  simp

theorem digestWordsEqNat_eq_one_iff (a b : Digest32Words) : digestWordsEqNat a b = 1 ↔ a = b := by
  constructor
  · intro h
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := a
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := b
    unfold digestWordsEqNat at h
    split at h
    · exact absurd h (by decide)
    · rename_i hne
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hne
      obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hne
      subst h0 h1 h2 h3 h4 h5 h6 h7
      rfl
  · rintro rfl
    exact digestWordsEqNat_self a

theorem assertSameClaims_zero_or_one :
    ∀ a b : U64ListList, assertSameClaims a b = 0 ∨ assertSameClaims a b = 1
  | .nil, .nil => Or.inr (by simp [assertSameClaims])
  | .nil, .cons _ _ => Or.inl (by simp [assertSameClaims])
  | .cons _ _, .nil => Or.inl (by simp [assertSameClaims])
  | .cons x ra, .cons y rb => by
    by_cases h : (assertSameLimbs x y == 1) = true
    · have e : assertSameClaims (.cons x ra) (.cons y rb) = assertSameClaims ra rb := by
        simp [assertSameClaims, h]
      rw [e]
      exact assertSameClaims_zero_or_one ra rb
    · exact Or.inl (by simp [assertSameClaims, h])

theorem verifyBatchBytesCore_zero_or_one (ef : Nat) (kb cb pb : ByteList) :
    verifyBatchBytesCore ef kb cb pb = 0 ∨ verifyBatchBytesCore ef kb cb pb = 1 := by
  unfold verifyBatchBytesCore
  dsimp only
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  exact assertSameClaims_zero_or_one _ _

theorem verifyMultiStarkProofWithFloor_zero_or_one (ef : Nat) (sd cd : Digest32Words)
    (kb cb pb : ByteList) :
    verifyMultiStarkProofWithFloor ef sd cd kb cb pb = 0 ∨
      verifyMultiStarkProofWithFloor ef sd cd kb cb pb = 1 := by
  unfold verifyMultiStarkProofWithFloor
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  exact verifyBatchBytesCore_zero_or_one ef kb cb pb

/-! ## The entry and the root verifier -/

/-- The entry accepts iff both digests are the packed BLAKE3 digests of their bytes and the
decode/verify core accepts. -/
theorem verifyMultiStarkProofWithFloor_eq_one_iff {ef : Nat} {sd cd : Digest32Words}
    {kb cb pb : ByteList} :
    verifyMultiStarkProofWithFloor ef sd cd kb cb pb = 1 ↔
      packDigest (blake3HashBytes kb) = sd ∧ packDigest (blake3HashBytes cb) = cd ∧
        verifyBatchBytesCore ef kb cb pb = 1 := by
  unfold verifyMultiStarkProofWithFloor
  constructor
  · intro h
    split at h
    · exact absurd h (by decide)
    · rename_i h1
      split at h
      · exact absurd h (by decide)
      · rename_i h2
        simp only [beq_iff_eq] at h1 h2
        refine ⟨(digestWordsEqNat_eq_one_iff _ _).1 ?_, (digestWordsEqNat_eq_one_iff _ _).1 ?_, h⟩
        · exact (digestWordsEqNat_zero_or_one _ _).resolve_left h1
        · exact (digestWordsEqNat_zero_or_one _ _).resolve_left h2
  · rintro ⟨rfl, rfl, h⟩
    simp only [digestWordsEqNat_self, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte, h]

/-- `CompressWrap::verify_root` with the reserved words zero and the statement digest of the key
and claims bytes is `verify_multi_stark_proof` at the packed digests of those bytes. -/
theorem verifyRootBytesWithFloor_stmt_eq_entry (ef : Nat) (kb cb pb : ByteList) :
    verifyRootBytesWithFloor ef 0 0 0 0 0 0 0 0
      (computeStatementDigest kb cb).w0 (computeStatementDigest kb cb).w1
      (computeStatementDigest kb cb).w2 (computeStatementDigest kb cb).w3
      (computeStatementDigest kb cb).w4 (computeStatementDigest kb cb).w5
      (computeStatementDigest kb cb).w6 (computeStatementDigest kb cb).w7 kb cb pb =
    verifyMultiStarkProofWithFloor ef (packDigest (blake3HashBytes kb))
      (packDigest (blake3HashBytes cb)) kb cb pb := by
  unfold verifyRootBytesWithFloor verifyMultiStarkProofWithFloor verifyBatchBytesCore
  simp only [bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    digestWordsEqNat_self, Nat.one_ne_zero, beq_iff_eq]

/-- An accepting run of the entry is an accepting run of the root verifier, with the reserved
words zero, at the statement digest of the same key and claims bytes. -/
theorem recursionEntry_mirrorAccepts {ef : Nat} {sd cd : Digest32Words} {kb cb pb : ByteList}
    (hacc : verifyMultiStarkProofWithFloor ef sd cd kb cb pb = 1) :
    verifyRootBytesWithFloor ef 0 0 0 0 0 0 0 0
      (computeStatementDigest kb cb).w0 (computeStatementDigest kb cb).w1
      (computeStatementDigest kb cb).w2 (computeStatementDigest kb cb).w3
      (computeStatementDigest kb cb).w4 (computeStatementDigest kb cb).w5
      (computeStatementDigest kb cb).w6 (computeStatementDigest kb cb).w7 kb cb pb = 1 := by
  obtain ⟨rfl, rfl, -⟩ := verifyMultiStarkProofWithFloor_eq_one_iff.1 hacc
  rw [verifyRootBytesWithFloor_stmt_eq_entry]
  exact hacc

/-- The root verifier accepts at the statement digest iff the entry accepts at the packed digests
of the key and claims bytes: an instance of the root verifier's acceptance is one of the
entry's, and conversely. -/
theorem recursionEntry_iff_root (ef : Nat) (kb cb pb : ByteList) :
    verifyMultiStarkProofWithFloor ef (packDigest (blake3HashBytes kb))
        (packDigest (blake3HashBytes cb)) kb cb pb = 1 ↔
      verifyRootBytesWithFloor ef 0 0 0 0 0 0 0 0
        (computeStatementDigest kb cb).w0 (computeStatementDigest kb cb).w1
        (computeStatementDigest kb cb).w2 (computeStatementDigest kb cb).w3
        (computeStatementDigest kb cb).w4 (computeStatementDigest kb cb).w5
        (computeStatementDigest kb cb).w6 (computeStatementDigest kb cb).w7 kb cb pb = 1 := by
  rw [verifyRootBytesWithFloor_stmt_eq_entry]

/-! ## CertiFRI's pinned verifier -/

/-- **The recursion entry's mirror gives CertiFRI's pinned verifier.** An accepting run of
`verifyMultiStarkProofPure sd cd` on `ofBytes` of `kb`, `cb`, `pb`, under the hypotheses of
`verifyBatchBytesPinned_of_checks`, gives `Pinned.verifyBatchBytesPinned kb cb pb = true`, and
the two public digests are the mirror's packed BLAKE3 digests of the key and claims bytes. -/
theorem verifyBatchBytesPinned_of_recursionEntry
    {sd cd : Digest32Words} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyMultiStarkProofPure sd cd
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hcov : ∀ a, decodeBatchPinned pb = some a → preambleClaimsOk k a.batch.preamble = true)
    (hK : ∀ kc ∈ k.circuits.toList, GraphEarlier kc.graph.nodes ∧ 1 ≤ kc.lookupGroupSize ∧
      kc.maxConstraintDegree ≤ 33)
    (hc : ∀ a S, decodeBatchPinned pb = some a → k.toPinnedSystem = some S →
      BatchChecks k (readSystem (ofBytes kb.data.toList)).val S
        (readBatchProof 1 (ofBytes pb.data.toList)).val a) :
    Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned kb cb pb = true ∧
      packDigest (blake3HashBytes (ofBytes kb.data.toList)) = sd ∧
      packDigest (blake3HashBytes (ofBytes cb.data.toList)) = cd := by
  obtain ⟨hs, hcl, -⟩ := verifyMultiStarkProofWithFloor_eq_one_iff.1 hacc
  exact ⟨verifyBatchBytesPinned_of_checks (recursionEntry_mirrorAccepts hacc) hk hkey hunseg hwt
    hcov hK hc, hs, hcl⟩

/-! ## The digests as `Address.blake3Pure` -/

/-- The eight public words of a packed digest as Goldilocks elements. -/
def digest8OfWords (w : Digest32Words) : Fin 8 → Ix.Cert.MultiStark.Fp := fun i =>
  ((digest32WordsToList w).getD i.val 0 : Ix.Cert.MultiStark.Fp)

theorem ofBytes_eq_ofUInt8List : ∀ bs : List UInt8, ofBytes bs = ofUInt8List bs
  | [] => rfl
  | b :: rest => by simp only [ofBytes, ofUInt8List, ofBytes_eq_ofUInt8List rest]

private theorem cvBytes_getD (cv : Blake3.Pure.CV) (k : Nat) (hk : k < 32) :
    (Blake3.Pure.cvBytes cv).toArray.getD k 0 = (Blake3.Pure.wordBytes cv[k / 4])[k % 4] := by
  unfold Blake3.Pure.cvBytes
  simp [Array.getD, hk]

private theorem wordBytes_pack (w : UInt32) :
    ((Blake3.Pure.wordBytes w)[0].toNat + 256 * (Blake3.Pure.wordBytes w)[1].toNat +
      65536 * (Blake3.Pure.wordBytes w)[2].toNat + 16777216 * (Blake3.Pure.wordBytes w)[3].toNat) =
      w.toNat := by
  unfold Blake3.Pure.wordBytes
  simp only [Vector.getElem_ofFn, Nat.toUInt8, UInt8.toNat_ofNat']
  have hw := w.toNat_lt
  omega

/-- `packDigest8V05` of the bytes of a chaining value reads back its words. -/
theorem packDigest8_cvBytes (cv : Blake3.Pure.CV) (j : Fin 8) :
    packDigest8V05 ⟨⟨(Blake3.Pure.cvBytes cv).toArray⟩⟩ j =
      ((cv[j.val]).toNat : Ix.Cert.MultiStark.Fp) := by
  unfold packDigest8V05
  have hj := j.isLt
  simp only
  rw [cvBytes_getD _ _ (by omega), cvBytes_getD _ _ (by omega), cvBytes_getD _ _ (by omega),
    cvBytes_getD _ _ (by omega)]
  simp only [show 4 * j.val / 4 = j.val by omega, show (4 * j.val + 1) / 4 = j.val by omega,
    show (4 * j.val + 2) / 4 = j.val by omega, show (4 * j.val + 3) / 4 = j.val by omega,
    show 4 * j.val % 4 = 0 by omega, show (4 * j.val + 1) % 4 = 1 by omega,
    show (4 * j.val + 2) % 4 = 2 by omega, show (4 * j.val + 3) % 4 = 3 by omega]
  rw [wordBytes_pack]

/-- **The mirror's packed BLAKE3 digest is `packDigest8V05 ∘ AddressV05.blake3Pure`** on every byte
array that BLAKE3 accepts natively (fewer than `2 ^ 64` bytes). -/
theorem packDigest8_blake3Pure_eq (b : ByteArray) (hb : b.size < 2 ^ 64) :
    packDigest8V05 (AddressV05.blake3Pure b) =
      digest8OfWords (packDigest (blake3HashBytes (ofBytes b.data.toList))) := by
  have hsize : b.data.toList.length = b.size := Array.length_toList
  have hlen : byteListLen (ofBytes b.data.toList) ≤ 1024 * 2 ^ 64 := by
    rw [byteListLen_ofBytes, hsize]
    omega
  have hvalid : ValidBytes (ofBytes b.data.toList) := by
    rw [ofBytes_eq_ofUInt8List]
    exact validBytes_ofUInt8List _
  have hpure := blake3HashBytes_eq_pure hvalid hlen
  rw [ofBytes_eq_ofUInt8List, byteListToUInt8List_ofUInt8List, ← ofBytes_eq_ofUInt8List] at hpure
  have haddr : AddressV05.blake3Pure b =
      ⟨⟨(Blake3.Pure.cvBytes (digest32ToCV (blake3HashBytes (ofBytes b.data.toList)))).toArray⟩⟩ := by
    show (⟨⟨(Blake3.Pure.digest b.data.toList).toArray⟩⟩ : AddressV05) = _
    rw [← hpure]
    rfl
  rw [haddr]
  funext j
  rw [packDigest8_cvBytes]
  generalize blake3HashBytes (ofBytes b.data.toList) = h
  fin_cases j <;> rfl

/-- The public inputs of an accepting entry run are `packDigest8V05 (AddressV05.blake3Pure kb)` and
`packDigest8V05 (AddressV05.blake3Pure cb)`, the packed BLAKE3 digests of the key and claims bytes. -/
theorem recursionEntry_digests {ef : Nat} {sd cd : Digest32Words} {kb cb pb : ByteArray}
    (hacc : verifyMultiStarkProofWithFloor ef sd cd
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hks : kb.size < 2 ^ 64) (hcs : cb.size < 2 ^ 64) :
    packDigest8V05 (AddressV05.blake3Pure kb) = digest8OfWords sd ∧
      packDigest8V05 (AddressV05.blake3Pure cb) = digest8OfWords cd := by
  obtain ⟨rfl, rfl, -⟩ := verifyMultiStarkProofWithFloor_eq_one_iff.1 hacc
  exact ⟨packDigest8_blake3Pure_eq kb hks, packDigest8_blake3Pure_eq cb hcs⟩

end WireBridge
