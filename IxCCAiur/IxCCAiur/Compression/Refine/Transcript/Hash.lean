import IxCCAiur.Compression.Refine.Transcript.Sample

/-! # The transcript's BLAKE3 helpers against the mirror (`Refine.StarkHash`)

The mirror's 8-word BLAKE3 chaining value `StarkWire.Digest32` is the deployed `[U32; 8]`
`vecV (digest32ToCV d)`: its eight words in order (`cvV`).

* `v6_*_cv_refines`: the three precomputed `derive_key` context keys are the mirror's constants
  `v6MerkleLeafCv`, `v6MerkleCompressCv`, `v6TranscriptBatchCv`.
* `b3_w4_onto_refines`, `b3_flatten_onto_refines`: pushing a word's four (a chaining value's 32)
  little-endian bytes in front of a stream is the mirror's `u32Onto` (`digest32Onto`).

The keyed hash `StarkHash::b3_dk_hash` and its loop functions `b3_dk_*` have no mirror function
of their own; their contracts are `MultiStarkSource.Keyed.*`, and the transcript's use of them is
joined to the mirror's `v6TranscriptBatchHash` in `Refine.Transcript.ch_sample8_refines`. -/

set_option autoImplicit false

namespace Refine.StarkHash

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open IxVM.Refinement.Ingress (vecV wv)
open WireBridge (ofBytes byteListLen_ofBytes)
open Refine.Transcript (validBytes_ofBytes toUInt8List_ofBytes ofBytes_toUInt8List
  transcriptHash_ofBytes)

/-- A mirror chaining value as the deployed `[UInt32::U32; 8]`. -/
abbrev cvV (d : Digest32) : SourceValue F := vecV (CompressWrapSpec.digest32ToCV d)

/-! ## The context keys -/

theorem transcriptBatchCv_eq :
    Ix.Cert.MultiStark.digestToCV CertiFri.P3.Blake3Domain.transcriptBatch.keyWords =
      CompressWrapSpec.digest32ToCV v6TranscriptBatchCv := by
  decide +kernel

theorem merkleLeafCv_eq :
    Ix.Cert.MultiStark.digestToCV CertiFri.P3.Blake3Domain.merkleLeaf.keyWords =
      CompressWrapSpec.digest32ToCV v6MerkleLeafCv := by
  decide +kernel

theorem merkleCompressCv_eq :
    Ix.Cert.MultiStark.digestToCV CertiFri.P3.Blake3Domain.merkleCompress.keyWords =
      CompressWrapSpec.digest32ToCV v6MerkleCompressCv := by
  decide +kernel

/-- **`StarkHash::v6_transcript_batch_cv()`** is the mirror's `v6TranscriptBatchCv`. -/
theorem v6_transcript_batch_cv_refines {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "StarkHash::v6_transcript_batch_cv" [] h r h') :
    h' = h ∧ r = cvV v6TranscriptBatchCv := by
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨rfl, rfl⟩ := MultiStarkSource.Aggregate.Keyed.transcript_batch_cv_spec ob
  exact ⟨rfl, by rw [transcriptBatchCv_eq]⟩

/-- **`StarkHash::v6_merkle_leaf_cv()`** is the mirror's `v6MerkleLeafCv`. -/
theorem v6_merkle_leaf_cv_refines {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "StarkHash::v6_merkle_leaf_cv" [] h r h') :
    h' = h ∧ r = cvV v6MerkleLeafCv := by
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨rfl, rfl⟩ := MultiStarkSource.Aggregate.Rows.merkle_leaf_cv_spec ob
  exact ⟨rfl, by rw [MultiStarkSource.Aggregate.Rows.leafKey, merkleLeafCv_eq]⟩

/-- **`StarkHash::v6_merkle_compress_cv()`** is the mirror's `v6MerkleCompressCv`. -/
theorem v6_merkle_compress_cv_refines {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn W "StarkHash::v6_merkle_compress_cv" [] h r h') :
    h' = h ∧ r = cvV v6MerkleCompressCv := by
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨rfl, rfl⟩ := MultiStarkSource.Aggregate.Mmcs.merkle_compress_cv_spec ob
  exact ⟨rfl, by rw [merkleCompressCv_eq]⟩

/-! ## Bytes of words and chaining values -/

/-- The mirror's `u32Onto` pushes BLAKE3's little-endian bytes of a word. -/
theorem u32Onto_ofBytes (w : UInt32) (t : List UInt8) :
    u32Onto w (ofBytes t) =
      ofBytes ((_root_.Blake3.Pure.wordBytes w)[0] :: (_root_.Blake3.Pure.wordBytes w)[1] ::
        (_root_.Blake3.Pure.wordBytes w)[2] :: (_root_.Blake3.Pure.wordBytes w)[3] :: t) := by
  have hw := w.toNat_lt
  simp only [u32Onto, StarkWire.byteOf_eq, ofBytes, _root_.Blake3.Pure.wordBytes, Vector.getElem_ofFn,
    Nat.toUInt8_eq, UInt8.toNat_ofNat', ByteList.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (try norm_num) <;> omega

/-- The mirror's `digest32Onto` pushes the 32 bytes of the chaining value. -/
theorem digest32Onto_ofBytes (d : Digest32) (t : List UInt8) :
    digest32Onto d (ofBytes t) =
      ofBytes ((_root_.Blake3.Pure.cvBytes (CompressWrapSpec.digest32ToCV d)).toList ++ t) := by
  rw [MultiStarkSource.Aggregate.Sample.cvBytes_list]
  simp only [digest32Onto, u32Onto_ofBytes, CompressWrapSpec.digest32ToCV]
  rfl

/-- **`StarkHash::b3_w4_onto(w, tail)`** is the mirror's `u32Onto`. -/
theorem b3_w4_onto_refines {w : UInt32} {t : ByteList} {tp r : SourceValue F} {h h' : Heap F}
    (ht : RepBytes h t tp) (ev : EvalFn W "StarkHash::b3_w4_onto" [wv w, tp] h r h') :
    Heap.Extends h h' ∧ RepBytes h' (u32Onto w t) r := by
  obtain ⟨l, rfl, s⟩ := ht
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨ext, s'⟩ := MultiStarkSource.Aggregate.Sample.w4_onto_spec s ob
  exact ⟨ext, _, u32Onto_ofBytes w l, s'⟩

/-- **`StarkHash::b3_flatten_onto(h, tail)`** is the mirror's `digest32Onto`. -/
theorem b3_flatten_onto_refines {d : Digest32} {t : ByteList} {tp r : SourceValue F}
    {h h' : Heap F} (ht : RepBytes h t tp)
    (ev : EvalFn W "StarkHash::b3_flatten_onto" [cvV d, tp] h r h') :
    Heap.Extends h h' ∧ RepBytes h' (digest32Onto d t) r := by
  obtain ⟨l, rfl, s⟩ := ht
  obtain ⟨_, ob⟩ := ev.observe
  obtain ⟨ext, s'⟩ := MultiStarkSource.Aggregate.Sample.flatten_onto_spec s ob
  exact ⟨ext, _, digest32Onto_ofBytes d l, s'⟩

end Refine.StarkHash
