import IxCCAiur.Compression.Refine.Aggr.ShapesRep

import IxCCAiur.Compression.CompressWrapSpec
import IxVMRefinement.Claim.Decode
import Ix.Cert.MultiStarkSource.Blake3

/-! # The packed BLAKE3 digest of a stream against the mirror (`Refine.Aggregation`)

The aggregation shapes check a preimage by `Blake3::pack_digest(Blake3::hash(bytes)) == digest`
(`aggr_load_preimage`, the output-claim check of every shape); the mirror checks
`packDigest (blake3HashBytes bytes) == digest` (`AggregatePure.checkPreimageDigest`). Both are the
eight little-endian 32-bit words of BLAKE3 of the bytes:

* the deployed `Blake3::hash` returns the library model's chaining value `hashModel l`
  (`MultiStarkSource.Aggregate.Hash.hash_spec`), whose bytes are BLAKE3 for fewer than `2^64`
  bytes (`Aiur.Library.Blake3.hash_model_spec`);
* the mirror's `blake3HashBytes` has the same bytes (`CompressWrapSpec.blake3HashBytes_eq_pure`);
* a chaining value is determined by its bytes (`cv_eq_of_cvBytes`), and `Blake3::pack_digest`
  packs word `k` back to its value (`IxVM.Refinement.Claim.pack_digest_spec`, moved from IxVM's
  world: the two programs share the BLAKE3 library, `packDigest_agree`). -/

set_option autoImplicit false

namespace Refine.Aggregation

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire AggregatePure
open MultiStark (F)
open MultiStarkSource.Transfer
open WireBridge (ofBytes byteListLen_ofBytes)

/-- **A packed digest** `[Field; 8]` as the deployed value. -/
def digestWV (w : Digest32Words) : SourceValue F :=
  .tuple [natV w.w0, natV w.w1, natV w.w2, natV w.w3, natV w.w4, natV w.w5, natV w.w6, natV w.w7]

/-! ## Chaining values and their bytes -/

/-- A word of a chaining value is the little-endian value of its four bytes. -/
theorem cv_word_toNat (cv : _root_.Blake3.Pure.CV) (k : Nat) (hk : k < 8) :
    (cv[k]).toNat = ((_root_.Blake3.Pure.cvBytes cv)[4 * k]'(by omega)).toNat +
      256 * ((_root_.Blake3.Pure.cvBytes cv)[4 * k + 1]'(by omega)).toNat +
      65536 * ((_root_.Blake3.Pure.cvBytes cv)[4 * k + 2]'(by omega)).toNat +
      16777216 * ((_root_.Blake3.Pure.cvBytes cv)[4 * k + 3]'(by omega)).toNat := by
  have hw : (cv[k]).toNat < 4294967296 := (cv[k]).toNat_lt
  interval_cases k <;>
  · simp [_root_.Blake3.Pure.cvBytes, Vector.getElem_ofFn, _root_.Blake3.Pure.wordBytes]; omega

/-- A chaining value is determined by its bytes. -/
theorem cv_eq_of_cvBytes {cv cv' : _root_.Blake3.Pure.CV}
    (h : _root_.Blake3.Pure.cvBytes cv = _root_.Blake3.Pure.cvBytes cv') : cv = cv' := by
  apply Vector.ext
  intro k hk
  apply UInt32.toNat_inj.mp
  rw [cv_word_toNat cv k hk, cv_word_toNat cv' k hk, h]

/-- **The mirror's BLAKE3 is the library model**: on fewer than `2^64` bytes, the chaining
value of `blake3HashBytes` is `hashModel`. -/
theorem digest32ToCV_blake3HashBytes (l : List UInt8) (hl : l.length < 2 ^ 64) :
    CompressWrapSpec.digest32ToCV (blake3HashBytes (ofBytes l)) =
      Aiur.Library.Blake3.hashModel l := by
  apply cv_eq_of_cvBytes
  have hlen : byteListLen (ofBytes l) ≤ 1024 * 2 ^ 64 := by
    rw [byteListLen_ofBytes]; omega
  have e := CompressWrapSpec.blake3HashBytes_eq_pure (validBytes_ofBytes l) hlen
  rw [toUInt8List_ofBytes] at e
  rw [Aiur.Library.Blake3.hash_model_spec l hl]
  exact e

/-! ## `Blake3::pack_digest` -/

/-- The functions and maps `Blake3::pack_digest` reaches in the aggregator. -/
def packDigestNames : List String :=
  multistark_closure% "Blake3::pack_digest"

/-- The aggregator's world and IxVM's agree on `Blake3::pack_digest`. -/
theorem packDigest_agree :
    Agree MultiStarkSource.Aggregate.W IxVM.source.world (· ∈ packDigestNames) :=
  agree_of_sourceAgree (fuel := 2) (by decide +kernel) rfl

/-- Word `k` of IxVM's packed digest of the bytes of a chaining value is that word's value. -/
theorem packDigest_cvBytes (cv : _root_.Blake3.Pure.CV) (k : Fin 8) :
    IxVM.Refinement.packDigest (IxVM.Refinement.Core.ixAddr (_root_.Blake3.Pure.cvBytes cv)) k =
      ((cv[k.val]).toNat : F) := by
  unfold IxVM.Refinement.packDigest
  dsimp only
  have getD_cv : ∀ m (hm : m < 32),
      ((IxVM.Refinement.Core.ixAddr (_root_.Blake3.Pure.cvBytes cv)).hash.data.getD m 0) =
        (_root_.Blake3.Pure.cvBytes cv)[m] := by
    intro m hm
    simp [IxVM.Refinement.Core.ixAddr, Array.getD, hm]
  have hk8 : k.val < 8 := k.isLt
  rw [getD_cv _ (by omega), getD_cv _ (by omega), getD_cv _ (by omega), getD_cv _ (by omega),
    cv_word_toNat cv k.val hk8]

/-- **`Blake3::pack_digest` of `Blake3::hash`** on a stream of fewer than `2^64` bytes is the
mirror's packed digest `packDigest (blake3HashBytes bytes)`, in an extension of the heap. -/
theorem pack_hash_spec {l : List UInt8} {s d r : SourceValue F} {h h1 h2 : Heap F}
    (hs : MultiStarkSource.Aggregate.Leaf.Stream h l s) (hl : l.length < 2 ^ 64)
    (evh : EvalFn MultiStarkSource.Aggregate.W "Blake3::hash" [s] h d h1)
    (evp : EvalFn MultiStarkSource.Aggregate.W "Blake3::pack_digest" [d] h1 r h2) :
    Heap.Extends h h2 ∧ r = digestWV (packDigest (blake3HashBytes (ofBytes l))) := by
  obtain ⟨ext1, rfl⟩ := MultiStarkSource.Aggregate.Hash.hash_spec evh hs
  obtain ⟨cs, ob⟩ := (EvalFn.transfer packDigest_agree evp (by decide +kernel)).observe
  obtain ⟨rfl, rfl⟩ := IxVM.Refinement.Claim.pack_digest_spec ob
  refine ⟨ext1, ?_⟩
  have hcv := digest32ToCV_blake3HashBytes l hl
  rw [← hcv]
  simp only [IxVM.Refinement.digestValue, List.ofFn_succ, List.ofFn_zero, packDigest_cvBytes,
    digestWV, packDigest, CompressWrapSpec.digest32ToCV]
  rfl

/-! ## `Blake3::bytes_to_addr` -/

/-- The bytes of a chaining value, as a mirror address, are the mirror's digest words laid out
as bytes. -/
theorem addrDB_cvBytes (D : Digest32) :
    addrDB (_root_.Blake3.Pure.cvBytes (CompressWrapSpec.digest32ToCV D)) =
      digest32ToDigestBytes D := by
  have h0 := D.w0.toNat_lt
  have h1 := D.w1.toNat_lt
  have h2 := D.w2.toNat_lt
  have h3 := D.w3.toNat_lt
  have h4 := D.w4.toNat_lt
  have h5 := D.w5.toNat_lt
  have h6 := D.w6.toNat_lt
  have h7 := D.w7.toNat_lt
  simp [addrDB, _root_.Blake3.Pure.cvBytes, Vector.getElem_ofFn, _root_.Blake3.Pure.wordBytes,
    CompressWrapSpec.digest32ToCV, digest32ToDigestBytes, u64OfTwoU32, u64OfBytes]
  and_intros <;> omega

/-- The functions and maps `Blake3::bytes_to_addr` reaches in the aggregator. -/
def bytesToAddrNames : List String :=
  multistark_closure% "Blake3::bytes_to_addr" ++ [instanceName [] "Lists::is_empty" (some [.field])]

/-- The aggregator's world and IxVM's agree on `Blake3::bytes_to_addr`. -/
theorem bytesToAddr_agree :
    Agree MultiStarkSource.Aggregate.W IxVM.source.world (· ∈ bytesToAddrNames) :=
  agree_of_sourceAgree (fuel := 2) (by decide +kernel) rfl

/-- **`Blake3::bytes_to_addr`** on a stream of fewer than `2^64` bytes stores the mirror's
`bytesToAddr` of the bytes, in an extension of the heap. -/
theorem bytes_to_addr_refines {l : List UInt8} {s r : SourceValue F} {h h' : Heap F}
    (hs : MultiStarkSource.Aggregate.Leaf.Stream h l s) (hl : l.length < 2 ^ 64)
    (ev : EvalFn MultiStarkSource.Aggregate.W "Blake3::bytes_to_addr" [s] h r h') :
    Heap.Extends h h' ∧ RepAddr h' (bytesToAddr (ofBytes l)) r := by
  obtain ⟨cs, ob⟩ := (EvalFn.transfer bytesToAddr_agree ev (by decide +kernel)).observe
  obtain ⟨ext, ld, -⟩ := IxVM.Refinement.Ingress.bytes_to_addr_spec hs ob
  refine ⟨ext, _, ?_, IxVM.Refinement.Claim.repAddressRef_of_load_digestV ld⟩
  rw [bytesToAddr, ← digest32ToCV_blake3HashBytes l hl, addrDB_cvBytes]

end Refine.Aggregation
