import IxCCAiur.Compression.Refine.Aggr.ShapesPreimage

/-! # Claim preimages of the pair shapes (`Refine.Aggregation`)

A pair shape reads three `CheckEnv` claims: the preimage of each child's claim digest
(`aggr_load_preimage`, IO channel 4), and the output claim (IO channel 2, key 2), whose packed
BLAKE3 digest must be the output claim digest. Each is parsed by `aggr_parse_check_env`.

* `child_claim_refines`: `aggr_parse_check_env(aggr_load_preimage(digest))`;
* `output_claim_refines`: the output claim read, hashed and parsed.

In both cases the bytes read pass `checkPreimageDigest` against the digest, `aggrParseCheckEnv`
accepts them, and the result represents the parsed context, subject root and assumptions. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.Aggregation

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire AggregatePure
open MultiStark (F)
open MultiStarkSource.Aggregate.Obs
open MultiStarkSource.Aggregate.Leaf (Stream)
open WireBridge (ofBytes)
open MultiStarkSource.Aggregate.Sample (stream_mono)

/-- What a parsed `CheckEnv` claim on bytes `l` gives: the mirror accepts, and `r` represents its
context, root and assumptions in `h`. -/
def ClaimRep (h : Heap F) (l : List UInt8) (r : SourceValue F) : Prop :=
  (aggrParseCheckEnv (ofBytes l)).ok = 1 ∧ ∃ cv rv av : SourceValue F,
    r = .tuple [cv, rv, av] ∧ RepCtx h (aggrParseCheckEnv (ofBytes l)).ctx cv ∧
    RepAddr h (aggrParseCheckEnv (ofBytes l)).root rv ∧
    RepOptAddr h (aggrParseCheckEnv (ofBytes l)).assumptions av

theorem ClaimRep.mono {h₁ h₂ : Heap F} {l : List UInt8} {r : SourceValue F}
    (ext : Heap.Extends h₁ h₂) (c : ClaimRep h₁ l r) : ClaimRep h₂ l r := by
  obtain ⟨ok, cv, rv, av, rfl, hc, hr, ha⟩ := c
  exact ⟨ok, cv, rv, av, rfl, hc.mono ext, hr.mono ext, ha.mono ext⟩

/-- **A child's claim**: `aggr_parse_check_env(aggr_load_preimage(digest))` on a packed digest of
canonical words. -/
theorem child_claim_refines (rbs : ReadByteStreamLeaf) {dg : Digest32Words}
    {s r : SourceValue F} {h m h' : Heap F} {cs1 cs2 : List (Call F)} (hd : DigestCanon dg)
    (lp : ObsFn W "Aggregation::aggr_load_preimage" [digestWV dg] h s m cs1)
    (hb : FieldArgsBounded cs1 callBound)
    (pc : ObsFn W "Aggregation::aggr_parse_check_env" [s] m r h' cs2) :
    Heap.Extends h h' ∧ ∃ l : List UInt8, checkPreimageDigest dg (ofBytes l) = 1 ∧
      ClaimRep h' l r := by
  obtain ⟨e1, l, -, hs, hck⟩ := load_preimage_refines rbs hd lp hb
  obtain ⟨e2, ok, cv, rv, av, rfl, hc, hr, ha⟩ := parse_check_env_refines hs pc
  exact ⟨e1.trans e2, l, hck, ok, cv, rv, av, rfl, hc, hr, ha⟩

/-- **The output claim**: the bytes read from IO channel 2, whose packed BLAKE3 digest is `out`,
parsed by `aggr_parse_check_env`. -/
theorem output_claim_refines (rbs : ReadByteStreamLeaf) {out : Digest32Words}
    {ch idx len s d pv r : SourceValue F} {h m1 m2 m3 h' : Heap F}
    {cs1 cs2 cs3 cs4 : List (Call F)} (hout : DigestCanon out)
    (rd : ObsFn W "StarkIO::read_byte_stream" [ch, idx, len] h s m1 cs1)
    (hb : FieldArgsBounded cs1 callBound)
    (evh : ObsFn W "Blake3::hash" [s] m1 d m2 cs2)
    (evp : ObsFn W "Blake3::pack_digest" [d] m2 pv m3 cs3) (hpv : pv = digestWV out)
    (pc : ObsFn W "Aggregation::aggr_parse_check_env" [s] m3 r h' cs4) :
    Heap.Extends h h' ∧ ∃ l : List UInt8, checkPreimageDigest out (ofBytes l) = 1 ∧
      ClaimRep h' l r := by
  obtain ⟨e1, l, hll, hs⟩ := rbs rd hb
  obtain ⟨e2, hpk⟩ := pack_hash_spec hs (lt_of_le_of_lt hll (by decide)) evh.erase evp.erase
  subst hpk
  have heq := digestWV_inj (digestCanon_packDigest _) hout hpv
  obtain ⟨e3, ok, cv, rv, av, rfl, hc, hr, ha⟩ := parse_check_env_refines (stream_mono e2 hs) pc
  refine ⟨e1.trans (e2.trans e3), l, ?_, ok, cv, rv, av, rfl, hc, hr, ha⟩
  rw [checkPreimageDigest, heq, digest32WordsEq_self]

end Refine.Aggregation
