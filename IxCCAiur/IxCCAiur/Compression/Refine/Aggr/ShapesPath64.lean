import IxCCAiur.Compression.Refine.Aggr.ShapesStructuralDiff
import IxCCAiur.Compression.Refine.Aggr.ShapesEquality64
import IxCCAiur.Compression.Refine.Aggr.ShapesClaims

/-! Full-width execution facts with the concrete bounded reader and the traversal mirror. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.Aggregation

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire AggregatePure
open MultiStark (F)
open MultiStarkSource.Aggregate.Obs
open MultiStarkSource.Aggregate.Leaf (Stream byteV)
open MultiStarkSource.Aggregate.Sample (stream_mono)
open WireBridge (ofBytes)
open Refine.Aggr.B2M16 (Addr64 RepAddr64 RepOptAddr64 CheckEnvCtx64 RepCtx64
  readAddr64 readOptAddr64 parseCheckEnv64 readAddr64_ofBytes b2m16Addr b2m16KeyDigest
  pack_hash_b2m16_spec)

/-- **`Aggregation::aggr_load_preimage(digest)`** on a packed digest of canonical words returns a
stream matching the eight words checked on this deployed claim-input path. -/
theorem load_preimage_words_refines (rbs : ReadByteStreamLeaf) {dg : Digest32Words}
    {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} (hd : DigestCanon dg)
    (ob : ObsFn W "Aggregation::aggr_load_preimage" [digestWV dg] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ l : List UInt8, l.length ≤ callBound ∧ Stream h' l r ∧
      b2m16KeyDigest l = dg := by
  obtain ⟨k, idx, len, v, m1, cs1, vp, m2, cs2, vh, m3, cs3, -, -, ev1, evh, evp, hvp, rfl, rfl,
    rfl⟩ := «Aggregation::aggr_load_preimage».obs ob
  obtain ⟨e1, l, hll, hs⟩ := rbs ev1 (hb.mono fun x hx => by simp [hx])
  obtain ⟨e2, hpk⟩ := pack_hash_b2m16_spec (lt_of_le_of_lt hll (by decide)) hs evh evp
  subst hpk
  exact ⟨e1.trans e2, l, hll, stream_mono e2 hs,
    digestWV_inj (a := b2m16KeyDigest l) (digestCanon_packDigest _) hd hvp⟩

/-- Derive the precise eight-word claim check directly from the bounded
byte reader. The claim wire and the address-preimage lookup are distinct. -/
theorem load_preimage_words_bounded {dg r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "Aggregation::aggr_load_preimage" [dg] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ l : List UInt8, l.length ≤ 8 * callBound + 7 ∧ Stream h' l r ∧
      dg = digestWV (b2m16KeyDigest l) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, -, rd, evh, evp, hvp, rfl, rfl, rfl⟩ :=
    «Aggregation::aggr_load_preimage».obs ob
  obtain ⟨e1, l, hll, hs⟩ := Refine.Outer.read_byte_stream_bounded rd
    (hb.mono fun x hx => by simp [hx])
  obtain ⟨e2, hpk⟩ := pack_hash_b2m16_spec (lt_of_le_of_lt hll (by decide)) hs evh evp
  exact ⟨e1.trans e2, l, hll, stream_mono e2 hs, hvp.symm.trans hpk⟩

/-- The lookup key in `aggr_load_preimage_addr` is only a hint. Acceptance
also compares the rehashed stream against the full original address. -/
theorem load_preimage_addr64_refines
    {a : Addr64} {addr r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ha : RepAddr64 h a addr)
    (ob : ObsFn W "Aggregation::aggr_load_preimage_addr" [addr] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ l : List UInt8, l.length ≤ 8 * callBound + 7 ∧ Stream h' l r ∧
      b2m16Addr l = a := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    pack, -, -, rd, hash, eq, heq, rfl, rfl, rfl⟩ :=
    «Aggregation::aggr_load_preimage_addr».obs ob
  obtain ⟨ext, l, hl, hs⟩ := Refine.Outer.read_byte_stream_bounded rd (hb.mono fun x hx => by simp [hx])
  obtain ⟨eh, hr⟩ := Refine.Aggr.B2M16.bytes_to_addr_b2m16_refines
    (lt_of_le_of_lt hl (by decide)) hs hash
  have e := pack.heap_extends.trans (ext.trans eh)
  obtain ⟨rfl, rfl⟩ := Refine.Aggr.B2M16.address64_eq_refines hr (ha.mono e) eq
  exact ⟨e, l, hl, stream_mono eh hs, by by_contra hne; simp [hne] at heq⟩

/-- What a parsed `CheckEnv` claim on bytes `l` gives: the mirror accepts, and `r` represents its
context, root and assumptions in `h`. -/
def ClaimRep64 (h : Heap F) (l : List UInt8) (r : SourceValue F) : Prop :=
  (parseCheckEnv64 (ofBytes l)).ok = 1 ∧ ∃ cv rv av : SourceValue F,
    r = .tuple [cv, rv, av] ∧ RepCtx64 h (parseCheckEnv64 (ofBytes l)).ctx cv ∧
    RepAddr64 h (parseCheckEnv64 (ofBytes l)).root rv ∧
    RepOptAddr64 h (parseCheckEnv64 (ofBytes l)).assumptions av

theorem ClaimRep64.mono {h₁ h₂ : Heap F} {l : List UInt8} {r : SourceValue F}
    (ext : Heap.Extends h₁ h₂) (c : ClaimRep64 h₁ l r) : ClaimRep64 h₂ l r := by
  obtain ⟨ok, cv, rv, av, rfl, hc, hr, ha⟩ := c
  exact ⟨ok, cv, rv, av, rfl, hc.mono ext, hr.mono ext, ha.mono ext⟩

/-- **A child's claim**: `aggr_parse_check_env(aggr_load_preimage(digest))` on a packed digest of
canonical words. -/
theorem child_claim64_of_words {dg : Digest32Words}
    {s r : SourceValue F} {h m h' : Heap F} {cs1 cs2 : List (Call F)} (hd : DigestCanon dg)
    (lp : ObsFn W "Aggregation::aggr_load_preimage" [digestWV dg] h s m cs1)
    (hb : FieldArgsBounded cs1 callBound)
    (pc : ObsFn W "Aggregation::aggr_parse_check_env" [s] m r h' cs2) :
    Heap.Extends h h' ∧ ∃ l : List UInt8, b2m16KeyDigest l = dg ∧
      ClaimRep64 h' l r := by
  obtain ⟨e1, l, -, hs, heq⟩ := load_preimage_words_bounded lp hb
  have hck := digestWV_inj (a := b2m16KeyDigest l) (digestCanon_packDigest _) hd heq.symm
  obtain ⟨e2, ok, cv, rv, av, rfl, hc, hr, ha⟩ := parse_check_env64_refines hs pc
  exact ⟨e1.trans e2, l, hck, ok, cv, rv, av, rfl, hc, hr, ha⟩

/-- **The output claim**: the bytes read from IO channel 2, whose packed eight-word B2M16 digest is `out`,
parsed by `aggr_parse_check_env`. -/
theorem output_claim64_of_words {out : Digest32Words}
    {ch idx len s d pv r : SourceValue F} {h m1 m2 m3 h' : Heap F}
    {cs1 cs2 cs3 cs4 : List (Call F)} (hout : DigestCanon out)
    (rd : ObsFn W "StarkIO::read_byte_stream" [ch, idx, len] h s m1 cs1)
    (hb : FieldArgsBounded cs1 callBound)
    (evh : ObsFn W "B2M16::hash" [s] m1 d m2 cs2)
    (evp : ObsFn W "B2M16::pack_digest" [d] m2 pv m3 cs3) (hpv : pv = digestWV out)
    (pc : ObsFn W "Aggregation::aggr_parse_check_env" [s] m3 r h' cs4) :
    Heap.Extends h h' ∧ ∃ l : List UInt8, b2m16KeyDigest l = out ∧
      ClaimRep64 h' l r := by
  obtain ⟨e1, l, hll, hs⟩ := Refine.Outer.read_byte_stream_bounded rd hb
  obtain ⟨e2, hpk⟩ := pack_hash_b2m16_spec (lt_of_le_of_lt hll (by decide)) hs evh evp
  subst hpk
  have heq := digestWV_inj (a := b2m16KeyDigest l) (digestCanon_packDigest _) hout hpv
  obtain ⟨e3, ok, cv, rv, av, rfl, hc, hr, ha⟩ := parse_check_env64_refines (stream_mono e2 hs) pc
  exact ⟨e1.trans (e2.trans e3), l, heq, ok, cv, rv, av, rfl, hc, hr, ha⟩

theorem canonical_root64_refines {L : List Addr64} {x r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hne : L ≠ []) (hx : RepAL64 h L x)
    (ob : ObsFn W "Aggregation::aggr_canonical_root" [x] h r h' cs) :
    Heap.Extends h h' ∧ RepAddr64 h' (aggrCanonicalRoot64 L) r :=
  canonical_root_refines hne hx ob

theorem load_canonical_tree64_refines {d : Addr64}
    {x r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} (hx : RepAddr64 h d x)
    (ob : ObsFn W "Aggregation::aggr_load_canonical_tree" [x] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ (tb : List UInt8) (L : List Addr64),
      aggrCheckCanonicalTree64 d (ofBytes tb) = ⟨1, L, .nil⟩ ∧ RepAL64 h' L r :=
  load_canonical_tree_bounded hx ob hb

theorem assert_axioms_merge64_refines {l m o : Option Addr64}
    {x y z r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} (hx : RepOptAddr64 h l x)
    (hy : RepOptAddr64 h m y) (hz : RepOptAddr64 h o z)
    (ob : ObsFn W "Aggregation::aggr_assert_axioms_merge" [x, y, z] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ tl tm to_ : List UInt8,
      aggrAssertAxiomsMerge64 l m o (ofBytes tl) (ofBytes tm) (ofBytes to_) = 1 :=
  assert_axioms_merge_bounded hx hy hz ob hb

theorem discharge_choice64_refines {cand leftRoot rightRoot : Addr64} {src : Nat}
    {cv lv rv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hsrc : Canon src) (hc : RepAddr64 h cand cv)
    (hl : RepAddr64 h leftRoot lv) (hr : RepAddr64 h rightRoot rv)
    (ob : ObsFn W "Aggregation::aggr_discharge_choice" [cv, natV src, lv, rv] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ (cb : List UInt8) (v : Nat),
      (v = 0 ∨ v = 1) ∧ r = natV v ∧
      aggrVerifyDischargeChoice64 cand src leftRoot rightRoot (ofBytes cb) = ⟨1, v, .nil⟩ :=
  discharge_choice_refines hsrc hc hl hr ob hb

theorem fold_path64_refines : ∀ (rem : Nat) {d : Addr64} {l : List UInt8}
    {dv sv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    Canon rem → RepAddr64 h d dv → Stream h l sv →
    ObsFn W "Aggregation::aggr_fold_path" [dv, natV rem, sv] h r h' cs →
    Heap.Extends h h' ∧ ∃ (d' : Addr64) (l' : List UInt8) (rv sv' : SourceValue F),
      aggrFoldPath64 d rem (ofBytes l) = ⟨1, d', ofBytes l'⟩ ∧ r = .tuple [rv, sv'] ∧
      RepAddr64 h' d' rv ∧ Stream h' l' sv' :=
  fold_path_refines

end Refine.Aggregation
