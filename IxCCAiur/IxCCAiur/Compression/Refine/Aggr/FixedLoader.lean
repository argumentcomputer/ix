import IxCCAiur.Compression.Refine.Aggr.Dec
import IxCCAiur.Compression.Refine.Outer.Transfer
import IxCCAiur.Compression.Refine.Aggr.ShapesHash
import IxCCAiur.Compression.Refine.SysDes.System
import Ix.Cert.MultiStarkSource.Obs.MAggrHint1
import Ix.Cert.MultiStarkSource.Obs.MAggregation1
import Ix.Cert.MultiStarkSource.Obs.MAggregation2
import Ix.Cert.MultiStarkSource.Obs.MAggregation3

/-! # Recovering the key of a source aggregation child

The loader reads a bounded byte stream, checks its packed digest and
consumes the whole stream in the system decoder. This theorem concerns
the observed source execution and does not assume a generic batch check.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.Aggr.FixedLoader

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open StarkWire CompressWrapPure
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Sample (stream_mono)

private theorem digest_proj {d : Digest32Words} {e r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "Aggregation::aggr_assert_digest" [wordsV d, e] h r h' cs) :
    Proj8 d e ∧ h' = h ∧ cs = [] := by
  rcases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_assert_digest».obs ev with
    ⟨a0, e0, a1, e1, a2, e2, a3, e3, a4, e4, a5, e5, a6, e6, a7, e7,
      pa0, pe0, q0, pa1, pe1, q1, pa2, pe2, q2, pa3, pe3, q3, pa4, pe4, q4, pa5, pe5, q5,
      pa6, pe6, q6, pa7, pe7, q7, -, rfl, rfl⟩
  refine ⟨fun i hi => ?_, rfl, rfl⟩
  interval_cases i
  · rw [pe0, pa0, q0]
  · rw [pe1, pa1, q1]
  · rw [pe2, pa2, q2]
  · rw [pe3, pa3, q3]
  · rw [pe4, pa4, q4]
  · rw [pe5, pa5, q5]
  · rw [pe6, pa6, q6]
  · rw [pe7, pa7, q7]

private theorem rest_nil {h : Heap F} {bs : ByteList} {v : SourceValue F}
    (hb : RepBytes h bs v)
    (ld : loadValue h v = .ok (.construct IxVM.Refinement.byteStreamEnum "Nil" [])) :
    bs = .nil := by
  obtain ⟨l, rfl, stream⟩ := hb
  cases stream with
  | nil _ => rfl
  | cons cell _ _ => simp [loadValue, cell] at ld

variable {kindV dv da r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}

/-- The read system and the asserted digest are tied to the same observed
stream. The zero branch selects the IxVM key, the other branch the
aggregation key. -/
theorem load_sys_cases
    (ob : ObsFn W "Aggregation::aggr_load_sys" [kindV, dv, da] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ kb : ByteArray,
      kb.size ≤ 8 * callBound + 7 ∧
      (readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1 ∧
      RepSys h' (readSystem (WireBridge.ofBytes kb.data.toList)).val r ∧
      (readSystemStrict (WireBridge.ofBytes kb.data.toList)).ok = 1 ∧
      SysDes.ReadSystemAdmissible (readSystem (WireBridge.ofBytes kb.data.toList)).val ∧
      ((kindV = .field 0 ∧ Proj8 (keyDigest kb.data.toList) dv) ∨
        (kindV ≠ .field 0 ∧ Proj8 (keyDigest kb.data.toList) da)) ∧
      ∃ cK ∈ cs, cK.name = readSystemName ∧ streamArg cK = some kb.data.toList := by
  rcases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_load_sys».obs ob with
    ⟨k, sidx, slen, vb, m1, cs1, vd, mp, csP, vh, mh, csH, vseg, mseg, csSeg, m7, cs7, sys,
      srest, -, -, ev1, evh, evp, hseg, evs, ld, rfl, rfl, hcalls⟩
  subst hcalls
  obtain ⟨e1, l, hll, hs⟩ := Refine.Outer.read_byte_stream_bounded ev1
    (hb.mono fun x hx => by simp [hx])
  obtain ⟨ep, rfl⟩ := Refine.Aggregation.pack_hash_spec hs (lt_of_le_of_lt hll (by decide))
    evh.erase evp.erase
  obtain ⟨hpin, rfl⟩ :
      ((kindV = .field 0 ∧ Proj8 (keyDigest l) dv) ∨
       (kindV ≠ .field 0 ∧ Proj8 (keyDigest l) da)) ∧ mseg = mp := by
    cases hseg with
    | n0 cs' hk ev _ =>
      obtain ⟨hp, rfl, _⟩ := digest_proj (d := keyDigest l) ev
      exact ⟨Or.inl ⟨hk, hp⟩, rfl⟩
    | other cs' hk ev _ =>
      obtain ⟨hp, rfl, _⟩ := digest_proj (d := keyDigest l) ev
      exact ⟨Or.inr ⟨hk, hp⟩, rfl⟩
  have hs' := stream_mono ep hs
  obtain ⟨e7, sysV', restV, rb, hv, hrb, himp⟩ :=
    Refine.SystemDeserialize.read_system_refines_admissible (kb := WireBridge.ofBytes l)
      evs.erase ⟨l, rfl, hs'⟩
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv
  obtain ⟨rfl, rfl⟩ := hv
  obtain ⟨hok, hstrict, hadm, hrep⟩ := himp (rest_nil hrb ld)
  refine ⟨e1.trans (ep.trans e7), ⟨l.toArray⟩, ?_⟩
  simp only [ByteArray.size, List.size_toArray]
  refine ⟨hll, hok, hrep, hstrict, hadm, hpin, ⟨"SystemDeserialize::read_system", [vb], mseg⟩,
    ?_, rfl, ?_⟩
  · simp
  · simp [streamArg, streamBytes_of_stream hs']

theorem load_sys
    (ob : ObsFn W "Aggregation::aggr_load_sys" [kindV, dv, da] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ kb : ByteArray,
      kb.size ≤ 8 * callBound + 7 ∧
      (readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1 ∧
      RepSys h' (readSystem (WireBridge.ofBytes kb.data.toList)).val r ∧
      (Proj8 (keyDigest kb.data.toList) dv ∨ Proj8 (keyDigest kb.data.toList) da) := by
  obtain ⟨ext, kb, bound, ok, rep, _, _, pin, _⟩ := load_sys_cases ob hb
  exact ⟨ext, kb, bound, ok, rep, pin.imp And.right And.right⟩

/-- Loading the recursive key checks the aggregation digest specifically. -/
theorem load_sys_one
    (ob : ObsFn W "Aggregation::aggr_load_sys" [.field 1, dv, da] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ kb : ByteArray,
      kb.size ≤ 8 * callBound + 7 ∧
      (readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1 ∧
      RepSys h' (readSystem (WireBridge.ofBytes kb.data.toList)).val r ∧
      Proj8 (keyDigest kb.data.toList) da := by
  obtain ⟨ext, kb, bound, ok, rep, _, _, pin, _⟩ := load_sys_cases ob hb
  refine ⟨ext, kb, bound, ok, rep, ?_⟩
  rcases pin with ⟨he, _⟩ | ⟨_, ha⟩
  · exact False.elim (one_ne_zero (Value.field.inj he))
  · exact ha

/-- info: 'Refine.Aggr.FixedLoader.load_sys_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms load_sys_cases

/-- info: 'Refine.Aggr.FixedLoader.load_sys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms load_sys

/-- info: 'Refine.Aggr.FixedLoader.load_sys_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms load_sys_one


end Refine.Aggr.FixedLoader
