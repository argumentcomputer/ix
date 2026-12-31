import IxCCAiur.Compression.Refine.Aggr.Dec
import IxCCAiur.Compression.Refine.Outer.Transfer
import IxCCAiur.Compression.Refine.Aggr.B2M16Refines
import IxCCAiur.Compression.Refine.SysDes.System
import Ix.Cert.MultiStarkSource.Obs.MAggrHint1
import Ix.Cert.MultiStarkSource.Obs.MAggregation1
import Ix.Cert.MultiStarkSource.Obs.MAggregation2
import Ix.Cert.MultiStarkSource.Obs.MAggregation3

/-! # Recovering the 64-byte `B2M16`-pinned key of a source aggregation child

The loader reads a bounded byte stream, hashes it with `B2M16::bytes_to_addr`, checks its
64-byte address via `B2M16::address64_eq`, and consumes the whole stream in the system decoder. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.Aggr.FixedLoader

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open StarkWire CompressWrapPure
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Sample (stream_mono)
open Refine.Aggr.B2M16 (Addr64 RepAddr64 b2m16Addr bytes_to_addr_b2m16_refines address64_eq_refines)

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

/-- Both loader proofs must use the stream authenticated by this very call.
Retain the checked key kind, both full address cases, the empty tail and
the exact position of the observed system reader in the trace. -/
theorem authenticated_read {aV aA : Addr64}
    (hdv : kindV = .field 0 → RepAddr64 h aV dv)
    (hda : kindV ≠ .field 0 → RepAddr64 h aA da)
    (ob : ObsFn W "Aggregation::aggr_load_sys" [kindV, dv, da] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    ∃ (l : List UInt8) (vb rest : SourceValue F) (mid : Heap F) (sub pre : List (Call F)),
      l.length ≤ 8 * callBound + 7 ∧ Heap.Extends h mid ∧
      MultiStarkSource.Aggregate.Leaf.Stream mid l vb ∧
      ((kindV = .field 0 ∧ b2m16Addr l = aV) ∨
        (kindV ≠ .field 0 ∧ b2m16Addr l = aA)) ∧
      ObsFn W "SystemDeserialize::read_system" [vb] mid (.tuple [r, rest]) h' sub ∧
      loadValue h' rest = .ok (.construct IxVM.Refinement.byteStreamEnum "Nil" []) ∧
      cs = pre ++ ⟨readSystemName, [vb], mid⟩ :: sub := by
  rcases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_load_sys».obs ob with
    ⟨k, sidx, slen, vb, m1, cs1, vd, mp, csP, vseg, mseg, csSeg, m7, cs7, sys,
      srest, -, -, ev1, evh, hseg, evs, ld, rfl, rfl, hcalls⟩
  subst hcalls
  obtain ⟨e1, l, hll, hs⟩ := Refine.Outer.read_byte_stream_bounded ev1
    (hb.mono fun x hx => by simp [hx])
  obtain ⟨ep, hvd⟩ := bytes_to_addr_b2m16_refines (lt_of_le_of_lt hll (by decide)) hs evh
  obtain ⟨hpin, rfl⟩ :
      ((kindV = .field 0 ∧ b2m16Addr l = aV) ∨
       (kindV ≠ .field 0 ∧ b2m16Addr l = aA)) ∧ mseg = mp := by
    cases hseg with
    | n0 vq m2 cs' hk ev hq _ hm2 _ =>
      obtain ⟨hr, rfl⟩ := address64_eq_refines hvd ((hdv hk).mono (e1.trans ep)) ev
      have heq : b2m16Addr l = aV := by
        by_contra hne; rw [hr] at hq; simp [hne] at hq
      exact ⟨Or.inl ⟨hk, heq⟩, hm2⟩
    | other vq m2 cs' hk ev hq _ hm2 _ =>
      obtain ⟨hr, rfl⟩ := address64_eq_refines hvd ((hda hk).mono (e1.trans ep)) ev
      have heq : b2m16Addr l = aA := by
        by_contra hne; rw [hr] at hq; simp [hne] at hq
      exact ⟨Or.inr ⟨hk, heq⟩, hm2⟩
  have hs' := stream_mono ep hs
  refine ⟨l, vb, srest, mseg, cs7,
    [⟨"StarkIO::read_byte_stream", [.field 1, sidx, slen], h⟩] ++ cs1 ++
    [⟨"B2M16::bytes_to_addr", [vb], m1⟩] ++ csP ++ csSeg,
    hll, e1.trans ep, hs', hpin, evs, ld, ?_⟩
  simp [readSystemName]

theorem load_sys_cases {aV aA : Addr64}
    (hdv : kindV = .field 0 → RepAddr64 h aV dv)
    (hda : kindV ≠ .field 0 → RepAddr64 h aA da)
    (ob : ObsFn W "Aggregation::aggr_load_sys" [kindV, dv, da] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ kb : ByteArray,
      kb.size ≤ 8 * callBound + 7 ∧
      (readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1 ∧
      RepSys h' (readSystem (WireBridge.ofBytes kb.data.toList)).val r ∧
      (readSystemStrict (WireBridge.ofBytes kb.data.toList)).ok = 1 ∧
      SysDes.ReadSystemAdmissible (readSystem (WireBridge.ofBytes kb.data.toList)).val ∧
      ((kindV = .field 0 ∧ b2m16Addr kb.data.toList = aV) ∨
        (kindV ≠ .field 0 ∧ b2m16Addr kb.data.toList = aA)) ∧
      ∃ cK ∈ cs, cK.name = readSystemName ∧ streamArg cK = some kb.data.toList := by
  obtain ⟨l, vb, _, mseg, _, _, hll, ext, hs', hpin, evs, ld, trace⟩ :=
    authenticated_read hdv hda ob hb
  obtain ⟨e7, sysV', restV, rb, hv, hrb, himp⟩ :=
    Refine.SystemDeserialize.read_system_refines_admissible (kb := WireBridge.ofBytes l)
      evs.erase ⟨l, rfl, hs'⟩
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv
  obtain ⟨rfl, rfl⟩ := hv
  obtain ⟨hok, hstrict, hadm, hrep⟩ := himp (rest_nil hrb ld)
  refine ⟨ext.trans e7, ⟨l.toArray⟩, ?_⟩
  simp only [ByteArray.size, List.size_toArray]
  refine ⟨hll, hok, hrep, hstrict, hadm, hpin, ⟨"SystemDeserialize::read_system", [vb], mseg⟩,
    ?_, rfl, ?_⟩
  · simp [trace, readSystemName]
  · simp [streamArg, streamBytes_of_stream hs']

theorem load_sys {aV aA : Addr64}
    (hdv : RepAddr64 h aV dv) (hda : RepAddr64 h aA da)
    (ob : ObsFn W "Aggregation::aggr_load_sys" [kindV, dv, da] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ kb : ByteArray,
      kb.size ≤ 8 * callBound + 7 ∧
      (readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1 ∧
      RepSys h' (readSystem (WireBridge.ofBytes kb.data.toList)).val r ∧
      (b2m16Addr kb.data.toList = aV ∨ b2m16Addr kb.data.toList = aA) := by
  obtain ⟨ext, kb, bound, ok, rep, _, _, pin, _⟩ :=
    load_sys_cases (fun _ => hdv) (fun _ => hda) ob hb
  exact ⟨ext, kb, bound, ok, rep, pin.imp And.right And.right⟩

/-- Loading the recursive key checks the 64-byte aggregation address specifically. -/
theorem load_sys_one {aA : Addr64} (hda : RepAddr64 h aA da)
    (ob : ObsFn W "Aggregation::aggr_load_sys" [.field 1, dv, da] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ kb : ByteArray,
      kb.size ≤ 8 * callBound + 7 ∧
      (readSystem (WireBridge.ofBytes kb.data.toList)).ok = 1 ∧
      RepSys h' (readSystem (WireBridge.ofBytes kb.data.toList)).val r ∧
      b2m16Addr kb.data.toList = aA := by
  obtain ⟨ext, kb, bound, ok, rep, _, _, pin, _⟩ :=
    load_sys_cases (aV := aA)
      (fun he => False.elim (one_ne_zero (Value.field.inj he))) (fun _ => hda) ob hb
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
