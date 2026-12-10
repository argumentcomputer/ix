import IxCCAiur.Compression.Refine.Aggr.Seg
import IxCCAiur.Compression.Refine.Aggr.InnerSeg
import Ix.Cert.MultiStarkSource.Obs.MAggrHint1
import Ix.Cert.MultiStarkSource.Obs.MAggregation1
import Ix.Cert.MultiStarkSource.Obs.MAggregation2
import Ix.Cert.MultiStarkSource.Obs.MAggregation3

/-! # The child check and the system it uses (`Refine.Aggr.ChildCheck`)

* `verify_child_seg`: `Aggregation::aggr_verify_child(sys, key)` on a system the key bytes
  decode to. Its first `read_claims` call reads claims bytes `cb` that `readClaims` accepts
  with nothing left over, and it returns those claims. Its first `verify_batch` call verifies a
  batch `B` that the reader returns at the key's pinning flag; `verifyBatchWithFloor 1` accepts
  `B`, and `B`'s claims are the decoded claims. None of its calls is a child check.
* `load_sys_seg`: `Aggregation::aggr_load_sys(kind, dV, dA)`. The last `read_system` call among
  its calls reads key bytes `kb` that `readSystem` accepts. The result represents the decoded
  system, the packed BLAKE3 digest of `kb` agrees with `dV` or `dA` (`Proj8`), and its calls are
  `read_system` calls or calls of leaf functions. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.Aggr

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open StarkWire CompressWrapPure
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Leaf (Stream)

theorem readClaims_body (args : List (SourceValue F)) :
    ∀ types locals expr, W.prepare "StarkVerifier::read_claims" args = .ok (types, locals, expr) →
      AllIn (· ∈ leafNames) (sourceCalls types expr) :=
  body_of_check MultiStarkSource.Aggregate.StarkVerifier.read_claims.lookup (by decide +kernel) args

/-- **`Aggregation::aggr_verify_child(sys, key)`** on a system the key bytes `kb` decode to. -/
theorem verify_child_seg {R : RepIface} (L : SliceLeaves R)
    {sysV keyV r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {kb : ByteList}
    (ob : ObsFn W "Aggregation::aggr_verify_child" [sysV, keyV] h r h' cs)
    (hb : FieldArgsBounded cs callBound) (hsys : (readSystem kb).ok = 1)
    (hrs : R.RepSys h (readSystem kb).val sysV) :
    Heap.Extends h h' ∧ ∃ (cC cB : Call F) (cb : List UInt8) (B : BatchProof),
      cs.find? (·.name == readClaimsName) = some cC ∧ streamArg cC = some cb ∧
      cs.find? (·.name == verifyBatchName) = some cB ∧ batchArg R cB = some B ∧
      (readClaims (WireBridge.ofBytes cb)).ok = 1 ∧
      RepU64ListList h' (readClaims (WireBridge.ofBytes cb)).val r ∧
      R.BatchOk (readSystem kb).val.params.pinning B ∧
      (verifyBatchWithFloor 1 (readSystem kb).val B).ok = 1 ∧
      assertSameClaims (verifyBatchWithFloor 1 (readSystem kb).val B).claims
        (readClaims (WireBridge.ofBytes cb)).val = 1 ∧
      (∃ (bv r' : SourceValue F) (h'' : Heap F) (cs' : List (Call F)),
        cB.args = [sysV, bv] ∧ R.RepSys cB.heap (readSystem kb).val sysV ∧
        R.RepBatch cB.heap B bv ∧ ObsFn W verifyBatchName cB.args cB.heap r' h'' cs' ∧
        FieldArgsBounded cs' callBound) ∧
      InnerSeg cs := by
  have hin : InnerSeg cs := fun c hc =>
    obs_calls_mem_of_body innerNames_closed ob
      (body_of_check MultiStarkSource.Aggregate.Aggregation.aggr_verify_child.lookup
        (by decide +kernel) _) c hc
  rcases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_verify_child».obs ob with
    ⟨k1, idx, len, k2, cidx, clen, v3, m3, cs3, m4, cs4, cv, restV, v6, m6, cs6,
      -, -, -, -, ev3, ev4, ld5, ev6, -, rfl, rfl, hcalls⟩
  subst hcalls
  obtain ⟨e3, l, -, hs⟩ := L.read_byte_stream ev3 (hb.mono fun x hx => by simp [hx])
  obtain ⟨e4, cv', restV', rb, hv4, hrb, himp⟩ :=
    L.read_claims ev4 (hb.mono fun x hx => by simp [hx]) ⟨l, rfl, hs⟩
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv4
  obtain ⟨rfl, rfl⟩ := hv4
  obtain rfl := repBytes_nil hrb ld5
  obtain ⟨hcok, hcrep⟩ := himp rfl
  obtain ⟨e6, cB, B, hfind, hbatch, hok, hvok, hasc, bv, r', h'', cs', hargs, hrs6, hrb6, hev6,
    hb6⟩ := verify_batch_at_seg L ev6 (hb.mono fun x hx => by simp [hx]) hsys
      (L.repSys_mono (e3.trans e4) hrs) hcrep
  have hl3 := leaf_calls_mem (by decide +kernel) ev3
  have hl4 := obs_calls_mem_of_body leafNames_closed ev4 (readClaims_body _)
  refine ⟨e3.trans (e4.trans e6), ⟨"StarkVerifier::read_claims", [v3], m3⟩, cB, l, B, ?_,
    by simp [streamArg, streamBytes_of_stream hs], ?_, hbatch, hcok,
    repU64ListList_mono e6 hcrep, hok, hvok, hasc, ⟨bv, r', h'', cs', hargs, hrs6, hrb6,
    hev6, hb6⟩, hin⟩
  · rw [List.find?_cons_of_neg (by simp [readClaimsName]),
      find?_append_of_none (fun c hc => by simpa using (ne_of_leaf (hl3 c hc)).2.2.1),
      List.find?_cons_of_pos (by simp [readClaimsName])]
  · rw [List.find?_cons_of_neg (by simp [verifyBatchName]),
      find?_append_of_none (fun c hc => by simpa using (ne_of_leaf (hl3 c hc)).2.2.2.1),
      List.find?_cons_of_neg (by simp [verifyBatchName]),
      find?_append_of_none (fun c hc => by simpa using (ne_of_leaf (hl4 c hc)).2.2.2.1),
      List.find?_cons_of_neg (by simp [verifyBatchName]), hfind]

theorem AllIn.mono {S T : String → Prop} {L : List Instance} (h : AllIn S L)
    (hST : ∀ n, S n → T n) : AllIn T L := fun i hi => hST _ (h i hi)

theorem readSystem_body (args : List (SourceValue F)) :
    ∀ types locals expr, W.prepare "SystemDeserialize::read_system" args =
      .ok (types, locals, expr) → AllIn (· ∈ leafNames) (sourceCalls types expr) :=
  body_of_check MultiStarkSource.Aggregate.SystemDeserialize.read_system.lookup
    (by decide +kernel) args

/-- The leaf functions and `read_system` form a closed set. -/
theorem closed_leaf_readSystem :
    Closed W (fun n => n ∈ leafNames ∨ n = readSystemName) := by
  intro name args types locals expr hn hp
  rcases hn with hn | rfl
  · exact (leafNames_closed _ _ _ _ _ hn hp).mono fun _ h => Or.inl h
  · exact (readSystem_body args _ _ _ hp).mono fun _ h => Or.inl h

/-- `aggr_assert_digest(actual, expected)` with `actual` a packed digest: `expected` agrees with
it at each position. -/
theorem assert_digest_proj {d : Digest32Words} {e r : SourceValue F} {h h' : Heap F}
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

/-- **`Aggregation::aggr_load_sys(kind, dV, dA)`**. -/
theorem load_sys_seg {R : RepIface} (L : SliceLeaves R)
    {kindV dv da r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "Aggregation::aggr_load_sys" [kindV, dv, da] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ (cK : Call F) (kb : List UInt8),
      cs.reverse.find? (·.name == readSystemName) = some cK ∧ streamArg cK = some kb ∧
      (readSystem (WireBridge.ofBytes kb)).ok = 1 ∧
      R.RepSys h' (readSystem (WireBridge.ofBytes kb)).val r ∧
      (Proj8 (keyDigest kb) dv ∨ Proj8 (keyDigest kb) da) ∧
      ∀ c ∈ cs, c.name ∈ leafNames ∨ c.name = readSystemName := by
  have hall : ∀ c ∈ cs, c.name ∈ leafNames ∨ c.name = readSystemName :=
    obs_calls_mem_of_body closed_leaf_readSystem ob fun _ _ _ hp =>
      (body_of_check (L := readSystemName :: leafNames)
        MultiStarkSource.Aggregate.Aggregation.aggr_load_sys.lookup (by decide +kernel) _ _ _ _
        hp).mono fun _ h => (List.mem_cons.1 h).elim Or.inr Or.inl
  rcases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_load_sys».obs ob with
    ⟨k, sidx, slen, vb, m1, cs1, vd, mp, csP, vh, mh, csH, vseg, mseg, csSeg, m7, cs7, sys,
      srest, -, -, ev1, evh, evp, hseg, evs, ld, rfl, rfl, hcalls⟩
  subst hcalls
  obtain ⟨e1, l, hll, hs⟩ := L.read_byte_stream ev1 (hb.mono fun x hx => by simp [hx])
  obtain ⟨ep, rfl⟩ := L.pack_hash hs (lt_of_le_of_lt hll (by decide)) evh.erase evp.erase
  obtain ⟨hpin, rfl, ed, rfl⟩ : (Proj8 (keyDigest l) dv ∨ Proj8 (keyDigest l) da) ∧ mseg = mp ∧
      ∃ ed, csSeg = [⟨"Aggregation::aggr_assert_digest", [wordsV (keyDigest l), ed], mp⟩] := by
    cases hseg with
    | n0 cs' _ ev hc =>
      obtain ⟨hp, rfl, rfl⟩ := assert_digest_proj ev
      exact ⟨Or.inl hp, rfl, _, hc⟩
    | other cs' _ ev hc =>
      obtain ⟨hp, rfl, rfl⟩ := assert_digest_proj ev
      exact ⟨Or.inr hp, rfl, _, hc⟩
  have hs' := Aiur.Library.Bytes.repByteStream_heapMono₂ _ ep hs
  obtain ⟨e7, sysV', restV, rb, hv, hrb, himp⟩ := L.read_system evs.erase ⟨l, rfl, hs'⟩
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv
  obtain ⟨rfl, rfl⟩ := hv
  obtain rfl := repBytes_nil hrb ld
  obtain ⟨hok, hrep⟩ := himp rfl
  have hl7 := obs_calls_mem_of_body leafNames_closed evs (readSystem_body _)
  have hn7 : cs7.reverse.find? (·.name == readSystemName) = none :=
    List.find?_eq_none.2 fun c hc => by
      simpa using (ne_of_leaf (hl7 c (List.mem_reverse.1 hc))).2.1
  refine ⟨e1.trans (ep.trans e7), ⟨"SystemDeserialize::read_system", [vb], mseg⟩, l, ?_,
    by simp [streamArg, streamBytes_of_stream hs'], hok, hrep, hpin, hall⟩
  simp only [readSystemName] at hn7 ⊢
  simp [List.reverse_append, List.find?_append, hn7]

end Refine.Aggr
