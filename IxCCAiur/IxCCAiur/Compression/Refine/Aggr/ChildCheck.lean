import IxCCAiur.Compression.Refine.Aggr.Seg
import IxCCAiur.Compression.Refine.Aggr.InnerSeg
import IxCCAiur.Compression.Refine.Aggr.B2M16Refines
import Ix.Cert.MultiStarkSource.Obs.MAggrHint1
import Ix.Cert.MultiStarkSource.Obs.MAggregation1
import Ix.Cert.MultiStarkSource.Obs.MAggregation2
import Ix.Cert.MultiStarkSource.Obs.MAggregation3

/-! # The child check and the 64-byte `B2M16`-pinned system it uses (`Refine.Aggr.ChildCheck`)

* `verify_child_seg`: `Aggregation::aggr_verify_child(sys, key)` on a system the key bytes
  decode to. Its first `read_claims` call reads claims bytes `cb` that `readClaims` accepts
  with nothing left over, and it returns those claims. Its first `verify_batch` call verifies a
  batch `B` that the reader returns at the key's pinning flag; `verifyBatchWithFloor 1` accepts
  `B`, and `B`'s claims are the decoded claims. None of its calls is a child check.
* `load_sys_seg`: `Aggregation::aggr_load_sys(kind, ixvm_vk_addr, self_vk_addr)`. The last
  `read_system` call among its calls reads key bytes `kb` that `readSystem` accepts. The result
  represents the decoded system, the 64-byte `B2M16` address `b2m16Addr kb` equals the pinned
  address `aV` or `aA`, and its calls are `read_system` calls or calls of leaf functions.
* `CheckOk64`, `Good64`: 64-byte `B2M16` check and trace goodness predicates with locality
  lemmas under call-list concatenation. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.Aggr

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open StarkWire CompressWrapPure RecursionEntryPure
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Leaf (Stream)
open MultiStarkSource.Aggregate.Sample (stream_mono)
open Refine.Aggr.B2M16 (Addr64 RepAddr64 b2m16Addr bytes_to_addr_b2m16_refines
  address64_eq_refines)

/-! ## 64-byte `B2M16` child-check goodness and locality -/

/-- **The check at position `j` accepts its child (64-byte `B2M16`)**: the key, claims and
batch calls exist and decode; the decode/verify core of the mirror accepts `(key, claims,
canonical proof)`; and the key's 64-byte `B2M16` address is one of the two addresses `aV`, `aA`
the aggregator pins, or the check is the external one of `aggr_dynamic_link`. -/
def CheckOk64 (R : RepIface) (aV aA : Addr64) (cs : List (Call F)) (j : Nat) : Prop :=
  ∃ (cK cC cB : Call F) (kb cb : List UInt8) (B : BatchProof),
    lastCall (·.name == readSystemName) cs j = some cK ∧ streamArg cK = some kb ∧
    nextCall readClaimsName cs j = some cC ∧ streamArg cC = some cb ∧
    nextCall verifyBatchName cs j = some cB ∧ batchArg R cB = some B ∧
    ChildFacts R kb cb B cB ∧
    (b2m16Addr kb = aV ∨ b2m16Addr kb = aA ∨
      ∃ cE, lastCall (fun c => c.name == loadSysName || c.name == dynLinkName) cs j = some cE ∧
        cE.name = dynLinkName)

/-- **Every child check in `cs` accepts its child (64-byte `B2M16`).** -/
def Good64 (R : RepIface) (aV aA : Addr64) (cs : List (Call F)) : Prop :=
  ∀ j c, cs[j]? = some c → c.name = avcName → CheckOk64 R aV aA cs j

theorem CheckOk64.childAt {R : RepIface} {aV aA : Addr64} {cs : List (Call F)} {j : Nat}
    (h : CheckOk64 R aV aA cs j) :
    ∃ (kb cb : List UInt8) (B : BatchProof),
      childAt R cs j = (kb, cb, R.encodeProof (pinOf kb) B) ∧
      verifyBatchBytesCore 1 (WireBridge.ofBytes kb) (WireBridge.ofBytes cb)
        (WireBridge.ofBytes (R.encodeProof (pinOf kb) B)) = 1 ∧
      (b2m16Addr kb = aV ∨ b2m16Addr kb = aA ∨
        ∃ cE, lastCall (fun c => c.name == loadSysName || c.name == dynLinkName) cs j = some cE ∧
          cE.name = dynLinkName) := by
  obtain ⟨cK, cC, cB, kb, cb, B, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨kb, cb, B, by simp [Refine.Aggr.childAt, h1, h2, h3, h4, h5, h6], h7.1, h8⟩

theorem CheckOk64.append_left {R : RepIface} {aV aA : Addr64} {l r : List (Call F)}
    {j : Nat} (hj : j < l.length) (h : CheckOk64 R aV aA l j) : CheckOk64 R aV aA (l ++ r) j := by
  obtain ⟨cK, cC, cB, kb, cb, B, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨cK, cC, cB, kb, cb, B, ?_, h2, nextCall_append_left hj h3, h4,
    nextCall_append_left hj h5, h6, h7, ?_⟩
  · rw [lastCall_append_left hj.le]; exact h1
  · rcases h8 with h8 | h8 | ⟨cE, hE, hn⟩
    · exact Or.inl h8
    · exact Or.inr (Or.inl h8)
    · exact Or.inr (Or.inr ⟨cE, by rw [lastCall_append_left hj.le]; exact hE, hn⟩)

theorem CheckOk64.append_right {R : RepIface} {aV aA : Addr64} {l r : List (Call F)}
    {j : Nat} (h : CheckOk64 R aV aA r j) : CheckOk64 R aV aA (l ++ r) (l.length + j) := by
  obtain ⟨cK, cC, cB, kb, cb, B, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨cK, cC, cB, kb, cb, B, lastCall_append_right h1, h2,
    by rw [nextCall_append_right]; exact h3, h4, by rw [nextCall_append_right]; exact h5, h6, h7, ?_⟩
  rcases h8 with h8 | h8 | ⟨cE, hE, hn⟩
  · exact Or.inl h8
  · exact Or.inr (Or.inl h8)
  · exact Or.inr (Or.inr ⟨cE, lastCall_append_right hE, hn⟩)

theorem Good64.append {R : RepIface} {aV aA : Addr64} {l r : List (Call F)}
    (hl : Good64 R aV aA l) (hr : Good64 R aV aA r) : Good64 R aV aA (l ++ r) := by
  intro j c hc hn
  by_cases hj : j < l.length
  · rw [List.getElem?_append_left hj] at hc
    exact (hl j c hc hn).append_left hj
  · obtain ⟨k, rfl⟩ : ∃ k, j = l.length + k := ⟨j - l.length, by omega⟩
    rw [List.getElem?_append_right (by omega), show l.length + k - l.length = k by omega] at hc
    exact (hr k c hc hn).append_right

theorem Good64.nil (R : RepIface) (aV aA : Addr64) : Good64 R aV aA [] :=
  fun _ _ hc _ => by simp at hc

theorem Good64.of_forall {R : RepIface} {aV aA : Addr64} {cs : List (Call F)}
    (h : ∀ c ∈ cs, c.name ≠ avcName) : Good64 R aV aA cs :=
  fun _ c hc hn => absurd hn (h c (List.mem_of_getElem? hc))

theorem Good64.cons {R : RepIface} {aV aA : Addr64} {c : Call F} {cs : List (Call F)}
    (hc : c.name ≠ avcName) (h : Good64 R aV aA cs) : Good64 R aV aA (c :: cs) := by
  have : c :: cs = [c] ++ cs := rfl
  rw [this]
  exact Good64.append (Good64.of_forall (by simpa using hc)) h

theorem InnerSeg.good64 {R : RepIface} {aV aA : Addr64} {cs : List (Call F)}
    (h : InnerSeg cs) : Good64 R aV aA cs :=
  Good64.of_forall fun c hc he => avcName_not_inner (he ▸ h c hc)

/-! ## Child verification and system loading -/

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

/-- **`Aggregation::aggr_load_sys(kind, ixvm_vk_addr, self_vk_addr)`** with 64-byte `B2M16`
pinned key addresses. -/
theorem load_sys_seg {R : RepIface} (L : SliceLeaves R) {aV aA : Addr64}
    {kindV dv da r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hdv : RepAddr64 h aV dv) (hda : RepAddr64 h aA da)
    (ob : ObsFn W "Aggregation::aggr_load_sys" [kindV, dv, da] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ (cK : Call F) (kb : List UInt8),
      cs.reverse.find? (·.name == readSystemName) = some cK ∧ streamArg cK = some kb ∧
      (readSystem (WireBridge.ofBytes kb)).ok = 1 ∧
      R.RepSys h' (readSystem (WireBridge.ofBytes kb)).val r ∧
      (b2m16Addr kb = aV ∨ b2m16Addr kb = aA) ∧
      ∀ c ∈ cs, c.name ∈ leafNames ∨ c.name = readSystemName := by
  have hall : ∀ c ∈ cs, c.name ∈ leafNames ∨ c.name = readSystemName :=
    obs_calls_mem_of_body closed_leaf_readSystem ob fun _ _ _ hp =>
      (body_of_check (L := readSystemName :: leafNames)
        MultiStarkSource.Aggregate.Aggregation.aggr_load_sys.lookup (by decide +kernel) _ _ _ _
        hp).mono fun _ h => (List.mem_cons.1 h).elim Or.inr Or.inl
  rcases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_load_sys».obs ob with
    ⟨k, sidx, slen, vb, m1, cs1, vd, mp, csP, vseg, mseg, csSeg, m7, cs7, sys,
      srest, -, -, ev1, evh, hseg, evs, ld, rfl, rfl, hcalls⟩
  subst hcalls
  obtain ⟨e1, l, hll, hs⟩ := L.read_byte_stream ev1 (hb.mono fun x hx => by simp [hx])
  obtain ⟨ep, hvd⟩ := bytes_to_addr_b2m16_refines (lt_of_le_of_lt hll (by decide)) hs evh
  obtain ⟨hpin, rfl⟩ :
      (b2m16Addr l = aV ∨ b2m16Addr l = aA) ∧ mseg = mp := by
    cases hseg with
    | n0 vq m2 cs' _ ev hq _ hm2 _ =>
      obtain ⟨hr, rfl⟩ := address64_eq_refines hvd (hdv.mono (e1.trans ep)) ev
      have heq : b2m16Addr l = aV := by
        by_contra hne; rw [hr] at hq; simp [hne] at hq
      exact ⟨Or.inl heq, hm2⟩
    | other vq m2 cs' _ ev hq _ hm2 _ =>
      obtain ⟨hr, rfl⟩ := address64_eq_refines hvd (hda.mono (e1.trans ep)) ev
      have heq : b2m16Addr l = aA := by
        by_contra hne; rw [hr] at hq; simp [hne] at hq
      exact ⟨Or.inr heq, hm2⟩
  have hs' := stream_mono ep hs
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

/-- info: 'Refine.Aggr.load_sys_seg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms load_sys_seg

end Refine.Aggr
