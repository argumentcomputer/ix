import IxCCAiur.Compression.Refine.Aggr.Shapes
import Ix.Cert.MultiStarkSource.Obs.MAggrHint3

/-! # The external child of the 64-byte `B2M16` dynamic link (`Refine.Aggr.Dyn`)

`Aggregation::aggr_dynamic_link` reads an external verifying key from channel `1`, computes its
64-byte `B2M16` address with `B2M16::bytes_to_addr`, decodes it with `read_system` (rejecting
trailing bytes), checks the security envelope, and runs the child check
`aggr_verify_child(sys, 0)` on it. The key bytes are bound to the output statement's `vkDigest`
by their 64-byte `B2M16` address, not to the aggregator's pinned key addresses. `ext_good`: the
calls of this sequence, preceded by the record of `aggr_dynamic_link` and followed by 64-byte
good calls, are 64-byte good: the check accepts its child through the decode/verify core, and
it is the external check (the last of `aggr_load_sys` and `aggr_dynamic_link` before it is the
latter). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Refine.Aggr

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open StarkWire CompressWrapPure
open MultiStarkSource.Aggregate (W)
open Refine.Aggr.B2M16 (Addr64 RepAddr64)

/-- A list with a child check at position `pre.length` is 64-byte good when that check is,
`pre` has no child check and the calls after it are 64-byte good. -/
theorem good64_of_split' {R : RepIface} {aV aA : Addr64} {pre post : List (Call F)}
    {c : Call F} (hpre : ∀ x ∈ pre, x.name ≠ avcName) (hpost : Good64 R aV aA post)
    (hok : CheckOk64 R aV aA (pre ++ c :: post) pre.length) : Good64 R aV aA (pre ++ c :: post) := by
  intro j x hx hn
  rcases Nat.lt_trichotomy j pre.length with hj | rfl | hj
  · rw [List.getElem?_append_left hj] at hx
    exact absurd hn (hpre x (List.mem_of_getElem? hx))
  · exact hok
  · obtain ⟨k, rfl⟩ : ∃ k, j = (pre ++ [c]).length + k := ⟨j - pre.length - 1, by simp; omega⟩
    have hl : pre ++ c :: post = (pre ++ [c]) ++ post := by simp
    rw [hl] at hx ⊢
    rw [List.getElem?_append_right (by omega), show (pre ++ [c]).length + k - (pre ++ [c]).length
      = k by omega] at hx
    exact (hpost k x hx hn).append_right

private def bytesToAddrClosedNames : List String := leafNames

private theorem bytesToAddrClosedNames_closed :
    Closed W (· ∈ bytesToAddrClosedNames) :=
  leafNames_closed

private theorem not_mem_bytesToAddrClosedNames :
    avcName ∉ bytesToAddrClosedNames ∧ loadSysName ∉ bytesToAddrClosedNames ∧
      dynLinkName ∉ bytesToAddrClosedNames :=
  ⟨not_mem_leafNames.1, not_mem_leafNames.2.2.2.2.1, not_mem_leafNames.2.2.2.2.2⟩

theorem envelope_body (args : List (SourceValue F)) :
    ∀ types locals expr, W.prepare "Aggregation::aggr_assert_security_envelope" args =
      .ok (types, locals, expr) → AllIn (· ∈ leafNames) (sourceCalls types expr) :=
  body_of_check MultiStarkSource.Aggregate.Aggregation.aggr_assert_security_envelope.lookup
    (by decide +kernel) args

theorem find?_reverse_none {p : Call F → Bool} {l : List (Call F)}
    (h : ∀ c ∈ l, p c = false) : l.reverse.find? p = none :=
  List.find?_eq_none.2 fun c hc => by simp [h c (List.mem_reverse.1 hc)]

/-- **The external check** of `aggr_dynamic_link`, between its record and 64-byte good calls. -/
theorem ext_good {R : RepIface} (L : SliceLeaves R) {aV aA : Addr64}
    {dargs : List (SourceValue F)} {h0 : Heap F}
    {sidx slen vb va sys srest venv vvc voc : SourceValue F} {h m1 m2 m7 menv mvc moc : Heap F}
    {cs1 cs2 cs7 csE csV csO post : List (Call F)}
    (ev1 : ObsFn W "StarkIO::read_byte_stream" [.field 1, sidx, slen] h vb m1 cs1)
    (evA : ObsFn W "B2M16::bytes_to_addr" [vb] m1 va m2 cs2)
    (evS : ObsFn W "SystemDeserialize::read_system" [vb] m2 (.tuple [sys, srest]) m7 cs7)
    (ld : loadValue m7 srest =
      .ok (.construct MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>» "Nil" []))
    (evE : ObsFn W "Aggregation::aggr_assert_security_envelope" [sys] m7 venv menv csE)
    (evV : ObsFn W "Aggregation::aggr_verify_child" [sys, .field 0] menv vvc mvc csV)
    (evO : ObsFn W "Aggregation::aggr_only_claim" [vvc] mvc voc moc csO)
    (hb1 : FieldArgsBounded cs1 callBound) (hbV : FieldArgsBounded csV callBound)
    (hpost : Good64 R aV aA post) :
    Good64 R aV aA (⟨"Aggregation::aggr_dynamic_link", dargs, h0⟩ ::
      ⟨"StarkIO::read_byte_stream", [.field 1, sidx, slen], h⟩ :: (cs1 ++
      ⟨"B2M16::bytes_to_addr", [vb], m1⟩ :: (cs2 ++
      ⟨"SystemDeserialize::read_system", [vb], m2⟩ :: (cs7 ++
      ⟨"Aggregation::aggr_assert_security_envelope", [sys], m7⟩ :: (csE ++
      ⟨"Aggregation::aggr_verify_child", [sys, .field 0], menv⟩ :: (csV ++
      ⟨"Aggregation::aggr_only_claim", [vvc], mvc⟩ :: (csO ++ post))))))) := by
  obtain ⟨e1, l, -, hs⟩ := L.read_byte_stream ev1 hb1
  have hs2 := Aiur.Library.Bytes.repByteStream_heapMono₂ _ evA.heap_extends hs
  obtain ⟨e7, sysV', restV, rb, hv, hrb, himp⟩ := L.read_system evS.erase ⟨l, rfl, hs2⟩
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hv
  obtain ⟨rfl, rfl⟩ := hv
  obtain rfl := repBytes_nil hrb ld
  obtain ⟨hsys, hrs⟩ := himp rfl
  obtain ⟨-, cC, cB, cb, B, hC, hcb, hB, hbatch, hcok, hcrep, hbok, hvok, hasc, hvb, hinV⟩ :=
    verify_child_seg L evV hbV hsys (L.repSys_mono evE.heap_extends hrs)
  have hone := only_claim_ok evO hcrep
  have hinO : InnerSeg csO := InnerSeg.of_obs evO (by decide +kernel)
  have l1 := leaf_calls_mem (by decide +kernel) ev1
  have l2 : ∀ c ∈ cs2, c.name ∈ bytesToAddrClosedNames :=
    obs_calls_mem_of_closed bytesToAddrClosedNames_closed evA (by decide +kernel)
  have l7 := obs_calls_mem_of_body leafNames_closed evS (readSystem_body _)
  have lE := obs_calls_mem_of_body leafNames_closed evE (envelope_body _)
  have hsplit :
      (⟨"Aggregation::aggr_dynamic_link", dargs, h0⟩ ::
        ⟨"StarkIO::read_byte_stream", [.field 1, sidx, slen], h⟩ :: (cs1 ++
        ⟨"B2M16::bytes_to_addr", [vb], m1⟩ :: (cs2 ++
        ⟨"SystemDeserialize::read_system", [vb], m2⟩ :: (cs7 ++
        ⟨"Aggregation::aggr_assert_security_envelope", [sys], m7⟩ :: (csE ++
        ⟨"Aggregation::aggr_verify_child", [sys, .field 0], menv⟩ :: (csV ++
        ⟨"Aggregation::aggr_only_claim", [vvc], mvc⟩ :: (csO ++ post))))))) =
      (⟨"Aggregation::aggr_dynamic_link", dargs, h0⟩ ::
        ⟨"StarkIO::read_byte_stream", [.field 1, sidx, slen], h⟩ :: (cs1 ++
        ⟨"B2M16::bytes_to_addr", [vb], m1⟩ :: (cs2 ++
        ⟨"SystemDeserialize::read_system", [vb], m2⟩ :: (cs7 ++
        ⟨"Aggregation::aggr_assert_security_envelope", [sys], m7⟩ :: csE)))) ++
      ⟨"Aggregation::aggr_verify_child", [sys, .field 0], menv⟩ ::
        (csV ++ ⟨"Aggregation::aggr_only_claim", [vvc], mvc⟩ :: (csO ++ post)) := by
    simp [List.append_assoc]
  rw [hsplit]
  refine good64_of_split' (pre := ⟨"Aggregation::aggr_dynamic_link", dargs, h0⟩ ::
      ⟨"StarkIO::read_byte_stream", [.field 1, sidx, slen], h⟩ :: (cs1 ++
      ⟨"B2M16::bytes_to_addr", [vb], m1⟩ :: (cs2 ++
      ⟨"SystemDeserialize::read_system", [vb], m2⟩ :: (cs7 ++
      ⟨"Aggregation::aggr_assert_security_envelope", [sys], m7⟩ :: csE))))
    ?_ ?_ ?_
  · intro x hx
    simp only [List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | rfl | hx | rfl | hx | rfl | hx | rfl | hx
    · simp [avcName]
    · simp [avcName]
    · exact (ne_of_leaf (l1 x hx)).1
    · simp [avcName]
    · exact fun he => not_mem_bytesToAddrClosedNames.1 (he ▸ l2 x hx)
    · simp [avcName]
    · exact (ne_of_leaf (l7 x hx)).1
    · simp [avcName]
    · exact (ne_of_leaf (lE x hx)).1
  · exact hinV.good64.append (Good64.cons (by simp [avcName]) (hinO.good64.append hpost))
  · refine ⟨⟨"SystemDeserialize::read_system", [vb], m2⟩, cC, cB, l, cb, B, ?_,
      by simp [streamArg, streamBytes_of_stream hs2], ?_, hcb, ?_, hbatch,
      ⟨verifyBatchBytesCore_of_steps hsys hcok (L.roundtrip hbok) hvok hasc, hone, hsys, hbok,
        ⟨_, hvb⟩⟩, Or.inr (Or.inr ⟨⟨"Aggregation::aggr_dynamic_link", dargs, h0⟩, ?_, rfl⟩)⟩
    · rw [lastCall_split]
      have hE := find?_reverse_none (p := (·.name == readSystemName))
        fun c hc => by simpa using (ne_of_leaf (lE c hc)).2.1
      have h7 := find?_reverse_none (p := (·.name == readSystemName))
        fun c hc => by simpa using (ne_of_leaf (l7 c hc)).2.1
      simp only [List.reverse_append, List.reverse_cons, List.find?_append, List.find?_cons, hE, h7]
      simp [readSystemName]
    · rw [nextCall_split]
      exact find?_append_some hC
    · rw [nextCall_split]
      exact find?_append_some hB
    · rw [lastCall_split]
      have n1 := find?_reverse_none (p := fun c => c.name == loadSysName || c.name == dynLinkName)
        fun c hc => by simpa using ⟨(ne_of_leaf (l1 c hc)).2.2.2.2.1,
          (ne_of_leaf (l1 c hc)).2.2.2.2.2⟩
      have n2 := find?_reverse_none (p := fun c => c.name == loadSysName || c.name == dynLinkName)
        fun c hc => by
          simpa using ⟨fun he => not_mem_bytesToAddrClosedNames.2.1 (he ▸ l2 c hc),
            fun he => not_mem_bytesToAddrClosedNames.2.2 (he ▸ l2 c hc)⟩
      have n7 := find?_reverse_none (p := fun c => c.name == loadSysName || c.name == dynLinkName)
        fun c hc => by simpa using ⟨(ne_of_leaf (l7 c hc)).2.2.2.2.1,
          (ne_of_leaf (l7 c hc)).2.2.2.2.2⟩
      have nE := find?_reverse_none (p := fun c => c.name == loadSysName || c.name == dynLinkName)
        fun c hc => by simpa using ⟨(ne_of_leaf (lE c hc)).2.2.2.2.1,
          (ne_of_leaf (lE c hc)).2.2.2.2.2⟩
      simp only [List.reverse_append, List.reverse_cons, List.find?_append, List.find?_cons,
        n1, n2, n7, nE]
      simp [loadSysName, dynLinkName]

private theorem good64_of_fab_sub {R : RepIface} {aV aA : Addr64} {sub cs : List (Call F)}
    (hb : FieldArgsBounded cs callBound) (hsub : ∀ x ∈ sub, x ∈ cs)
    (h : FieldArgsBounded sub callBound → Good64 R aV aA sub) : Good64 R aV aA sub :=
  h (hb.mono hsub)

/-- **`Aggregation::aggr_dynamic_link`**: its record followed by its calls is 64-byte good. -/
theorem dynamic_link_good {R : RepIface} (L : SliceLeaves R) {aV aA : Addr64}
    {dv da vi ai ad od r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hdv : RepAddr64 h aV dv) (hda : RepAddr64 h aA da)
    (ob : ObsFn W "Aggregation::aggr_dynamic_link" [dv, da, vi, ai, ad, od] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Good64 R aV aA (⟨"Aggregation::aggr_dynamic_link", [dv, da, vi, ai, ad, od], h⟩ :: cs) := by
  cases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_dynamic_link».obs ob with
  | NoBridge =>
    subst cs
    exact ext_good L (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption)
      (hb.mono fun x hx => by simp [hx]) (hb.mono fun x hx => by simp [hx])
      (InnerSeg.good64 (by inner_seg))
  | SomeBridge =>
    subst cs
    refine ext_good L (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption)
      (hb.mono fun x hx => by simp [hx]) (hb.mono fun x hx => by simp [hx]) ?_
    refine good64_of_fab_sub hb
      (fun _ hx => List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_append_right _
              (List.mem_cons_of_mem _ (List.mem_append_right _
                (List.mem_cons_of_mem _ (List.mem_append_right _ hx))))))))))))
      fun hpost => ?_
    good_seg L, hpost

/-- info: 'Refine.Aggr.dynamic_link_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dynamic_link_good

end Refine.Aggr
