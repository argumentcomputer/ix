import IxCCAiur.Compression.Refine.Aggr.FixedHeaders
import IxCCAiur.Compression.Refine.Aggr.FixedMessages
import IxCCAiur.Compression.Refine.Aggr.FixedReadPins
import IxCCAiur.Compression.Refine.Aggr.FixedRangeEntry
import IxCCAiur.Compression.Refine.Aggr.Seg
import IxCCAiur.Compression.Refine.Range.Preamble
import Ix.Cert.MultiStarkSource.Obs.MAggrHint3

/-! # Decoding the pinned range preamble in the fixed aggregator -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace Refine.Aggr.FixedPreamble

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open StarkWire CompressWrapPure AggregatePure WireBridge
open Refine.Range (Preamble readCountLax readShardHeaderVecNLax readBatchMessageVecNLax
  readOpenedRoundNLax readPinnedLax readPreambleLax)
open MultiStarkSource.Aggregate.Obs
open MultiStarkSource.Transfer
open Refine.Aggregation
open private reachable from IxCCAiur.Compression.Refine.StarkVerifier.FixedSource

private def helpers := ["Aggregation::aggr_load_preamble"]

def check (s : Source F) : Bool :=
  sharedCalls s MultiStarkSource.Aggregate.source (helpers ++ reachable helpers)

theorem address {x y : SourceValue F} {h t : Heap F} {cs : List (Call F)}
    {a b : DigestBytes} (hx : RepAddr h a x) (hy : RepAddr h b y)
    (eq : ObsFn W "Bytes::address_eq" [x, y] h (.field 1) t cs) : a = b := by
  have one := (address_eq_refines hx hy eq).1
  apply (CompressWrapSpec.digestBytesEq_eq_one_iff _ _).mp
  apply (AggregateSpec.digestBytesEq_zero_or_one _ _).resolve_left
  intro zero
  rw [zero] at one
  exact one_ne_zero (Value.field.inj one)

private theorem count {s : ByteList} {p n rest : SourceValue F}
    {h t : Heap F} {cs : List (Call F)}
    (hs : RepBytes h s p)
    (ob : ObsFn W "ProofDeserialize::read_count" [p] h (.tuple [n, rest]) t cs) :
    (readCountLax s).ok = 1 ∧ n = natV (readCountLax s).val ∧
      Canon (readCountLax s).val ∧ RepBytes t (readCountLax s).rest rest := by
  obtain ⟨_, ok, _, eq, small, rep⟩ := ProofDeserialize.read_count_refines hs ob.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at eq
  obtain ⟨hn, rfl⟩ := eq
  exact ⟨ok, hn, lt_trans small (by decide), rep⟩

/-- The bytes are the entire preimage read by this call. All three
returned lists represent the fields of the same parsed preamble. -/
theorem result {s : Source F} {key d hv mv pv : SourceValue F} {addressBytes : DigestBytes}
    {h t : Heap F} {cs : List (Call F)}
    (ok : check s = true) (hd : RepAddr h addressBytes d)
    (ob : ObsFn s.world "Aggregation::aggr_load_preamble" [key, d, .field 1]
      h (.tuple [hv, mv, pv]) t cs)
    (bound : FieldArgsBounded cs callBound) :
    ∃ (l : List UInt8) (pre : Preamble), l.length ≤ 8 * callBound + 7 ∧
      bytesToAddr (ofBytes l) = addressBytes ∧ readPreambleLax 1 (ofBytes l) = some pre ∧
      RepShardHeaderList t pre.headers hv ∧ RepBatchMessageList t pre.messages mv ∧
      RepOpenedRound t pre.pinned pv := by
  have run := obs_of_sharedCalls ok (List.mem_append_left _ (by simp [helpers])) ob
  cases «Aggregation::aggr_load_preamble».obs run
  rename_i read hash compare eq nh rh nm rm segment stop values endHeap trace
  subst endHeap
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at values
  obtain ⟨rfl, rfl, rfl⟩ := values
  subst eq
  obtain ⟨e, l, len, stream⟩ := Refine.Outer.read_byte_stream_bounded read
    (bound.mono fun _ hx => by rw [trace]; simp [hx])
  obtain ⟨ex, addr⟩ := bytes_to_addr_refines stream (lt_of_le_of_lt len (by decide)) hash.erase
  have digest := address addr (hd.mono (e.trans ex)) compare
  have bs : RepBytes _ (ofBytes l) _ := ⟨l, rfl, stream⟩
  obtain ⟨okH, rfl, limH, tailH⟩ := count (bs.mono (ex.trans compare.heap_extends)) nh
  obtain ⟨hs, hv', afterH⟩ := FixedHeaders.result tailH limH rh
  obtain ⟨okM, rfl, limM, tailM⟩ := count afterH nm
  obtain ⟨ms, mv', afterM⟩ := FixedMessages.result tailM limM rm
  cases segment with
  | n0 =>
    rename_i zero _ _ _ _
    exact (one_ne_zero (Value.field.inj zero)).elim
  | n1 =>
    rename_i np rp _
    obtain ⟨okP, rfl, limP, tailP⟩ := count afterM np
    obtain ⟨ps, pv', afterP⟩ := FixedReadPins.result tailP limP rp
    have atEnd := repBytes_nil afterP stop
    have ep := np.heap_extends.trans rp.heap_extends
    have em := nm.heap_extends.trans (rm.heap_extends.trans ep)
    refine ⟨l, ⟨_, _, _⟩, len, digest, ?_, repShardHeaderList_mono em hv',
      repBatchMessageList_mono ep mv', pv'⟩
    simp [readPreambleLax, readPinnedLax, okH, hs, okM, ms, okP, ps, atEnd]

/-- info: 'Refine.Aggr.FixedPreamble.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms result

end Refine.Aggr.FixedPreamble
