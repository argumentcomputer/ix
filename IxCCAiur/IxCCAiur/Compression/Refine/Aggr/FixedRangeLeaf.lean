import IxCCAiur.Compression.Refine.Aggr.FixedBatchSize
import IxCCAiur.Compression.Refine.Aggr.FixedInterval
import IxCCAiur.Compression.Refine.Aggr.FixedLeafSlice
import IxCCAiur.Compression.Refine.Aggr.FixedPreamble
import IxCCAiur.Compression.Refine.Aggr.FixedRangeChallenge
import IxCCAiur.Compression.Refine.Range.Assembly64
import IxCCAiur.Compression.Refine.ProofDes.RoundTrip

/-! # The verified leaf of a fixed 64-byte `B2M16` aggregation range

Recover the public statement and preamble before using any checks
inherited from the root. Those checks and the upper endpoint bound
then suffice to recover the shard proofs accepted by this leaf. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace Refine.Aggr.FixedRangeLeaf

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open StarkWire CompressWrapPure AggregatePure WireBridge
open Refine.Lenient (SampleBound)
open Refine.Range (Preamble LeafOk64 readPreambleLax rangeLo64 rangeHi64)
open Refine.Aggr.B2M16 (Addr64 b2m16Addr b2m16BytesToAddr b2m16BytesToAddr_ofBytes
  b2m16KeyDigest_canon b2m16KeyDigest_ofBytes b2m16StmtDigest parseRange64 parseRange64_valid)
open Refine.ProofDes (proofsL szProofs countBound)
open FixedRangeEntry (Within)
open private sizeShardProofsBody from IxCCAiur.Compression.Refine.Aggr.FixedBatchSize

def check (s : Source F) : Bool :=
  FixedPreamble.check s && FixedLeafSlice.check s && FixedInterval.check s

/-- The serialized proof list includes the count consumed at the starting cursor. -/
def proofBytes (P : ShardProofList) : ByteList :=
  encodeCountOnto (shardProofListLen P) (encodeShardProofsBodyOnto P .nil)

theorem proofBytes_length (P : ShardProofList) :
    byteListLen (proofBytes P) = szProofs P := by
  simp only [proofBytes, Refine.Wire.byteListLen_encodeCountOnto, sizeShardProofsBody,
    byteListLen, Nat.add_zero, szProofs]

/-- Exact source calls and the field endpoint for the extracted proof bytes.
The serialized length here is cast to the field, as in the source addition. -/
def Cursor (s : Source F) (cs : List (Call F)) (start : Nat) (P : ShardProofList) : Prop :=
  readCount (proofBytes P) = ⟨1, (proofsL P).length, encodeShardProofsBodyOnto P .nil⟩ ∧
  ∃ (idx len : F) (h t : Heap F) (hs ps input z l f total : SourceValue F),
    len = (byteListLen (proofBytes P) : F) ∧
    (szProofs P < 2 ^ 40 → len.val = szProofs P) ∧
    Within s cs "ProofDeserialize::read_count_at" [.field idx]
      h (.tuple [natV (proofsL P).length, .field (idx + 8)]) h ∧
    Within s cs "Aggregation::aggr_verify_range_fixed"
      [hs, ps, .field (idx + 8), natV start, natV (proofsL P).length, input, z, l, f,
        .tuple [.field 0, .field 0, .field 0]]
      h (.tuple [total, .field (idx + len)]) t

def Evidence (kb : ByteArray) (tbl : FlatIxvmTables) (vk : Addr64) (od : Digest32Words)
    (out pb : ByteList) (pre : Preamble) : Prop :=
  od = b2m16StmtDigest out ∧ (parseRange64 out).ok = 1 ∧
  b2m16BytesToAddr pb = (parseRange64 out).batchDigest ∧ readPreambleLax 1 pb = some pre ∧
  rangeLo64 (parseRange64 out) ≤ rangeHi64 (parseRange64 out) ∧
  (FixedRangeChallenge.Inputs tbl pre → rangeHi64 (parseRange64 out) ≤ 65536 →
    ∃ P, LeafOk64 vk ⟨ofBytes kb.data.toList, pb, out, pre, P⟩)

def Result (kb : ByteArray) (tbl : FlatIxvmTables) (vk : Addr64) (od : Digest32Words) : Prop :=
  vk = b2m16Addr kb.data.toList ∧
    ∃ out pb pre, Evidence kb tbl vk od out pb pre

variable {s : Source F} {kb : ByteArray} {tbl : FlatIxvmTables}
  {cs : List (Call F)} {t : Heap F}

/-- The two bounds inherited from the range tree are needed only at the
point of verifying the reconstructed proofs. The ordering is already
enforced by the observed endpoint comparison. -/
theorem verify {out pb : ByteList} {pre : Preamble} {b c : Heap F}
    {hv mv pv z l f input : SourceValue F}
    (code : check s = true) (program : FixedVerifier.programChecks s kb tbl = true)
    (valid : FixedChild.checkKey kb = true) (table : FixedChild.tableFor kb = some tbl)
    (stmt : (parseRange64 out).ok = 1)
    (addr : b2m16BytesToAddr pb = (parseRange64 out).batchDigest)
    (parsed : readPreambleLax 1 pb = some pre)
    (hh : Refine.RepShardHeaderList b pre.headers hv)
    (hm : Refine.RepBatchMessageList b pre.messages mv)
    (hp : Refine.RepOpenedRound b pre.pinned pv)
    (challenge : Within s cs "FixedIxvmKey::batch_challenges_fixed" [hv, mv, pv] b
      (.tuple [z, l, f, input]) c)
    (slice : FixedLeafSlice.Calls s cs (u64V (parseRange64 out).lo)
      (u64V (parseRange64 out).hi) (extV (parseRange64 out).residual)
      hv pv z l f input c t)
    (bound : FieldArgsBounded cs callBound) (samples : SampleBound 64 cs) :
    rangeLo64 (parseRange64 out) ≤ rangeHi64 (parseRange64 out) ∧
    (FixedRangeChallenge.Inputs tbl pre → rangeHi64 (parseRange64 out) ≤ 65536 →
      ∃ P, LeafOk64 (b2m16Addr kb.data.toList) ⟨ofBytes kb.data.toList, pb, out, pre, P⟩ ∧
        Cursor s cs (rangeLo64 (parseRange64 out)) P) := by
  simp only [check, Bool.and_eq_true] at code
  obtain ⟨_, chSub, ch⟩ := challenge
  obtain ⟨lo, hi, _, _⟩ := parseRange64_valid stmt
  obtain ⟨_, ordered, _, _, _, idx, len, hs, ps, total, m, headers, pins, read, interval, eq⟩ :=
    FixedLeafSlice.result code.1.2 lo hi (repShardHeaderList_mono ch.heap_extends hh)
      (repOpenedRound_mono ch.heap_extends hp) slice
  refine ⟨ordered, ?_⟩
  intro data cap
  unfold rangeHi64 at cap
  obtain ⟨bch, size, hz, hl, hf, inputRep, small⟩ :=
    FixedRangeChallenge.result program valid table data hh hm hp ch
      (bound.mono chSub) (samples.mono fun _ hx => chSub hx)
  have wfH := data.read.headers.2
  have wfP := data.pins.2
  obtain ⟨ds, sub, ob⟩ := interval
  obtain ⟨P, value, plen, wf, _, _, ret, accepted, residual⟩ :=
    FixedInterval.result code.2 program (by omega) headers
      (by rw [FixedLeafSlice.headers_drop]; exact fun x hx => wfH x (List.mem_of_mem_drop hx))
      pins (by rw [FixedLeafSlice.pins_drop]; exact fun x hx => wfP x (List.mem_of_mem_drop hx))
      (by rw [FixedLeafSlice.pins_drop]; exact fun x hx => small x (List.mem_of_mem_drop hx))
      inputRep (by rw [size]; decide)
      (StarkVerifier.repExt_iff_rep.1 hz) (StarkVerifier.repExt_iff_rep.1 hl)
      (StarkVerifier.repExt_iff_rep.1 hf) (Refine.Pcs.repExt_zero c) ob
      (bound.mono sub) (samples.mono fun _ hx => sub hx)
  obtain ⟨same, used⟩ := FixedLeafSlice.byteCount ret
  subst value
  have checks := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp program).1).1
  simp only [FixedExecution.programChecks, Bool.and_eq_true, beq_iff_eq] at checks
  have pin : (FixedChild.sys kb).params.pinning = 1 := by
    have budget := checks.1.1.2
    simp only [FixedBudget.check, Bool.and_eq_true, beq_iff_eq] at budget
    exact budget.1.1.2
  refine ⟨P, ⟨b2m16BytesToAddr_ofBytes kb.data.toList, checks.1.1.1, stmt, addr, ?_, bch, ordered,
    accepted, eq _ residual, ⟨?_, wf⟩⟩, ?_⟩
  · change readPreambleLax (FixedChild.sys kb).params.pinning pb = some pre
    rw [pin, parsed]
  · rw [plen]
    unfold countBound
    omega
  · change len = (szProofs P : F) at used
    refine ⟨?_, idx, len, c, m, hs, ps, input, z, l, f, total, ?_, ?_, ?_, ?_⟩
    · rw [proofBytes, ← ProofDes.shardProofListLen_eq]
      apply Refine.Wire.readCount_onto
      · rw [ProofDes.shardProofListLen_eq, plen]
        omega
      · exact Refine.Wire.len_proofsBody P .nil
    · rw [proofBytes_length, used]
    · intro smallBytes
      rw [used]
      exact ZMod.val_natCast_of_lt (lt_trans smallBytes (by decide))
    · rw [plen]
      exact read
    · rw [plen]
      exact ⟨ds, sub, ob⟩

theorem result {vk : Addr64} {od : Digest32Words} {r : SourceValue F}
    (code : check s = true) (program : FixedVerifier.programChecks s kb tbl = true)
    (valid : FixedChild.checkKey kb = true) (table : FixedChild.tableFor kb = some tbl)
    (canon : WordsCanon od)
    (run : FixedRangeEntry.Leaf s vk (b2m16Addr kb.data.toList) (wordsV od) r t cs)
    (bound : FieldArgsBounded cs callBound) (samples : SampleBound 64 cs) :
    Result kb tbl vk od := by
  obtain ⟨key, _, a, b, c, d, lo, hi, res, hv, mv, pv, z, l, f, input, statement,
    load, challenge, slice⟩ := run
  obtain ⟨bs, _, digest, parsed, _, fields, address⟩ := statement
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at fields
  obtain ⟨rfl, rfl, rfl, rfl⟩ := fields
  obtain ⟨_, sub, load⟩ := load
  have preamble := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp code).1).1
  obtain ⟨bytes, pre, _, addr, read, hh, hm, hp⟩ :=
    FixedPreamble.result preamble address load (bound.mono sub)
  obtain ⟨ordered, finish⟩ := verify code program valid table parsed addr read hh hm hp
    challenge slice bound samples
  refine ⟨key, ofBytes bs, ofBytes bytes, pre,
    by simpa only [b2m16KeyDigest_ofBytes] using wordsV_inj canon (b2m16KeyDigest_canon bs) digest,
    parsed, addr, read, ordered, ?_⟩
  intro data cap
  obtain ⟨P, ok, _⟩ := finish data cap
  rw [key]
  exact ⟨P, ok⟩

/-- info: 'Refine.Aggr.FixedRangeLeaf.verify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify

/-- info: 'Refine.Aggr.FixedRangeLeaf.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms result

end Refine.Aggr.FixedRangeLeaf
