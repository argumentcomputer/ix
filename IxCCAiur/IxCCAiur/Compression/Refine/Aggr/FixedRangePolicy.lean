import IxCCAiur.Compression.Refine.Aggr.FixedLeafExecution
import IxCCAiur.Compression.Refine.Aggr.FixedRangeEntry
import IxCCAiur.Compression.Refine.Range.PreambleWf

/-! # Batch policy at the root of a fixed recursive range

The range root reads just the preamble. All charges and closure checks
are determined by that preamble and the populated fixed tables, so they
apply to every list of proofs recovered from the range children.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Refine.Aggr.FixedRangePolicy

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open MultiStarkSource.Aggregate.Obs.Names
open StarkWire CompressWrapPure WireBridge Refine.StarkVerifier
open Refine.ProofDes (headersL countBound)
open Refine.Range (Preamble readPreambleLax readPreambleLax_wf)
open FixedRangeEntry (Within)
open private transferLength from IxCCAiur.Compression.Refine.Aggr.FixedBatch

def batch (pre : Preamble) (proofs : ShardProofList) : BatchProof :=
  ⟨pre.headers, pre.messages, proofs, pre.pinned⟩

structure Policy (kb : ByteArray) (tbl : FlatIxvmTables) (pre : Preamble) : Prop where
  nonempty : shardHeaderListLen pre.headers ≠ 0
  count : shardHeaderListLen pre.headers ≤ 65536
  pairs : assertClosurePairs pre.messages u64Zero u64Zero 0 = 1
  table : ∀ proofs, FixedBatch.TableFacts tbl (batch pre proofs)
  budget : rowBudgetOk (FixedChild.sys kb) pre.headers = 1

theorem result {s : Source F} {kb : ByteArray} {tbl : FlatIxvmTables}
    {bytes : ByteList} {pre : Preamble} {headers messages lo hi n : SourceValue F}
    {c m1 m2 m3 m4 m5 m6 m7 m8 m9 : Heap F} {cs : List (Call F)}
    (checks : FixedVerifier.programChecks s kb tbl = true)
    (valid : FixedChild.checkKey kb = true) (table : FixedChild.tableFor kb = some tbl)
    (read : readPreambleLax 1 bytes = some pre)
    (hh : RepShardHeaderList c pre.headers headers) (hm : RepBatchMessageList c pre.messages messages)
    (len : Within s cs «Lists::length<ProofDeserialize::ShardHeader>» [headers] c n m1)
    (cnt : Within s cs "StarkVerifier::assert_shard_count_ok" [n] m1 (.field 1) m2)
    (bounds : Within s cs "FixedIxvmKey::assert_batch_bounds_fixed" [headers] m2 (.field 1) m3)
    (budget : Within s cs "FixedIxvmKey::assert_row_budget_fixed" [headers] m3 (.field 1) m4)
    (low : Within s cs "UInt64::to_field" [lo] m4 (.field 0) m5)
    (high : Within s cs "UInt64::to_field" [hi] m5 n m6)
    (pairs : Within s cs "StarkVerifier::assert_closure_pairs" [messages, .field 0, .field 0] m6 (.field 1) m7)
    (widths : Within s cs "FixedIxvmKey::assert_closure_widths_ok_fixed" [headers, messages] m7 (.field 1) m8)
    (_unseg : Within s cs "FixedIxvmKey::assert_unsegmented_rom_shards_ok_fixed" [headers] m8 (.field 1) m9) :
    n = natV (shardHeaderListLen pre.headers) ∧ Policy kb tbl pre := by
  simp only [FixedVerifier.programChecks, FixedExecution.programChecks, FixedPolicy.programChecks,
    Bool.and_eq_true, beq_iff_eq] at checks
  obtain ⟨⟨⟨⟨⟨sys, bud⟩, ⟨batchChecks, policy⟩⟩, _⟩, _⟩, _⟩ := checks
  simp only [FixedBatch.sourceChecks, Bool.and_eq_true, and_assoc] at batchChecks
  obtain ⟨_, _, _, shared, _, lengths, _⟩ := batchChecks
  obtain ⟨wfH, wfM, wfP⟩ := readPreambleLax_wf read
  obtain ⟨_, _, eLen⟩ := len
  obtain ⟨_, _, eCnt⟩ := cnt
  obtain ⟨_, _, eBnd⟩ := bounds
  obtain ⟨_, _, eBud⟩ := budget
  obtain ⟨_, _, eLo⟩ := low
  obtain ⟨_, _, eHi⟩ := high
  obtain ⟨_, _, ePr⟩ := pairs
  obtain ⟨_, _, eW⟩ := widths
  have headersRep := repHeaders_of_rep hh
  obtain ⟨rfl, rfl⟩ := lenHeaders_leaf RepHeader headersRep
    (transferLength lengths (by decide +kernel) eLen)
  obtain ⟨rfl, _, ne, cap⟩ := FixedSource.count shared eCnt
  have hp : p = 18446744069414584321 := rfl
  have hcb : countBound = 2 ^ 56 := rfl
  have hnB : (headersL pre.headers).length < countBound := wfH.1
  have hnp : (headersL pre.headers).length < p := by omega
  rw [val_natCast hnp] at ne cap
  have ext4 := eBnd.heap_extends.trans eBud.heap_extends
  have ext6 := ext4.trans (eLo.heap_extends.trans eHi.heap_extends)
  obtain ⟨rfl, _, hpairs⟩ := FixedSource.pairs shared
    (repMessages_mono ext6 (repMessages_iff_rep.2 hm)) ePr
  have ck := policy
  simp only [FixedPolicy.sourceChecks, Bool.and_eq_true, and_assoc] at ck
  obtain ⟨inputs, scan, rom, widthsOk, rowsOk, weight, bounded, _⟩ := ck
  have ok := FixedInputs.checked inputs
  have wc : FixedPolicy.check s tbl = true := by simp [FixedPolicy.check, ok, scan, rom, widthsOk]
  simp only [FixedLookup.check, Bool.and_eq_true] at ok
  have maps := ok.1.1.1.1.1
  obtain ⟨_, _, _, _, scanOb, _, _, _, finish⟩ := FixedWidths.result widthsOk
    (repShardHeaderList_mono ext6 hh) (repBatchMessageList_mono ext6 hm) wfM.1 eW
  obtain ⟨_, passed, count⟩ := finish _
    (FixedRom.widths rom (FixedMaps.count maps) (FixedPolicy.rows wc) scanOb)
  obtain ⟨_, k, found, _, keychecks⟩ := FixedChild.checkKey_spec.mp valid
  rw [table] at found
  cases found
  have keyFacts := keychecks
  simp only [FixedChild.keyChecks, Bool.and_eq_true] at keyFacts
  obtain ⟨ws, hw⟩ := fixedRowWeightsWithRom_of_cover keyFacts.1.1.1.2
  have facts : ∀ proofs, FixedBatch.TableFacts tbl (batch pre proofs) := by
    intro proofs
    refine ⟨⟨ws, hw, FixedRows.rows rowsOk shared keychecks hw headersRep eBnd ?_⟩,
      (show (assertClosureWidthsLoop pre.messages (fixedRomWidths tbl) 0).fst ≠ 0 by simp [passed]), count⟩
    intro a b wv calls _ ob
    obtain ⟨ws', eq, rep⟩ := FixedWeights.weights weight bounded
      (FixedMaps.count maps) (FixedPolicy.weights policy) ob
    rw [hw] at eq
    cases eq
    exact rep
  have good : ProofDes.BatchProofOk 1 (batch pre .nil) :=
    ⟨wfH, wfM, ⟨by change 0 < countBound; decide, by simp [batch, ProofDes.proofsL]⟩, wfP⟩
  refine ⟨?_, ?_, ?_, hpairs, facts, ?_⟩
  · rw [StarkVerifier.shardHeaderListLen_eq]
  · rwa [StarkVerifier.shardHeaderListLen_eq]
  · rwa [StarkVerifier.shardHeaderListLen_eq]
  exact FixedBudget.result (kb := kb) (B := batch pre .nil) bud maps valid table sys good (facts .nil)
    (repShardHeaderList_mono eBnd.heap_extends hh) eBud

/-- info: 'Refine.Aggr.FixedRangePolicy.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms result

end Refine.Aggr.FixedRangePolicy
