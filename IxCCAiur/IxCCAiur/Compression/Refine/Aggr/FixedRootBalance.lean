import IxCCAiur.Compression.Refine.Aggr.FixedRangeEntry
import IxCCAiur.Compression.Refine.Aggr.FixedLeafExecution

/-! # Balance at the fixed 64-byte `B2M16` aggregation range root

The root adds closure messages to the residual parsed from the recursive
child. Its zero check establishes balance for that same residual and the
two challenges obtained from the preamble. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.Aggr.FixedRootBalance

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open StarkWire CompressWrapPure AggregatePure Refine.StarkVerifier
open Refine.Aggr.B2M16 (parseRange64)
open FixedRangeEntry (Within)

private theorem residual_ok {bs : ByteList} (parsed : (parseRange64 bs).ok = 1) :
    ExtOk (parseRange64 bs).residual := by
  revert parsed
  unfold parseRange64
  dsimp only
  split
  · simp
  · split
    · simp
    · iterate 5 (split; · simp)
      split
      · simp
      · split
        · simp
        · intro _
          exact ⟨glValBytes_lt _, glValBytes_lt _, glValBytes_lt _⟩

theorem result {s : Source F} {kb : ByteArray} {tbl : FlatIxvmTables}
    {bs : ByteList} {M : BatchMessageList} {lch fch : ExtGl}
    {messages lv fv acc : SourceValue F} {m10 m11 m12 : Heap F} {cs : List (Call F)}
    (checks : FixedVerifier.programChecks s kb tbl = true)
    (parsed : (parseRange64 bs).ok = 1)
    (hm : Refine.RepBatchMessageList m10 M messages)
    (hl : StarkVerifier.RepExt m10 lch lv) (hf : StarkVerifier.RepExt m10 fch fv)
    (msgs : Within s cs "StarkVerifier::messages_acc"
      [extV (parseRange64 bs).residual, messages, lv, fv] m10 acc m11)
    (zero : Within s cs "StarkVerifier::ext_is_zero" [acc] m11 (.field 1) m12) :
    (messagesAcc (parseRange64 bs).residual M lch fch).ok = 1 ∧
    extIsZero (messagesAcc (parseRange64 bs).residual M lch fch).lastAcc = 1 := by
  simp only [FixedVerifier.programChecks, FixedExecution.programChecks,
    FixedPolicy.programChecks, FixedBatch.sourceChecks, Bool.and_eq_true] at checks
  obtain ⟨⟨⟨⟨_, ⟨source, _⟩⟩, _⟩, _⟩, _⟩ := checks
  obtain ⟨⟨⟨⟨_, shared⟩, _⟩, _⟩, _⟩ := source
  obtain ⟨_, _, msgs⟩ := msgs
  obtain ⟨_, _, zero⟩ := zero
  rw [hl.1, hf.1] at msgs
  obtain ⟨rfl, ok, eq, good⟩ := messages_acc_refines M (residual_ok parsed) hl.2 hf.2
    (repMessages_iff_rep.2 hm) (FixedSource.transfer shared (by decide +kernel) msgs)
  obtain ⟨_, value⟩ := ext_is_zero_refines ⟨eq, good⟩
    (FixedSource.transfer shared (by decide +kernel) zero)
  refine ⟨ok, ?_⟩
  rcases extIsZero_bit (messagesAcc (parseRange64 bs).residual M lch fch).lastAcc with e | e
  · rw [e] at value
    simp [natV] at value
  · exact e

/-- info: 'Refine.Aggr.FixedRootBalance.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms result

end Refine.Aggr.FixedRootBalance
