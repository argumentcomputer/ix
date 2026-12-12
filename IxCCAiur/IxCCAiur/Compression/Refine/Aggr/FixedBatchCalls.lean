import IxCCAiur.Compression.Refine.Aggr.FixedBatchExtract

/-! # Recovering the two shared accumulator checks of a fixed batch -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Refine.Aggr.FixedBatch

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open StarkWire CompressWrapPure WireBridge Refine.Lenient Refine.StarkVerifier
open WireBridge.FixedChild

/-- Transcript and shard calls of the fixed verifier. Each applies
only to observed calls within the actual trace on represented inputs. -/
structure TranscriptAndShards (s : Source F) (kb : ByteArray) (B : BatchProof)
    (cs : List (Call F)) : Prop where
  transcript : ∀ {h t hv mv nv z l f input calls}, calls ⊆ cs →
    Refine.RepShardHeaderList h B.headers hv → Refine.RepBatchMessageList h B.messages mv →
    Refine.RepOpenedRound h B.pinned nv →
    ObsFn s.world "FixedIxvmKey::batch_challenges_fixed" [hv, mv, nv] h
      (.tuple [z, l, f, input]) t calls →
    (challenge (sys kb) B).ok = 1 ∧ StarkVerifier.RepExt t (challenge (sys kb) B).z0 z ∧
    StarkVerifier.RepExt t (challenge (sys kb) B).lch l ∧
    StarkVerifier.RepExt t (challenge (sys kb) B).fch f ∧
    RepBytes t (challenge (sys kb) B).input input
  shards : ∀ {h t hv pv nv input z l f acc out calls}, calls ⊆ cs →
    Refine.RepShardHeaderList h B.headers hv → Refine.RepProofList h B.proofs pv →
    Refine.RepOpenedRound h B.pinned nv → RepBytes h (challenge (sys kb) B).input input →
    StarkVerifier.RepExt h (challenge (sys kb) B).z0 z →
    StarkVerifier.RepExt h (challenge (sys kb) B).lch l →
    StarkVerifier.RepExt h (challenge (sys kb) B).fch f →
    StarkVerifier.RepExt h (initial (sys kb) B).lastAcc acc →
    ObsFn s.world "FixedIxvmKey::verify_shards_fixed"
      [hv, pv, nv, .field 0, input, z, l, f, acc] h out t calls →
    (total (sys kb) B).ok = 1 ∧ StarkVerifier.RepExt t (total (sys kb) B).lastAcc out

/-- Refinements for the original batch calculation lemma. The row
budget is discharged independently by the fixed budget proof. -/
structure FixedCalls (s : Source F) (kb : ByteArray) (B : BatchProof)
    (cs : List (Call F)) : Prop extends TranscriptAndShards s kb B cs where
  budget : ∀ {h t hv calls}, calls ⊆ cs → Refine.RepShardHeaderList h B.headers hv →
    ObsFn s.world "FixedIxvmKey::assert_row_budget_fixed" [hv] h (.field 1) t calls →
    rowBudgetOk (sys kb) B.headers = 1

/-- The shared message accumulator and final zero test follow from the
execution trace. The three fixed calls still need refinement to complete `Calculations`. -/
theorem calculations {s : Source F} {kb : ByteArray} {B : BatchProof}
    {h t : Heap F} {cs : List (Call F)} (steps : Steps s B h t cs)
    (fixed : FixedCalls s kb B cs) : Calculations kb B := by
  obtain ⟨hv, mv, pv, nv, z, l, f, input, acc, out, m3, m4, m8, mu, m10, m11, m12, m13,
    _, _, _, _, _, _, _, _, hh, hm, hp, hn, bounds, budget, widths, unseg, ch, msgs, shards,
    zero, _, _, subB, _, _, subC, _, subS, _⟩ := steps
  have x3 := bounds.heap_extends
  have bud := fixed.budget subB (repShardHeaderList_mono x3 hh) budget
  have xu := ((x3.trans budget.heap_extends).trans widths.heap_extends).trans unseg.heap_extends
  obtain ⟨ok, hz, hl, hf, hi⟩ := fixed.transcript subC (repShardHeaderList_mono xu hh)
    (repBatchMessageList_mono xu hm) (repOpenedRound_mono xu hn) ch
  have x10 := xu.trans ch.heap_extends
  have rep := repMessages_mono x10 (repMessages_iff_rep.2 hm)
  rw [← extV_extZero, hl.1, hf.1] at msgs
  obtain ⟨rfl, init, eq, good⟩ := messages_acc_refines B.messages extOk_zero hl.2 hf.2 rep msgs
  obtain ⟨accepted, last⟩ := fixed.shards subS (repShardHeaderList_mono x10 hh)
    (repProofList_mono x10 hp) (repOpenedRound_mono x10 hn) hi hz hl hf ⟨eq, good⟩ shards
  obtain ⟨_, value⟩ := extIsZero_leaf last zero
  refine ⟨bud, ok, init, accepted, ?_⟩
  rcases extIsZero_bit (total (sys kb) B).lastAcc with e | e
  · rw [e] at value
    simp [natV] at value
  · exact e

/-- info: 'Refine.Aggr.FixedBatch.calculations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms calculations

end Refine.Aggr.FixedBatch
