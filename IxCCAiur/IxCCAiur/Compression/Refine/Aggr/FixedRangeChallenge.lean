import IxCCAiur.Compression.Refine.Aggr.FixedLeafExecution
import IxCCAiur.Compression.Refine.Range.PreambleWf
import IxCCAiur.Compression.Refine.Range.Assembly

/-! # Fixed transcript reconstruction from the common range preamble

Only the decoded preamble and the root's policy checks are used here.
The proof list is independent of all challenges.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace Refine.Aggr.FixedRangeChallenge

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open StarkWire CompressWrapPure WireBridge WireBridge.FixedChild
open Refine.StarkVerifier Refine.Lenient
open Refine.Range (Preamble bchOf)

def batch (pre : Preamble) : BatchProof := ⟨pre.headers, pre.messages, .nil, pre.pinned⟩

structure Inputs (tbl : FlatIxvmTables) (pre : Preamble) : Prop where
  read : FixedChallenge.PreambleFacts (batch pre)
  facts : FixedBatch.TableFacts tbl (batch pre)
  pins : ProofDes.OpenedRoundWf ProofDes.countBound pre.pinned

theorem result {s : Source F} {kb : ByteArray} {tbl : FlatIxvmTables}
    {pre : Preamble} {cs : List (Call F)} {h t : Heap F}
    {hv mv nv z l f input : SourceValue F}
    (program : FixedVerifier.programChecks s kb tbl = true)
    (valid : FixedChild.checkKey kb = true) (table : FixedChild.tableFor kb = some tbl)
    (data : Inputs tbl pre)
    (hh : Refine.RepShardHeaderList h pre.headers hv)
    (hm : Refine.RepBatchMessageList h pre.messages mv)
    (hn : Refine.RepOpenedRound h pre.pinned nv)
    (ch : ObsFn s.world "FixedIxvmKey::batch_challenges_fixed" [hv, mv, nv] h
      (.tuple [z, l, f, input]) t cs)
    (bound : FieldArgsBounded cs callBound) (samples : SampleBound 64 cs) :
    let out := bchOf (sys kb) pre
    out.ok = 1 ∧ byteListLen out.input = 56 ∧
    StarkVerifier.RepExt t out.z0 z ∧ StarkVerifier.RepExt t out.lch l ∧
    StarkVerifier.RepExt t out.fch f ∧ RepBytes t out.input input ∧
    ∀ pins ∈ ProofDes.roundL pre.pinned, pins.toL.length < 2 ^ 16 ∧
      ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17 := by
  let B := batch pre
  obtain ⟨read, facts, wf⟩ := data
  have checks := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp program).1).1
  simp only [FixedExecution.programChecks, FixedExecution.check, Bool.and_eq_true, beq_iff_eq] at checks
  obtain ⟨⟨⟨hk, budget⟩, _⟩, ⟨⟨⟨⟨⟨challengeOk, limbs⟩, prep⟩, loop⟩, rows⟩, _⟩⟩ := checks
  have pin : (FixedChild.sys kb).params.pinning = 1 := by
    simp only [FixedBudget.check, Bool.and_eq_true, beq_iff_eq] at budget
    exact budget.1.1.2
  have one : FixedPinLoop.Shard s (sys kb).circuits (sys kb).prepIndices :=
    fun a n w sh => FixedPinRows.result rows a n w sh
  obtain ⟨accepted, size, hz, hl, hf, hi⟩ := FixedChallenge.preamble challengeOk valid table hk pin read facts
    (FixedLimbs.literal limbs) (fun a n p => (FixedPinLoop.result loop one a n wf p).2.2)
    (fun tl => (FixedLimbs.result limbs tl).2) (fun pc => FixedPrep.result prep pc)
    bound samples hh hm hn ch
  obtain ⟨_, _, _, _, _, _, _, _, _, _, shape, rfl, _, _, _, _⟩ :=
    FixedChallenge.Paths.«FixedIxvmKey::batch_challenges_fixed».obs (FixedLimbs.literal limbs)
      (FixedDispatch.lookup_of_match (Bool.and_eq_true_iff.mp challengeOk).1) ch
  have good := (FixedPinLoop.result loop one (repHeaders_of_rep hh) (repRound_iff_rep.2 hn) wf shape).2.2
  have len : (ProofDes.headersL B.headers).length ≤ 65536 := by
    rw [← StarkVerifier.shardHeaderListLen_eq]
    exact read.cap
  refine ⟨accepted, size, hz, hl, hf, hi, ?_⟩
  rw [StarkVerifier.roundL_toL]
  exact (pinsInputOk_of_pinsOk (S := sys kb) (readSystem_extra_ok hk).1 len good).2

/-- info: 'Refine.Aggr.FixedRangeChallenge.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms result

end Refine.Aggr.FixedRangeChallenge
