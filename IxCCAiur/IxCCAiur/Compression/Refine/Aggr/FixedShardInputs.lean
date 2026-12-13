import IxCCAiur.Compression.Refine.Aggr.FixedExecution

/-! # Shard input bounds from a fixed-key batch execution -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Refine.Aggr.FixedShardInputs

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open StarkWire CompressWrapPure WireBridge WireBridge.FixedChild
open Refine.StarkVerifier Refine.Lenient

/-- The observed pin-shape check bounds the rows consumed by each shard,
and the Fiat–Shamir input has exactly 56 bytes. -/
theorem result {s : Source F} {kb cb : ByteArray} {tbl : FlatIxvmTables}
    {B : BatchProof} {cs : List (Call F)} {h t : Heap F}
    (checks : FixedExecution.programChecks s kb tbl = true) (valid : FixedChild.checkKey kb = true)
    (table : FixedChild.tableFor kb = some tbl) (read : FixedBatch.ReadFacts cb B)
    (facts : FixedBatch.TableFacts tbl B) (bound : FieldArgsBounded cs callBound)
    (samples : SampleBound 64 cs) (steps : FixedBatch.Steps s B h t cs) :
    byteListLen (challenge (sys kb) B).input = 56 ∧
    ∀ pins ∈ ProofDes.roundL B.pinned, pins.toL.length < 2 ^ 16 ∧
      ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17 := by
  simp only [FixedExecution.programChecks, FixedExecution.check, Bool.and_eq_true, beq_iff_eq] at checks
  obtain ⟨⟨⟨hk, budget⟩, _⟩, ⟨⟨⟨⟨⟨challengeOk, limbs⟩, prep⟩, loop⟩, rows⟩, _⟩⟩ := checks
  have pin : (FixedChild.sys kb).params.pinning = 1 := by
    simp only [FixedBudget.check, Bool.and_eq_true, beq_iff_eq] at budget
    exact budget.1.1.2
  obtain ⟨hv, mv, pv, nv, z, l, f, input, acc, out, m3, m4, m8, mu, m10, m11, m12, m13,
    _, _, _, _, _, _, _, _, hh, hm, _, hn, bounds, bud, widths, unseg, ch, _, _,
    _, _, _, _, _, _, subC, _⟩ := steps
  have xu := ((bounds.heap_extends.trans bud.heap_extends).trans widths.heap_extends).trans unseg.heap_extends
  replace hh := repShardHeaderList_mono xu hh
  replace hm := repBatchMessageList_mono xu hm
  replace hn := repOpenedRound_mono xu hn
  have wf : ProofDes.OpenedRoundWf ProofDes.countBound B.pinned := by
    rcases read.batch.2.2.2 with ⟨bad, _⟩ | ⟨_, good⟩
    · contradiction
    · exact good
  have one : FixedPinLoop.Shard s (sys kb).circuits (sys kb).prepIndices :=
    fun a n w sh => FixedPinRows.result rows a n w sh
  obtain ⟨_, size, _⟩ := FixedChallenge.transcript challengeOk valid table hk pin read facts
    (FixedLimbs.literal limbs) (fun a n p => (FixedPinLoop.result loop one a n wf p).2.2)
    (fun tl => (FixedLimbs.result limbs tl).2) (fun pc => FixedPrep.result prep pc)
    (bound.mono fun _ h => subC h) (samples.mono fun _ h => subC h) hh hm hn ch
  obtain ⟨_, _, _, _, _, _, _, _, _, _, shape, rfl, _, _, _, _⟩ :=
    FixedChallenge.Paths.«FixedIxvmKey::batch_challenges_fixed».obs (FixedLimbs.literal limbs)
      (FixedDispatch.lookup_of_match (Bool.and_eq_true_iff.mp challengeOk).1) ch
  have good := (FixedPinLoop.result loop one (repHeaders_of_rep hh) (repRound_iff_rep.2 hn) wf shape).2.2
  have len : (ProofDes.headersL B.headers).length ≤ 65536 := by
    rw [← StarkVerifier.shardHeaderListLen_eq]
    exact read.cap
  refine ⟨size, ?_⟩
  rw [StarkVerifier.roundL_toL]
  exact (pinsInputOk_of_pinsOk (S := sys kb) (readSystem_extra_ok hk).1 len good).2

/-- info: 'Refine.Aggr.FixedShardInputs.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms result

end Refine.Aggr.FixedShardInputs
