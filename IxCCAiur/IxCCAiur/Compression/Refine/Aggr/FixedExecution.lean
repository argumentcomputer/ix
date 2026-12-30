import IxCCAiur.Compression.Refine.Aggr.FixedPrep
import IxCCAiur.Compression.Refine.Aggr.FixedPinLoop
import IxCCAiur.Compression.Refine.Aggr.FixedPinRows
import IxCCAiur.Compression.Refine.Aggr.FixedShardLoop

/-! # Fixed child execution from an observed leaf dispatch

The fixed transcript and both list traversals are internal. The remaining
verifier obligation concerns individual, observed shard calls.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Refine.Aggr.FixedExecution

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open StarkWire CompressWrapPure AggregatePure WireBridge Refine.Lenient
open Refine.Aggr.B2M16 (Addr64 RepAddr64 b2m16Addr)
open Refine.EndToEnd.CompiledIxVMFixedGate (checkClaim)
open Ix.Cert.MultiStark.Pinned (verifyBatchBytesPinnedWeak)

def check (s : Source F) (tbl : FlatIxvmTables) (S : SysKey) : Bool :=
  FixedChallenge.check s && FixedLimbs.check s S.transcriptLimbs &&
  FixedPrep.check s (optCommitCap S.prepCommit) && FixedPinLoop.check s S.circuits &&
  FixedPinRows.check s tbl S.circuits S.prepIndices && FixedShardLoop.check s

def programChecks (s : Source F) (kb : ByteArray) (tbl : FlatIxvmTables) : Bool :=
  let parsed := readSystem (ofBytes kb.data.toList)
  parsed.ok == 1 && FixedBudget.check s tbl parsed.val && FixedPolicy.programChecks s tbl &&
    check s tbl parsed.val

theorem calls {s : Source F} {kb cb : ByteArray} {tbl : FlatIxvmTables}
    {B : BatchProof} {cs : List (Call F)}
    (checks : programChecks s kb tbl = true) (valid : FixedChild.checkKey kb = true)
    (table : FixedChild.tableFor kb = some tbl) (read : FixedBatch.ReadFacts cb B)
    (facts : FixedBatch.TableFacts tbl B) (bound : FieldArgsBounded cs callBound)
    (samples : SampleBound 64 cs) (leaf : FixedShardLoop.Leaf s kb B cs) :
    FixedBatch.TranscriptAndShards s kb B cs := by
  simp only [programChecks, check, Bool.and_eq_true, beq_iff_eq] at checks
  obtain ⟨⟨⟨hk, budget⟩, _⟩, ⟨⟨⟨⟨⟨challenge, limbs⟩, prep⟩, loop⟩, rows⟩, shards⟩⟩ := checks
  have pin : (FixedChild.sys kb).params.pinning = 1 := by
    simp only [FixedBudget.check, Bool.and_eq_true, beq_iff_eq] at budget
    exact budget.1.1.2
  refine ⟨?_, FixedShardLoop.shards shards read leaf⟩
  intro h t hv mv nv z l f input trace sub hh hm hn ob
  have wf : ProofDes.OpenedRoundWf ProofDes.countBound B.pinned := by
    rcases read.batch.2.2.2 with ⟨bad, _⟩ | ⟨_, good⟩
    · contradiction
    · exact good
  have one : FixedPinLoop.Shard s (FixedChild.sys kb).circuits (FixedChild.sys kb).prepIndices :=
    fun a n w sh => FixedPinRows.result rows a n w sh
  obtain ⟨accepted, _, hz, hl, hf, hi⟩ := FixedChallenge.transcript challenge valid table hk pin read facts
    (FixedLimbs.literal limbs) (fun a n p => (FixedPinLoop.result loop one a n wf p).2.2)
    (fun tl => (FixedLimbs.result limbs tl).2) (fun pc => FixedPrep.result prep pc)
    (bound.mono fun _ h => sub h) (samples.mono fun _ h => sub h) hh hm hn ob
  exact ⟨accepted, hz, hl, hf, hi⟩

/-- Recover a fixed verifier batch. A sampler bound, correctness of each
observed shard and the byte limit suffice to recover weak pinned verification. -/
theorem extract {s : Source F} {kb : ByteArray} {tbl : FlatIxvmTables}
    {d : Addr64} {idx : Nat} {key dv da ai ad out : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (checks : programChecks s kb tbl = true) (valid : FixedChild.checkKey kb = true)
    (table : FixedChild.tableFor kb = some tbl) (klen : kb.size < 2 ^ 40)
    (hdv : RepAddr64 h d dv) (index : Canon idx)
    (ob : ObsFn s.world "Aggregation::aggr_child_check_env_digest"
      [.field 0, key, dv, da, natV idx, ai, ad] h out h' cs)
    (bound : FieldArgsBounded cs callBound) :
    d = b2m16Addr kb.data.toList ∧
    ∃ (cb : ByteArray) (B : BatchProof) (c : U64List) (m t : Heap F) (vc : List (Call F)),
      FixedBatch.ReadFacts cb B ∧ checkClaim idx cb = true ∧
      CompressWrapPure.batchClaims B.headers = .cons c .nil ∧
      out = wordsV (aggrClaimDigest c 2) ∧ WordsCanon (aggrClaimDigest c 2) ∧
      FixedBatch.Steps s B m t vc ∧ vc ⊆ cs ∧ FieldArgsBounded vc callBound ∧
      FixedBatch.TableFacts tbl B ∧
      rowBudgetOk (FixedChild.sys kb) B.headers = 1 ∧
      (SampleBound 64 vc → FixedShardLoop.Leaf s kb B vc →
       ProofDes.szBatch 1 B < 2 ^ 40 →
       (FixedBatch.encoded B).size = ProofDes.szBatch 1 B ∧
       verifyBatchBytesPinnedWeak kb cb (FixedBatch.encoded B) = true) := by
  have upstream : FixedBudget.programChecks s kb tbl = true := (Bool.and_eq_true_iff.mp checks).1
  obtain ⟨pin, cb, B, c, m, t, vc, read, claim, same, eq, words, steps, sub, fields, facts, row, finish⟩ :=
    FixedBudget.extract upstream valid table klen hdv index ob bound
  exact ⟨pin, cb, B, c, m, t, vc, read, claim, same, eq, words, steps, sub, fields, facts, row,
    fun samples leaf => finish (calls checks valid table read facts fields samples leaf)⟩

/-- info: 'Refine.Aggr.FixedExecution.extract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extract

end Refine.Aggr.FixedExecution
