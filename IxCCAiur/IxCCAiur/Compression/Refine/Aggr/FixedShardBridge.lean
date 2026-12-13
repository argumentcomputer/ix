import IxCCAiur.Compression.Refine.Aggr.FixedShard
import IxCCAiur.Compression.Refine.Aggr.FixedShardInputs

/-! # From a fixed child call to pinned verification with a local out-of-domain check -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Refine.Aggr.FixedVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open StarkWire CompressWrapPure AggregatePure WireBridge Refine.Lenient
open Refine.EndToEnd.CompiledIxVMFixedGate (checkClaim)
open Ix.Cert.MultiStark.Pinned (verifyBatchBytesPinnedWeak)

open Refine.StarkVerifier

theorem shards {s : Source F} {kb cb : ByteArray} {tbl : FlatIxvmTables}
    {B : BatchProof} {cs : List (Call F)} {h t : Heap F}
    (batch : FixedExecution.programChecks s kb tbl = true)
    (shard : FixedShard.check s tbl (FixedChild.sys kb) = true) (valid : FixedChild.checkKey kb = true)
    (table : FixedChild.tableFor kb = some tbl) (read : FixedBatch.ReadFacts cb B)
    (facts : FixedBatch.TableFacts tbl B) (bound : FieldArgsBounded cs callBound)
    (samples : SampleBound 64 cs) (steps : FixedBatch.Steps s B h t cs)
    (ood : FixedShard.Ood s (FixedChild.sys kb)) :
    FixedShardLoop.Leaf s kb B cs := by
  obtain ⟨input, small⟩ := FixedShardInputs.result batch valid table read facts bound samples steps
  simp only [FixedExecution.programChecks, Bool.and_eq_true, beq_iff_eq] at batch
  obtain ⟨sysOk, keyOk, widths, -⟩ := readSystem_extra_ok batch.1.1.1
  intro hd i q pins hv pv iv zv lv fv nv out m n trace _ sub index mem
    header wh proof wq hi hz hl hf hn wn ob
  obtain ⟨_, ok, last⟩ := FixedShard.result shard ood sysOk keyOk widths header wh (by omega : i < 2 ^ 32)
    proof wq hi (by rw [input]; decide) (repExt_iff_rep.1 hl) (repExt_iff_rep.1 hf) (repExt_iff_rep.1 hz)
    hn wn (fun _ => small pins mem) ob (bound.mono fun _ h => sub h) (samples.mono fun _ h => sub h)
  rw [verifyShardWithFloorF_64] at ok last
  exact ⟨ok, repExt_iff_rep.2 last⟩

/-- info: 'Refine.Aggr.FixedVerifier.shards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shards

end Refine.Aggr.FixedVerifier
