import IxCCAiur.Compression.Refine.Aggr.FixedParentRisk
import IxCCAiur.Compression.Refine.Aggr.FixedRangeLeaf
import IxCCAiur.Compression.Refine.Aggr.FixedRangeRoot

/-! # Range evidence from a fixed 64-byte `B2M16` parent execution

Recover the branch selected by the controller and the checks on its actual
statement preimages. A leaf's interval is checked against the common
preamble once the enclosing root provides the bounds and transcript inputs. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace Refine.Aggr.FixedRangeExecution

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open StarkWire CompressWrapPure AggregatePure WireBridge Refine.Lenient
open Refine.Aggr.B2M16 (RepAddr64 AllowedParams64 allowedV64 allowedA64
  b2m16KeyDigest b2m16StmtDigest)
open FixedAllowed (params indexAt)
open Refine.Range (JoinNode JoinOk64)
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp

def check (s : Source F) : Bool :=
  FixedParent.check s && FixedJoin.check s && FixedRangeLeaf.check s

def Result (kb : ByteArray) (tbl : FlatIxvmTables) (ap : AllowedParams64)
    (ad od : Digest32Words) : Nat → Prop
  | 10 => FixedRangeLeaf.Result kb tbl ap.ixvmVkAddr od
  | 11 => ∃ j : JoinNode, od = b2m16StmtDigest j.outBytes ∧
      FixedParent.Child kb ap ad true (b2m16StmtDigest j.leftBytes) ∧
      FixedParent.Child kb ap ad true (b2m16StmtDigest j.rightBytes) ∧
      JoinOk64 j j.leftBytes j.rightBytes
  | 12 => FixedRangeRoot.Result kb tbl ap ad od
  | _ => False

def Observed (s : Source F) (kb : ByteArray) (tbl : FlatIxvmTables) (ad od : Digest32Words)
    (r : SourceValue F) (t : Heap F) (cs : List (Call F)) : Prop :=
    ∃ blob : List UInt8, blob.length = 144 ∧ ad = b2m16KeyDigest blob ∧
      Canon (indexAt blob 64) ∧ Canon (indexAt blob 136) ∧
      ∃ (shape : Nat) (vAddr aAddr : SourceValue F) (m : Heap F) (calls : List (Call F)),
        shape < 19 ∧ calls ⊆ cs ∧
        RepAddr64 m (allowedV64 blob) vAddr ∧ RepAddr64 m (allowedA64 blob) aAddr ∧
        (⟨FixedEntry.name shape, FixedEntry.args shape vAddr aAddr blob (wordsV od), m⟩ : Call F) ∈ cs ∧
        ObsFn s.world (FixedEntry.name shape) (FixedEntry.args shape vAddr aAddr blob (wordsV od)) m r t calls ∧
        (shape < 10 → FixedParent.Whole kb (params blob) ad od shape) ∧
        (10 ≤ shape → shape ≤ 12 → Result kb tbl (params blob) ad od shape) ∧
        (13 ≤ shape → FixedParent.BindingResult s kb (params blob) ad od calls shape)

variable {s : Source F} {kb : ByteArray} {tbl : FlatIxvmTables} {ad od : Digest32Words}
    {h t : Heap F} {r : SourceValue F} {cs : List (Call F)}

theorem extract (code : check s = true)
    (run : FixedParent.Execution s kb tbl ad od h r t cs) (samples : SampleBound 64 cs) :
    Observed s kb tbl ad od r t cs := by
  obtain ⟨checks, leaf⟩ := Bool.and_eq_true_iff.mp code
  obtain ⟨controller, join⟩ := Bool.and_eq_true_iff.mp checks
  obtain ⟨blob, len, key, vi, ai, n, vAddr, aAddr, m, calls, limit, sub, vRep, aRep, mem, obs,
    whole, ranges, binding⟩ :=
    FixedParent.extract controller run.checks run.valid run.table run.klen run.auth run.output
      run.run run.args samples
  refine ⟨blob, len, key, vi, ai, n, vAddr, aAddr, m, calls, limit, sub, vRep, aRep, mem, obs,
    whole, ?_, binding⟩
  intro low high
  have evidence := ranges low high
  have args := run.args.mono sub
  have draws : SampleBound 64 calls := samples.mono fun _ hx => sub hx
  rcases (show n = 10 ∨ n = 11 ∨ n = 12 by omega) with rfl | rfl | rfl
  · exact FixedRangeLeaf.result leaf run.checks run.valid run.table run.output evidence args draws
  · exact FixedJoin.result kb join run.output evidence
  · have preamble := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp leaf).1).1
    exact FixedRangeRoot.result (Bool.and_eq_true_iff.mp controller).2 join preamble
      run.checks run.valid run.table vi run.output evidence args draws

theorem of_replay (code : check s = true)
    (run : FixedParent.Execution s kb tbl ad od h r t cs)
    (samples : FixedSamples.check cs = true) :
    Observed s kb tbl ad od r t cs :=
  extract code run (FixedSamples.bound samples)

/-- The selected shape may depend on the oracle answers. The bound covers
failure of the local extraction only, with explicit log coverage. -/
theorem covered_miss_le {α : Type} {c : OracleComp ByteAns α} {Q : Nat}
    (hc : c.QueryBound Q) :
    prob (fun _ l => ∃ s kb tbl ad od h r t cs, check s = true ∧
      FixedParent.Execution s kb tbl ad od h r t cs ∧
      FixedSamples.Covered l cs ∧ ¬ Observed s kb tbl ad od r t cs) c [] ≤
      (Q : ℝ) ^ 2 / 2 ^ 257 := by
  refine le_trans (prob_mono_of_outcome ?_) (FixedSamples.covered_failure_le hc)
  rintro _ _ _ ⟨_, _, _, _, _, _, _, _, cs, ok, run, cover, miss⟩
  exact ⟨cs, cover, fun samples => miss (extract ok run samples)⟩

/-- info: 'Refine.Aggr.FixedRangeExecution.extract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extract
/-- info: 'Refine.Aggr.FixedRangeExecution.of_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms of_replay
/-- info: 'Refine.Aggr.FixedRangeExecution.covered_miss_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms covered_miss_le

end Refine.Aggr.FixedRangeExecution
