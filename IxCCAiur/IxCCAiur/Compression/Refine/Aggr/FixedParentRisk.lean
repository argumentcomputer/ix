import IxCCAiur.Compression.Refine.Aggr.FixedShapes
import IxCCAiur.Compression.Refine.Aggr.FixedSamplesRisk

/-! # Local extraction on an adaptively selected parent

The oracle event explicitly requires coverage of the observed sampling
calls. No independence of the selected execution or key is assumed.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Refine.Aggr.FixedParent

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open StarkWire WireBridge
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp

/-- Everything checked locally before using the sampling guarantee. -/
structure Execution (s : Source F) (kb : ByteArray) (tbl : FlatIxvmTables)
    (ad od : Digest32Words) (h : Heap F) (r : SourceValue F) (t : Heap F)
    (cs : List (Call F)) : Prop where
  code : check s = true
  checks : FixedVerifier.programChecks s kb tbl = true
  valid : FixedChild.checkKey kb = true
  table : FixedChild.tableFor kb = some tbl
  klen : kb.size < 2 ^ 40
  auth : WordsCanon ad
  output : WordsCanon od
  run : ObsFn s.world "MultiStark::ix_aggr" [wordsV ad, wordsV od] h r t cs
  args : FieldArgsBounded cs callBound

variable {s : Source F} {kb : ByteArray} {tbl : FlatIxvmTables} {ad od : Digest32Words}
    {h t : Heap F} {r : SourceValue F} {cs : List (Call F)}

theorem of_replay (run : Execution s kb tbl ad od h r t cs)
    (samples : FixedSamples.check cs = true) :
    Observed s kb ad od r t cs :=
  extract run.code run.checks run.valid run.table run.klen run.auth run.output
    run.run run.args (FixedSamples.bound samples)

/-- Joint probability of a covered execution and a failure to extract
the selected controller's checks. This bound leaves proof sizes and
recursive knowledge exactly as stated in `Observed`. -/
theorem covered_miss_le {α : Type} {c : OracleComp ByteAns α} {Q : Nat}
    (hc : c.QueryBound Q) :
    prob (fun _ l => ∃ s kb tbl ad od h r t cs, Execution s kb tbl ad od h r t cs ∧
      FixedSamples.Covered l cs ∧ ¬ Observed s kb ad od r t cs) c [] ≤
      (Q : ℝ) ^ 2 / 2 ^ 257 := by
  refine le_trans (prob_mono_of_outcome ?_) (FixedSamples.covered_failure_le hc)
  rintro _ _ _ ⟨_, _, _, _, _, _, _, _, cs, run, cover, miss⟩
  exact ⟨cs, cover, fun samples => miss (extract run.code run.checks run.valid run.table
    run.klen run.auth run.output run.run run.args samples)⟩

/-- info: 'Refine.Aggr.FixedParent.of_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms of_replay
/-- info: 'Refine.Aggr.FixedParent.covered_miss_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms covered_miss_le

end Refine.Aggr.FixedParent
