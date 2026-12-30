import IxCCAiur.Compression.Refine.Aggr.FixedLeafExecution
import IxCCAiur.Compression.Refine.ProofDes.Bridge
import IxCCAiur.Compression.Refine.Range.VerifyRange

/-! # Verification of the fixed-key shard interval

A range leaf consumes one proof from the field cursor per header and
one pinned opening per proof. The returned cursor and residual are
those of this same list of recovered proofs.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

open private adapt from IxCCAiur.Compression.Refine.Aggr.FixedDispatch
open Aiur.Generic.Derive MultiStarkSource.Derive in
run_cmd do
  let all := ["Aggregation::aggr_verify_range_fixed"]
  let .ok (src, _) := MultiStarkSource.Elab.prepareProgram
      (MultiStark.withAggregateLibraries MultiStark.FixedIxvmKey.aggregateSourceFixedTemplate)
      "MultiStark::ix_aggr" | throwError "could not prepare fixed program"
  let selected := src.program.functions.filter fun f => all.contains f.name
  unless selected.length == all.length do throwError "missing fixed interval function"
  MultiStarkSource.Elab.emitPrepared `Refine.Aggr.FixedInterval.Code
    { src.program with functions := selected, consts := [], enums := [], maps := [], structs := [], aliases := [] }
    [] .anonymous
  let .ok nt := ObsExt.nameTable MultiStark.F | throwError "bad name table"
  for name in all do
    let _ : Target MultiStark.F := extTarget [name]
    let run := ObsExt.run nt src (· == name)
    unless run.derived.size == 1 do throwError "missing shard loop paths {repr run.skipped}"
    let paths := (adapt (extText [name] run) [name]).replace
      "Refine.Aggr.FixedDispatch." "Refine.Aggr.FixedInterval."
    let paths := paths.replace "variable {s : Aiur.Generic.Source F}"
      "open Refine.Aggr.FixedDispatch (closureOf)\nvariable {s : Aiur.Generic.Source F}"
    let paths := paths.replace "Refine.Aggr.FixedInterval.closureOf" "Refine.Aggr.FixedDispatch.closureOf"
    elabText "fixed interval" paths

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Refine.Aggr.FixedInterval

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStarkSource.Transfer
open StarkWire CompressWrapPure AggregatePure Refine.Lenient Refine.StarkVerifier
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open WireBridge.FixedChild (sys)
open Refine.ProofDes (headersL proofsL roundL countBound sumSz szProof)
open FixedDispatch (matchesFunction lookup_of_match)
open private reachable from IxCCAiur.Compression.Refine.StarkVerifier.FixedSource

private def roots := ["ProofDeserialize::read_proof", "Pcs::eg3_add"]

def check (s : Source F) : Bool :=
  matchesFunction s "Aggregation::aggr_verify_range_fixed" Code.Aggregation.aggr_verify_range_fixed &&
  sharedCalls s MultiStarkSource.Aggregate.source (roots ++ reachable roots)

/-- An observed interval reconstructs the ordered proofs. Its field cursor
advances by the sum of their encoded lengths and the verified residual
includes the incoming accumulator. -/
theorem result {s : Source F} {kb : ByteArray} {tbl : FlatIxvmTables}
    {H : ShardHeaderList} {N : OpenedRound} {i n : Nat} {cursor : F}
    {input : ByteList} {z0 lch fch acc : ExtGl} {h t : Heap F}
    {hv nv iv zv lv fv av r : SourceValue F} {cs : List (Call F)}
    (code : check s = true) (program : FixedVerifier.programChecks s kb tbl = true)
    (cap : i + n ≤ 2 ^ 32)
    (hh : Refine.RepShardHeaderList h H hv)
    (wh : ∀ hd ∈ headersL H, ProofDes.ShardHeaderWf countBound hd)
    (hn : Refine.RepOpenedRound h N nv)
    (wn : ∀ pins ∈ roundL N, ProofDes.ExtListListWf countBound pins)
    (small : ∀ pins ∈ roundL N, pins.toL.length < 2 ^ 16 ∧
      ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17)
    (hi : RepBytes h input iv) (len : byteListLen input < 2 ^ 58)
    (hz : Refine.RepExt h z0 zv) (hl : Refine.RepExt h lch lv)
    (hf : Refine.RepExt h fch fv) (ha : Refine.RepExt h acc av)
    (ob : ObsFn s.world "Aggregation::aggr_verify_range_fixed"
      [hv, nv, .field cursor, natV i, natV n, iv, zv, lv, fv, av] h r t cs)
    (bound : Bounded cs) (sample : SampleBound 64 cs) :
    ∃ (P : ShardProofList) (total : SourceValue F),
      (proofsL P).length = n ∧ (∀ q ∈ proofsL P, ProofDes.ShardProofWf countBound q) ∧
      n ≤ (headersL H).length ∧ n ≤ (roundL N).length ∧
      r = .tuple [total, .field (cursor + (sumSz szProof (proofsL P) : F))] ∧
      let out := aggrVerifyRangeWithFloor 1 (sys kb) H P N i n input lch fch z0 acc
      out.ok = 1 ∧ Refine.RepExt t out.residual total := by
  obtain ⟨lookup, shared⟩ := Bool.and_eq_true_iff.mp code
  simp only [FixedVerifier.programChecks, Bool.and_eq_true] at program
  obtain ⟨⟨batch, shard⟩, evaluations⟩ := program
  simp only [FixedExecution.programChecks, Bool.and_eq_true, beq_iff_eq] at batch
  obtain ⟨sysOk, keyOk, widths, _⟩ := readSystem_extra_ok batch.1.1.1
  induction n generalizing H N i cursor acc h hv nv av cs with
  | zero =>
    cases Paths.«Aggregation::aggr_verify_range_fixed».obs (lookup_of_match lookup) ob with
    | n0 _ hr ht _ =>
      subst hr ht
      exact ⟨.nil, av, rfl, by simp [proofsL], Nat.zero_le _, Nat.zero_le _,
        by simp [proofsL, Range.sumSz_nil], by simp [aggrVerifyRangeWithFloor],
        by simpa [aggrVerifyRangeWithFloor] using ha⟩
    | other => contradiction
  | succ n ih =>
    cases Paths.«Aggregation::aggr_verify_range_fixed».obs (lookup_of_match lookup) ob with
    | n0 he =>
      have cn : Canon (n + 1) := by show n + 1 < 18446744069414584321; omega
      exact (Range.natV_succ_ne_zero cn he).elim
    | other =>
      rename_i xh xhr xpin xnr m1 reads xp j val m2 calls recs next remain sum m3 adds _
        ldH ldN read verify inc dec add recur trace
      rw [← Refine.headerNodeEnum_eq] at ldH
      rw [← Refine.roundNodeEnum_eq] at ldN
      obtain ⟨hd, hs, eqH, header, tailH⟩ := repList_cons hh ldH
      obtain ⟨pins, ns, eqN, pinned, tailN⟩ := repList_cons hn ldN
      cases H with
      | nil => cases eqH
      | cons _ H =>
      cases N with
      | nil => cases eqN
      | cons _ N =>
      cases eqH
      cases eqN
      have read' := obs_of_sharedCalls shared
        (List.mem_append_left _ (show "ProofDeserialize::read_proof" ∈ roots by decide)) read
      obtain ⟨e1, q, qv, wf, proof, pair⟩ := ProofDes.read_proof_shape read'.erase
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at pair
      obtain ⟨rfl, rfl⟩ := pair
      have part : calls ⊆ cs := by intro x hx; rw [trace]; simp [hx]
      obtain ⟨e2, good, last⟩ := FixedShard.result shard (FixedVerifier.ood evaluations)
        sysOk keyOk widths (Refine.repShardHeader_mono e1 header) (wh _ (by simp [headersL]))
        (by omega : i < 2 ^ 32) (ProofDes.repProof_toRep proof) wf
        (RepBytes.mono e1 hi) len (Refine.repExt_mono e1 hl) (Refine.repExt_mono e1 hf)
        (Refine.repExt_mono e1 hz) (Refine.repExtListList_mono e1 pinned)
        (wn _ (by simp [roundL])) (fun _ => small _ (by simp [roundL])) verify
        (bound.mono fun _ h => part h) (sample.mono fun _ h => part h)
      rw [verifyShardWithFloorF_64] at good last
      obtain ⟨e3, plus⟩ := eg3Add_leaf
        (repExt_iff_rep.2 (Refine.repExt_mono (e1.trans e2) ha)) (repExt_iff_rep.2 last)
        (obs_of_sharedCalls shared
          (List.mem_append_left _ (show "Pcs::eg3_add" ∈ roots by decide)) add)
      have ext := e1.trans (e2.trans e3)
      obtain rfl := natV_add_one inc
      obtain rfl := Range.sub_one_natV dec
      have tail : recs ⊆ cs := by intro x hx; rw [trace]; simp [hx]
      obtain ⟨P, total, size, well, hlen, nlen, ret, ok, residual⟩ :=
        ih (H := H) (N := N) (i := i+1) (by omega)
          (Refine.repShardHeaderList_mono ext tailH)
          (fun hd' mem => wh hd' (by simp [headersL, mem]))
          (Refine.repOpenedRound_mono ext tailN)
          (fun ps mem => wn ps (by simp [roundL, mem]))
          (fun ps mem => small ps (by simp [roundL, mem]))
          (RepBytes.mono ext hi) (Refine.repExt_mono ext hz) (Refine.repExt_mono ext hl)
          (Refine.repExt_mono ext hf) (repExt_iff_rep.1 plus) recur
          (bound.mono fun _ h => tail h) (sample.mono fun _ h => tail h)
      refine ⟨.cons q P, total, by simp [proofsL, size], ?_, by simpa [headersL] using hlen,
        by simpa [roundL] using nlen, ?_, ?_⟩
      · intro q' mem
        simp only [proofsL, List.mem_cons] at mem
        rcases mem with rfl | mem
        · exact wf
        · exact well q' mem
      · rw [ret]
        simp only [proofsL, Range.sumSz_cons]
        push_cast
        ring_nf
      · simpa [aggrVerifyRangeWithFloor, nextPins, restPins, good] using And.intro ok residual

/-- info: 'Refine.Aggr.FixedInterval.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms result

end Refine.Aggr.FixedInterval
