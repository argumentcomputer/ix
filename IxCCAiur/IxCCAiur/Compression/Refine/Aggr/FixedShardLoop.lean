import IxCCAiur.Compression.Refine.Aggr.FixedBudget
import IxCCAiur.Compression.Refine.StarkVerifier.BatchShards
import IxCCAiur.Compression.Refine.StarkVerifier.BatchLeafProofs

/-! # Fixed-key shard loop

The fixed verifier consumes one pinned opening per header. Its recursive
call uses the next index and the accumulator returned by the shared
extension addition. Only the individual shard verifier remains a leaf.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

open private adapt from IxCCAiur.Compression.Refine.Aggr.FixedDispatch
open Aiur.Generic.Derive MultiStarkSource.Derive in
run_cmd do
  let all := ["FixedIxvmKey::verify_shards_fixed"]
  let .ok (src, _) := MultiStarkSource.Elab.prepareProgram
      (MultiStark.withAggregateLibraries MultiStark.FixedIxvmKey.aggregateSourceFixedTemplate)
      "MultiStark::ix_aggr" | throwError "could not prepare fixed program"
  let selected := src.program.functions.filter fun f => all.contains f.name
  unless selected.length == all.length do throwError "missing fixed shard loop function"
  MultiStarkSource.Elab.emitPrepared `Refine.Aggr.FixedShardLoop.Code
    { src.program with functions := selected, consts := [], enums := [], maps := [], structs := [], aliases := [] }
    [] .anonymous
  let .ok nt := ObsExt.nameTable MultiStark.F | throwError "bad name table"
  for name in all do
    let _ : Target MultiStark.F := extTarget [name]
    let run := ObsExt.run nt src (· == name)
    unless run.derived.size == 1 do throwError "missing shard loop paths {repr run.skipped}"
    let paths := (adapt (extText [name] run) [name]).replace
      "Refine.Aggr.FixedDispatch." "Refine.Aggr.FixedShardLoop."
    let paths := paths.replace "variable {s : Aiur.Generic.Source F}"
      "open Refine.Aggr.FixedDispatch (closureOf)\nvariable {s : Aiur.Generic.Source F}"
    let paths := paths.replace "Refine.Aggr.FixedShardLoop.closureOf" "Refine.Aggr.FixedDispatch.closureOf"
    elabText "fixed shard loop" paths

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Refine.Aggr.FixedShardLoop

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStarkSource.Transfer
open StarkWire CompressWrapPure WireBridge.FixedChild Refine.StarkVerifier
open Refine.ProofDes (headersL proofsL roundL countBound)
open FixedDispatch (matchesFunction lookup_of_match)
open private reachable from IxCCAiur.Compression.Refine.StarkVerifier.FixedSource

private def roots := ["Pcs::eg3_add"]

def check (s : Source F) : Bool :=
  matchesFunction s "FixedIxvmKey::verify_shards_fixed" Code.FixedIxvmKey.verify_shards_fixed &&
  sharedCalls s MultiStarkSource.Aggregate.source (roots ++ reachable roots)

/-- One observed shard in the batch trace, at the batch's challenges. -/
def Leaf (s : Source F) (kb : ByteArray) (B : BatchProof) (cs : List (Call F)) : Prop :=
  ∀ {hd : ShardHeader} {i : Nat} {q : ShardProof} {pins : ExtGlListList}
    {hv pv iv zv lv fv nv r : SourceValue F} {h t : Heap F} {calls : List (Call F)},
    (⟨"FixedIxvmKey::verify_shard_fixed", [hv, natV i, pv, iv, zv, lv, fv, nv], h⟩ : Call F) ∈ cs →
    calls ⊆ cs → i < 65536 → pins ∈ roundL B.pinned →
    Refine.RepShardHeader h hd hv → ProofDes.ShardHeaderWf countBound hd →
    Refine.RepProof h q pv → ProofDes.ShardProofWf countBound q →
    RepBytes h (challenge (sys kb) B).input iv →
    StarkVerifier.RepExt h (challenge (sys kb) B).z0 zv →
    StarkVerifier.RepExt h (challenge (sys kb) B).lch lv →
    StarkVerifier.RepExt h (challenge (sys kb) B).fch fv →
    Refine.RepExtListList h pins nv → ProofDes.ExtListListWf countBound pins →
    ObsFn s.world "FixedIxvmKey::verify_shard_fixed"
      [hv, natV i, pv, iv, zv, lv, fv, nv] h r t calls →
    let ch := challenge (sys kb) B
    let result := verifyShardWithFloor 1 (sys kb) hd i q ch.input ch.lch ch.fch ch.z0 pins
    result.ok = 1 ∧ StarkVerifier.RepExt t result.lastAcc r

variable {s : Source F} {kb cb : ByteArray} {B : BatchProof} {cs : List (Call F)}

theorem loop (hs : check s = true) (leaf : Leaf s kb B cs)
    {H : ShardHeaderList} {P : ShardProofList} {N : OpenedRound} {i : Nat}
    {acc : ExtGl} {h t : Heap F} {hv pv nv iv zv lv fv av out : SourceValue F}
    {calls : List (Call F)} (sub : calls ⊆ cs)
    (part : roundL N ⊆ roundL B.pinned)
    (cap : i + (headersL H).length ≤ 65536)
    (hh : Refine.RepShardHeaderList h H hv)
    (wh : ∀ hd ∈ headersL H, ProofDes.ShardHeaderWf countBound hd)
    (hp : Refine.RepProofList h P pv)
    (wp : ∀ q ∈ proofsL P, ProofDes.ShardProofWf countBound q)
    (hn : RepRound h N nv)
    (wn : ∀ pins ∈ roundL N, ProofDes.ExtListListWf countBound pins)
    (hi : RepBytes h (challenge (sys kb) B).input iv)
    (hz : StarkVerifier.RepExt h (challenge (sys kb) B).z0 zv)
    (hl : StarkVerifier.RepExt h (challenge (sys kb) B).lch lv)
    (hf : StarkVerifier.RepExt h (challenge (sys kb) B).fch fv)
    (ha : StarkVerifier.RepExt h acc av)
    (ob : ObsFn s.world "FixedIxvmKey::verify_shards_fixed"
      [hv, pv, nv, natV i, iv, zv, lv, fv, av] h out t calls) :
    let ch := challenge (sys kb) B
    let result := verifyShardsWithFloor 1 (sys kb) H P N i ch.input ch.lch ch.fch ch.z0 acc
    result.ok = 1 ∧ StarkVerifier.RepExt t result.lastAcc out := by
  obtain ⟨lookup, shared⟩ := Bool.and_eq_true_iff.mp hs
  induction H generalizing P N i acc h hv pv nv av calls
  all_goals
    rcases Paths.«FixedIxvmKey::verify_shards_fixed».obs (lookup_of_match lookup) ob with
      ⟨ldH, ldP, ldN, hr, ht, -⟩ |
      ⟨xh, xhr, xp, xpr, xs, xsr, vr, m1, vs, recs, nxt, sum, m2, adds,
        ldH, ldP, ldN, eVS, plus, eAdd, eRec, eq⟩
  · rw [← Refine.proofNodeEnum_eq] at ldP
    have eP : P = .nil := proofs_eq_nil (by rw [proofsL_toL]; exact repList_nil hp ldP)
    rw [← roundNodeEnum_eq] at ldN
    have eN := round_eq_nil (repList_nil hn ldN)
    subst eP eN hr ht
    exact ⟨by simp [verifyShardsWithFloor], by simpa [verifyShardsWithFloor] using ha⟩
  · rw [← Refine.headerNodeEnum_eq] at ldH
    obtain ⟨_, _, e, -⟩ := repList_cons hh ldH
    cases e
  · rw [← Refine.headerNodeEnum_eq] at ldH
    cases repList_nil hh ldH
  · rename_i hd rest ih
    rw [← Refine.headerNodeEnum_eq] at ldH
    rw [← Refine.proofNodeEnum_eq] at ldP
    rw [← roundNodeEnum_eq] at ldN
    obtain ⟨_, _, eH, hhd, hrest⟩ := repList_cons hh ldH
    cases eH
    obtain ⟨q, qs, eP, hq, hqs⟩ := repList_cons hp ldP
    obtain ⟨Pr, rfl, ePr⟩ := proofs_toL_cons eP
    obtain ⟨pins, tail, eN, hsp, htail⟩ := repList_cons hn ldN
    obtain ⟨Nr, rfl, eNr⟩ := round_eq_cons eN
    simp only [headersL, List.length_cons] at cap
    obtain ⟨ok, last⟩ := leaf (i := i) (by apply sub; rw [eq]; exact List.mem_cons_self)
      (fun c hc => sub (by rw [eq]; simp [hc])) (by omega) (part (by simp [roundL]))
      hhd (wh hd (by simp [headersL])) hq (wp q (by simp [proofsL])) hi hz hl hf
      (repExtListList_iff_rep.1 hsp) (wn pins (by simp [roundL])) eVS
    have eidx := natV_add_one plus
    subst eidx
    obtain ⟨x, hsum⟩ := eg3Add_leaf (repExt_mono eVS.heap_extends ha) last
      (obs_of_sharedCalls shared (List.mem_append_left _ (show "Pcs::eg3_add" ∈ roots by decide)) eAdd)
    have ext := eVS.heap_extends.trans x
    have rp : Refine.RepProofList m2 Pr xpr := by
      show Aiur.Library.List.RepList Refine.proofNodeEnum Refine.RepProof _ Pr.toL _
      rw [ePr]
      exact Aiur.Library.List.repList_heapMono₂ _ Refine.repProof_mono ext hqs
    have rn : RepRound m2 Nr xsr := by
      apply repRound_mono ext
      show Aiur.Library.List.RepList roundNodeEnum StarkVerifier.RepExtListList _ (roundL Nr) _
      rw [eNr]
      exact htail
    have tailOk := ih (fun c hc => sub (by rw [eq]; simp [hc])) (i := i+1)
      (fun _ hm => part (by simp [roundL, hm])) (by omega)
      (Aiur.Library.List.repList_heapMono₂ _ repShardHeader_mono ext hrest)
      (fun hd' hm => wh hd' (by simp [headersL, hm])) rp
      (fun q' hm => wp q' (by simp [proofsL, hm])) rn
      (fun x' hm => wn x' (by simp [roundL, hm]))
      (RepBytes.mono ext hi) (repExt_mono ext hz) (repExt_mono ext hl) (repExt_mono ext hf)
      hsum eRec
    simpa [verifyShardsWithFloor, nextPins, restPins, ok] using tailOk


/-- The shard component of the fixed batch refinement. -/
theorem shards (hs : check s = true) (read : FixedBatch.ReadFacts cb B)
    (leaf : Leaf s kb B cs) :
  ∀ {h t hv pv nv input z l f acc out calls}, calls ⊆ cs →
    Refine.RepShardHeaderList h B.headers hv → Refine.RepProofList h B.proofs pv →
    Refine.RepOpenedRound h B.pinned nv → RepBytes h (challenge (sys kb) B).input input →
    StarkVerifier.RepExt h (challenge (sys kb) B).z0 z →
    StarkVerifier.RepExt h (challenge (sys kb) B).lch l →
    StarkVerifier.RepExt h (challenge (sys kb) B).fch f →
    StarkVerifier.RepExt h (initial (sys kb) B).lastAcc acc →
    ObsFn s.world "FixedIxvmKey::verify_shards_fixed"
      [hv, pv, nv, .field 0, input, z, l, f, acc] h out t calls →
    (total (sys kb) B).ok = 1 ∧ StarkVerifier.RepExt t (total (sys kb) B).lastAcc out := by
  intro h t hv pv nv iv zv lv fv av out calls sub hh hp hn hi hz hl hf ha ob
  have cap := read.cap
  rw [StarkVerifier.shardHeaderListLen_eq] at cap
  obtain ⟨wh, _, wp, wn⟩ := read.batch
  rcases wn with ⟨bad, _⟩ | ⟨_, wf⟩
  · cases bad
  exact loop hs leaf (i := 0) sub (fun _ h => h) (by simpa using cap) hh wh.2 hp wp.2
    (repRound_iff_rep.2 hn) wf.2 hi hz hl hf ha (by simpa [natV] using ob)

/-- info: 'Refine.Aggr.FixedShardLoop.shards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms shards

end Refine.Aggr.FixedShardLoop
