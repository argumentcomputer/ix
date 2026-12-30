import IxCCAiur.Compression.Refine.Aggr.FixedBudget
import IxCCAiur.Compression.Refine.StarkVerifier.BatchAssembly

/-! # Transcript of the fixed-key batch

The template identifies function bodies. The transcript limb count and
preprocessed commitment flag are read from the populated program.
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

open private adapt from IxCCAiur.Compression.Refine.Aggr.FixedDispatch
open Aiur.Generic.Derive MultiStarkSource.Derive in
run_cmd do
  let cap := "FixedIxvmKey::fixed_prep_cap"
  let batch := "FixedIxvmKey::batch_challenges_fixed"
  let all := [cap, batch]
  let .ok (src, _) := MultiStarkSource.Elab.prepareProgram
      (MultiStark.withAggregateLibraries MultiStark.FixedIxvmKey.aggregateSourceFixedTemplate)
      "MultiStark::ix_aggr" | throwError "could not prepare fixed program"
  let selected := src.program.functions.filter fun f => all.contains f.name
  unless selected.length == all.length do throwError "missing fixed transcript function"
  MultiStarkSource.Elab.emitPrepared `Refine.Aggr.FixedChallenge.Code
    { src.program with functions := selected, consts := [], enums := [], maps := [], structs := [], aliases := [] }
    [] .anonymous
  let .ok nt := ObsExt.nameTable MultiStark.F | throwError "bad name table"
  for name in all do
    let _ : Target MultiStark.F := extTarget [name]
    let run := ObsExt.run nt src (· == name)
    unless run.derived.size == 1 do throwError "missing transcript paths {repr run.skipped}"
    let paths := (adapt (extText [name] run) [name]).replace
      "Refine.Aggr.FixedDispatch." "Refine.Aggr.FixedChallenge."
    let paths := paths.replace "Refine.Aggr.FixedChallenge.closureOf" "Refine.Aggr.FixedDispatch.closureOf"
    let [before, after] := paths.splitOn ".global_literal_inv Names."
      | throwError "expected one fixed literal"
    let paths := before ++ ".global_literal_inv literal\n" ++
      String.intercalate "\n" ((after.splitOn "\n").drop 1)
    let paths := paths.replace "variable {s : Aiur.Generic.Source F}"
      "open Refine.Aggr.FixedDispatch (closureOf)\nvariable {s : Aiur.Generic.Source F} {constant : F}"
    let global := if name == batch then "TLIMBS" else "HAS_COMMIT"
    let paths := paths.replace ".obs (lookup :"
      (".obs (literal : s.world.constant \"FixedIxvmKey::" ++ global ++ "\" " ++
        "(Aiur.Generic.Ty.subst [] .field) = .ok (.literal constant)) (lookup :")
    let paths := if name == batch then
      (paths.replace ".Path (s := s)" ".Path (s := s) (constant := constant)").replace
        "[(Value.field 0), (Value.field 0)]" "[(Value.field 0), (Value.field constant)]"
    else
      -- The template specializes the discriminator to zero. Preserve the
      -- selected branch when the populated flag takes either value.
      (((((paths.replace ".Path h r h' calls := by" ".Path (s := s) (constant := constant) h r h' calls := by").replace
        "| n0\n" "| n0 (zero : Value.field constant = (Value.field 0 : SourceValue F))\n").replace
        "| other\n" "| other (nz : Value.field constant ≠ (Value.field 0 : SourceValue F))\n").replace
        "clear hv13" "skip").replace ".Path.n0 rfl" ".Path.n0 hv13 rfl").replace
          ".Path.other _" ".Path.other hne23 _"
    elabText "fixed transcript" paths

namespace Refine.Aggr.FixedChallenge

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open MultiStarkSource.Transfer
open StarkWire CompressWrapPure WireBridge WireBridge.FixedChild
open Refine.StarkVerifier Refine.Lenient
open Refine.ProofDes (headersL digestsL)
open FixedDispatch (matchesFunction lookup_of_match)
open private reachable from IxCCAiur.Compression.Refine.StarkVerifier.FixedSource

open private shardRowsCheck_bounds from IxCCAiur.Compression.Refine.StarkVerifier.BatchBoundsProof

variable {kb cb : ByteArray} {tbl : FlatIxvmTables} {B : BatchProof} {s : Source F}

/-- Only transfer calls for the shared Fiat–Shamir routine. -/
def check (s : Source F) : Bool :=
  matchesFunction s "FixedIxvmKey::batch_challenges_fixed" Code.FixedIxvmKey.batch_challenges_fixed &&
  sharedCalls s MultiStarkSource.Aggregate.source
    ("Transcript::pinned_fiat_shamir" :: reachable ["Transcript::pinned_fiat_shamir"])

/-- The challenge computation depends on the preamble alone. Its
bounds come from the root policy and the unique public claim. -/
structure PreambleFacts (B : BatchProof) : Prop where
  headers : ProofDes.ShardHeaderListWf ProofDes.countBound B.headers
  cap : shardHeaderListLen B.headers ≤ 65536
  pairs : assertClosurePairs B.messages u64Zero u64Zero 0 = 1
  one : ∃ c, CompressWrapPure.batchClaims B.headers = .cons c .nil ∧ u64ListLen c = 10

theorem of_read (r : FixedBatch.ReadFacts cb B) : PreambleFacts B := by
  obtain ⟨c, one, width⟩ := r.one
  exact ⟨r.batch.1, r.cap, r.pairs, c,
    ((CompressWrapSpec.assertSameClaims_eq_one_iff _ _).mp r.same).trans one, width⟩

/-- The observed weighted row test fixes the length of each header's
activation list. The claim width follows from the public output. -/
theorem preambleInputs (valid : checkKey kb = true) (table : tableFor kb = some tbl)
    (hk : (readSystem (ofBytes kb.data.toList)).ok = 1)
    (r : PreambleFacts B) (facts : FixedBatch.TableFacts tbl B) :
    (∀ hd ∈ headersL B.headers, StarkVerifier.HeaderOk hd) ∧ MessagesOk B.messages ∧
    Refine.Transcript.BatchInputOk (sys kb).transcriptLimbs
      (optCommitCap (sys kb).prepCommit) B.headers B.messages := by
  obtain ⟨hSok, _, _, hTlLen, hCapLen⟩ := readSystem_extra_ok hk
  have shapes := FixedBudget.shapes facts (FixedBudget.count_eq valid hk table)
  have hCircLt : (sys kb).circuits.toL.length < 2 ^ 16 := by
    rw [← circuitsL_toL]; exact hSok.2.2.2.2.2.2.2.2.1
  have size : ∀ hd ∈ headersL B.headers,
      hd.active.toL.length < 2 ^ 16 ∧ hd.logDegrees.toL.length < 2 ^ 16 := by
    intro hd hm
    have hb := shardRowsCheck_bounds _ _ _ (shapes hd hm)
    rw [circuitRowWeights_len, circuitsL_toL] at hb
    exact ⟨by omega, by omega⟩
  have claims : ClaimsTotalOk (CompressWrapPure.batchClaims B.headers) (2 ^ 32) := by
    obtain ⟨c, one, width⟩ := r.one
    rw [one]
    rw [ProofDes.u64ListLen_eq] at width
    simp [ClaimsTotalOk, U64ListList.toL, width]
  have pairs := closurePairsBoundsLeaf_closed (ne_of_eq_of_ne r.pairs (by decide))
  refine ⟨?_, ⟨by omega, fun m hm => by have := pairs.2 m hm; omega⟩, ?_⟩
  · intro hd hm
    exact ⟨lt_trans (size hd hm).2 (by decide), (r.headers.2 hd hm).2.2.1.2,
      (header_claimsOk_of_batch claims).1 hd hm⟩
  · refine batchInputOk_of_bounds (S := sys kb) hTlLen hCapLen
      (by rw [← StarkVerifier.shardHeaderListLen_eq]; exact r.cap) (fun hd hm => ?_) claims pairs
    obtain ⟨d, hdEq, _⟩ := (r.headers.2 hd hm).2.1
    exact ⟨(size hd hm).1, (size hd hm).2, by rw [hdEq]; rfl⟩

/-- Recover all three challenges and the 56-byte input of the shard loop
from the pinned transcript on the observed batch. -/
theorem preamble (ok : check s = true) (valid : checkKey kb = true)
    (table : tableFor kb = some tbl) (hk : (readSystem (ofBytes kb.data.toList)).ok = 1)
    (pin : (sys kb).params.pinning = 1)
    (r : PreambleFacts B) (facts : FixedBatch.TableFacts tbl B)
    (literal : s.world.constant "FixedIxvmKey::TLIMBS" (Generic.Ty.subst [] .field) =
      .ok (.literal ((sys kb).transcriptLimbs.toL.length : F)))
    (pins : ∀ {h t hv nv calls}, RepHeaders h B.headers hv → RepRound h B.pinned nv →
      ObsFn s.world "FixedIxvmKey::assert_batch_pins_shape_fixed" [hv, nv] h (.field 1) t calls →
      pinsOk (sys kb).circuits (sys kb).prepIndices B.headers B.pinned = 1)
    (limbs : ∀ {h t v calls}, ObsFn s.world "FixedIxvmKey::fixed_tlimbs"
      [.field 0, natV (sys kb).transcriptLimbs.toL.length] h v t calls →
      RepU64List t (sys kb).transcriptLimbs v)
    (cap : ∀ {h t v calls}, ObsFn s.world "FixedIxvmKey::fixed_prep_cap" [] h v t calls →
      RepDigestList t (optCommitCap (sys kb).prepCommit) v)
    {h t : Heap F} {hv mv nv z l f input : SourceValue F} {calls : List (Call F)}
    (bound : FieldArgsBounded calls callBound) (sample : SampleBound 64 calls)
    (hh : Refine.RepShardHeaderList h B.headers hv) (hm : Refine.RepBatchMessageList h B.messages mv)
    (hn : Refine.RepOpenedRound h B.pinned nv)
    (ob : ObsFn s.world "FixedIxvmKey::batch_challenges_fixed" [hv, mv, nv] h
      (.tuple [z, l, f, input]) t calls) :
    (challenge (sys kb) B).ok = 1 ∧ byteListLen (challenge (sys kb) B).input = 56 ∧
    StarkVerifier.RepExt t (challenge (sys kb) B).z0 z ∧
    StarkVerifier.RepExt t (challenge (sys kb) B).lch l ∧
    StarkVerifier.RepExt t (challenge (sys kb) B).fch f ∧ RepBytes t (challenge (sys kb) B).input input := by
  obtain ⟨code, shared⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_, _, _, _, _, _, _, _, _, _, shape, rfl, tl, prep, fs, trace⟩ :=
    Paths.«FixedIxvmKey::batch_challenges_fixed».obs literal (lookup_of_match code) ob
  have ph := repHeaders_of_rep hh
  have pn := repRound_iff_rep.2 hn
  have good := pins ph pn shape
  have len : (headersL B.headers).length ≤ 65536 := by rw [← StarkVerifier.shardHeaderListLen_eq]; exact r.cap
  obtain ⟨headers, messages, data⟩ := preambleInputs valid table hk r facts
  have hSok : SysOk (sys kb) := (readSystem_extra_ok hk).1
  have hPinInp := (pinsInputOk_of_pinsOk hSok len good).1
  have x := (shape.heap_extends.trans tl.heap_extends).trans prep.heap_extends
  have moved := obs_of_sharedCalls shared List.mem_cons_self fs
  obtain ⟨_, accepted, size, _, _, _, _, eq, hz, hl, hf, hi⟩ :=
    Refine.Transcript.pinned_fiat_shamir_refinesF (fuel := 64)
      (repU64List_mono prep.heap_extends (limbs tl)) (cap prep) (repHeaders_mono x ph)
      (repMessages_mono x (repMessages_iff_rep.2 hm)) (repRound_mono x pn) headers (by omega)
      messages data hPinInp (bound.mono fun c hc => by rw [trace]; simp [hc])
      (sample.mono fun c hc => by rw [trace]; simp [hc]) moved
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at eq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := eq
  unfold challenge
  rw [← batchChallengesF_64]
  have ch : batchChallengesF 64 (sys kb) B.headers B.messages B.pinned =
      pinnedFiatShamirF 64 (sys kb).transcriptLimbs (optCommitCap (sys kb).prepCommit)
        B.headers B.messages B.pinned := by simp [batchChallengesF, pin, good]
  rw [ch]
  exact ⟨accepted, size, hz, hl, hf, hi⟩

/-- The observed weighted row test fixes the length of each header's
activation list. The claim width follows from the public output. -/
theorem inputs (valid : checkKey kb = true) (table : tableFor kb = some tbl)
    (hk : (readSystem (ofBytes kb.data.toList)).ok = 1)
    (r : FixedBatch.ReadFacts cb B) (facts : FixedBatch.TableFacts tbl B) :
    (∀ hd ∈ headersL B.headers, StarkVerifier.HeaderOk hd) ∧ MessagesOk B.messages ∧
    Refine.Transcript.BatchInputOk (sys kb).transcriptLimbs
      (optCommitCap (sys kb).prepCommit) B.headers B.messages :=
  preambleInputs valid table hk (of_read r) facts

/-- Recover all three challenges and the 56-byte input of the shard loop
from the pinned transcript on the observed batch. -/
theorem transcript (ok : check s = true) (valid : checkKey kb = true)
    (table : tableFor kb = some tbl) (hk : (readSystem (ofBytes kb.data.toList)).ok = 1)
    (pin : (sys kb).params.pinning = 1)
    (r : FixedBatch.ReadFacts cb B) (facts : FixedBatch.TableFacts tbl B)
    (literal : s.world.constant "FixedIxvmKey::TLIMBS" (Generic.Ty.subst [] .field) =
      .ok (.literal ((sys kb).transcriptLimbs.toL.length : F)))
    (pins : ∀ {h t hv nv calls}, RepHeaders h B.headers hv → RepRound h B.pinned nv →
      ObsFn s.world "FixedIxvmKey::assert_batch_pins_shape_fixed" [hv, nv] h (.field 1) t calls →
      pinsOk (sys kb).circuits (sys kb).prepIndices B.headers B.pinned = 1)
    (limbs : ∀ {h t v calls}, ObsFn s.world "FixedIxvmKey::fixed_tlimbs"
      [.field 0, natV (sys kb).transcriptLimbs.toL.length] h v t calls →
      RepU64List t (sys kb).transcriptLimbs v)
    (cap : ∀ {h t v calls}, ObsFn s.world "FixedIxvmKey::fixed_prep_cap" [] h v t calls →
      RepDigestList t (optCommitCap (sys kb).prepCommit) v)
    {h t : Heap F} {hv mv nv z l f input : SourceValue F} {calls : List (Call F)}
    (bound : FieldArgsBounded calls callBound) (sample : SampleBound 64 calls)
    (hh : Refine.RepShardHeaderList h B.headers hv) (hm : Refine.RepBatchMessageList h B.messages mv)
    (hn : Refine.RepOpenedRound h B.pinned nv)
    (ob : ObsFn s.world "FixedIxvmKey::batch_challenges_fixed" [hv, mv, nv] h
      (.tuple [z, l, f, input]) t calls) :
    (challenge (sys kb) B).ok = 1 ∧ byteListLen (challenge (sys kb) B).input = 56 ∧
    StarkVerifier.RepExt t (challenge (sys kb) B).z0 z ∧
    StarkVerifier.RepExt t (challenge (sys kb) B).lch l ∧
    StarkVerifier.RepExt t (challenge (sys kb) B).fch f ∧ RepBytes t (challenge (sys kb) B).input input :=
  preamble ok valid table hk pin (of_read r) facts literal pins limbs cap bound sample hh hm hn ob

/-- info: 'Refine.Aggr.FixedChallenge.preamble' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms preamble

/-- info: 'Refine.Aggr.FixedChallenge.transcript' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transcript

end Refine.Aggr.FixedChallenge
