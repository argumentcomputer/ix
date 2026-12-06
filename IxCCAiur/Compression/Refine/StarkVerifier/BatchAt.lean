import IxCCAiur.Compression.Refine.StarkVerifier.BatchSmall
import IxCCAiur.Compression.Refine.ProofDes.Bridge
import IxCCAiur.Compression.Refine.Mmcs.Pcs

/-! # The batch challenges and a batch at a cursor (`Refine.StarkVerifier.BatchAt`)

* `batch_challenges_refines`: `StarkVerifier::batch_challenges(sys, headers, messages, pinned)`
  is `batchChallenges` where the batch transcript's samples succeed: without pinning the pinned
  values are empty and the challenges are those of `batchFiatShamir` with `z₀ = 0`; under
  pinning the claimed values have the layout of the headers (`pinsOk`) and the challenges are
  those of `pinnedFiatShamir`.
* `verify_batch_at_refines`: `StarkVerifier::verify_batch_at(sys, idx, len, claims)` reads a batch
  proof at the cursor (`ProofDeserialize::read_batch`, a well-formed batch `B` of the proof
  reader), verifies it and compares its claims with `claims`: where the mirror's challenger
  samples succeed on `B`, the mirror accepts `B` and its claims are `claims`. -/

set_option autoImplicit false

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open Refine.ProofDes (headersL proofsL messagesL roundL extssL extsL countBound)

/-- **`StarkVerifier::batch_challenges(sys, headers, messages, pinned)`** is `batchChallenges`,
where the batch transcript's samples succeed. -/
theorem batch_challenges_refines (Lbfs : BatchFsLeaf) (Lpfs : PinnedFsLeaf)
    (Llen3 : LengthLeaf MultiStarkSource.Aggregate.Obs.Names.«Lists::length<[Field; 3]>»
      extNodeEnum)
    {S : SysKey} {H : ShardHeaderList} {M : BatchMessageList} {N : OpenedRound}
    {sv hv mv nv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hSr : Refine.RepSys h S sv) (hSok : SysOk S)
    (hHr : Refine.RepShardHeaderList h H hv) (wfH : ProofDes.ShardHeaderListWf countBound H)
    (hMr : Refine.RepBatchMessageList h M mv) (wfM : ProofDes.BatchMessageListWf countBound M)
    (hNr : Refine.RepOpenedRound h N nv) (wfN : ProofDes.PinnedWf countBound S.params.pinning N)
    (hfs : if S.params.pinning = 1 then
      (pinnedFiatShamir S.transcriptLimbs (optCommitCap S.prepCommit) H M N).ok = 1
      else (batchFiatShamir S.transcriptLimbs (optCommitCap S.prepCommit) H M).ok = 1)
    (ob : ObsFn W "StarkVerifier::batch_challenges" [sv, hv, mv, nv] h r h' cs)
    (hb : Bounded cs) :
    Heap.Extends h h' ∧ (batchChallenges S H M N).ok = 1 ∧
      ∃ zv lv fv iv, r = .tuple [zv, lv, fv, iv] ∧
        RepExt h' (batchChallenges S H M N).z0 zv ∧ RepExt h' (batchChallenges S H M N).lch lv ∧
        RepExt h' (batchChallenges S H M N).fch fv ∧
        RepBytes h' (batchChallenges S H M N).input iv := by
  have hS := repSys_of_rep hSr
  have hH := repHeaders_of_rep hHr
  have hM := repMessages_iff_rep.2 hMr
  have hN := repRound_iff_rep.2 hNr
  obtain ⟨xPar0, xTl0, xC0, xCom0, xIdx0, hsv, hPar, hTl, hC, hCom, hIdx⟩ := id hS
  have hpinC : Canon S.params.pinning := by
    have := hSok.2.2.2.2.2.2.2.1
    have hp : p = 18446744069414584321 := rfl
    unfold Canon; omega
  rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::batch_challenges».obs ob with
    ⟨xPar, xTl, xC, xCom, xIdx, vcap, m1, cs1, m2, cs2, m3, cs3, l, f, i, hsys, eCap, ePin, ldN,
      eFs, hr, hh, hcalls⟩ |
    ⟨xPar, xTl, xC, xCom, xIdx, vcap, m1, cs1, m2, cs2, v, m3, cs3, cs4, hsys, eCap, ePin, ePins,
      hv1, eFs, hcalls⟩
  · rw [hsv] at hsys
    simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hsys
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hsys
    obtain ⟨x1, hcap⟩ := opt_commit_cap_refines hCom eCap
    obtain ⟨rfl, hpin⟩ := sys_pinning_refines (repSys_mono x1 hS) ePin
    have hp0 : S.params.pinning = 0 :=
      natCast_inj hpinC (by simp [Canon, p]) (by simpa using (Value.field.inj hpin).symm)
    rw [← roundNodeEnum_eq] at ldN
    have hN0 := round_eq_nil (repList_nil (repRound_mono x1 hN) ldN)
    subst hN0 hh hr
    have hok : (batchFiatShamir S.transcriptLimbs (optCommitCap S.prepCommit) H M).ok = 1 := by
      split at hfs
      · omega
      · exact hfs
    obtain ⟨x2, l', f', i', hr', hl, hf, hi⟩ := Lbfs (repU64List_mono x1 hTl) hcap
      (repHeaders_mono x1 hH) wfH (repMessages_mono x1 hM) wfM hok eFs
      (hb.mono fun c hc => by rw [hcalls]; simp [hc])
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr'
    obtain ⟨rfl, rfl, rfl⟩ := hr'
    have hbc : batchChallenges S H M .nil =
        let bfs := batchFiatShamir S.transcriptLimbs (optCommitCap S.prepCommit) H M
        { ok := bfs.ok, z0 := extZero, lch := bfs.lch, fch := bfs.fch, input := bfs.input } := by
      simp [batchChallenges, hp0]
    rw [hbc]
    exact ⟨x1.trans x2, hok, _, _, _, _, rfl, ⟨extV_extZero.symm, extOk_zero⟩, hl, hf, hi⟩
  · rw [hsv] at hsys
    simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hsys
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hsys
    obtain ⟨x1, hcap⟩ := opt_commit_cap_refines hCom eCap
    obtain ⟨rfl, hpin⟩ := sys_pinning_refines (repSys_mono x1 hS) ePin
    have hp1 : S.params.pinning = 1 := natV_eq_one' hpinC hpin.symm
    have wfN' : ProofDes.OpenedRoundWf countBound N := by
      rcases wfN with ⟨h0, -⟩ | ⟨-, w⟩
      · omega
      · exact w
    have hw : ∀ c ∈ circuitsL S.circuits, c.mainWidth < 2 ^ 16 ∧ c.prepWidth < 2 ^ 16 :=
      hSok.widths
    obtain ⟨rfl, rfl⟩ := pins_ok_refines Llen3 H (repSysCircuits_mono x1 hC)
      (repOptIdxs_mono x1 hIdx) (repHeaders_mono x1 hH) (repRound_mono x1 hN) wfN' hw ePins
    have hpo : pinsOk S.circuits S.prepIndices H N = 1 := by
      rcases pinsOk_bit S.circuits S.prepIndices H N with e | e
      · rw [e] at hv1; simp [natV] at hv1
      · exact e
    have hok : (pinnedFiatShamir S.transcriptLimbs (optCommitCap S.prepCommit) H M N).ok = 1 := by
      split at hfs
      · exact hfs
      · omega
    obtain ⟨x2, z', l', f', i', hr', hz, hl, hf, hi⟩ := Lpfs (repU64List_mono x1 hTl) hcap
      (repHeaders_mono x1 hH) wfH (repMessages_mono x1 hM) wfM (repRound_mono x1 hN) wfN' hok
      eFs (hb.mono fun c hc => by rw [hcalls]; simp [hc])
    have hbc : batchChallenges S H M N =
        pinnedFiatShamir S.transcriptLimbs (optCommitCap S.prepCommit) H M N := by
      simp [batchChallenges, hp1, hpo]
    rw [hbc]
    exact ⟨x1.trans x2, hok, z', l', f', i', hr', hz, hl, hf, hi⟩

/-- **`StarkVerifier::verify_batch_at(sys, idx, len, claims)`**: the proof reader yields a
well-formed batch proof `B` (`ProofDes.BatchProofOk`, in the layout of `Refine.Rep`), and where
the mirror's challenger samples succeed on `B` (`BatchSide Q S B`), the mirror accepts `B` and
returns the caller's claims. -/
theorem verify_batch_at_refines {Q : ShardSide} (L : VerifyBatchLeaves Q)
    (Llen3 : LengthLeaf MultiStarkSource.Aggregate.Obs.Names.«Lists::length<[Field; 3]>»
      extNodeEnum)
    {S : SysKey} {C : U64ListList} {i : F} {sv lenv cv r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (hS : Refine.RepSys h S sv) (hSok : SysOk S) (hC : RepU64ListList h C cv)
    (ob : ObsFn W "StarkVerifier::verify_batch_at" [sv, .field i, lenv, cv] h r h' cs)
    (hb : Bounded cs) :
    Heap.Extends h h' ∧ r = .field 1 ∧
      ∃ B : BatchProof, ProofDes.BatchProofOk S.params.pinning B ∧
        (BatchSide Q S B →
          (verifyBatchWithFloor 1 S B).ok = 1 ∧
            assertSameClaims (verifyBatchWithFloor 1 S B).claims C = 1) := by
  have ext := ob.heap_extends
  obtain ⟨m1, cs1, vpin, m0, cs0, xb, xstop, vadd, vfound, m2, cs2, vsame, m3, cs3, ePin, eRead,
    hadd, hstop, eVer, eSame, hsame, hr, hh, hcalls⟩ :=
    MultiStarkSource.Aggregate.Obs.«StarkVerifier::verify_batch_at».obs ob
  have hpinC : Canon S.params.pinning := by
    have := hSok.2.2.2.2.2.2.2.1
    have hp : p = 18446744069414584321 := rfl
    unfold Canon; omega
  obtain ⟨rfl, rfl⟩ := sys_pinning_refines (repSys_of_rep hS) ePin
  obtain ⟨x1, B, bv, hok, hB, hrb⟩ := Refine.ProofDes.read_batch_shape_rep hpinC eRead.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrb
  obtain ⟨rfl, -⟩ := hrb
  refine ⟨ext, hr, B, hok, fun hside => ?_⟩
  obtain ⟨x2, hvok, hcl⟩ := verify_batch_refines L Llen3 (Refine.repSys_mono x1 hS) hSok hB hok
    hside eVer (hb.mono fun c hc => by rw [hcalls]; simp [hc])
  obtain ⟨-, hsame1, -⟩ := Refine.Mmcs.assert_same_claims_refines eSame.erase hcl
    (repU64ListList_mono (x1.trans x2) hC)
  exact ⟨hvok, hsame1⟩

end Refine.StarkVerifier
