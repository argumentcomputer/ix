import IxCCAiur.Compression.Refine.StarkVerifier.BatchBoundsProof
import IxCCAiur.Compression.Refine.StarkVerifier.BatchLeafProofs
import IxCCAiur.Compression.Refine.StarkVerifier.BatchAt
import IxCCAiur.Compression.Refine.StarkVerifier.BoundsShard
import IxCCAiur.Compression.Refine.StarkVerifier.BoundsBatch
import IxCCAiur.Compression.Refine.StarkVerifier.BoundsRowBudget
import IxCCAiur.Compression.Refine.StarkVerifier.BoundsClosure
import IxCCAiur.Compression.Refine.StarkVerifier.BoundsWidths
import IxCCAiur.Compression.Refine.StarkVerifier.BoundsMsg
import IxCCAiur.Compression.Refine.Transcript.PinnedFs

/-! # Unconditional lenient assembly of `StarkVerifier::verify_batch` and `verify_batch_at` (`Refine.StarkVerifier.BatchAssembly`)

Assembles the full batch verifier with **zero open leaves**:

* `verify_shards_refinesF`: refines `StarkVerifier::verify_shards` against
  `Refine.Lenient.verifyShardsWithFloorF fuel 1` using `verify_shard_refinesF` and `eg3Add_leaf`;
* `batch_challenges_segF`: refines the batch-challenge segment of `StarkVerifier::verify_batch`
  against `Refine.Lenient.batchChallengesF fuel` using `batch_fiat_shamir_refinesF`,
  `pinned_fiat_shamir_refinesF`, `batchInputOk_of_bounds`, and `pinsInputOk_of_pinsOk`;
* `verify_batch_refinesF`: refines `StarkVerifier::verify_batch` against
  `Refine.Lenient.verifyBatchWithFloorF fuel 1`, discharging all 14 callees internally;
* `verify_batch_at_refinesF`: refines `StarkVerifier::verify_batch_at` against
  `Refine.Lenient.verifyBatchWithFloorF fuel 1` (using `assert_same_claims` first to lift the
  caller's `ClaimsTotalOk` onto `batchClaims B.headers`);
* `verify_batch_at_coreF` & `verify_batch_at_core_64`: produces a canonical proof `ByteArray` `pb`
  such that `verifyBatchBytesCoreF fuel 1 kb cb (ofBytes pb) = 1` (and strict
  `verifyBatchBytesCore 1` at `fuel = 64`). -/

set_option autoImplicit false

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure Refine.Lenient
open MultiStark (F)
open Refine.ProofDes (headersL proofsL messagesL roundL extssL extsL digestsL countBound)

/-! ## Key helpers -/

private theorem sysLookupListLen_eq_lookupsL : ∀ lks : SysLookupList,
    sysLookupListLen lks = (lookupsL lks).length
  | .nil => rfl
  | .cons _ rest => by simp [sysLookupListLen, lookupsL, sysLookupListLen_eq_lookupsL rest]; omega

private theorem lookupCountsOk_aux : ∀ (C : SysCircuitList) (I : OptIdxList),
    OodKeyOk C I → ∀ c ∈ circuitsL C, (lookupsL c.lookups).length < 2 ^ 16
  | .nil, _, _, _, hm => by simp [circuitsL] at hm
  | .cons c rest, .nil, hOod, _, _ => by simp [OodKeyOk] at hOod
  | .cons c rest, .cons _ irest, ⟨hc, -, hrest⟩, c', hm => by
    simp only [circuitsL, List.mem_cons] at hm
    rcases hm with rfl | hm
    · rw [← sysLookupListLen_eq_lookupsL]; exact hc.2.2.1
    · exact lookupCountsOk_aux rest irest hrest c' hm

theorem lookupCountsOk_of_oodKeyOk {S : SysKey} (hOod : OodKeyOk S.circuits S.prepIndices) :
    LookupCountsOk S :=
  lookupCountsOk_aux S.circuits S.prepIndices hOod

private theorem circuitRowWeights_len' : ∀ C : SysCircuitList,
    (circuitRowWeights C).toL.length = C.toL.length
  | .nil => rfl
  | .cons _ rest => by simp [circuitRowWeights, NatList.toL, SysCircuitList.toL, circuitRowWeights_len' rest]

private theorem nextPins_small {N : OpenedRound}
    (hN : ∀ pins ∈ N.toL, pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17) :
    (nextPins N).toL.length < 2 ^ 16 ∧ ∀ row ∈ (nextPins N).toL, extGlListLen row < 2 ^ 17 := by
  cases N with
  | nil => exact ⟨by simp [nextPins, ExtGlListList.toL], fun _ h => by simp [nextPins, ExtGlListList.toL] at h⟩
  | cons p _ => exact hN p (by simp [nextPins, OpenedRound.toL])

private theorem restPins_small {N : OpenedRound}
    (hN : ∀ pins ∈ N.toL, pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17) :
    ∀ pins ∈ (restPins N).toL, pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17 := by
  cases N with
  | nil => intro _ h; simp [restPins, OpenedRound.toL] at h
  | cons _ rest => exact fun p hp => hN p (by simp [restPins] at hp; simp [OpenedRound.toL, hp])

/-! ## Lenient shard loop (`verify_shards_refinesF`) -/

private theorem verify_shards_leF (fuel : Nat) (n : Nat) :
    ∀ {S : SysKey} {H : ShardHeaderList} {P : ShardProofList} {N : OpenedRound} {shard : Nat}
      {inp : ByteList} {lch fch z0 acc : ExtGl}
      {sv hv pv nv iv lv fv zv av r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    cs.length ≤ n →
    ShardsCtx S H P N inp lch fch z0 h sv hv pv nv iv lv fv zv →
    OodKeyOk S.circuits S.prepIndices →
    (∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18) →
    byteListLen inp < 2 ^ 58 →
    (S.params.pinning = 1 →
      ∀ pins ∈ N.toL, pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17) →
    shard + (headersL H).length < 2 ^ 32 →
    RepExt h acc av →
    ObsFn W "StarkVerifier::verify_shards" [sv, hv, pv, nv, natV shard, iv, lv, fv, zv, av] h r h'
      cs →
    Bounded cs → SampleBound fuel cs →
    Heap.Extends h h' ∧
      (verifyShardsWithFloorF fuel 1 S H P N shard inp lch fch z0 acc).ok = 1 ∧
      RepExt h' (verifyShardsWithFloorF fuel 1 S H P N shard inp lch fch z0 acc).lastAcc r := by
  induction n with
  | zero =>
    intro S H P N shard inp lch fch z0 acc sv hv pv nv iv lv fv zv av r h h' cs hcs ctx
      _ _ _ _ _ hacc ob _ _
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::verify_shards».obs ob with
      ⟨ldH, ldP, hr, hh, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        hcalls⟩
    · rw [← Refine.headerNodeEnum_eq] at ldH
      rw [← Refine.proofNodeEnum_eq] at ldP
      have e1 := headers_eq_nil (by rw [headersL_toL]; exact repList_nil ctx.headers ldH)
      have e2 := proofs_eq_nil (by rw [proofsL_toL]; exact repList_nil ctx.proofs ldP)
      subst e1 e2 hr hh
      exact ⟨Heap.Extends.refl _, by simp [verifyShardsWithFloorF], by
        simpa [verifyShardsWithFloorF] using hacc⟩
    · subst hcalls; simp at hcs
  | succ n ih =>
    intro S H P N shard inp lch fch z0 acc sv hv pv nv iv lv fv zv av r h h' cs hcs ctx
      hOod hS2w hInpLen hPinsAll hsh hacc ob hb hsamp
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::verify_shards».obs ob with
      ⟨ldH, ldP, hr, hh, -⟩ |
      ⟨xh, xhr, xp, xpr, m1, csNP, xpins, xprest, vR, m2, csVS, csRec, vS, vA, m3, csAdd,
        ldH, ldP, eNP, eVS, hAdd, eAdd, eRec, hcalls⟩
    · rw [← Refine.headerNodeEnum_eq] at ldH
      rw [← Refine.proofNodeEnum_eq] at ldP
      have e1 := headers_eq_nil (by rw [headersL_toL]; exact repList_nil ctx.headers ldH)
      have e2 := proofs_eq_nil (by rw [proofsL_toL]; exact repList_nil ctx.proofs ldP)
      subst e1 e2 hr hh
      exact ⟨Heap.Extends.refl _, by simp [verifyShardsWithFloorF], by
        simpa [verifyShardsWithFloorF] using hacc⟩
    · rw [← Refine.headerNodeEnum_eq] at ldH
      rw [← Refine.proofNodeEnum_eq] at ldP
      obtain ⟨hd, hds, eH, hhd, hHr⟩ := repList_cons ctx.headers ldH
      obtain ⟨q, qs, eP, hq, hPr⟩ := repList_cons ctx.proofs ldP
      obtain ⟨Hr, rfl, eHr⟩ := headers_toL_cons eH
      obtain ⟨Pr, rfl, ePr⟩ := proofs_toL_cons eP
      have sub : ∀ {c : Call F} {l : List (Call F)}, c ∈ l →
          (l = csNP ∨ l = csVS ∨ l = csAdd ∨ l = csRec) → c ∈ cs := by
        intro c l hc hl
        rw [hcalls]
        rcases hl with rfl | rfl | rfl | rfl <;> simp [hc]
      have hlen : csRec.length ≤ n := by
        rw [hcalls] at hcs
        simp only [List.length_cons, List.length_append] at hcs
        omega
      -- `next_pins`
      obtain ⟨x1, pv1, rv1, hpr, hpins, hrest⟩ := next_pins_refines ctx.pinned eNP
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hpr
      obtain ⟨rfl, rfl⟩ := hpr
      -- `verify_shard`
      have hlenH : (headersL (.cons hd Hr)).length = hds.length + 1 := by
        simp [headersL, headersL_toL, eHr]
      have hShardLt : shard < 2 ^ 32 := by omega
      obtain ⟨x2, hok, hlast⟩ := verify_shard_refinesF (fuel := fuel)
        (Refine.repSys_mono x1 ctx.sys) ctx.sysOk hOod hS2w
        (repShardHeader_mono x1 hhd) (ctx.headersWf hd (by simp [headersL])) hShardLt
        (Refine.repProof_mono x1 hq) (ctx.proofsWf q (by simp [proofsL]))
        (RepBytes.mono x1 ctx.input) hInpLen
        (repExt_mono x1 ctx.lch) (repExt_mono x1 ctx.fch) (repExt_mono x1 ctx.z0)
        (repExtListList_iff_rep.1 hpins) (nextPins_wf ctx.pinnedWf)
        (fun hp1 => nextPins_small (hPinsAll hp1))
        eVS (hb.mono fun c hc => sub hc (.inr (.inl rfl)))
        (hsamp.mono fun c hc => sub hc (.inr (.inl rfl)))
      -- next index & accumulator
      have hS := natV_add_one hAdd
      subst hS
      obtain ⟨x3, hsum⟩ := eg3Add_leaf (repExt_mono (x1.trans x2) hacc) hlast eAdd
      have x123 := x1.trans (x2.trans x3)
      have ctx' : ShardsCtx S Hr Pr (restPins N) inp lch fch z0 m3 sv xhr xpr xprest iv lv fv zv :=
        { sys := Refine.repSys_mono x123 ctx.sys
          sysOk := ctx.sysOk
          headers := by
            show Aiur.Library.List.RepList Refine.headerNodeEnum Refine.RepShardHeader _ Hr.toL _
            rw [eHr]
            exact Aiur.Library.List.repList_heapMono₂ _ repShardHeader_mono x123 hHr
          headersWf := fun hd' hm => ctx.headersWf hd' (by simp [headersL]; exact .inr hm)
          proofs := by
            show Aiur.Library.List.RepList Refine.proofNodeEnum Refine.RepProof _ Pr.toL _
            rw [ePr]
            exact Aiur.Library.List.repList_heapMono₂ _ Refine.repProof_mono x123 hPr
          proofsWf := fun q' hm => ctx.proofsWf q' (by simp [proofsL]; exact .inr hm)
          pinned := repRound_mono (x2.trans x3) hrest
          pinnedWf := restPins_wf ctx.pinnedWf
          input := RepBytes.mono x123 ctx.input
          lch := repExt_mono x123 ctx.lch
          fch := repExt_mono x123 ctx.fch
          z0 := repExt_mono x123 ctx.z0 }
      have hsh' : shard + 1 + (headersL Hr).length < 2 ^ 32 := by
        rw [hlenH] at hsh
        rw [headersL_toL, eHr]
        omega
      obtain ⟨x4, hok', hlast'⟩ := ih hlen ctx' hOod hS2w hInpLen
        (fun hp1 => restPins_small (hPinsAll hp1)) hsh' hsum eRec
        (hb.mono fun c hc => sub hc (.inr (.inr (.inr rfl))))
        (hsamp.mono fun c hc => sub hc (.inr (.inr (.inr rfl))))
      refine ⟨x123.trans x4, ?_, ?_⟩
      · simp only [verifyShardsWithFloorF, hok]; simpa using hok'
      · simp only [verifyShardsWithFloorF, hok]; simpa using hlast'

/-- **`StarkVerifier::verify_shards` refines `verifyShardsWithFloorF fuel 1`** with zero open leaves. -/
theorem verify_shards_refinesF {fuel : Nat}
    {S : SysKey} {H : ShardHeaderList} {P : ShardProofList} {N : OpenedRound} {shard : Nat}
    {inp : ByteList} {lch fch z0 acc : ExtGl}
    {sv hv pv nv iv lv fv zv av r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ctx : ShardsCtx S H P N inp lch fch z0 h sv hv pv nv iv lv fv zv)
    (hOod : OodKeyOk S.circuits S.prepIndices)
    (hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18)
    (hInpLen : byteListLen inp < 2 ^ 58)
    (hPinsAll : S.params.pinning = 1 →
      ∀ pins ∈ N.toL, pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17)
    (hsh : shard + (headersL H).length < 2 ^ 32) (hacc : RepExt h acc av)
    (ob : ObsFn W "StarkVerifier::verify_shards" [sv, hv, pv, nv, natV shard, iv, lv, fv, zv, av]
      h r h' cs)
    (hb : Bounded cs) (hsamp : SampleBound fuel cs) :
    Heap.Extends h h' ∧
      (verifyShardsWithFloorF fuel 1 S H P N shard inp lch fch z0 acc).ok = 1 ∧
      RepExt h' (verifyShardsWithFloorF fuel 1 S H P N shard inp lch fch z0 acc).lastAcc r :=
  verify_shards_leF fuel cs.length (le_refl _) ctx hOod hS2w hInpLen hPinsAll hsh hacc ob hb hsamp

/-! ## Lenient batch challenges segment (`batch_challenges_segF`) -/

private theorem batch_challenges_segF {fuel : Nat}
    {S : SysKey} {H : ShardHeaderList} {M : BatchMessageList} {N : OpenedRound}
    {sv capv xPar xTl xC xCom xIdx hv mv pv bv nv xZ xL xF xIn : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hS : RepSys h S sv) (hSok : SysOk S) (hTl : RepU64List h S.transcriptLimbs xTl)
    (hC : RepSysCircuits h S.circuits xC) (hIdx : RepOptIdxs h S.prepIndices xIdx)
    (hcap : RepDigestList h (optCommitCap S.prepCommit) capv)
    (hH : RepHeaders h H hv) (hHlen : (headersL H).length ≤ 65536)
    (hHok : ∀ hd ∈ headersL H, Refine.Transcript.HeaderOk hd)
    (hM : RepMessages h M mv) (hMok : Refine.Transcript.MessagesOk M)
    (hBinp : Refine.Transcript.BatchInputOk S.transcriptLimbs (optCommitCap S.prepCommit) H M)
    (hN : RepRound h N nv) (wfN : ProofDes.PinnedWf countBound S.params.pinning N)
    (seg : MultiStarkSource.Aggregate.Obs.«StarkVerifier::verify_batch».Seg_pgmiovbd capv xPar xTl
      xC xCom xIdx hv mv pv nv sv bv h (.tuple [xZ, xL, xF, xIn]) h' cs)
    (hb : Bounded cs) (hsamp : SampleBound fuel cs) :
    Heap.Extends h h' ∧ (batchChallengesF fuel S H M N).ok = 1 ∧
      byteListLen (batchChallengesF fuel S H M N).input = 56 ∧
      (S.params.pinning = 1 → pinsOk S.circuits S.prepIndices H N = 1) ∧
      RepExt h' (batchChallengesF fuel S H M N).z0 xZ ∧
      RepExt h' (batchChallengesF fuel S H M N).lch xL ∧
      RepExt h' (batchChallengesF fuel S H M N).fch xF ∧
      RepBytes h' (batchChallengesF fuel S H M N).input xIn := by
  have hpinC : Canon S.params.pinning := by
    have := hSok.2.2.2.2.2.2.2.1
    have hp : p = 18446744069414584321 := rfl
    unfold Canon; omega
  have hHn32 : (headersL H).length < 2 ^ 32 := by omega
  cases seg with
  | n0 m1 cs1 m2 cs2 l f i ePin ldN eFs hr hh hcalls =>
    obtain ⟨rfl, hpin⟩ := sys_pinning_refines hS ePin
    have hp0 : S.params.pinning = 0 :=
      natCast_inj hpinC (by simp [Canon, p]) (by simpa using (Value.field.inj hpin).symm)
    rw [← roundNodeEnum_eq] at ldN
    have hN0 := round_eq_nil (repList_nil hN ldN)
    subst hN0 hh
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hr
    obtain ⟨x, hok, hlen56, l', f', i', hr', hl, hf, hi⟩ :=
      Refine.Transcript.batch_fiat_shamir_refinesF (fuel := fuel) hTl hcap hH hM hHok hHn32 hMok
        hBinp (hsamp.mono fun c hc => by rw [hcalls]; simp [hc]) eFs
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr'
    obtain ⟨rfl, rfl, rfl⟩ := hr'
    have hbc : batchChallengesF fuel S H M .nil =
        let bfs := batchFiatShamirF fuel S.transcriptLimbs (optCommitCap S.prepCommit) H M
        { ok := bfs.ok, z0 := extZero, lch := bfs.lch, fch := bfs.fch, input := bfs.input } := by
      simp [batchChallengesF, hp0]
    rw [hbc]
    exact ⟨x, hok, hlen56, fun h1 => by omega, ⟨extV_extZero.symm, extOk_zero⟩, hl, hf, hi⟩
  | n1 m1 cs1 v m2 cs2 cs3 ePin ePins hv1 eFs hcalls =>
    obtain ⟨rfl, hpin⟩ := sys_pinning_refines hS ePin
    have hp1 : S.params.pinning = 1 := natV_eq_one' hpinC hpin.symm
    have wfN' : ProofDes.OpenedRoundWf countBound N := by
      rcases wfN with ⟨h0, -⟩ | ⟨-, w⟩
      · omega
      · exact w
    obtain ⟨rfl, rfl⟩ := pins_ok_refines len3_leaf H hC hIdx hH hN wfN' hSok.widths ePins
    have hpo : pinsOk S.circuits S.prepIndices H N = 1 := by
      rcases pinsOk_bit S.circuits S.prepIndices H N with e | e
      · rw [e] at hv1; simp [natV] at hv1
      · exact e
    have hPinInp := (pinsInputOk_of_pinsOk hSok hHlen hpo).1
    obtain ⟨x, hok, hlen56, z', l', f', i', hr', hz, hl, hf, hi⟩ :=
      Refine.Transcript.pinned_fiat_shamir_refinesF (fuel := fuel) hTl hcap hH hM hN hHok hHn32
        hMok hBinp hPinInp (hb.mono fun c hc => by rw [hcalls]; simp [hc])
        (hsamp.mono fun c hc => by rw [hcalls]; simp [hc]) eFs
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hr'
    have hbc : batchChallengesF fuel S H M N =
        pinnedFiatShamirF fuel S.transcriptLimbs (optCommitCap S.prepCommit) H M N := by
      simp [batchChallengesF, hp1, hpo]
    rw [hbc]
    exact ⟨x, hok, hlen56, fun _ => hpo, hz, hl, hf, hi⟩

/-! ## Unconditional lenient `verify_batch_refinesF` -/

/-- The claims returned by `StarkVerifier::verify_batch(sys, batch)` always represent
`batchClaims B.headers` in the final heap (independent of sampler fuel or claim bounds). -/
theorem verify_batch_claims_refines {S : SysKey} {B : BatchProof} {sv bv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hBr : Refine.RepBatch h B bv)
    (ob : ObsFn W "StarkVerifier::verify_batch" [sv, bv] h r h' cs) :
    Heap.Extends h h' ∧ RepU64ListList h' (batchClaims B.headers) r := by
  have hB := repBatch_of_rep hBr
  obtain ⟨xH0, xM0, xP0, xN0, hbv, hH, -, -, -⟩ := id hB
  rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::verify_batch».obs ob with
    ⟨xH, xM, xP, xN, vCnt, m2, csCnt, vLen, m1, csLen, vBnd, m3, csBnd, vBud, m4, csBud, vLP,
      vLH, m5, csLP, m6, csLH, vPr, m7, csPr, xPar, xTl, xC, xCom, xIdx, vW, m8, csW, vCap, m9,
      csCap, m10, csSeg, xZ, xL, xF, xIn, vAcc, m11, csAcc, vTot, m12, csSh, vZ, m13, csZ, csCl,
      hbat, eLen, eCnt, _, eBnd, _, eBud, _, eLP, eLH, _, ePr, _, _, eW, _, eCap,
      seg, eAcc, eSh, eZ, _, eCl, _⟩
  rw [hbv] at hbat
  simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hbat
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hbat
  have xSeg : Heap.Extends m9 m10 := by
    cases seg with
    | n0 _ _ _ _ _ _ _ ePin _ eFs _ hh _ =>
      subst hh; exact ePin.heap_extends.trans eFs.heap_extends
    | n1 _ _ _ _ _ _ _ ePin ePins _ eFs _ =>
      exact (ePin.heap_extends.trans ePins.heap_extends).trans eFs.heap_extends
  have ext13 : Heap.Extends h m13 :=
    (((((((((((eLen.heap_extends.trans eCnt.heap_extends).trans eBnd.heap_extends).trans
      eBud.heap_extends).trans eLP.heap_extends).trans eLH.heap_extends).trans
      ePr.heap_extends).trans eW.heap_extends).trans eCap.heap_extends).trans
      xSeg).trans eAcc.heap_extends).trans eSh.heap_extends).trans eZ.heap_extends
  obtain ⟨x14, hcl⟩ := batch_claims_refines concatClaims_leaf B.headers (repHeaders_mono ext13 hH) eCl
  exact ⟨ext13.trans x14, hcl⟩

/-- **`StarkVerifier::verify_batch(sys, batch)` refines `verifyBatchWithFloorF fuel 1`** with
**zero open leaves**: discharges every callee internally from `readSystem` invariants, `BatchProofOk`,
`ClaimsTotalOk (batchClaims B.headers) (2 ^ 32)`, `Bounded cs`, and `SampleBound fuel cs`. -/
theorem verify_batch_refinesF {fuel : Nat} {S : SysKey} {B : BatchProof} {sv bv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hSr : Refine.RepSys h S sv) (hSok : SysOk S)
    (hOod : OodKeyOk S.circuits S.prepIndices)
    (hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18)
    (hTlLen : S.transcriptLimbs.toL.length < 2 ^ 20)
    (hCapLen : (digestsL (optCommitCap S.prepCommit)).length ≤ 1)
    (hBr : Refine.RepBatch h B bv)
    (hBok : ProofDes.BatchProofOk S.params.pinning B)
    (hClTotal : ClaimsTotalOk (batchClaims B.headers) (2 ^ 32))
    (ob : ObsFn W "StarkVerifier::verify_batch" [sv, bv] h r h' cs)
    (hb : Bounded cs) (hsamp : SampleBound fuel cs) :
    Heap.Extends h h' ∧ (verifyBatchWithFloorF fuel 1 S B).ok = 1 ∧
      RepU64ListList h' (verifyBatchWithFloorF fuel 1 S B).claims r := by
  have hS := repSys_of_rep hSr
  have hB := repBatch_of_rep hBr
  obtain ⟨xH0, xM0, xP0, xN0, hbv, hH, hM, hP, hN⟩ := id hB
  have hHP : Refine.RepShardHeaderList h B.headers xH0 ∧ Refine.RepProofList h B.proofs xP0 := by
    obtain ⟨a, b, c, d, hv', ha, -, hc, -⟩ := hBr
    rw [hbv] at hv'
    simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hv'
    obtain ⟨rfl, -, rfl, -⟩ := hv'
    exact ⟨ha, hc⟩
  obtain ⟨xPar0, xTl0, xC0, xCom0, xIdx0, hsv, hPar, hTl, hC, hCom, hIdx⟩ := id hS
  obtain ⟨wfH, wfM, wfP, wfN⟩ := hBok
  rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::verify_batch».obs ob with
    ⟨xH, xM, xP, xN, vCnt, m2, csCnt, vLen, m1, csLen, vBnd, m3, csBnd, vBud, m4, csBud, vLP,
      vLH, m5, csLP, m6, csLH, vPr, m7, csPr, xPar, xTl, xC, xCom, xIdx, vW, m8, csW, vCap, m9,
      csCap, m10, csSeg, xZ, xL, xF, xIn, vAcc, m11, csAcc, vTot, m12, csSh, vZ, m13, csZ, csCl,
      hbat, eLen, eCnt, hCnt, eBnd, hBnd, eBud, hBud, eLP, eLH, hLeq, ePr, hPr, hsys, eW, hW, eCap,
      seg, eAcc, eSh, eZ, hZ, eCl, hcalls⟩
  have sub : ∀ {l : List (Call F)}, (∀ c ∈ l, c ∈ cs) → Bounded l := fun hl => hb.mono hl
  have subS : ∀ {l : List (Call F)}, (∀ c ∈ l, c ∈ cs) → SampleBound fuel l := fun hl => hsamp.mono hl
  rw [hbv] at hbat
  simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hbat
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hbat
  rw [hsv] at hsys
  simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hsys
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hsys
  -- 1. shard count
  obtain ⟨rfl, rfl⟩ := lenHeaders_leaf RepHeader hH eLen
  have hnB : (headersL B.headers).length < countBound := wfH.1
  have hp : p = 18446744069414584321 := rfl
  have hcb : countBound = 2 ^ 56 := rfl
  have hnp : (headersL B.headers).length < p := by omega
  obtain ⟨x2, hcnt⟩ := shardCountLeaf eCnt (sub fun c hc => by rw [hcalls]; simp [hc])
  have hcnt1 := hcnt hCnt
  rw [val_natCast hnp] at hcnt1
  have hHlenLe : (headersL B.headers).length ≤ 65536 := by
    unfold shardCountOk at hcnt1
    split at hcnt1
    · simp at hcnt1
    · rename_i hne
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hne
      omega
  -- 2. key & header bounds, row budget
  obtain ⟨x3, hbnd⟩ := batchBoundsLeaf_of_lookupCounts (repSys_mono x2 hS) hSok
    (lookupCountsOk_of_oodKeyOk hOod) (repHeaders_mono x2 hH) eBnd
  have hbnd1 := hbnd hBnd
  have x23 := x2.trans x3
  obtain ⟨x4, hbud⟩ := rowBudgetLeaf (repSys_mono x23 hS) hSok (repHeaders_mono x23 hH) wfH hbnd1
    eBud (sub fun c hc => by rw [hcalls]; simp [hc])
  have hbud1 := hbud hBud
  have x24 := x23.trans x4
  obtain ⟨hlk, hrows⟩ : ¬ (lookupsCountOk S.circuits == 0) = true ∧
      batchRowsOk (circuitRowWeights S.circuits) B.headers 0 = 1 := by
    unfold batchBoundsOk at hbnd1
    split at hbnd1
    · simp at hbnd1
    · exact ⟨by assumption, hbnd1⟩
  -- 3. one proof per header
  obtain ⟨rfl, rfl⟩ := lenProofs_leaf RepProof (repProofs_mono x24 hP) eLP
  obtain ⟨rfl, rfl⟩ := lenHeaders_leaf RepHeader (repHeaders_mono x24 hH) eLH
  have hpB : (proofsL B.proofs).length < countBound := wfP.1
  have hpl : (proofsL B.proofs).length = (headersL B.headers).length :=
    natCast_inj (by unfold Canon; omega) hnp (Value.field.inj hLeq)
  -- 4. closure messages & widths
  obtain ⟨x7, hpr⟩ := closurePairsLeaf (repMessages_mono x24 hM) wfM ePr
    (sub fun c hc => by rw [hcalls]; simp [hc])
  have hpr1 := hpr hPr
  have x27 := x24.trans x7
  obtain ⟨x8, hw⟩ := closureWidthsLeaf (repSysCircuits_mono x27 hC) hSok (repHeaders_mono x27 hH)
    wfH (repMessages_mono x27 hM) wfM eW (sub fun c hc => by rw [hcalls]; simp [hc])
  have hw1 := hw hW
  obtain ⟨x9, hcap⟩ := opt_commit_cap_refines (repOptCommit_mono (x27.trans x8) hCom) eCap
  have x29 := (x27.trans x8).trans x9
  -- 5. derive HeaderOk, MessagesOk, and BatchInputOk from batch bounds + claims bound
  have hHdrBnds := batchRowsOk_header_bounds _ _ _ hrows
  have hCircLt : S.circuits.toL.length < 2 ^ 16 := by
    rw [← circuitsL_toL]; exact hSok.2.2.2.2.2.2.2.2.1
  have hClHdr := (header_claimsOk_of_batch hClTotal).1
  have hHok : ∀ hd ∈ headersL B.headers, Refine.Transcript.HeaderOk hd := by
    intro hd hhd
    have hb := hHdrBnds hd hhd
    rw [circuitRowWeights_len'] at hb
    exact ⟨by omega, (wfH.2 hd hhd).2.2.1.2, hClHdr hd hhd⟩
  have hMpair := closurePairsBoundsLeaf_closed (by rw [hpr1]; exact Nat.one_ne_zero)
  have hMok : Refine.Transcript.MessagesOk B.messages :=
    ⟨by omega, fun m hm => by have := hMpair.2 m hm; omega⟩
  have hBinp : Refine.Transcript.BatchInputOk S.transcriptLimbs (optCommitCap S.prepCommit)
      B.headers B.messages := by
    refine batchInputOk_of_bounds hTlLen hCapLen hHlenLe (fun hd hhd => ?_) hClTotal hMpair
    have hb := hHdrBnds hd hhd
    rw [circuitRowWeights_len'] at hb
    obtain ⟨d, hdEq, -⟩ := (wfH.2 hd hhd).2.1
    exact ⟨by omega, by omega, by rw [hdEq]; rfl⟩
  -- 6. batch challenges (lenient!)
  obtain ⟨x10, hch, hInp56, hPo1, hz, hl, hf, hi⟩ := batch_challenges_segF (fuel := fuel)
    (repSys_mono x29 hS) hSok (repU64List_mono x29 hTl) (repSysCircuits_mono x29 hC)
    (repOptIdxs_mono x29 hIdx) hcap (repHeaders_mono x29 hH) hHlenLe hHok
    (repMessages_mono x29 hM) hMok hBinp (repRound_mono x29 hN) wfN seg
    (sub fun c hc => by rw [hcalls]; simp [hc])
    (subS fun c hc => by rw [hcalls]; simp [hc])
  have x210 := x29.trans x10
  -- 7. messages accumulator
  obtain ⟨x11, hmok, hacc⟩ := messagesAccLeaf ⟨extV_extZero.symm, extOk_zero⟩
    (repMessages_mono x210 hM) wfM hl hf eAcc (sub fun c hc => by rw [hcalls]; simp [hc])
  -- 8. shard loop (lenient!)
  rw [← natV_zero] at eSh
  have x211 := x210.trans x11
  have ctx : ShardsCtx S B.headers B.proofs B.pinned
      (batchChallengesF fuel S B.headers B.messages B.pinned).input
      (batchChallengesF fuel S B.headers B.messages B.pinned).lch
      (batchChallengesF fuel S B.headers B.messages B.pinned).fch
      (batchChallengesF fuel S B.headers B.messages B.pinned).z0 m11 sv xH0 xP0 xN0 xIn xL xF xZ :=
    { sys := Refine.repSys_mono x211 hSr
      sysOk := hSok
      headers := Refine.repShardHeaderList_mono x211 hHP.1
      headersWf := wfH.2
      proofs := Refine.repProofList_mono x211 hHP.2
      proofsWf := wfP.2
      pinned := repRound_mono x211 hN
      pinnedWf := by
        rcases wfN with ⟨-, e⟩ | ⟨-, w⟩
        · rw [e]; simp [roundL]
        · exact w.2
      input := RepBytes.mono x11 hi
      lch := repExt_mono x11 hl
      fch := repExt_mono x11 hf
      z0 := repExt_mono x11 hz }
  have hPinsAll : S.params.pinning = 1 →
      ∀ pins ∈ B.pinned.toL, pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17 :=
    fun hp1 => (pinsInputOk_of_pinsOk hSok hHlenLe (hPo1 hp1)).2
  obtain ⟨x12, hsok, htot⟩ := verify_shards_refinesF (fuel := fuel) (shard := 0) ctx hOod hS2w
    (by omega) hPinsAll (by omega) hacc eSh
    (sub fun c hc => by rw [hcalls]; simp [hc])
    (subS fun c hc => by rw [hcalls]; simp [hc])
  obtain ⟨x13, hz0⟩ := extIsZero_leaf htot eZ
  rw [hZ] at hz0
  have hz1 : extIsZero (verifyShardsWithFloorF fuel 1 S B.headers B.proofs B.pinned 0
      (batchChallengesF fuel S B.headers B.messages B.pinned).input
      (batchChallengesF fuel S B.headers B.messages B.pinned).lch
      (batchChallengesF fuel S B.headers B.messages B.pinned).fch
      (batchChallengesF fuel S B.headers B.messages B.pinned).z0
      (messagesAcc extZero B.messages (batchChallengesF fuel S B.headers B.messages B.pinned).lch
        (batchChallengesF fuel S B.headers B.messages B.pinned).fch).lastAcc).lastAcc = 1 := by
    rcases extIsZero_bit _ with e | e
    · rw [e] at hz0; simp [natV] at hz0
    · exact e
  -- 9. claims
  obtain ⟨x14, hcl⟩ := batch_claims_refines concatClaims_leaf B.headers
    (repHeaders_mono (x211.trans (x12.trans x13)) hH) eCl
  -- 10. assemble verifyBatchWithFloorF fuel 1 S B = { ok := 1, claims := batchClaims B.headers }
  have hcnt2 : ¬ ((shardHeaderListLen B.headers == 0 || shardHeaderListLen B.headers > 65536) = true) := by
    rw [shardHeaderListLen_eq]
    unfold shardCountOk at hcnt1
    split at hcnt1
    · simp at hcnt1
    · assumption
  have hcw : ¬ (((assertClosureWidthsLoop B.messages (systemRomWidths S.circuits) 0).fst == 0 ||
      (assertClosureWidthsLoop B.messages (systemRomWidths S.circuits) 0).snd >
        shardHeaderListLen B.headers * natListLen (systemRomWidths S.circuits)) = true) := by
    unfold closureWidthsOk at hw1
    simp only at hw1
    split at hw1
    · simp at hw1
    · assumption
  have hpl' : shardProofListLen B.proofs = shardHeaderListLen B.headers := by
    rw [shardProofListLen_eq, shardHeaderListLen_eq, hpl]
  have hmir : verifyBatchWithFloorF fuel 1 S B = { ok := 1, claims := batchClaims B.headers } := by
    unfold verifyBatchWithFloorF
    simp [hcnt2, hpl', hlk, hrows, hbud1, hpr1, hcw, hch, hmok, hsok, hz1]
  refine ⟨x211.trans (x12.trans (x13.trans x14)), by rw [hmir], by rw [hmir]; exact hcl⟩

/-! ## Unconditional lenient `verify_batch_at` & canonical byte-core corollaries -/

/-- **`StarkVerifier::verify_batch_at(sys, idx, len, claims)` refines `verifyBatchWithFloorF fuel 1`**
with zero open leaves: extracts `assertSameClaims (batchClaims B.headers) C = 1` first so the
caller's `ClaimsTotalOk C (2 ^ 32)` discharges every batch transcript & shard bound automatically. -/
theorem verify_batch_at_refinesF {fuel : Nat} {S : SysKey} {C : U64ListList} {i : F}
    {sv lenv cv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hS : Refine.RepSys h S sv) (hSok : SysOk S)
    (hOod : OodKeyOk S.circuits S.prepIndices)
    (hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18)
    (hTlLen : S.transcriptLimbs.toL.length < 2 ^ 20)
    (hCapLen : (digestsL (optCommitCap S.prepCommit)).length ≤ 1)
    (hC : RepU64ListList h C cv) (hCtotal : ClaimsTotalOk C (2 ^ 32))
    (ob : ObsFn W "StarkVerifier::verify_batch_at" [sv, .field i, lenv, cv] h r h' cs)
    (hb : Bounded cs) (hsamp : SampleBound fuel cs) :
    Heap.Extends h h' ∧ r = .field 1 ∧
      ∃ B : BatchProof, ProofDes.BatchProofOk S.params.pinning B ∧
        (verifyBatchWithFloorF fuel 1 S B).ok = 1 ∧
        assertSameClaims (verifyBatchWithFloorF fuel 1 S B).claims C = 1 := by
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
  -- First extract `assertSameClaims (batchClaims B.headers) C = 1` to lift `ClaimsTotalOk`!
  obtain ⟨x2', hcl'⟩ := verify_batch_claims_refines hB eVer
  obtain ⟨-, hsame1, -⟩ := Refine.Mmcs.assert_same_claims_refines eSame.erase hcl'
    (repU64ListList_mono (x1.trans x2') hC)
  have hBtotal : ClaimsTotalOk (batchClaims B.headers) (2 ^ 32) :=
    claimsTotalOk_of_same hsame1 hCtotal
  -- Now run `verify_batch_refinesF`!
  obtain ⟨x2, hvok, hcl⟩ := verify_batch_refinesF (fuel := fuel)
    (Refine.repSys_mono x1 hS) hSok hOod hS2w hTlLen hCapLen hB hok hBtotal eVer
    (hb.mono fun c hc => by rw [hcalls]; simp [hc])
    (hsamp.mono fun c hc => by rw [hcalls]; simp [hc])
  obtain ⟨-, hsame2, -⟩ := Refine.Mmcs.assert_same_claims_refines eSame.erase hcl
    (repU64ListList_mono (x1.trans x2) hC)
  exact ⟨ext, hr, B, hok, hvok, hsame2⟩

/-- **Byte-core refinement of `StarkVerifier::verify_batch_at` for ANY sampler fuel `fuel`**:
given valid system bytes `kb` (`readSystem`) and valid claims bytes `cb` (`readClaims`) with
`ClaimsTotalOk (readClaims cb).val (2 ^ 32)`, produces a canonical proof `ByteArray` `pb`
accepted by `Refine.Lenient.verifyBatchBytesCoreF fuel 1`. -/
theorem verify_batch_at_coreF {fuel : Nat} {kb cb : ByteList} {i : F}
    {sv lenv cv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hSys : (readSystem kb).ok = 1) (hCl : (readClaims cb).ok = 1)
    (hS : Refine.RepSys h (readSystem kb).val sv)
    (hC : RepU64ListList h (readClaims cb).val cv)
    (hCtotal : ClaimsTotalOk (readClaims cb).val (2 ^ 32))
    (ob : ObsFn W "StarkVerifier::verify_batch_at" [sv, .field i, lenv, cv] h r h' cs)
    (hb : Bounded cs) (hsamp : SampleBound fuel cs) :
    Heap.Extends h h' ∧ r = .field 1 ∧
      ∃ pb : ByteArray,
        verifyBatchBytesCoreF fuel 1 kb cb (WireBridge.ofBytes pb.data.toList) = 1 := by
  obtain ⟨hSok, hOod, hS2w, hTlLen, hCapLen⟩ := readSystem_extra_ok hSys
  obtain ⟨ext, hr, B, hBok, hvok, hsame⟩ :=
    verify_batch_at_refinesF hS hSok hOod hS2w hTlLen hCapLen hC hCtotal ob hb hsamp
  obtain ⟨pb, -, hcore⟩ := verifyBatchBytesCoreF_of_accept hSys hCl hBok hvok hsame hCtotal.toShort
  exact ⟨ext, hr, pb, hcore⟩

/-- **Strict fuel-64 specialization**: under `SampleBound 64 cs`, `StarkVerifier::verify_batch_at`
produces a canonical proof `ByteArray` accepted by `CompressWrapPure.verifyBatchBytesCore 1`. -/
theorem verify_batch_at_core_64 {kb cb : ByteList} {i : F}
    {sv lenv cv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hSys : (readSystem kb).ok = 1) (hCl : (readClaims cb).ok = 1)
    (hS : Refine.RepSys h (readSystem kb).val sv)
    (hC : RepU64ListList h (readClaims cb).val cv)
    (hCtotal : ClaimsTotalOk (readClaims cb).val (2 ^ 32))
    (ob : ObsFn W "StarkVerifier::verify_batch_at" [sv, .field i, lenv, cv] h r h' cs)
    (hb : Bounded cs) (hsamp : SampleBound 64 cs) :
    Heap.Extends h h' ∧ r = .field 1 ∧
      ∃ pb : ByteArray,
        verifyBatchBytesCore 1 kb cb (WireBridge.ofBytes pb.data.toList) = 1 := by
  obtain ⟨ext, hr, pb, hcore⟩ := verify_batch_at_coreF hSys hCl hS hC hCtotal ob hb hsamp
  rw [verifyBatchBytesCoreF_64] at hcore
  exact ⟨ext, hr, pb, hcore⟩

/-- info: 'Refine.StarkVerifier.verify_shards_refinesF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_shards_refinesF

/-- info: 'Refine.StarkVerifier.verify_batch_refinesF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_batch_refinesF

/-- info: 'Refine.StarkVerifier.verify_batch_at_refinesF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_batch_at_refinesF

/-- info: 'Refine.StarkVerifier.verify_batch_at_coreF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_batch_at_coreF

/-- info: 'Refine.StarkVerifier.verify_batch_at_core_64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_batch_at_core_64

end Refine.StarkVerifier
