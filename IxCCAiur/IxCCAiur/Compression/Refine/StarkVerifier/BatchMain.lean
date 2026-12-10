import IxCCAiur.Compression.Refine.StarkVerifier.BatchShards
import IxCCAiur.Compression.Refine.StarkVerifier.BatchPins
import IxCCAiur.Compression.Refine.StarkVerifier.BatchClaims
import IxCCAiur.Compression.Refine.StarkVerifier.BoundsBatch
import IxCCAiur.Compression.RowBudgetSpec
import Ix.Cert.MultiStarkSource.Obs.Sv4Shard

/-! # The batch verifier (`Refine.StarkVerifier.BatchMain`)

`StarkVerifier::verify_batch(sys, batch)` checks the shard count, the key's lookup and row
bounds, the row budget, one proof per header and the closure messages, draws the batch
challenges (`z₀`, `β`, `γ` and the transcript every shard forks from; under pinning after
checking the layout of the claimed values at `z₀`; where the mirror's challenger samples
succeed), accumulates the messages, runs every shard
and checks that the accumulators sum to zero, and returns the headers' claims. Every step is a
step of `CompressWrapPure.verifyBatchWithFloor 1` (with the batch challenges of
`batchChallenges` inlined), so an accepting derivation makes the mirror accept with the claims
it returns. -/

set_option autoImplicit false

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open Refine.ProofDes (headersL proofsL messagesL roundL extssL extsL countBound)

/-! ## Small callees -/

/-- `StarkVerifier::sys_pinning(sys)` is the key's pinning flag. -/
def SysPinningLeaf : Prop :=
  ∀ {S : SysKey} {sv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepSys h S sv → ObsFn W "StarkVerifier::sys_pinning" [sv] h r h' cs →
    h' = h ∧ r = natV S.params.pinning

/-- `StarkVerifier::opt_commit_cap(commit)` is `optCommitCap`. -/
def OptCommitCapLeaf : Prop :=
  ∀ {oc : OptCommit} {ov r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepOptCommit h oc ov → ObsFn W "StarkVerifier::opt_commit_cap" [ov] h r h' cs →
    Heap.Extends h h' ∧ RepDigestList h' (optCommitCap oc) r

/-! ## Bits -/

theorem shardCountOk_bit (n : Nat) : shardCountOk n = 0 ∨ shardCountOk n = 1 := by
  unfold shardCountOk; split <;> simp

theorem extIsZero_bit (e : ExtGl) : extIsZero e = 0 ∨ extIsZero e = 1 := by
  have g : ∀ x, glIsZero x = 0 ∨ glIsZero x = 1 := by
    intro x; unfold glIsZero; split <;> simp
  unfold extIsZero
  rcases g e.c0 with h0 | h0 <;> rcases g e.c1 with h1 | h1 <;> simp [h0, h1]
  exact g e.c2

theorem natV_eq_one' {n : Nat} (hn : Canon n) (e : (natV n : SourceValue F) = .field 1) :
    n = 1 :=
  natCast_inj hn (by simp [Canon, p]) (by simpa using Value.field.inj e)

/-- Any non-empty `StarkVerifier::verify_shards` derivation forces `S.params.logBlowup = 2`
via shard 0's `StarkVerifier::verify_shard` inner-preset check. -/
theorem verify_shards_obs_lb2 {S : SysKey} {H : ShardHeaderList}
    {sv hv pv nv shv iv lv fv zv av r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hS : RepSys h S sv) (hSok : SysOk S) (hH : RepHeaders h H hv) (hne : H ≠ .nil)
    (ob : ObsFn W "StarkVerifier::verify_shards" [sv, hv, pv, nv, shv, iv, lv, fv, zv, av] h r h' cs) :
    S.params.logBlowup = 2 := by
  rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::verify_shards».obs ob with
    ⟨ldH, -, -, -, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ldH, _, _, eVS, _, _, _, _⟩
  · cases hdrL_nil hH ldH; exact (hne rfl).elim
  · obtain ⟨_, _, _, _, xLb, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _,
      _, _, _, _, _,
      _, _, _, _, _, _,
      hsysEq, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hlb2, _⟩ :=
      MultiStarkSource.Aggregate.Obs.«StarkVerifier::verify_shard».obs eVS
    obtain ⟨pv0, _, _, _, _, hSv, ⟨hpv0, _⟩, -⟩ := hS
    rw [hSv, hpv0] at hsysEq
    simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hsysEq
    obtain ⟨⟨rfl, -⟩, -⟩ := hsysEq
    have clb : Canon S.params.logBlowup := by
      have := hSok.1; have hp : p = 18446744069414584321 := rfl; unfold Canon; omega
    exact natCast_inj clb (canon_of_lt (by omega)) (by simpa using Value.field.inj hlb2)

/-! ## The batch challenges -/

/-- The result of the batch-challenge segment of `verify_batch` (the `match` on the pinning
flag): the mirror's `batchChallenges` accepts and the four values represent its result. -/
theorem batch_challenges_seg {Q : ShardSide} (L : VerifyBatchLeaves Q) (Lpin : SysPinningLeaf)
    (Llen3 : LengthLeaf MultiStarkSource.Aggregate.Obs.Names.«Lists::length<[Field; 3]>»
      extNodeEnum)
    {S : SysKey} {H : ShardHeaderList} {M : BatchMessageList} {N : OpenedRound}
    {sv capv xPar xTl xC xCom xIdx hv mv pv bv nv xZ xL xF xIn : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hS : RepSys h S sv) (hSok : SysOk S) (hTl : RepU64List h S.transcriptLimbs xTl)
    (hC : RepSysCircuits h S.circuits xC) (hIdx : RepOptIdxs h S.prepIndices xIdx)
    (hcap : RepDigestList h (optCommitCap S.prepCommit) capv)
    (hH : RepHeaders h H hv) (wfH : ProofDes.ShardHeaderListWf countBound H)
    (hM : RepMessages h M mv) (wfM : ProofDes.BatchMessageListWf countBound M)
    (hN : RepRound h N nv) (wfN : ProofDes.PinnedWf countBound S.params.pinning N)
    (hfs : if S.params.pinning = 1 then
      (pinnedFiatShamir S.transcriptLimbs (optCommitCap S.prepCommit) H M N).ok = 1
      else (batchFiatShamir S.transcriptLimbs (optCommitCap S.prepCommit) H M).ok = 1)
    (seg : MultiStarkSource.Aggregate.Obs.«StarkVerifier::verify_batch».Seg_pgmiovbd capv xPar xTl
      xC xCom xIdx hv mv pv nv sv bv h (.tuple [xZ, xL, xF, xIn]) h' cs)
    (hb : Bounded cs) :
    Heap.Extends h h' ∧ (batchChallenges S H M N).ok = 1 ∧
      RepExt h' (batchChallenges S H M N).z0 xZ ∧ RepExt h' (batchChallenges S H M N).lch xL ∧
      RepExt h' (batchChallenges S H M N).fch xF ∧
      RepBytes h' (batchChallenges S H M N).input xIn := by
  have hpinC : Canon S.params.pinning := by
    have := hSok.2.2.2.2.2.2.2.1
    have hp : p = 18446744069414584321 := rfl
    unfold Canon; omega
  cases seg with
  | n0 m1 cs1 m2 cs2 l f i ePin ldN eFs hr hh hcalls =>
    obtain ⟨rfl, hpin⟩ := Lpin hS ePin
    have hp0 : S.params.pinning = 0 :=
      natCast_inj hpinC (by simp [Canon, p]) (by simpa using (Value.field.inj hpin).symm)
    rw [← roundNodeEnum_eq] at ldN
    have hN0 := round_eq_nil (repList_nil hN ldN)
    subst hN0 hh
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hr
    have hok : (batchFiatShamir S.transcriptLimbs (optCommitCap S.prepCommit) H M).ok = 1 := by
      split at hfs
      · omega
      · exact hfs
    obtain ⟨x, l', f', i', hr', hl, hf, hi⟩ := L.batchFs hTl hcap hH wfH hM wfM hok eFs
      (hb.mono fun c hc => by rw [hcalls]; simp [hc])
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr'
    obtain ⟨rfl, rfl, rfl⟩ := hr'
    have hbc : batchChallenges S H M .nil =
        let bfs := batchFiatShamir S.transcriptLimbs (optCommitCap S.prepCommit) H M
        { ok := bfs.ok, z0 := extZero, lch := bfs.lch, fch := bfs.fch, input := bfs.input } := by
      simp [batchChallenges, hp0]
    rw [hbc]
    exact ⟨x, hok, ⟨extV_extZero.symm, extOk_zero⟩, hl, hf, hi⟩
  | n1 m1 cs1 v m2 cs2 cs3 ePin ePins hv1 eFs hcalls =>
    obtain ⟨rfl, hpin⟩ := Lpin hS ePin
    have hp1 : S.params.pinning = 1 := natV_eq_one' hpinC hpin.symm
    have wfN' : ProofDes.OpenedRoundWf countBound N := by
      rcases wfN with ⟨h0, -⟩ | ⟨-, w⟩
      · omega
      · exact w
    have hw : ∀ c ∈ circuitsL S.circuits, c.mainWidth < 2 ^ 16 ∧ c.prepWidth < 2 ^ 16 :=
      hSok.widths
    obtain ⟨rfl, rfl⟩ := pins_ok_refines Llen3 H hC hIdx hH hN wfN' hw ePins
    have hpo : pinsOk S.circuits S.prepIndices H N = 1 := by
      rcases pinsOk_bit S.circuits S.prepIndices H N with e | e
      · rw [e] at hv1; simp [natV] at hv1
      · exact e
    have hok : (pinnedFiatShamir S.transcriptLimbs (optCommitCap S.prepCommit) H M N).ok = 1 := by
      split at hfs
      · exact hfs
      · omega
    obtain ⟨x, z', l', f', i', hr', hz, hl, hf, hi⟩ := L.pinnedFs hTl hcap hH wfH hM wfM hN
      wfN' hok eFs (hb.mono fun c hc => by rw [hcalls]; simp [hc])
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hr'
    have hbc : batchChallenges S H M N =
        pinnedFiatShamir S.transcriptLimbs (optCommitCap S.prepCommit) H M N := by
      simp [batchChallenges, hp1, hpo]
    rw [hbc]
    exact ⟨x, hok, hz, hl, hf, hi⟩

/-! ## `verify_batch` -/

/-- **`StarkVerifier::verify_batch(sys, batch)` refines `verifyBatchWithFloor 1`**, given the
refinements of its callees: on a key `S` and a well-formed batch proof `B` (the reader's
`BatchProofOk`) in the layouts of `Refine.Rep`, where the mirror's challenger samples succeed
(`BatchSide Q S B`), an accepting derivation whose calls satisfy the execution bound makes the
mirror accept, and its result holds the mirror's claims. -/
theorem verify_batch_refines_of {Q : ShardSide} (L : VerifyBatchLeaves Q) (Lpin : SysPinningLeaf)
    (Lcap : OptCommitCapLeaf)
    (Llen3 : LengthLeaf MultiStarkSource.Aggregate.Obs.Names.«Lists::length<[Field; 3]>»
      extNodeEnum)
    {S : SysKey} {B : BatchProof} {sv bv r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (hSr : Refine.RepSys h S sv) (hSok : SysOk S) (hBr : Refine.RepBatch h B bv)
    (hBok : ProofDes.BatchProofOk S.params.pinning B) (hside : BatchSide Q S B)
    (ob : ObsFn W "StarkVerifier::verify_batch" [sv, bv] h r h' cs) (hb : Bounded cs) :
    Heap.Extends h h' ∧ (verifyBatchWithFloor 1 S B).ok = 1 ∧
      RepU64ListList h' (verifyBatchWithFloor 1 S B).claims r := by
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
      vLH, m5, csLP, m6, csLH, vPr, m7, csPr, xPar, xTl, xC, xCom, xIdx, vFM, mFM, csFM,
      vW, m8, csW, vU, mU, csU,
      vCap, m9, csCap, m10, csSeg, xZ, xL, xF, xIn, vAcc, m11, csAcc, vTot, m12, csSh, vZ, m13,
      csZ, csCl,
      hbat, eLen, eCnt, hCnt, eBnd, hBnd, eBud, hBud, eLP, eLH, hLeq, ePr, hPr, hsys, eFM, hFM,
      eW, hW, eU, hU, eCap, seg, eAcc, eSh, eZ, hZ, eCl, hcalls⟩
  have sub : ∀ {l : List (Call F)}, (∀ c ∈ l, c ∈ cs) → Bounded l := fun hl => hb.mono hl
  rw [hbv] at hbat
  simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hbat
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hbat
  rw [hsv] at hsys
  simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hsys
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hsys
  -- the shard count
  obtain ⟨rfl, rfl⟩ := L.lenHeaders RepHeader hH eLen
  have hnB : (headersL B.headers).length < countBound := wfH.1
  have hp : p = 18446744069414584321 := rfl
  have hcb : countBound = 2 ^ 56 := rfl
  have hnp : (headersL B.headers).length < p := by omega
  obtain ⟨x2, hcnt⟩ := L.shardCount eCnt (sub fun c hc => by rw [hcalls]; simp [hc])
  have hcnt1 := hcnt hCnt
  rw [val_natCast hnp] at hcnt1
  -- key and header bounds, row budget
  obtain ⟨x3, hbnd⟩ := L.batchBounds (repSys_mono x2 hS) hSok (repHeaders_mono x2 hH) wfH eBnd
    (sub fun c hc => by rw [hcalls]; simp [hc])
  have hbnd1 := hbnd hBnd
  have x23 := x2.trans x3
  obtain ⟨x4, hbud⟩ := L.rowBudget (repSys_mono x23 hS) hSok (repHeaders_mono x23 hH) wfH hbnd1
    eBud
    (sub fun c hc => by rw [hcalls]; simp [hc])
  have hbud1 := hbud hBud
  have x24 := x23.trans x4
  -- one proof per header
  obtain ⟨rfl, rfl⟩ := L.lenProofs RepProof (repProofs_mono x24 hP) eLP
  obtain ⟨rfl, rfl⟩ := L.lenHeaders RepHeader (repHeaders_mono x24 hH) eLH
  have hpB : (proofsL B.proofs).length < countBound := wfP.1
  have hpl : (proofsL B.proofs).length = (headersL B.headers).length :=
    natCast_inj (by unfold Canon; omega) hnp (Value.field.inj hLeq)
  -- closure messages
  obtain ⟨x7, hpr⟩ := L.closurePairs (repMessages_mono x24 hM) wfM ePr
    (sub fun c hc => by rw [hcalls]; simp [hc])
  have hpr1 := hpr hPr
  have x27 := x24.trans x7
  obtain ⟨-, xFM, hfm⟩ := assert_no_forbidden_memseg_refines
    (repSysCircuits_mono x27 hC) hSok.circuitOk eFM
  have x27f := x27.trans xFM
  obtain ⟨x8, hw⟩ := L.closureWidths (repSysCircuits_mono x27f hC) hSok (repHeaders_mono x27f hH)
    wfH (repMessages_mono x27f hM) wfM eW (sub fun c hc => by rw [hcalls]; simp [hc])
  have hw1 := hw hW
  have x28 := x27f.trans x8
  obtain ⟨-, xU, hunseg⟩ := assert_unsegmented_rom_shards_ok_refines
    (repSysCircuits_mono x28 hC) hSok.circuitOk (repHeaders_mono x28 hH) wfH.1 eU
  obtain ⟨x9, hcap⟩ := Lcap (repOptCommit_mono (x28.trans xU) hCom) eCap
  have x29 := (x28.trans xU).trans x9
  -- the batch challenges
  obtain ⟨x10, hch, hz, hl, hf, hi⟩ := batch_challenges_seg L Lpin Llen3 (repSys_mono x29 hS) hSok
    (repU64List_mono x29 hTl) (repSysCircuits_mono x29 hC) (repOptIdxs_mono x29 hIdx) hcap
    (repHeaders_mono x29 hH) wfH (repMessages_mono x29 hM) wfM (repRound_mono x29 hN) wfN
    hside.1 seg
    (sub fun c hc => by rw [hcalls]; simp [hc])
  have x210 := x29.trans x10
  -- the messages' accumulator
  obtain ⟨x11, hmok, hacc⟩ := L.messagesAcc ⟨extV_extZero.symm, extOk_zero⟩
    (repMessages_mono x210 hM) wfM hl hf eAcc (sub fun c hc => by rw [hcalls]; simp [hc])
  -- the shards
  rw [← natV_zero] at eSh
  have x211 := x210.trans x11
  have ctx : ShardsCtx S B.headers B.proofs B.pinned
      (batchChallenges S B.headers B.messages B.pinned).input
      (batchChallenges S B.headers B.messages B.pinned).lch
      (batchChallenges S B.headers B.messages B.pinned).fch
      (batchChallenges S B.headers B.messages B.pinned).z0 m11 sv xH0 xP0 xN0 xIn xL xF xZ :=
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
  obtain ⟨x12, hsok, htot⟩ := verify_shards_refines (shard := 0) L.verifyShard L.eg3Add ctx
    hside.2 (by simpa using hnp) hacc eSh (sub fun c hc => by rw [hcalls]; simp [hc])
  obtain ⟨x13, hz0⟩ := L.extIsZero htot eZ
  rw [hZ] at hz0
  have hz1 : extIsZero (verifyShardsWithFloor 1 S B.headers B.proofs B.pinned 0
      (batchChallenges S B.headers B.messages B.pinned).input
      (batchChallenges S B.headers B.messages B.pinned).lch
      (batchChallenges S B.headers B.messages B.pinned).fch
      (batchChallenges S B.headers B.messages B.pinned).z0
      (messagesAcc extZero B.messages (batchChallenges S B.headers B.messages B.pinned).lch
        (batchChallenges S B.headers B.messages B.pinned).fch).lastAcc).lastAcc = 1 := by
    rcases extIsZero_bit (verifyShardsWithFloor 1 S B.headers B.proofs B.pinned 0
      (batchChallenges S B.headers B.messages B.pinned).input
      (batchChallenges S B.headers B.messages B.pinned).lch
      (batchChallenges S B.headers B.messages B.pinned).fch
      (batchChallenges S B.headers B.messages B.pinned).z0
      (messagesAcc extZero B.messages (batchChallenges S B.headers B.messages B.pinned).lch
        (batchChallenges S B.headers B.messages B.pinned).fch).lastAcc).lastAcc with e | e
    · rw [e] at hz0; simp [natV] at hz0
    · exact e
  -- the claims
  obtain ⟨x14, hcl⟩ := batch_claims_refines L.concatClaims B.headers
    (repHeaders_mono (x211.trans (x12.trans x13)) hH) eCl
  -- the mirror
  have hcnt2 : ¬ ((shardHeaderListLen B.headers == 0 || shardHeaderListLen B.headers > 65536)
      = true) := by
    rw [shardHeaderListLen_eq]
    unfold shardCountOk at hcnt1
    split at hcnt1
    · simp at hcnt1
    · assumption
  obtain ⟨hlk, hcpulls, hrows⟩ : ¬ (lookupsCountOk S.circuits == 0) = true ∧
      ¬ (circuitCallPullsOk S.circuits == 0) = true ∧
      batchRowsOk (circuitRowWeights S.circuits) B.headers 0 = 1 := by
    unfold batchBoundsOk at hbnd1
    split at hbnd1
    · simp at hbnd1
    · split at hbnd1
      · simp at hbnd1
      · exact ⟨by assumption, by assumption, hbnd1⟩
  have hHne : B.headers ≠ .nil := by
    intro h0; rw [h0] at hcnt2; simp [shardHeaderListLen] at hcnt2
  have hlb2 : S.params.logBlowup = 2 :=
    verify_shards_obs_lb2 (repSys_mono x211 hS) hSok (repHeaders_mono x211 hH) hHne eSh
  have hbud1' : rowBudgetOkWithFloor 1 S B.headers = 1 := by
    change rowBudgetOk S B.headers = 1
    rw [RowBudgetSpec.rowBudgetOk_eq_floor0_of_lb2 S B.headers hlb2]
    exact hbud1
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
  have hmir : verifyBatchWithFloor 1 S B = { ok := 1, claims := batchClaims B.headers } := by
    unfold verifyBatchWithFloor
    simp [hcnt2, hpl', hlk, hcpulls, hrows, hbud1', hpr1, hfm, hcw, hunseg, hch, hmok, hsok, hz1]
  refine ⟨x211.trans (x12.trans (x13.trans x14)), by rw [hmir], by rw [hmir]; exact hcl⟩

end Refine.StarkVerifier
