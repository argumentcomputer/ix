import Ix.Cert.MultiStark.VerifierRefinement.Ood
import Ix.Cert.MultiStark.VerifierRefinement.Transcript
import Ix.Cert.MultiStark.VerifierRefinement.Shape
import Ix.Cert.MultiStark.VerifierRefinement.Pcs

/-! # Inner Aiur Protocol `v6` verifier refinement, part 4: shards and batches

This file compares the per-shard verifier `verifyShardWithOpts` and the batch verifiers
`verifyBatch` / `verifyBatchTensorCapped` of `Ix.Cert.MultiStark.Verifier` with CertiFRI's
`shardOkTensor` and `verifyBatchTensor`. The CertiFRI side is instantiated with
`prunedMmcs (baseHasherSep .v6Batch)`, `prunedMmcs (ext3HasherSep .v6Batch)` and
`challenger3V6Batch`, starting from the `v6` preamble state `v6BatchInit sys`.

This verifier targets **inner Aiur Protocol `v6` batch proofs** (`logFinalPolyLen = 0`,
`maxLogArity = 1`, binary folding). Multi-arity Endpoint 1 shrunk proofs
(`maxLogArity = 3`, `logFinalPolyLen = 8`) and `v6-zk` proofs require the multi-arity
verifier extension.

* `verifyShard_refines_shardOkTensor`: an accepted shard (under `checkSystemWithFloor` and
  `shardTensorChallengeCapOk`) satisfies `shardOkTensor` and returns CertiFRI's `residual`.
* `verifyBatch_refines_verifyBatchTensor`: `verifyBatch sys batch maxLogDeg = some claims`
  plus the explicit arithmetic challenge-count cap `shardTensorChallengeCapOk` (`kCol + kOpen ≤ 32`)
  for each shard implies `verifyBatchTensor … (v6BatchInit sys) sys.toCertiFri batch.toCertiFri = true`.
* `verifyBatchBytes_refines_verifyBatchTensor`: the byte-level corollary for `verifyBatchBytes`.
* `verifyBatchTensorCapped_refines_verifyBatchTensor` and
  `verifyBatchBytesTensorCapped_refines_verifyBatchTensor`: **zero-residual-hypothesis**
  refinements for the capped wrappers `verifyBatchTensorCapped` / `verifyBatchBytesTensorCapped`,
  which enforce `shardTensorChallengeCapOk` (`kCol + kOpen ≤ 32`) at runtime while leaving the
  closure-manifest-pinned `verifyBatch` / `verifyBatchBytes` definitions unchanged.

**Discharged from verifier acceptance:**
* the batch transcript, i.e. the lookup challenges (`batchChallenger_refines`);
* the batch size checks and the message accumulator;
* for each shard:
  * **C1 (`Cryptix.CertiFRI.Stark.shapeOk`)** (`shard_shapeOk` in `VerifierRefinement.Shape`);
  * the per-shard transcript, i.e. `mainChallenges` (`shardAirChallenges_refines`);
  * the header equalities and the claims accumulator;
  * **C6 PCS (`Cryptix.CertiFRI.Fri.verifyClaimsFromTensor`, including `widthsUniform`,
    `openingClaims` equivalence, `shardFriChallenges` = `transcriptFromTensor`, `widthsOk`
    derived from `prunedMmcs` Merkle openings, and `logMaxHeight ≤ 32`)**
    (`shard_verifyClaimsFromTensor` in `VerifierRefinement.Pcs`);
  * `zetaOk` and `constraintsOk`, via `checkCircuitOod_refines_circuitOk` on every active circuit;
  * the residual;
* the final residual sum.

The sole remaining arithmetic check between `verifyBatch` and `Cryptix.CertiFRI.Stark.tensorCapOk` is
`shardTensorChallengeCapOk` (`kCol + kOpen ≤ 32`), which is enforced explicitly at runtime by
`verifyBatchTensorCapped` / `verifyBatchBytesTensorCapped`.
-/

namespace Ix.Cert.MultiStark

open Cryptix.CertiFRI Cryptix.CertiFRI.P3

section BatchRefinement

private theorem array_getD_of_getElem?_some' {α : Type} {a : Array α} {i : Nat} {v d : α}
    (h : a[i]? = some v) : a.getD i d = v := by
  rw [Array.getD_eq_getD_getElem?, h]; rfl

private theorem forIn_range_eq_list_range' {m : Type → Type} [Monad m] {β : Type}
    (n : Nat) (init : β) (f : Nat → β → m (ForInStep β)) :
    forIn [:n] init f = forIn (List.range n) init f :=
  forIn_range_eq_list_range_vr n init f

private theorem bne3_false {α β γ : Type} [BEq α] [BEq β] [BEq γ] {a a' : α} {b b' : β}
    {c c' : γ} (h : ¬ ((a != a' || b != b' || c != c') = true)) :
    (a == a') = true ∧ (b == b') = true ∧ (c == c') = true := by
  simp only [bne] at h
  cases h1 : (a == a') <;> cases h2 : (b == b') <;> cases h3 : (c == c') <;> simp_all

private theorem true_of_not_not {b : Bool} (h : ¬ ((!b) = true)) : b = true := by
  cases b <;> simp_all

/-- What one iteration of the out-of-domain loop of `verifyShardWithOpts` certifies. -/
def ShardStepOk (sys : StarkSystem) (p : ShardProof) (beta gamma alpha zeta : EF)
    (acc : EF) (pos : Nat) (acc' : EF) : Prop :=
  acc' = p.intermediateAccumulators.getD pos 0 ∧
    (!(Cryptix.CertiFRI.fieldPowTwo zeta (p.logDegrees.getD pos 0) == 1)) = true ∧
    Cryptix.CertiFRI.Stark.circuitOk
      (sys.toCertiFri.circuits.getD ((activeCircuitIndices p.active).getD pos 0) default)
      (p.logDegrees.getD pos 0) beta gamma acc acc' alpha zeta
      (Cryptix.CertiFRI.Stark.preprocessedRows sys.toCertiFri p.toCertiFri
        ((activeCircuitIndices p.active).getD pos 0))
      (p.stage1OpenedValues.getD pos #[]) (p.stage2OpenedValues.getD pos #[])
      ((p.quotientOpenedValues.getD pos #[]).getD 0 #[]) = true

private theorem ite_none_bind_eq_some {c : Prop} [Decidable c] {α β : Type} {f : α → Option β}
    {rest : Option β} {r : β} (h : (if c then (none : Option α) >>= f else rest) = some r) :
    ¬ c ∧ rest = some r := by
  by_cases hc : c
  · simp [hc] at h
  · simp only [hc, ↓reduceIte] at h; exact ⟨hc, h⟩

private theorem num_ok {n m : Nat} (h : ¬ ((n == 0 || m != n) = true)) : n ≠ 0 ∧ m = n := by
  refine ⟨fun h0 => h (by simp [h0]), ?_⟩
  by_cases hne : m = n
  · exact hne
  · exact absurd (by simp [bne, hne]) h

private theorem shard_step_finish {sys : StarkSystem} {p : ShardProof}
    {beta gamma alpha zeta acc : EF} {pos ci ld : Nat} {c : SysCircuit} {accNext : EF}
    {s1 s2 qPts : Array (Array EF)} {s1Cur s1Next s2Cur s2Next qRow pc pn : Array EF}
    (hci : (activeCircuitIndices p.active)[pos]? = some ci) (hc : sys.circuits[ci]? = some c)
    (hld : p.logDegrees[pos]? = some ld) (hacc : p.intermediateAccumulators[pos]? = some accNext)
    (hs1 : p.stage1OpenedValues[pos]? = some s1) (hs1c : s1[0]? = some s1Cur)
    (hs1n : s1[1]? = some s1Next)
    (hs2 : p.stage2OpenedValues[pos]? = some s2) (hs2c : s2[0]? = some s2Cur)
    (hs2n : s2[1]? = some s2Next)
    (hq : p.quotientOpenedValues[pos]? = some qPts) (hqr : qPts[0]? = some qRow)
    (hp0 : (Cryptix.CertiFRI.Stark.preprocessedRows sys.toCertiFri p.toCertiFri ci).getD 0 #[] = pc)
    (hp1 : (Cryptix.CertiFRI.Stark.preprocessedRows sys.toCertiFri p.toCertiFri ci).getD 1 #[] = pn)
    (hck : checkCircuitOod c ld pc pn s1Cur s1Next s2Cur s2Next qRow beta gamma acc accNext
      alpha zeta = true) :
    ShardStepOk sys p beta gamma alpha zeta acc pos accNext := by
  have hciD : (activeCircuitIndices p.active).getD pos 0 = ci := array_getD_of_getElem?_some' hci
  have hcD : sys.toCertiFri.circuits.getD ci default = c.toCertiFri := by
    show (sys.circuits.map SysCircuit.toCertiFri).getD ci default = _
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, hc]; rfl
  have hldD : p.logDegrees.getD pos 0 = ld := array_getD_of_getElem?_some' hld
  have haccD : p.intermediateAccumulators.getD pos 0 = accNext := array_getD_of_getElem?_some' hacc
  have hs1D : p.stage1OpenedValues.getD pos #[] = s1 := array_getD_of_getElem?_some' hs1
  have hs2D : p.stage2OpenedValues.getD pos #[] = s2 := array_getD_of_getElem?_some' hs2
  have hqD : p.quotientOpenedValues.getD pos #[] = qPts := array_getD_of_getElem?_some' hq
  have hqrD : qPts.getD 0 #[] = qRow := array_getD_of_getElem?_some' hqr
  obtain ⟨hne1, hok⟩ := checkCircuitOod_refines_circuitOk c ld pc pn s1Cur s1Next s2Cur s2Next
    qRow beta gamma acc accNext alpha zeta _ hp0 hp1 s1 s2
    (array_getD_of_getElem?_some' hs1c) (array_getD_of_getElem?_some' hs1n)
    (array_getD_of_getElem?_some' hs2c) (array_getD_of_getElem?_some' hs2n) hck
  unfold ShardStepOk
  rw [hciD, hcD, hldD, haccD, hs1D, hs2D, hqD, hqrD]
  have hne1' : (!(Cryptix.CertiFRI.fieldPowTwo zeta ld == 1)) = true := by simpa using hne1
  exact ⟨rfl, hne1', hok⟩

/-- **Shard refinement.** An accepted shard under a structurally valid system
(`checkSystemWithFloor`) and the Tier-2 tensor challenge cap `shardTensorChallengeCapOk`
(`kCol + kOpen ≤ 32`) passes CertiFRI's `shardOkTensor` under the shared batch state and
lookup challenges, and its residual is CertiFRI's `residual`. Both C1 (`shapeOk`) and C6's
PCS verification (`verifyClaimsFromTensor`, `widthsOk`, `logMaxHeight ≤ 32`) are fully
discharged from acceptance. -/
theorem verifyShard_refines_shardOkTensor {sys : StarkSystem} {h : ShardHeader} {shardIdx : Nat}
    {p : ShardProof} {bs : ChallengerState} {beta gamma r : EF} {allowBelowFloor : Bool}
    (hbs : bs.exhausted = false)
    (hsys : checkSystemWithFloor sys allowBelowFloor = true)
    (hv : verifyShardWithOpts sys h shardIdx p bs beta gamma false = some r)
    (hcap : shardTensorChallengeCapOk sys p = true) :
    Cryptix.CertiFRI.Stark.shardOkTensor (prunedMmcs (baseHasherSep .v6Batch))
        (prunedMmcs (ext3HasherSep .v6Batch)) challenger3V6Batch sys.toCertiFri bs beta gamma
        shardIdx h.toCertiFri p.toCertiFri = true ∧
      Cryptix.CertiFRI.Stark.residual p.toCertiFri = r := by
  unfold verifyShardWithOpts at hv
  dsimp only at hv
  obtain ⟨hhdr, hv⟩ := ite_none_bind_eq_some hv
  obtain ⟨hnum, hv⟩ := ite_none_bind_eq_some hv
  obtain ⟨⟨alpha, zeta, post⟩, hair, hv⟩ := option_bind_eq_some' hv
  obtain ⟨hz, hv⟩ := ite_none_bind_eq_some hv
  obtain ⟨⟨shape, commits, points, values⟩, hpcsIn, hv⟩ := option_bind_eq_some' hv
  obtain ⟨hfriShape', hv⟩ := ite_none_bind_eq_some hv
  obtain ⟨friCh, hfriCh, hv⟩ := option_bind_eq_some' hv
  obtain ⟨hvFri', hv⟩ := ite_none_bind_eq_some hv
  obtain ⟨acc0, hacc0, hv⟩ := option_bind_eq_some' hv
  obtain ⟨accF, hloop, hv⟩ := option_bind_eq_some' hv
  have hfriShape : Fri.shapeOk (F := F) sys.params.toFriParams shape commits points values
      p.openingProof = true := true_of_not_not hfriShape'
  have hvFri : verifyFriTensorWith (prunedMmcs (baseHasherSep .v6Batch))
      (prunedMmcs (ext3HasherSep .v6Batch)) sys.params.toFriParams shape commits points values
      p.openingProof friCh = true := true_of_not_not hvFri'
  have hr : accF = r := Option.some.inj hv
  rw [forIn_range_eq_list_range'] at hloop
  have traj := forIn_option_trajectory (ShardStepOk sys p beta gamma alpha zeta) _ _ _ _ hloop
  obtain ⟨st, hst0, hstn, hR⟩ := traj (by
    intro pos acc r hb
    obtain ⟨ci, hci, hb⟩ := option_bind_eq_some' hb
    obtain ⟨c, hc, hb⟩ := option_bind_eq_some' hb
    obtain ⟨ld, hld, hb⟩ := option_bind_eq_some' hb
    obtain ⟨accNext, hacc, hb⟩ := option_bind_eq_some' hb
    obtain ⟨s1, hs1, hb⟩ := option_bind_eq_some' hb
    obtain ⟨s1Cur, hs1c, hb⟩ := option_bind_eq_some' hb
    obtain ⟨s1Next, hs1n, hb⟩ := option_bind_eq_some' hb
    obtain ⟨s2, hs2, hb⟩ := option_bind_eq_some' hb
    obtain ⟨s2Cur, hs2c, hb⟩ := option_bind_eq_some' hb
    obtain ⟨s2Next, hs2n, hb⟩ := option_bind_eq_some' hb
    obtain ⟨qPts, hq, hb⟩ := option_bind_eq_some' hb
    obtain ⟨qRow, hqr, hb⟩ := option_bind_eq_some' hb
    obtain ⟨prepSlot, hps, hb⟩ := option_bind_eq_some' hb
    split at hb
    · rename_i slot prepOpened hpo
      obtain ⟨pts, hpts, hb⟩ := option_bind_eq_some' hb
      obtain ⟨p0, hp0, hb⟩ := option_bind_eq_some' hb
      obtain ⟨p1, hp1, hb⟩ := option_bind_eq_some' hb
      obtain ⟨pp, hpp, hb⟩ := option_bind_eq_some' hb
      have hpp' : (p0, p1) = pp := Option.some.inj hpp
      subst hpp'
      obtain ⟨hck, hb⟩ := ite_none_bind_eq_some hb
      refine ⟨accNext, (Option.some.inj hb).symm, ?_⟩
      have hrows : Cryptix.CertiFRI.Stark.preprocessedRows sys.toCertiFri p.toCertiFri ci = pts := by
        unfold Cryptix.CertiFRI.Stark.preprocessedRows
        have hidx : sys.toCertiFri.preprocessedIndices.getD ci none = some slot :=
          array_getD_of_getElem?_some' hps
        rw [hidx]
        show (p.preprocessedOpenedValues.getD #[]).getD slot #[] = pts
        rw [hpo]
        exact array_getD_of_getElem?_some' hpts
      exact shard_step_finish hci hc hld hacc hs1 hs1c hs1n hs2 hs2c hs2n hq hqr
        (by rw [hrows]; exact array_getD_of_getElem?_some' hp0)
        (by rw [hrows]; exact array_getD_of_getElem?_some' hp1) (true_of_not_not hck)
    · obtain ⟨pp, hpp, hb⟩ := option_bind_eq_some' hb
      have hpp' : ((#[], #[]) : Array EF × Array EF) = pp := Option.some.inj hpp
      subst hpp'
      obtain ⟨hck, hb⟩ := ite_none_bind_eq_some hb
      refine ⟨accNext, (Option.some.inj hb).symm, ?_⟩
      have hrows : Cryptix.CertiFRI.Stark.preprocessedRows sys.toCertiFri p.toCertiFri ci = #[] := by
        unfold Cryptix.CertiFRI.Stark.preprocessedRows
        have hidx : sys.toCertiFri.preprocessedIndices.getD ci none = none :=
          array_getD_of_getElem?_some' hps
        rw [hidx]
      exact shard_step_finish hci hc hld hacc hs1 hs1c hs1n hs2 hs2c hs2n hq hqr
        (by rw [hrows]; rfl) (by rw [hrows]; rfl) (true_of_not_not hck)
    · obtain ⟨_, hnone, _⟩ := option_bind_eq_some' hb
      cases hnone)
  -- Facts from the guards + discharged C1 (`shapeOk`) and C6 (`verifyClaimsFromTensor` + `tensorCapOk`).
  obtain ⟨hactB, hstageB, hldB⟩ := bne3_false hhdr
  obtain ⟨hn0, hIA⟩ := num_ok hnum
  obtain ⟨hmain, hpostEx, _, _⟩ := shardAirChallenges_refines hbs hair
  have hshape : Cryptix.CertiFRI.Stark.shapeOk sys.toCertiFri p.toCertiFri = true :=
    shard_shapeOk hsys hn0 hIA hpcsIn hfriShape
  obtain ⟨hpcs'', hlogH, hshardSh⟩ :=
    shard_verifyClaimsFromTensor hpostEx hn0 hpcsIn hfriShape hfriCh hvFri
  have hcap' : Cryptix.CertiFRI.Stark.tensorCapOk sys.toCertiFri.fri
      (Fri.claimShape (Cryptix.CertiFRI.Stark.openingClaims sys.toCertiFri p.toCertiFri zeta)) = true :=
    shard_tensorCapOk hlogH hshardSh hcap
  have hlen : (Cryptix.CertiFRI.Stark.activeIndices p.toCertiFri.active).length =
      (activeCircuitIndices p.active).size := by
    show (Cryptix.CertiFRI.Stark.activeIndices p.active).length = _
    rw [← activeCircuitIndices_toList, Array.length_toList]
  have hRat : ∀ pos, pos < (activeCircuitIndices p.active).size →
      ShardStepOk sys p beta gamma alpha zeta (st pos) pos (st (pos + 1)) := by
    intro pos hpos
    have := hR pos (by simpa using hpos)
    simpa using this
  have hprev : ∀ pos, pos < (activeCircuitIndices p.active).size →
      st pos = if pos = 0 then acc0 else p.intermediateAccumulators.getD (pos - 1) 0 := by
    intro pos hpos
    cases pos with
    | zero => simpa using hst0
    | succ j =>
      obtain ⟨h1, _⟩ := hRat j (by omega)
      simpa using h1
  have hstn' : st (activeCircuitIndices p.active).size = r := by
    rw [← hr, ← hstn, List.length_range]
  refine ⟨?_, ?_⟩
  · have hzeta : (zeta == 0) = false := by
      cases hzz : (zeta == GoldilocksExt3.zero)
      · rfl
      · exact absurd hzz hz
    have hzOk : Cryptix.CertiFRI.Stark.zetaOk p.toCertiFri zeta = true := by
      unfold Cryptix.CertiFRI.Stark.zetaOk
      rw [Bool.and_eq_true, List.all_eq_true]
      refine ⟨by simp [hzeta], ?_⟩
      intro pos hpos
      rw [List.mem_range, hlen] at hpos
      exact (hRat pos hpos).2.1
    have hcons : Cryptix.CertiFRI.Stark.constraintsOk sys.toCertiFri p.toCertiFri beta gamma acc0 alpha
        zeta = true := by
      unfold Cryptix.CertiFRI.Stark.constraintsOk
      rw [List.all_eq_true]
      rintro ⟨ci, pos⟩ hmem
      rw [List.mem_zipIdx_iff_getElem?] at hmem
      change (Cryptix.CertiFRI.Stark.activeIndices p.active)[pos]? = some ci at hmem
      rw [← activeCircuitIndices_toList, Array.getElem?_toList] at hmem
      have hpos : pos < (activeCircuitIndices p.active).size := by
        by_contra hge
        rw [Array.getElem?_eq_none (by omega)] at hmem
        cases hmem
      have hciD : (activeCircuitIndices p.active).getD pos 0 = ci :=
        array_getD_of_getElem?_some' hmem
      obtain ⟨hnext, _, hok⟩ := hRat pos hpos
      rw [hciD, hprev pos hpos, hnext] at hok
      exact hok
    have hcl : Cryptix.CertiFRI.Stark.claimsAccumulator beta gamma h.toCertiFri.claims = (true, acc0) :=
      claimsAccumulator?_refines beta gamma h.claims hacc0
    have hact' : (h.toCertiFri.active == p.toCertiFri.active) = true := hactB
    have hld' : (h.toCertiFri.logDegrees == p.toCertiFri.logDegrees) = true := hldB
    have hcommit : (h.toCertiFri.stage1Commit == p.toCertiFri.stage1Commit) = true := by
      show (h.stage1Trace.getD 0 default == p.commitments.stage1Trace.getD 0 default) = true
      rw [eq_of_beq hstageB]; exact beq_self_eq_true _
    unfold Cryptix.CertiFRI.Stark.shardOkTensor Cryptix.CertiFRI.Stark.checkAfterChallengesTensor
    simp only [Bool.and_eq_true]
    generalize hch : Cryptix.CertiFRI.Stark.mainChallenges
        (InputProof := (prunedMmcs (baseHasherSep .v6Batch)).MultiProof)
        (CommitProof := (prunedMmcs (ext3HasherSep .v6Batch)).MultiProof) challenger3V6Batch
        (challenger3V6Batch.observe bs (Cryptix.CertiFRI.Stark.observeNat shardIdx)) p.toCertiFri = ch
    obtain rfl : ch = { alpha := alpha, zeta := zeta, state := post } := hch.symm.trans hmain
    generalize hacc : Cryptix.CertiFRI.Stark.claimsAccumulator (F := F) (EF := EF) _ _ _ = accP
    obtain rfl : accP = (true, acc0) := hacc.symm.trans hcl
    exact ⟨⟨⟨⟨hshape, hact'⟩, hcommit⟩, hld'⟩, rfl, ⟨⟨hzOk, hcap'⟩, hpcs''⟩, hcons⟩
  · unfold Cryptix.CertiFRI.Stark.residual
    obtain ⟨hlast, _, _⟩ := hRat ((activeCircuitIndices p.active).size - 1) (by omega)
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0), hstn'] at hlast
    rw [hlast]
    show p.intermediateAccumulators.back?.getD 0 = _
    rw [Array.back?, hIA, Array.getD_eq_getD_getElem?]

private theorem ite_false_eq_true {c : Prop} [Decidable c] {rest : Bool}
    (h : (if c then false else rest) = true) : ¬ c ∧ rest = true := by
  by_cases hc : c
  · simp [hc] at h
  · simp only [hc, ↓reduceIte] at h; exact ⟨hc, h⟩

private theorem validatePreamble_facts {sys : StarkSystem} {batch : BatchProof} {m : Nat}
    {a b : Bool} (h : validatePreambleWithFloor sys batch m a b = true) :
    checkSystemWithFloor sys a = true ∧
      batch.preamble.headers.size ≠ 0 ∧ batch.proofs.size = batch.preamble.headers.size := by
  unfold validatePreambleWithFloor at h
  obtain ⟨h1, h⟩ := ite_false_eq_true h
  obtain ⟨h2, h⟩ := ite_false_eq_true h
  obtain ⟨h3, _⟩ := ite_false_eq_true h
  refine ⟨true_of_not_not h1, ?_, ?_⟩
  · intro h0; exact h2 (by simp [h0])
  · by_contra hne; exact h3 (by simp [bne, hne])

private theorem array_mem_of_getElem? {α : Type} {a : Array α} {i : Nat} {x : α}
    (h : a[i]? = some x) : x ∈ a := by
  rw [Array.getElem?_eq_some_iff] at h
  obtain ⟨hi, rfl⟩ := h
  exact Array.getElem_mem hi

private theorem foldl_eq_of_steps {α β : Type} (f : β → α → β) (L : List α) (a : Nat → β)
    (h : ∀ i (hi : i < L.length), a (i + 1) = f (a i) L[i]) : L.foldl f (a 0) = a L.length := by
  suffices hk : ∀ k, k ≤ L.length → (L.take k).foldl f (a 0) = a k by
    simpa using hk L.length (Nat.le_refl _)
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    rw [List.take_add_one, List.foldl_append, ih (by omega), List.getElem?_eq_getElem (by omega)]
    simp [h k (by omega)]

/-- **Batch refinement.** If the native Lean inner-Aiur `v6` batch verifier `verifyBatch` accepts
and every shard satisfies the Tier-2 arithmetic tensor challenge cap `shardTensorChallengeCapOk`
(`kCol + kOpen ≤ 32`), CertiFRI's tensor-batched multi-STARK batch verifier `verifyBatchTensor`
accepts the translated batch from `v6BatchInit sys`. Both C1 (`shapeOk`) and C6's PCS checks
(`verifyClaimsFromTensor`, `widthsOk`, `logMaxHeight ≤ 32`) are fully discharged. -/
theorem verifyBatch_refines_verifyBatchTensor {sys : StarkSystem} {batch : BatchProof}
    {maxLogDeg : Nat} {claims : Array (Array F)}
    (hv : verifyBatch sys batch maxLogDeg = some claims)
    (hcap : ∀ p ∈ batch.proofs, shardTensorChallengeCapOk sys p = true) :
    Cryptix.CertiFRI.Stark.verifyBatchTensor (prunedMmcs (baseHasherSep .v6Batch))
      (prunedMmcs (ext3HasherSep .v6Batch)) challenger3V6Batch (v6BatchInit sys)
      sys.toCertiFri batch.toCertiFri = true := by
  unfold verifyBatch verifyBatchWithFloor at hv
  dsimp only at hv
  obtain ⟨hpre, hv⟩ := ite_none_bind_eq_some hv
  obtain ⟨⟨bs, beta, gamma⟩, hbc, hv⟩ := option_bind_eq_some' hv
  obtain ⟨total0, hmsg, hv⟩ := option_bind_eq_some' hv
  obtain ⟨stF, hloop, hv⟩ := option_bind_eq_some' hv
  obtain ⟨htot, _⟩ := ite_none_bind_eq_some hv
  obtain ⟨hSysOk, hH0, hPH⟩ := validatePreamble_facts (true_of_not_not hpre)
  obtain ⟨hlc, hbsEx⟩ := batchChallenger_refines hbc
  have hmsgs := messagesAccumulator?_refines beta gamma batch.preamble.messages hmsg
  rw [forIn_range_eq_list_range'] at hloop
  have traj := fun R => forIn_option_trajectory R _ _ _ _ hloop
  obtain ⟨st, hst0, hstn, hR⟩ := traj (fun st s st' => ∃ hdr prf res,
      batch.preamble.headers[s]? = some hdr ∧ batch.proofs[s]? = some prf ∧
      verifyShardWithOpts sys hdr s prf bs beta gamma false = some res ∧
      st'.1 = st.1.add res) (by
    intro s acc r hb
    split at hb
    · rename_i hdr hhdr
      split at hb
      · rename_i prf hprf
        obtain ⟨res, hres, hb⟩ := option_bind_eq_some' hb
        exact ⟨_, (Option.some.inj hb).symm, hdr, prf, res, hhdr, hprf, hres, rfl⟩
      · obtain ⟨_, hn, _⟩ := option_bind_eq_some' hb
        cases hn
    · obtain ⟨_, hn, _⟩ := option_bind_eq_some' hb
      cases hn)
  have hH : ∀ s, s < batch.preamble.headers.size → ∃ hdr prf res,
      batch.preamble.headers[s]? = some hdr ∧ batch.proofs[s]? = some prf ∧
      verifyShardWithOpts sys hdr s prf bs beta gamma false = some res ∧
      (st (s + 1)).1 = (st s).1.add res := by
    intro s hs
    have := hR s (by simpa using hs)
    simp only [List.getElem_range] at this
    exact this
  have hmsgEq : (batch.preamble.toCertiFri.messages.toList.map fun m => (m.args, m.multiplicity)) =
      batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity) := by
    show ((batch.preamble.messages.map BatchMessage.toCertiFri).toList.map _) = _
    rw [Array.toList_map, List.map_map]; rfl
  unfold Cryptix.CertiFRI.Stark.verifyBatchTensor
  dsimp only [BatchProof.toCertiFri]
  rw [hlc]
  dsimp only
  rw [hmsgEq, hmsgs]
  dsimp only
  simp only [Bool.and_eq_true]
  have hshard : ∀ s (hs : s < batch.preamble.headers.size), ∃ hdr prf,
      batch.preamble.headers[s]? = some hdr ∧ batch.proofs[s]? = some prf ∧
      Cryptix.CertiFRI.Stark.shardOkTensor (prunedMmcs (baseHasherSep .v6Batch))
        (prunedMmcs (ext3HasherSep .v6Batch)) challenger3V6Batch sys.toCertiFri bs beta gamma
        s hdr.toCertiFri prf.toCertiFri = true ∧
      (st (s + 1)).1 = (st s).1 + Cryptix.CertiFRI.Stark.residual prf.toCertiFri := by
    intro s hs
    obtain ⟨hdr, prf, res, hh, hp, hres, hst⟩ := hH s hs
    obtain ⟨hok, hresid⟩ := verifyShard_refines_shardOkTensor hbsEx hSysOk hres
      (hcap prf (array_mem_of_getElem? hp))
    refine ⟨hdr, prf, hh, hp, hok, ?_⟩
    rw [hst, hresid]
    rfl
  refine ⟨⟨?_, ?_⟩, ⟨trivial, ?_⟩, ?_⟩
  · show ((batch.preamble.headers.map ShardHeader.toCertiFri).size != 0) = true
    rw [Array.size_map]
    simp [hH0]
  · show ((batch.preamble.headers.map ShardHeader.toCertiFri).size ==
      (batch.proofs.map ShardProof.toCertiFri).size) = true
    rw [Array.size_map, Array.size_map, hPH]
    exact beq_self_eq_true _
  · rw [List.all_eq_true]
    rintro ⟨⟨hd', pf'⟩, s⟩ hmem
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some] at hmem
    obtain ⟨hhd, hpf⟩ := hmem
    change (batch.preamble.headers.map ShardHeader.toCertiFri).toList[s]? = some hd' at hhd
    change (batch.proofs.map ShardProof.toCertiFri).toList[s]? = some pf' at hpf
    rw [Array.getElem?_toList, Array.getElem?_map] at hhd hpf
    have hs : s < batch.preamble.headers.size := by
      by_contra hge
      rw [Array.getElem?_eq_none (by omega)] at hhd
      cases hhd
    obtain ⟨hdr, prf, hh, hp, hok, _⟩ := hshard s hs
    rw [hh] at hhd
    rw [hp] at hpf
    cases hhd
    cases hpf
    exact hok
  · have hstn' : st batch.preamble.headers.size = stF := by
      simpa only [List.length_range] using hstn
    have hfold : (batch.proofs.map ShardProof.toCertiFri).toList.foldl
        (fun total proof => total + Cryptix.CertiFRI.Stark.residual proof) total0 = stF.1 := by
      have hsteps := foldl_eq_of_steps (fun total proof => total + Cryptix.CertiFRI.Stark.residual proof)
        (batch.proofs.map ShardProof.toCertiFri).toList (fun i => (st i).1) (by
          intro i hi
          have hi' : i < batch.preamble.headers.size := by simpa [hPH] using hi
          obtain ⟨hdr, prf, _, hp, _, hst⟩ := hshard i hi'
          obtain ⟨_, hget⟩ := Array.getElem?_eq_some_iff.mp hp
          rw [hst]
          simp only [Array.getElem_toList, Array.getElem_map, hget])
      simp only [hst0, Array.length_toList, Array.size_map, hPH, hstn'] at hsteps
      exact hsteps
    have hz : (stF.1 == GoldilocksExt3.zero) = true := by
      cases hb : (stF.1 == GoldilocksExt3.zero)
      · exact absurd (by simp [bne, hb]) htot
      · rfl
    show (Array.foldl (fun total proof => total + Cryptix.CertiFRI.Stark.residual proof) total0
      (batch.proofs.map ShardProof.toCertiFri) == 0) = true
    rw [← Array.foldl_toList, hfold]
    exact hz

/-- **Byte-level corollary.** If the unpinned byte verifier `verifyBatchBytesUnpinned` accepts
(the verifier `verifyBatchBytes` runs on every key that `StarkSystem.fromBytes` accepts,
`verifyBatchBytes_of_fromBytes_ok`), the three byte strings decode to a system, a batch and the
expected claims; the native verifier returns claims equal (`==`) to the expected ones; the batch
has one shard unless the parameters reach `128` unique-decoding bits and the key's lookup rounds
hold (`unpinnedRoundsOk`); and, given only the arithmetic cap `shardTensorChallengeCapOk`
(`kCol + kOpen ≤ 32`) per shard, CertiFRI's `verifyBatchTensor` accepts the decoded batch from
`v6BatchInit sys`. -/
theorem verifyBatchBytesUnpinned_refines_verifyBatchTensor
    {vkBytes claimsBytes proofBytes : ByteArray} {maxLogDeg? : Option Nat}
    (h : verifyBatchBytesUnpinned vkBytes claimsBytes proofBytes maxLogDeg? = true) :
    ∃ sys batch expected found, StarkSystem.fromBytes vkBytes = .ok sys ∧
      decodeClaims claimsBytes = .ok expected ∧ BatchProof.fromBytes proofBytes = .ok batch ∧
      verifyBatch sys batch (maxLogDeg?.getD sys.unpinnedMaxLogDegree) = some found ∧
      (found == expected) = true ∧
      ((batch.preamble.headers.size = 1 ∧ unpinnedSingleShardRoundsOk sys = true) ∨
        (udBits128Ok sys.params = true ∧ unpinnedRoundsOk sys = true)) ∧
      ((∀ p ∈ batch.proofs, shardTensorChallengeCapOk sys p = true) →
        Cryptix.CertiFRI.Stark.verifyBatchTensor (prunedMmcs (baseHasherSep .v6Batch))
          (prunedMmcs (ext3HasherSep .v6Batch)) challenger3V6Batch (v6BatchInit sys)
          sys.toCertiFri batch.toCertiFri = true) := by
  obtain ⟨sys, batch, expected, found, hsys, hcl, hb, hfound, heq, hshards⟩ :=
    verifyBatchBytesUnpinned_eq_true h
  exact ⟨sys, batch, expected, found, hsys, hcl, hb, hfound, heq, hshards,
    fun hcap => verifyBatch_refines_verifyBatchTensor hfound hcap⟩

/-- **Zero-residual batch refinement.** If `verifyBatchTensorCapped` accepts (running
`verifyBatch` plus the explicit `kCol + kOpen ≤ 32` Tier-2 tensor challenge cap per shard),
CertiFRI's `Cryptix.CertiFRI.Stark.verifyBatchTensor` accepts the translated batch from
`v6BatchInit sys` with **zero** residual hypotheses. -/
theorem verifyBatchTensorCapped_refines_verifyBatchTensor {sys : StarkSystem} {batch : BatchProof}
    {maxLogDeg : Nat} {claims : Array (Array F)}
    (hv : verifyBatchTensorCapped sys batch maxLogDeg = some claims) :
    Cryptix.CertiFRI.Stark.verifyBatchTensor (prunedMmcs (baseHasherSep .v6Batch))
      (prunedMmcs (ext3HasherSep .v6Batch)) challenger3V6Batch (v6BatchInit sys)
      sys.toCertiFri batch.toCertiFri = true := by
  unfold verifyBatchTensorCapped at hv
  by_cases hc : batch.proofs.all (shardTensorChallengeCapOk sys) = true
  · simp only [hc, ↓reduceIte] at hv
    refine verifyBatch_refines_verifyBatchTensor hv ?_
    intro p hp
    rw [Array.mem_iff_getElem] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    exact Array.all_eq_true.mp hc i hi
  · simp only [hc] at hv
    cases hv

/-- **Zero-residual byte-level corollary.** If `verifyBatchBytesTensorCappedUnpinned` accepts
(the verifier `verifyBatchBytesTensorCapped` runs on every key that `StarkSystem.fromBytes`
accepts), the three byte strings decode to a system, a batch and the expected claims; the
verifier returns claims equal (`==`) to the expected ones; the batch has one shard unless the
parameters reach `128` unique-decoding bits and the key's lookup rounds hold; and CertiFRI's
`verifyBatchTensor` accepts the decoded batch from `v6BatchInit sys` with **zero** residual
hypotheses. -/
theorem verifyBatchBytesTensorCappedUnpinned_refines_verifyBatchTensor
    {vkBytes claimsBytes proofBytes : ByteArray} {maxLogDeg? : Option Nat}
    (h : verifyBatchBytesTensorCappedUnpinned vkBytes claimsBytes proofBytes maxLogDeg? = true) :
    ∃ sys batch expected found, StarkSystem.fromBytes vkBytes = .ok sys ∧
      decodeClaims claimsBytes = .ok expected ∧ BatchProof.fromBytes proofBytes = .ok batch ∧
      verifyBatchTensorCapped sys batch (maxLogDeg?.getD sys.unpinnedMaxLogDegree) = some found ∧
      (found == expected) = true ∧
      ((batch.preamble.headers.size = 1 ∧ unpinnedSingleShardRoundsOk sys = true) ∨
        (udBits128Ok sys.params = true ∧ unpinnedRoundsOk sys = true)) ∧
      Cryptix.CertiFRI.Stark.verifyBatchTensor (prunedMmcs (baseHasherSep .v6Batch))
        (prunedMmcs (ext3HasherSep .v6Batch)) challenger3V6Batch (v6BatchInit sys)
        sys.toCertiFri batch.toCertiFri = true := by
  unfold verifyBatchBytesTensorCappedUnpinned at h
  split at h
  · rename_i sys expected batch hsys hcl hb
    dsimp only at h
    split at h
    · cases h
    · split at h
      · rename_i found hfound
        simp only [Bool.and_eq_true, unpinnedShardsOk, Bool.or_eq_true] at h
        exact ⟨sys, batch, expected, found, hsys, hcl, hb, hfound, h.1,
          h.2.imp (fun h1 => ⟨beq_iff_eq.mp h1.1, h1.2⟩) id,
          verifyBatchTensorCapped_refines_verifyBatchTensor hfound⟩
      · cases h
  · cases h

end BatchRefinement

end Ix.Cert.MultiStark
