import IxCCAiur.Compression.WireBridge.OodLoop
import IxCCAiur.Compression.WireBridge.Accept
import IxCCAiur.Compression.WireBridge.Transcript
import IxCCAiur.Compression.WireBridge.Accumulator

/-! # The constraint checks of a shard from the mirror's shard (`WireBridge.AcceptCore`)

`constraintsOk_of_verifyShard`: when the mirror's `verifyShardWithFloor` accepts a shard,
CertiFRI's `constraintsOk` accepts the related shard proof at the challenges `α`, `ζ` that
`mainChallenges` draws from a related challenger state, with the lookup sum of the shard's claims.
It composes

* `verifyShard_ood`: an accepted mirror shard selected its active circuits and fixed indices,
  drew `α`, `ζ` (`shardFiatShamir`), accumulated its claims (`claimsAcc`) and passed `oodLoop`;
* `select_rel`: the circuits the mirror selects are CertiFRI's circuits at the active positions
  (`activeIndices`);
* `shardFiatShamir_bridge`: the mirror's `α`, `ζ` are CertiFRI's;
* `constraintsOk_bridge` (`WireBridge.OodLoop`).

The hypotheses left are the shape of the key's circuits (operations reading earlier nodes,
lookup group size at least `1`, constraint degree at most `33`), the length of the challenger's
buffer, and the alignment of the fixed rows the loop hands each active position with CertiFRI's
`preprocessedRows` of the circuit there.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

private theorem ite_shard_ok {c : Prop} [Decidable c] {t : VerifyShardOut}
    (h : (if c then ({ ok := 0, lastAcc := extZero } : VerifyShardOut) else t).ok = 1) :
    ¬ c ∧ t.ok = 1 := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h; exact ⟨hc, h⟩

/-- **An accepted mirror shard**: it selected its active circuits and fixed indices, drew its
challenges, accumulated its claims and passed the out-of-domain loop from the claims' sum. -/
theorem verifyShard_ood {e : Nat} {sys : SysKey} {header : StarkWire.ShardHeader} {shard : Nat}
    {proof : StarkWire.ShardProof} {input : ByteList} {lch fch z0 : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloor e sys header shard proof input lch fch z0 pins).ok = 1) :
    (selectActiveCircuits sys.circuits proof.active).ok = 1 ∧
      (selectActivePrep sys.prepIndices proof.active).ok = 1 ∧
      (shardFiatShamir input shard proof.commitments.stage2 proof.commitments.quotient
        proof.intermediateAccs).ok = 1 ∧
      (claimsAcc extZero header.claims lch fch).ok = 1 ∧
      oodLoop (selectActiveCircuits sys.circuits proof.active).circuits
        (selectActivePrep sys.prepIndices proof.active).prepIndices proof.logDegrees
        proof.intermediateAccs proof.stage1Opened proof.stage2Opened proof.preprocessedOpened
        proof.quotientOpened (claimsAcc extZero header.claims lch fch).lastAcc lch fch
        (shardFiatShamir input shard proof.commitments.stage2 proof.commitments.quotient
          proof.intermediateAccs).alpha
        (shardFiatShamir input shard proof.commitments.stage2 proof.commitments.quotient
          proof.intermediateAccs).zeta = 1 ∧
      header.active = proof.active ∧ header.stage1 = proof.commitments.stage1 ∧
      header.logDegrees = proof.logDegrees ∧
      natListLen proof.active = sysCircuitListLen sys.circuits := by
  unfold verifyShardWithFloor at hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨h10, hok⟩ := ite_shard_ok hok
  obtain ⟨hacp, hok⟩ := ite_shard_ok hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨h13, hok⟩ := ite_shard_ok hok
  obtain ⟨h14, hok⟩ := ite_shard_ok hok
  obtain ⟨h15, hok⟩ := ite_shard_ok hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨-, hok⟩ := ite_shard_ok hok
  obtain ⟨hfs, hok⟩ := ite_shard_ok hok
  obtain ⟨hca, hok⟩ := ite_shard_ok hok
  obtain ⟨hood, -⟩ := ite_shard_ok hok
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hacp hfs hca hood h13 h14 h15
  exact ⟨(selectActiveCircuits_ok01 _ _).resolve_left hacp.1,
    (selectActivePrep_ok01 _ _).resolve_left hacp.2,
    (CompressWrapSpec.shardFiatShamir_ok_zero_or_one _ _ _ _ _).resolve_left hfs.1,
    (CompressWrapSpec.claimsAcc_ok_zero_or_one _ _ _ _).resolve_left hca,
    (CompressWrapSpec.oodLoop_zero_or_one _ _ _ _ _ _ _ _ _ _ _ _ _).resolve_left hood,
    (CompressWrapSpec.assertSameNatList_eq_one_iff _ _).mp
      ((CompressWrapSpec.assertSameNatList_zero_or_one _ _).resolve_left h13),
    (CompressWrapSpec.assertSameCap_eq_one_iff _ _).mp
      ((CompressWrapSpec.assertSameCap_zero_or_one _ _).resolve_left h14),
    (CompressWrapSpec.assertSameNatList_eq_one_iff _ _).mp
      ((CompressWrapSpec.assertSameNatList_zero_or_one _ _).resolve_left h15),
    by simpa using h10⟩

/-- **The selected circuits**: the circuits the mirror keeps from `ms` under the bitmap `ma` are
the circuits of `full` at the set positions of the bitmap, `ms` being `full` from position `i`
on. -/
theorem select_rel : ∀ (ms : SysCircuitList) (ma : NatList) (full : List KeyCircuit)
    (bs : List Bool) (i : Nat),
    LRel CircuitRel (sysCircuitListToList ms) (full.drop i) → LRel BitRel (natListToList ma) bs →
    (selectActiveCircuits ms ma).ok = 1 →
    LRel CircuitRel (sysCircuitListToList (selectActiveCircuits ms ma).circuits)
      ((actList bs i).map fun ci => full.getD ci default)
  | .nil, .nil, _, [], _, _, _, _ => by
    simp [selectActiveCircuits, sysCircuitListToList, actList, LRel]
  | .nil, .nil, _, _ :: _, _, _, hb, _ => absurd hb id
  | .nil, .cons _ _, _, _, _, _, _, hok => by simp [selectActiveCircuits] at hok
  | .cons _ _, .nil, _, _, _, _, _, hok => by simp [selectActiveCircuits] at hok
  | .cons _ _, .cons _ _, _, [], _, _, hb, _ => absurd hb id
  | .cons c cs, .cons b arest, full, bb :: bs, i, hc, hb, hok => by
    obtain ⟨hc0, hcr⟩ := list_drop_cons default hc
    obtain ⟨hbb, hbs⟩ := hb
    cases bb with
    | false =>
      have hb0 : b = 0 := by simpa [BitRel] using hbb
      subst hb0
      simp only [selectActiveCircuits, beq_self_eq_true, ↓reduceIte] at hok ⊢
      by_cases hph : (c.prepHeight != 0) = true
      · rw [ite_eq_left hph] at hok; cases hok
      · rw [ite_eq_right hph] at hok ⊢
        simp only [actList, Bool.false_eq_true, ↓reduceIte]
        exact select_rel cs arest full bs (i + 1) hcr hbs hok
    | true =>
      have hb1 : b = 1 := by simpa [BitRel] using hbb
      subst hb1
      simp only [selectActiveCircuits, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte] at hok ⊢
      simp only [sysCircuitListToList, actList, ↓reduceIte, List.map_cons]
      exact ⟨hc0, select_rel cs arest full bs (i + 1) hcr hbs hok⟩

theorem lt_of_mem_activeIndices' {a : Array Bool} {ci : Nat} (h : ci ∈ activeIndices a) :
    ci < a.size := by
  unfold activeIndices at h
  exact List.mem_range.mp (List.mem_filter.mp h).1

/-- **The constraint checks of a shard.** If the mirror's `verifyShardWithFloor` accepts a shard
`p` of a key related to `k`, CertiFRI's `constraintsOk` accepts the related proof `P` under `k`'s
pinned system, at the lookup challenges related to the mirror's, the lookup sum `acc` of the
shard's claims, and the `α`, `ζ` that `mainChallenges` draws from a challenger state related to
the mirror's, given

* `hK`: every circuit of `k` has operations reading earlier nodes, a lookup group size at least
  `1` and a constraint degree at most `33`;
* `hsz`: the challenger's buffer after the shard's second message fits BLAKE3's counter;
* `hprep`: the fixed rows `oodLoop` hands active position `j` are CertiFRI's `preprocessedRows`
  of the circuit at that position. -/
theorem constraintsOk_of_verifyShard {e : Nat} {m : SysKey} {k : Key}
    {sys : System Goldilocks Digest} (hrel : SysKeyRel m k) (hs : k.toPinnedSystem = some sys)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0 : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloor e m header shard p input lch fch z0 pins).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P)
    {beta gamma : GoldilocksExt3} (hb : ExtRel lch beta) (hg : ExtRel fch gamma)
    {s : Cryptix.CertiFRI.P3.ChallengerState} (hch : ChallengerRel { input := input, output := .nil } s)
    (hsh : shard < 2 ^ 32)
    (hsz : (challenger3V6Batch.observeAll (challenger3V6Batch.observe s (observeNat shard))
      (secondMessage P)).input.size ≤ 1024 * 2 ^ 64)
    {acc : GoldilocksExt3}
    (hacc : toF3 (claimsAcc extZero header.claims lch fch).lastAcc = tm acc)
    (hK : ∀ kc ∈ k.circuits.toList, GraphEarlier kc.graph.nodes ∧ 1 ≤ kc.lookupGroupSize ∧
      kc.maxConstraintDegree ≤ 33)
    (hprep : ∀ j, j < (activeIndices P.active).length →
      (prepRowsAt p.preprocessedOpened (selectActivePrep m.prepIndices p.active).prepIndices j).ok
        ≠ 0 →
      LookRel (prepRowsAt p.preprocessedOpened
          (selectActivePrep m.prepIndices p.active).prepIndices j).prep
          ((preprocessedRows sys P ((activeIndices P.active).getD j 0)).getD 0 #[]) ∧
        LookRel (prepRowsAt p.preprocessedOpened
          (selectActivePrep m.prepIndices p.active).prepIndices j).prepNext
          ((preprocessedRows sys P ((activeIndices P.active).getD j 0)).getD 1 #[])) :
    constraintsOk sys P beta gamma acc
      (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).alpha
      (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).zeta
      = true := by
  obtain ⟨hsc, hsp, hfs, -, hood, -⟩ := verifyShard_ood hok
  obtain ⟨hbits, -, hc2, hcq, haccs, hlds, -, hqo, -, hs1o, hs2o⟩ := hP
  obtain ⟨hal, hze, -⟩ := shardFiatShamir_bridge hch hsh hc2 hcq haccs hsz hfs
  obtain ⟨-, hcirc, -, hidx⟩ := hrel
  obtain ⟨hbl, -⟩ := fixedActive_of_select _ _ _ _ _ _ hcirc hidx hbits hsc hsp
  have hsize : P.active.size = k.circuits.size := by
    rw [← Array.length_toList, hbl, Array.length_toList]
  have hsel := select_rel m.circuits p.active k.circuits.toList P.active.toList 0
    (by simpa using hcirc) hbits hsc
  rw [← activeIndices_eq] at hsel
  have hsysc : sys.circuits = k.circuits.map KeyCircuit.toCircuit := (toPinnedSystem_fields hs).1
  have hlt : ∀ ci ∈ activeIndices P.active, ci < k.circuits.size := fun ci h =>
    hsize ▸ lt_of_mem_activeIndices' h
  have hgetD : ∀ ci, ci < k.circuits.size →
      k.circuits.toList.getD ci default = k.circuits.getD ci default := fun ci _ =>
    (array_getD_eq_toList _ _ _).symm
  refine constraintsOk_bridge hb hg hal hze hacc hsel ?_ ?_ (by simp) hlds haccs hs1o hs2o hqo
    ?_ hood
  · intro kc hkc
    obtain ⟨ci, hci, rfl⟩ := List.mem_map.mp hkc
    apply hK
    have hci' : ci < k.circuits.toList.length := by simpa using hlt ci hci
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hci', Option.getD_some]
    exact List.getElem_mem hci'
  · intro pos hpos
    have hget : (activeIndices P.active).getD pos 0 = (activeIndices P.active)[pos] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos, Option.getD_some]
    have hci := hlt _ (List.getElem_mem hpos)
    rw [hget, hsysc, circuits_getD_map hci]
    simp [List.getD_eq_getElem?_getD, hpos]
  · intro j hj hokj
    rw [hsel.length_eq, List.length_map] at hj
    exact hprep j hj hokj

end WireBridge
