import IxCCAiur.Compression.WireBridge.MirrorClosed

/-! # Shard obligations for a fixed-key child

Recover the fixed openings and the PCS check from a single accepted shard
under the batch's pinned challenges. This argument uses no generic batch
admission test and makes no assumption about the row weights.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

private theorem shardPins_at {cs : SysCircuitList} {ps : OptIdxList}
    {hs : ShardHeaderList} {rs : OpenedRound} {i : Nat} {h : StarkWire.ShardHeader}
    (ok : CompressWrapPure.pinsOk cs ps hs rs = 1)
    (hh : (shardHeaderListToList hs)[i]? = some h) :
    CompressWrapPure.shardPinsOk cs ps h.active (nextPins (restPinsN rs i)) = 1 := by
  induction hs generalizing rs i with
  | nil => simp [shardHeaderListToList] at hh
  | cons a hs ih =>
    cases rs with
    | nil => simp [CompressWrapPure.pinsOk] at ok
    | cons r rs =>
      simp only [CompressWrapPure.pinsOk] at ok
      split at ok
      · contradiction
      next hn =>
        cases i with
        | zero =>
          simp only [shardHeaderListToList, List.getElem?_cons_zero, Option.some.injEq] at hh
          subst h
          exact (shardPinsOk_ok01 cs ps a.active r).resolve_left (fun e => hn (beq_iff_eq.mpr e))
        | succ i => exact ih (rs := rs) (i := i) ok hh

/-- The batch challenge checks every pin width. One successful shard ties
the header's bits to its proof and checks activation of the fixed circuits. -/
theorem pins_fixedActive_of_fixed
    {k : Key} {m : SysKey} {S : System Goldilocks Digest}
    {mb : StarkWire.BatchProof} {a : PinnedBatch} {i : Nat}
    {h : StarkWire.ShardHeader} {p : StarkWire.ShardProof} {P : Wire.ShardProof}
    (hrel : SysKeyRel m k) (hchk : k.check = true) (hS : k.toPinnedSystem = some S)
    (hp1 : m.params.pinning = 1)
    (hrelB : PinnedBatchRel mb a)
    (hbch : (batchChallenges m mb.headers mb.messages mb.pinned).ok = 1)
    (hh : (shardHeaderListToList mb.headers)[i]? = some h)
    (hp : (shardProofListToList mb.proofs)[i]? = some p) (hP : a.batch.proofs[i]? = some P)
    (hok : (verifyShardWithFloor 1 m h i p
      (batchChallenges m mb.headers mb.messages mb.pinned).input
      (batchChallenges m mb.headers mb.messages mb.pinned).lch
      (batchChallenges m mb.headers mb.messages mb.pinned).fch
      (batchChallenges m mb.headers mb.messages mb.pinned).z0
      (nextPins (restPinsN mb.pinned i))).ok = 1) :
    Stark.shardPinsOk S P.active (a.pinned.getD i #[]) = true ∧ FixedActive S P.active := by
  obtain ⟨P', hP', hPrel⟩ := lrel_getElem_some hrelB.1.2.2 hp
  rw [Array.getElem?_toList, hP] at hP'
  cases hP'
  obtain ⟨hsc, hsp, -, -, -, hact, -, -, hlen⟩ := verifyShard_ood hok
  have hpr := pins_rel hrelB.2 i
  have hcheck := shardPins_at (batchChallenges_pinned hp1 hbch).1 hh
  rw [hact] at hcheck
  have hpins := shardPinsOk_bridge hrel hchk hS hPrel.1 hlen hpr hcheck
  have hfa : FixedActive S P.active := by
    obtain ⟨H, -, -⟩ := lrel_getElem_some hrelB.1.1 hh
    have all := fixedActive_header hrel hS (h := { H with active := P.active }) hPrel.1 hsc hsp
    intro ci hci hsome
    have yes := List.all_eq_true.mp all ci (List.mem_range.mpr hci)
    simp only [Admissible.hasFixed, hsome, Bool.true_or, Bool.not_true, Bool.or_false] at yes
    exact yes
  exact ⟨hpins, hfa⟩

/-- info: 'WireBridge.pins_fixedActive_of_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pins_fixedActive_of_fixed

/-- For one accepted shard, the runnable checks suffice for the PCS and
preprocessed row obligations of the pinned verifier. -/
theorem shardObligations_of_fixed {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    {k : Key} {m : SysKey} {S : System Goldilocks Digest}
    {mb : StarkWire.BatchProof} {a : PinnedBatch} {i : Nat}
    {h : StarkWire.ShardHeader} {p : StarkWire.ShardProof} {P : Wire.ShardProof}
    (hrel : SysKeyRel m k) (hchk : k.check = true) (hS : k.toPinnedSystem = some S)
    (hrank : OptIdxRanked 0 m.prepIndices) (hfixed : S.FixedOk) (hp1 : m.params.pinning = 1)
    (hrelB : PinnedBatchRel mb a)
    (hbch : (batchChallenges m mb.headers mb.messages mb.pinned).ok = 1)
    (hch : ChallengerRel
      { input := (batchChallenges m mb.headers mb.messages mb.pinned).input, output := .nil }
      (lcOf (v6BatchInit k) S a).2.2)
    (hz0 : ExtRel (batchChallenges m mb.headers mb.messages mb.pinned).z0 (zOf (v6BatchInit k) S a).1)
    (hsh : i < 2 ^ 32) (hh : (shardHeaderListToList mb.headers)[i]? = some h)
    (hp : (shardProofListToList mb.proofs)[i]? = some p) (hP : a.batch.proofs[i]? = some P)
    (hok : (verifyShardWithFloor 1 m h i p
      (batchChallenges m mb.headers mb.messages mb.pinned).input
      (batchChallenges m mb.headers mb.messages mb.pinned).lch
      (batchChallenges m mb.headers mb.messages mb.pinned).fch
      (batchChallenges m mb.headers mb.messages mb.pinned).z0
      (nextPins (restPinsN mb.pinned i))).ok = 1)
    (hr : MirrorRunnableFullAtQ qlog k m S mb a) :
    ShardObligationsQ qlog (Ix.Cert.MultiStark.Pinned.aiurProfile k).multiArity m S p P
      (a.pinned.getD i #[]) (zOf (v6BatchInit k) S a).1 (lcOf (v6BatchInit k) S a).2.2 i := by
  obtain ⟨P', hP', hPrel⟩ := lrel_getElem_some hrelB.1.2.2 hp
  rw [Array.getElem?_toList, hP] at hP'
  cases hP'
  obtain ⟨hpins, hfa⟩ := pins_fixedActive_of_fixed hrel hchk hS hp1 hrelB hbch hh hp hP hok
  have hsp := (verifyShard_select hok).2.1
  have hpr := pins_rel hrelB.2 i
  have hidx : LRel IdxRel (optIdxListToList m.prepIndices) S.preprocessedIndices.toList := by
    rw [(toPinnedSystem_fields hS).2]
    exact hrel.2.2.2
  have hprep := prepAligned_of_parts (m := m) (sys := S) (p := p) (P := P) hrank hidx hsp
    hPrel.1 hPrel.2.2.2.2.2.2.2.2.1
  have hs := hr.base.checks.shards i p P hp hP
  have hq := hr.base.pcs i p P hp hP
  have hin := hr.inputs i p P hp hP
  refine ⟨hs.bufSize, hprep, hs.shape, hs.zeta, hs.pinPoint, hs.tensorCap, ?_⟩
  have hcl := claimsShapeOk_of_layoutWith hs.shape hfixed hpins hfa hs.layout
  refine pcs_of_mirror_tail hrel hS hok hPrel hch hsh hs.bufSize hs.mirrorShape hs.tensorCap
    hcl hq.layout hq.witnessBytes hq.pcsBuffer ?_
  exact pcsTail_of_shard hrel hchk hS hrank hfixed hp1 hok hPrel hch hsh hs.bufSize hz0 hpr
    hs.shape hpins hfa hs.mirrorShape hcl hq.layout hin.inputLayout hin.openedBytes _

/-- info: 'WireBridge.shardObligations_of_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shardObligations_of_fixed

end WireBridge
