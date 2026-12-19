import IxCCAiur.Compression.Refine.StarkVerifier.BatchBasic
import IxCCAiur.Compression.Refine.StarkVerifier.BatchRepBridge
import IxCCAiur.Compression.Refine.Rep.Names

/-! # The shard verifier's leaf and the mirror-side conditions (`Refine.StarkVerifier.BatchShardLeaf`)

The deployed challenger never gives up (`Transcript::ch_sample_field` rejects words `≥ p`
without bound), while the mirror's gives up after 64 consecutive rejections; and the keyed
BLAKE3 contract of the transcript hash covers inputs below `2^64` bytes. A deployed run
therefore makes the mirror accept only where the mirror's challenger samples succeed. These
conditions are properties of the mirror's values alone:

* `FsSide S B`: the batch transcript's samples succeed (`batchFiatShamir` without pinning,
  `pinnedFiatShamir` under pinning);
* `ShardSide`: the type of the per-shard condition (the shard transcript and the PCS's samples);
  `ShardsSide Q` requires it of every shard the mirror's shard loop runs, at the arguments the
  loop passes.

`VerifyShardLeaf Q` is the refinement of `StarkVerifier::verify_shard` under `Q`, on the
representations of `Refine.Rep`; `VerifyBatchLeaves Q` bundles every callee of
`StarkVerifier::verify_batch` proved outside this directory. -/

set_option autoImplicit false

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open Refine.ProofDes (headersL proofsL messagesL roundL extssL extsL countBound)

/-! ## Mirror-side conditions -/

/-- A condition on one shard's run of `verifyShardWithFloor 1`, at its arguments
`(sys, header, shard, proof, input, β, γ, z₀, pins)`. -/
abbrev ShardSide : Type :=
  SysKey → ShardHeader → Nat → ShardProof → ByteList → ExtGl → ExtGl → ExtGl → ExtGlListList → Prop

/-- `Q` holds at every shard the mirror's `verifyShardsWithFloor` runs. -/
def ShardsSide (Q : ShardSide) (S : SysKey) :
    ShardHeaderList → ShardProofList → OpenedRound → Nat → ByteList → ExtGl → ExtGl → ExtGl →
    Prop
  | .cons hd H, .cons q P, N, shard, inp, lch, fch, z0 =>
    Q S hd shard q inp lch fch z0 (nextPins N) ∧ ShardsSide Q S H P (restPins N) (shard + 1) inp lch fch z0
  | _, _, _, _, _, _, _, _ => True

/-- The batch transcript's samples succeed. -/
def FsSide (S : SysKey) (B : BatchProof) : Prop :=
  if S.params.pinning = 1 then
    (pinnedFiatShamir S.transcriptLimbs (optCommitCap S.prepCommit) B.headers B.messages
      B.pinned).ok = 1
  else (batchFiatShamir S.transcriptLimbs (optCommitCap S.prepCommit) B.headers B.messages).ok = 1

/-- **The mirror-side condition of a batch**: the batch transcript's samples succeed and `Q`
holds at every shard, at the challenges the batch draws. -/
def BatchSide (Q : ShardSide) (S : SysKey) (B : BatchProof) : Prop :=
  FsSide S B ∧
    ShardsSide Q S B.headers B.proofs B.pinned 0
      (batchChallenges S B.headers B.messages B.pinned).input
      (batchChallenges S B.headers B.messages B.pinned).lch
      (batchChallenges S B.headers B.messages B.pinned).fch
      (batchChallenges S B.headers B.messages B.pinned).z0

/-! ## The shard verifier -/

/-- **`StarkVerifier::verify_shard(sys, header, shard, proof, input, β, γ, z₀, pins)`** is
`verifyShardWithFloor 1`: under the mirror-side condition `Q`, the mirror accepts and the result
is the shard's last accumulator. -/
def VerifyShardLeaf (Q : ShardSide) : Prop :=
  ∀ {S : SysKey} {hd : ShardHeader} {shard : Nat} {p : ShardProof} {inp : ByteList}
    {lch fch z0 : ExtGl} {pins : ExtGlListList}
    {sv hv pv iv lv fv zv nv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    Refine.RepSys h S sv → SysOk S → Refine.RepShardHeader h hd hv →
    ProofDes.ShardHeaderWf countBound hd → Canon shard → Refine.RepProof h p pv →
    ProofDes.ShardProofWf countBound p → RepBytes h inp iv →
    Refine.RepExt h lch lv → Refine.RepExt h fch fv → Refine.RepExt h z0 zv →
    Refine.RepExtListList h pins nv → ProofDes.ExtListListWf countBound pins →
    Q S hd shard p inp lch fch z0 pins →
    ObsFn W "StarkVerifier::verify_shard" [sv, hv, natV shard, pv, iv, lv, fv, zv, nv] h r h' cs →
    Bounded cs →
    Heap.Extends h h' ∧ (verifyShardWithFloor 1 S hd shard p inp lch fch z0 pins).ok = 1 ∧
      Refine.RepExt h' (verifyShardWithFloor 1 S hd shard p inp lch fch z0 pins).lastAcc r

/-! ## The bundle -/

open MultiStarkSource.Aggregate.Obs.Names in
/-- **The callees of `StarkVerifier::verify_batch` proved outside this directory**, with the
shard verifier under the mirror-side condition `Q`. -/
structure VerifyBatchLeaves (Q : ShardSide) : Prop where
  lenHeaders : LengthLeaf «Lists::length<ProofDeserialize::ShardHeader>» headerNodeEnum
  lenProofs : LengthLeaf «Lists::length<ProofDeserialize::Proof>» proofNodeEnum
  concatClaims : ConcatLeaf «Lists::concat<&Lists::Node<[Field; 8]>>» u64ListNodeEnum
  eg3Add : Eg3AddLeaf
  extIsZero : ExtIsZeroLeaf
  shardCount : ShardCountLeaf
  batchBounds : BatchBoundsLeaf
  rowBudget : RowBudgetLeaf
  closurePairs : ClosurePairsLeaf
  closureWidths : ClosureWidthsLeaf
  messagesAcc : MessagesAccLeaf
  batchFs : BatchFsLeaf
  pinnedFs : PinnedFsLeaf
  verifyShard : VerifyShardLeaf Q

/-! ## Lists in `Rep`'s layout -/

theorem headers_toL_cons {H : ShardHeaderList} {x : ShardHeader} {xs : List ShardHeader}
    (e : H.toL = x :: xs) : ∃ Hr, H = .cons x Hr ∧ Hr.toL = xs := by
  rw [← headersL_toL] at e
  obtain ⟨Hr, rfl, e'⟩ := headers_eq_cons e
  exact ⟨Hr, rfl, by rw [← headersL_toL]; exact e'⟩

theorem proofs_toL_cons {P : ShardProofList} {x : ShardProof} {xs : List ShardProof}
    (e : P.toL = x :: xs) : ∃ Pr, P = .cons x Pr ∧ Pr.toL = xs := by
  rw [← proofsL_toL] at e
  obtain ⟨Pr, rfl, e'⟩ := proofs_eq_cons e
  exact ⟨Pr, rfl, by rw [← proofsL_toL]; exact e'⟩

end Refine.StarkVerifier
