import IxCCAiur.Compression.Refine.EndToEnd.ShardProof
import IxCCAiur.IxVM.ShardTreeSlots

/-! # Matching replayed claims to an aggregate tree

The aggregate must commit to the exact serialized root claim. The tree
coverage condition asks for a kind-zero child of this tree at the digest of
each expected input. It does not assume that any hidden witness agrees with
the public replay.
-/

set_option autoImplicit false

namespace IxCCAiur.IxVM.ShardCoherence

open Wire WireLift PartitionGlue CompiledChain
open IxCC.AiurBackend.IxVMCertChain
open IxCC.AiurBackend.CompiledSourceLink (digest32OfDigest8)
open Refine.EndToEnd.CompiledIxVMAggrE2E
open Refine.EndToEnd.CompiledIxVMAggrExtract (BoundClaim Extracted)
open Ix.Cert.IxVMBridge (Digest8)
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionIx
open CertiFri CertiFri.Oracle CertiFri.Oracle.OracleComp
open CertiFri.P3 CertiFri.P3.ByteOracle CertiFri.P3.ByteLink CertiFri.P3.ByteLinkPinned
open CertiFri.P3.Wire (Key)
open AggregateSpec AggregatePure

universe u

def publicDigest (bytes : ByteArray) : StarkWire.Digest32Words :=
  digest32OfDigest8 (_root_.IxVM.Refinement.packDigest (_root_.Address.blake3Pure bytes))

private theorem sameWords {x y : Digest8} (h : digest32OfDigest8 x = digest32OfDigest8 y) :
    digestWordsOfDigest8 x = digestWordsOfDigest8 y := by
  unfold digestWordsOfDigest8
  unfold digest32OfDigest8 at h
  simp only [StarkWire.Digest32Words.mk.injEq, DigestWords.mk.injEq] at h ⊢
  exact h

private theorem digestEq {bytes : ByteArray} {d : Digest8}
    (eq : digest32OfDigest8 d = publicDigest bytes) :
    digestWordsOfAddress (_root_.Address.blake3Pure bytes) = digestWordsOfDigest8 d := by
  have hx := sameWords (x := d) (y := _root_.IxVM.Refinement.packDigest
    (_root_.Address.blake3Pure bytes)) eq
  rw [digestWordsOfDigest8_packDigest (a := _root_.Address.blake3Pure bytes)
    (Blake3.Pure.hash bytes).property] at hx
  exact hx.symm

def TreeHasClaim (allowed : StarkWire.Digest32Words) (t : AggrTreeWitness) (bytes : ByteArray) : Prop :=
  ∃ ap w, TreeUsesChild t w ∧ ChildDigestAccepted 0 ap allowed w (publicDigest bytes)

def TreeCoversFrames (allowed : StarkWire.Digest32Words) (t : AggrTreeWitness)
    (binding : ByteArray) (ss : List ShardLeafInput) : Prop :=
  TreeHasClaim allowed t binding ∧ ∀ s ∈ ss, TreeHasClaim allowed t s.claimBytes

private def checkShards (t : AggrTreeWitness) (allowed : StarkWire.Digest32Words) :
    List ShardLeafInput → List Route → Bool
  | [], [] => true
  | s :: ss, r :: rs =>
    checkRoute t allowed (publicDigest s.claimBytes) r && checkShards t allowed ss rs
  | _, _ => false

/-- The first route is for the binding, then one for each shard in order.
Extra paths and missing paths are both rejected. -/
def checkTreeRoutes (t : AggrTreeWitness) (allowed : StarkWire.Digest32Words)
    (binding : ByteArray) (ss : List ShardLeafInput) : List Route → Bool
  | [] => false
  | r :: rs => checkRoute t allowed (publicDigest binding) r && checkShards t allowed ss rs

private theorem checkShards_sound {t : AggrTreeWitness} {allowed : StarkWire.Digest32Words}
    {ss : List ShardLeafInput} {rs : List Route} (h : checkShards t allowed ss rs = true) :
    ∀ s ∈ ss, TreeHasClaim allowed t s.claimBytes := by
  induction ss generalizing rs with
  | nil => simp
  | cons s ss ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      obtain ⟨found, rest⟩ := (Bool.and_eq_true _ _).mp h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | later
      · exact checkRoute_sound found
      · exact ih rest x later

theorem checkTreeRoutes_sound {t : AggrTreeWitness} {allowed : StarkWire.Digest32Words}
    {binding : ByteArray} {ss : List ShardLeafInput} {rs : List Route}
    (h : checkTreeRoutes t allowed binding ss rs = true) : TreeCoversFrames allowed t binding ss := by
  cases rs with
  | nil => contradiction
  | cons r rs =>
    obtain ⟨found, rest⟩ := (Bool.and_eq_true _ _).mp h
    exact ⟨checkRoute_sound found, checkShards_sound rest⟩

variable {hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}} {m : Manifest}
    {p : VerifyParams} {binding : ByteArray} {frames : List Frame} {ss : List ShardLeafInput}
    {kA kV : Key} {idxA idxV : Nat} {ch : Log ByteAns → ByteNode → List ByteNode}
    {n : ByteNode} {depth : Nat} {l : Log ByteAns}
    {allowed : StarkWire.Digest32Words} {tree : AggrTreeWitness}

theorem reachable_of_tree
    (run : verifyManifest m p binding frames = some ss)
    (paths : PcdAggrTreeLeavesInPcd kA kV idxV ch n depth l allowed tree)
    (uses : TreeCoversFrames allowed tree binding ss) :
    PcdShardedPartitionWitness kA kV idxV ch n depth l binding m.ctx.binding
      (ss.map (fun s => (s.claimBytes, s.claim))) := by
  obtain ⟨_, _, _, part, _⟩ := verifyFrames_spec (verifyManifest_spec run).1
  obtain ⟨_, _, hb, eb⟩ := uses.1
  obtain ⟨path, leaf, dg, hp, hn, hv, hc, equal⟩ := paths hb eb
  refine ⟨part.bindDe, ⟨path, leaf, dg, hp, hn, hv, hc, digestEq equal⟩, ?_⟩
  intro pr member
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp member
  obtain ⟨_, decode, scope, _⟩ := part.shardsValid s hs
  obtain ⟨_, _, hu, eu⟩ := uses.2 s hs
  obtain ⟨path, leaf, dg, hp, hn, hv, hc, equal⟩ := paths hu eu
  exact ⟨decode, scope, path, leaf, dg, hp, hn, hv, hc, digestEq equal⟩

theorem linked_of_tree
    (run : verifyManifest m p binding frames = some ss)
    (leaves : TreeLeafConclusionsHold hΩ allowed (TreeUsesChild tree))
    (uses : TreeCoversFrames allowed tree binding ss) :
    LinkedLeaves hΩ p binding ss := by
  obtain ⟨same, _, each, part, _⟩ := verifyFrames_spec (verifyManifest_spec run).1
  obtain ⟨_, _, hb, eb⟩ := uses.1
  obtain ⟨db, eqb, bound⟩ := leaves hb eb
  refine ⟨db, linkedLeaf part.bindOk same (digestEq eqb) bound, ?_⟩
  intro s hs
  obtain ⟨_, _, hu, eu⟩ := uses.2 s hs
  obtain ⟨da, eqa, checked⟩ := leaves hu eu
  exact ⟨da, linkedLeaf (part.shardsValid s hs).1 (each s hs) (digestEq eqa) checked,
    ixvmVSetFullTwoRunConclusion_of_conclusions hΩ bound.1.1 checked.1.1⟩

/-- An extracted execution fixes one tree at the public root. On that
very tree, the manifest's claimed children give the reachable leaf and
paired binding conclusions. -/
theorem extracted_root
    (run : verifyManifest m p binding frames = some ss)
    (root : BoundClaim idxA n allowed (publicDigest m.claim))
    (proof : Extracted hΩ kA kV idxA idxV ch l n depth) :
    ∃ t, verifyAggregateRoot allowed (publicDigest m.claim) t = 1 ∧
      SubtreesAccepted allowed t ∧
      PcdAggrTreeLeavesInPcd kA kV idxV ch n depth l allowed t ∧
      (∀ rs, checkTreeRoutes t allowed binding ss rs = true →
        PcdShardedPartitionWitness kA kV idxV ch n depth l binding m.ctx.binding
          (ss.map (fun s => (s.claimBytes, s.claim))) ∧
        LinkedLeaves hΩ p binding ss) := by
  obtain ⟨ad, od, t, h, accepted, subtrees, paths, leaves⟩ := proof
  obtain ⟨rfl, rfl⟩ := root.unique h
  refine ⟨t, accepted, subtrees, paths, ?_⟩
  intro rs checked
  have uses := checkTreeRoutes_sound checked
  exact ⟨reachable_of_tree run paths uses, linked_of_tree run leaves uses⟩

end IxCCAiur.IxVM.ShardCoherence

#guard_kernel_axioms IxCCAiur.IxVM.ShardCoherence.checkTreeRoutes_sound
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCCAiur.IxVM.ShardCoherence.reachable_of_tree
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCCAiur.IxVM.ShardCoherence.linked_of_tree
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCCAiur.IxVM.ShardCoherence.extracted_root
  [propext, Classical.choice, Quot.sound]
