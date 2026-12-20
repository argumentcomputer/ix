import IxCCAiur.IxVM.ShardManifest
import Ix.Cert.Aggr.ClaimCoverage

/-! # Aggregate audit and replay on the same public statement

The coverage audit uses the environment's claimability policy. The replay
also reads the serialized subject tree under the public root using the
verifier's pure Merkle parser. The resulting common environment covers
each address counted by the host audit.
-/

set_option autoImplicit false

namespace IxCCAiur.IxVM.ShardCoherence

open Ix.Kernel Wire WireLift PartitionGlue

universe u

def Manifest.ofStatement (statement : _root_.Aggr.CheckEnvTrees)
    (claimable : Array Address) (assumeBinding : Bool) : Manifest :=
  { ctx := statement.ctx
    root := statement.subjects.root
    claim := statement.claim.ser
    tree := statement.subjects.ser
    expected := claimable.toList
    assumeBinding }

theorem audited_statement (V : Type u) [SetTheory V]
    {env : Ixon.Env} {statement : _root_.Aggr.CheckEnvTrees} {claimable : Array Address}
    {count : Nat} {policy : Bool} {p : VerifyParams} {binding : ByteArray}
    {frames : List Frame} {ss : List ShardLeafInput}
    (audit : _root_.Aggr.auditAggregateConstantsWith env statement claimable = .ok count)
    (run : verifyManifest (Manifest.ofStatement statement claimable policy) p binding frames = some ss) :
    statement.assumptions = none ∧ count = claimable.size ∧
    statement.subjects.leaves.toList.Nodup ∧
    Covers (Manifest.ofStatement statement claimable policy) ss ∧
    VerifiedPartition p binding statement.ctx.binding ss ∧
    ss.map (fun s => (s.params, s.claimBytes)) = frames ∧
    (ActuallyHashedCollision p binding statement.ctx.binding frames ∨
      ∃ rt X, Nonempty (Model V X) ∧ Consistent X ∧
        ∀ a ∈ statement.subjects.leaves, ∃ j : Fin ss.length, ∃ st seeds res,
          ShardPreparedAt rt statement.ctx.binding ss[j] st seeds res ∧ EnvExtCoherent res.2 X ∧
          digestWordsOfAddress a ∈ seeds ∧
          ConditionalSound.SeedStoredInEnv rt blake3PureWords st X (digestWordsOfAddress a) ∧
          SeedSingletonByteTied rt st ss[j].params X (digestWordsOfAddress a)) := by
  obtain ⟨discharged, size, _, nodup, mem⟩ := _root_.Aggr.auditAggregateConstantsWith_coverage audit
  obtain ⟨covered, part, order, rest⟩ := verifyManifest_sound V run
  refine ⟨discharged, size, nodup, covered, part, order, ?_⟩
  rcases rest with col | ⟨rt, X, model, consistent, owner⟩
  · exact .inl col
  exact .inr ⟨rt, X, model, consistent, fun a ha =>
    owner a (Array.mem_toList_iff.mpr ((mem a).mp ha))⟩

/-- The environment and statement are sufficient public inputs to determine
the expected set, context, claim bytes and subject-tree bytes. -/
def verifyAudited (env : Ixon.Env) (statement : _root_.Aggr.CheckEnvTrees)
    (policy : Bool) (p : VerifyParams) (binding : ByteArray) (frames : List Frame) :
    Option (Nat × List ShardLeafInput) :=
  let claimable := _root_.IxVM.ClaimHarness.claimableConsts env
  match _root_.Aggr.auditAggregateConstantsWith env statement claimable with
  | .error _ => none
  | .ok count =>
    match verifyManifest (Manifest.ofStatement statement claimable policy) p binding frames with
    | none => none
    | some ss => some (count, ss)

theorem verifyAudited_spec {env : Ixon.Env} {statement : _root_.Aggr.CheckEnvTrees}
    {policy : Bool} {p : VerifyParams} {binding : ByteArray} {frames : List Frame}
    {count : Nat} {ss : List ShardLeafInput}
    (h : verifyAudited env statement policy p binding frames = some (count, ss)) :
    _root_.Aggr.auditAggregateConstants env statement = .ok count ∧
    verifyManifest (Manifest.ofStatement statement (_root_.IxVM.ClaimHarness.claimableConsts env) policy)
      p binding frames = some ss := by
  unfold verifyAudited at h
  dsimp only at h
  split at h
  · contradiction
  split at h
  · contradiction
  cases h
  exact ⟨‹_›, ‹_›⟩

theorem verifyAudited_sound (V : Type u) [SetTheory V]
    {env : Ixon.Env} {statement : _root_.Aggr.CheckEnvTrees}
    {policy : Bool} {p : VerifyParams} {binding : ByteArray} {frames : List Frame}
    {count : Nat} {ss : List ShardLeafInput}
    (h : verifyAudited env statement policy p binding frames = some (count, ss)) :
    statement.assumptions = none ∧ count = (_root_.IxVM.ClaimHarness.claimableConsts env).size ∧
    statement.subjects.leaves.toList.Nodup ∧
    Covers (Manifest.ofStatement statement (_root_.IxVM.ClaimHarness.claimableConsts env) policy) ss ∧
    VerifiedPartition p binding statement.ctx.binding ss ∧
    ss.map (fun s => (s.params, s.claimBytes)) = frames ∧
    (ActuallyHashedCollision p binding statement.ctx.binding frames ∨
      ∃ rt X, Nonempty (Model V X) ∧ Consistent X ∧
        ∀ a ∈ statement.subjects.leaves, ∃ j : Fin ss.length, ∃ st seeds res,
          ShardPreparedAt rt statement.ctx.binding ss[j] st seeds res ∧ EnvExtCoherent res.2 X ∧
          digestWordsOfAddress a ∈ seeds ∧
          ConditionalSound.SeedStoredInEnv rt blake3PureWords st X (digestWordsOfAddress a) ∧
          SeedSingletonByteTied rt st ss[j].params X (digestWordsOfAddress a)) := by
  obtain ⟨audit, checked⟩ := verifyAudited_spec h
  exact audited_statement V (env := env) audit checked

end IxCCAiur.IxVM.ShardCoherence

#guard_kernel_axioms IxCCAiur.IxVM.ShardCoherence.audited_statement
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCCAiur.IxVM.ShardCoherence.verifyAudited_sound
  [propext, Classical.choice, Quot.sound]
