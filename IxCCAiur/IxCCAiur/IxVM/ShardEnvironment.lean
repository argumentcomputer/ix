import IxCCAiur.IxVM.ShardWitness
import Ix.Cert.Aggr.EnvironmentCoverage

/-! # Full-environment replay against the caller's Ixon bytes

A public address must belong to the environment. Each copy of such a
record in a replayed frame must be byte-identical to its storage window.
Additional records may supply the binding prelude. The replay still
authenticates the bytes it uses and checks the partition and the owners.
-/

set_option autoImplicit false

namespace IxCCAiur.IxVM.ShardCoherence

open Ix.Kernel Wire WireLift IxonWire PartitionGlue VerifySemantics

universe u

def validWindows (env : Ixon.Env) : Bool :=
  env.consts.toList.all fun (a, c) =>
    a.hash.size == 32 && decide (c.off + c.len ≤ c.buf.size)

private def matchesConstants (env : Ixon.Env) (p : VerifyParams) : Bool :=
  p.consts.all fun (k, raw) =>
    match env.consts[addressOfDigestWords k]? with
    | none => true
    | some c => decide (raw = byteListOfByteArray c.rawBytes)

def matchesRecords (env : Ixon.Env) (p : VerifyParams) : Bool :=
  matchesConstants env p && p.blobs.all fun (k, raw) =>
    match env.blobs[addressOfDigestWords k]? with
    | none => true
    | some b => decide (raw = byteListOfByteArray b)

/-- Select the table carried by the environment. An absent section uses
the committed default. A malformed section can never select the default. -/
def inputBinding (env : Ixon.Env) : Option Admission.Binding :=
  match env.roleBinding with
  | some sectionBytes => some ⟨sectionBytes.address, sectionBytes.bytes⟩
  | none => do
    let address ← Reader.defaultTableAddress.toOption
    let bytes ← Reader.defaultTableBytes.toOption
    return ⟨address, bytes⟩

section
variable (source : Option Admission.Binding)
  (decodeSection : Admission.Binding → Except Admission.BindingError RoleTable)
  (pinned : RoleTable → Except Admission.Error Unit)

private def checkSection (addr : Address) (p : VerifyParams)
    (ss : List ShardLeafInput) : Bool :=
  match source with
  | none => false
  | some table =>
    match decodeSection table with
    | .error _ => false
    | .ok roles =>
      match pinned roles with
      | .error _ => false
      | .ok () =>
        let same := fun q : VerifyParams =>
          decide (q.index.readRole (digestWordsOfAddress addr) = some (byteListOfByteArray table.bytes))
        decide (table.address = addr) && same p && ss.all (fun s => same s.params)

private def SectionAccepted (addr : Address) (p : VerifyParams)
    (ss : List ShardLeafInput) : Prop :=
  ∃ table roles, source = some table ∧ table.address = addr ∧
    decodeSection table = .ok roles ∧
    pinned roles = .ok () ∧
    p.index.readRole (digestWordsOfAddress addr) = some (byteListOfByteArray table.bytes) ∧
    ∀ s ∈ ss, s.params.index.readRole (digestWordsOfAddress addr) = some (byteListOfByteArray table.bytes)

private theorem checkSection_sound {addr : Address}
    {p : VerifyParams} {ss : List ShardLeafInput}
    (ok : checkSection source decodeSection pinned addr p ss = true) :
    SectionAccepted source decodeSection pinned addr p ss := by
  unfold checkSection at ok
  cases src : source with
  | none => rw [src] at ok; cases ok
  | some table =>
    rw [src] at ok
    dsimp only at ok
    cases decode : decodeSection table with
    | error e => rw [decode] at ok; cases ok
    | ok roles =>
      rw [decode] at ok
      dsimp only at ok
      cases pins : pinned roles with
      | error e => rw [pins] at ok; cases ok
      | ok evidence =>
        cases evidence
        rw [pins] at ok
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
        exact ⟨table, roles, rfl, ok.1.1, decode, pins, ok.1.2, ok.2⟩

end

def checkReplayRoles (env : Ixon.Env) (addr : Address) (p : VerifyParams)
    (ss : List ShardLeafInput) : Bool :=
  checkSection (inputBinding env) (Admission.admitBinding Address.blake3Pure)
    (Admission.admitPinnedRoles .committed) addr p ss

def ReplayRoles (env : Ixon.Env) (addr : Address) (p : VerifyParams)
    (ss : List ShardLeafInput) : Prop :=
  ∃ table roles, inputBinding env = some table ∧ table.address = addr ∧
    Admission.admitBinding Address.blake3Pure table = .ok roles ∧
    Admission.admitPinnedRoles .committed roles = .ok () ∧
    p.index.readRole (digestWordsOfAddress addr) = some (byteListOfByteArray table.bytes) ∧
    ∀ s ∈ ss, s.params.index.readRole (digestWordsOfAddress addr) = some (byteListOfByteArray table.bytes)

theorem checkReplayRoles_sound {env : Ixon.Env} {addr : Address}
    {p : VerifyParams} {ss : List ShardLeafInput}
    (ok : checkReplayRoles env addr p ss = true) : ReplayRoles env addr p ss :=
  checkSection_sound (inputBinding env) (Admission.admitBinding Address.blake3Pure)
    (Admission.admitPinnedRoles .committed) ok

def verifyEnvironment (env : Ixon.Env) (statement : _root_.Aggr.CheckEnvTrees)
    (policy : Bool) (p : VerifyParams) (binding : ByteArray) (frames : List Frame) :
    Option (List ShardLeafInput) :=
  if validWindows env && matchesRecords env p then
    match verifyAudited env statement policy p binding frames with
    | none => none
    | some (count, ss) =>
      if count == env.consts.size && ss.all (fun s => matchesRecords env s.params) &&
          checkReplayRoles env statement.ctx.binding p ss then some ss
      else none
  else none

variable {env : Ixon.Env} {statement : _root_.Aggr.CheckEnvTrees}
  {policy : Bool} {p : VerifyParams} {binding : ByteArray} {frames : List Frame}
  {ss : List ShardLeafInput}

theorem verifyEnvironment_spec (h : verifyEnvironment env statement policy p binding frames = some ss) :
    validWindows env = true ∧ matchesRecords env p = true ∧
    verifyAudited env statement policy p binding frames = some (env.consts.size, ss) ∧
    (∀ s ∈ ss, matchesRecords env s.params = true) ∧
    ReplayRoles env statement.ctx.binding p ss := by
  unfold verifyEnvironment at h
  split at h <;> try contradiction
  rename_i first
  split at h <;> try contradiction
  rename_i count xs checked
  split at h <;> try contradiction
  rename_i last
  cases h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at first last
  rw [last.1.1] at checked
  exact ⟨first.1, first.2, checked, last.1.2, checkReplayRoles_sound last.2⟩

theorem matchesRecords_read {a : Address} {c : Ixon.LazyConstant} {bs : ByteList}
    (windows : validWindows env = true) (sameBytes : matchesRecords env p = true)
    (found : env.consts[a]? = some c) (read : p.index.readConst (digestWordsOfAddress a) = some bs) :
    c.off + c.len ≤ c.buf.size ∧ bs = byteListOfByteArray c.rawBytes ∧
    Address.blake3Pure c.rawBytes = a := by
  have shape := List.all_eq_true.mp windows (a, c)
    (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr found)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at shape
  obtain ⟨lookup, hash⟩ := readAuth_sound read
  have stored := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp sameBytes).1 _ (index_consts_mem lookup)
  dsimp only at stored
  rw [addressOfDigestWords_ofAddress shape.1, found] at stored
  have same : bs = byteListOfByteArray c.rawBytes := of_decide_eq_true stored
  have digest := addressBlake3_eq_of_blake3PureWords_eq shape.1 hash
  rw [same, byteArrayOfByteList_ofByteArray] at digest
  exact ⟨shape.2, same, digest⟩

def BlobAgreement (env : Ixon.Env) (p : VerifyParams) : Prop :=
  ∀ k raw bytes, p.index.readBlob k = some raw → env.blobs[addressOfDigestWords k]? = some bytes →
    raw = byteListOfByteArray bytes ∧ digestWordsOfAddress (Address.blake3Pure bytes) = k

theorem matchesRecords_blobs (agree : matchesRecords env p = true) : BlobAgreement env p := by
  intro k raw bytes read found
  obtain ⟨lookup, hash⟩ := readAuth_sound read
  have stored := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp agree).2 _ (index_blobs_mem lookup)
  dsimp only at stored
  rw [found] at stored
  have same : raw = byteListOfByteArray bytes := of_decide_eq_true stored
  rw [same, blake3PureWords_eq_digestWordsOfAddress, byteArrayOfByteList_ofByteArray] at hash
  exact ⟨same, hash⟩

def EnvironmentResult (V : Type u) [SetTheory V] (env : Ixon.Env)
    (statement : _root_.Aggr.CheckEnvTrees) (p : VerifyParams) (binding : ByteArray)
    (frames : List Frame) (ss : List ShardLeafInput) : Prop :=
    statement.assumptions = none ∧ statement.subjects.leaves.toList.Nodup ∧
    (∀ a, a ∈ statement.subjects.leaves ↔ a ∈ env.consts) ∧
    VerifiedPartition p binding statement.ctx.binding ss ∧
    ReplayRoles env statement.ctx.binding p ss ∧
    BlobAgreement env p ∧ (∀ s ∈ ss, BlobAgreement env s.params) ∧
    (ActuallyHashedCollision p binding statement.ctx.binding frames ∨
      ∃ rt X, Nonempty (Model V X) ∧ Consistent X ∧
        ∀ a c, env.consts[a]? = some c →
          c.off + c.len ≤ c.buf.size ∧ Address.blake3Pure c.rawBytes = a ∧
          ∃ j : Fin ss.length, ∃ st seeds res pc,
            ShardPreparedAt rt statement.ctx.binding ss[j] st seeds res ∧
            EnvExtCoherent res.2 X ∧ digestWordsOfAddress a ∈ seeds ∧
            ShardDeclKeptIn rt st X ∧
            ss[j].params.index.readConst (digestWordsOfAddress a) = some (byteListOfByteArray c.rawBytes) ∧
            parseWConstantWithRefs (byteListOfByteArray c.rawBytes) = some pc ∧
            ConditionalSound.SeedStoredInEnv rt blake3PureWords st X (digestWordsOfAddress a) ∧
            SeedSingletonByteTied rt st ss[j].params X (digestWordsOfAddress a))

theorem verifyEnvironment_sound (V : Type u) [SetTheory V]
    (run : verifyEnvironment env statement policy p binding frames = some ss) :
    EnvironmentResult V env statement p binding frames ss := by
  obtain ⟨windows, bindOk, checked, all, roles⟩ := verifyEnvironment_spec run
  obtain ⟨audit, manifest⟩ := verifyAudited_spec checked
  obtain ⟨closed, distinct, covers⟩ := _root_.Aggr.auditAggregateConstants_all audit rfl
  obtain ⟨accepted, covered⟩ := verifyManifest_spec manifest
  obtain ⟨_, framesEq, _, partition, ordered⟩ := verifyFrames_spec accepted
  refine ⟨closed, distinct, covers, partition, roles, matchesRecords_blobs bindOk,
    fun s hs => matchesRecords_blobs (all s hs), ?_⟩
  rcases gluePartition_move1_with_decls.{u, u} V partition ordered with col |
    ⟨rt, _, _, _, _, _, X, states, subjects, results, _, _, _, _, _, _, models,
      consistent, _, _, _, coherent, _, retained, each⟩
  · exact .inl (framesEq ▸ col)
  refine .inr ⟨rt, X, models V, consistent, ?_⟩
  intro a c found
  have mem := Std.HashMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)
  have wanted := (_root_.Aggr.auditAggregateConstants_coverage audit).2.2.2.2 a
  obtain ⟨j, _, lookup, seed⟩ := covered.owner (a := a)
    (Array.mem_toList_iff.mpr (wanted.mp ((covers a).mpr mem)))
  obtain ⟨prepared, seedsOk⟩ := each j
  cases Option.some.inj (lookup.symm.trans prepared.2.2.2.1)
  obtain ⟨kept, tied⟩ := seedsOk _ seed
  have original := tied
  obtain ⟨_, raw, pc, _, read, _, parsed, _⟩ := tied
  obtain ⟨bounds, same, hash⟩ := matchesRecords_read windows
    (all _ (List.getElem_mem _)) found read
  subst raw
  exact ⟨bounds, hash, j, states j, subjects j, results j, pc, prepared, coherent j, seed,
    retained j, read, parsed, kept, original⟩

end IxCCAiur.IxVM.ShardCoherence

#guard_kernel_axioms IxCCAiur.IxVM.ShardCoherence.verifyEnvironment_sound
  [propext, Classical.choice, Quot.sound]
