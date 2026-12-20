import IxCCAiur.IxVM.ShardAudit
import IxCCAiur.Compression.Refine.EndToEnd.CompiledConsumer
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMAggrExtract

/-! # Public frame replay and the leaves of a compiled proof

The proof exposes digests. The replay gives a particular set of checked
inputs and a common model. Every verified input at the same digest must
agree on the public claim and on any authenticated records read in both
runs, modulo actual byte collisions. Hints and unread records can differ.
-/

set_option autoImplicit false

namespace IxCCAiur.IxVM.ShardCoherence

open Ix.Kernel Wire WireLift IxonWire PartitionGlue VerifySemantics AxiomsTreeSemantics
open IxCC.AiurBackend.IxVMCertChain CompiledChain
open Ix.Cert.IxVMBridge (Digest8)
open Refine.EndToEnd.CompiledIxVMAggrE2E
open Refine.EndToEnd.CompiledIxVMAggrExtract (BoundClaim)
open IxCC.AiurBackend.CompiledSourceLink (digest32OfDigest8)
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionIx
open CertiFri CertiFri.P3 CertiFri.Oracle CertiFri.Oracle.OracleComp
open CertiFri.P3.ByteOracle CertiFri.P3.ByteLink CertiFri.P3.ByteLinkPinned

universe u

/-- The same digest does not require the same witness. The agreement
concerns the public claim and what both runs authenticated. -/
structure SharedReads (shown hidden : VerifyParams) (bytes : ByteArray) : Prop where
  claim : hidden.claim = shown.claim ∨ ClaimBytesCollision hidden bytes
  roles : ∀ k rt rt', AuthRoleTableIn shown k rt → AuthRoleTableIn hidden k rt' →
    rt = rt' ∨ GenuineRoleTableCollisionAt shown hidden k
  records : ∀ k x y, shown.index.readConst k = some x → hidden.index.readConst k = some y →
    x = y ∨ ConstBytesCollision hidden (byteArrayOfByteList x)
  blobs : ∀ k x y, shown.index.readBlob k = some x → hidden.index.readBlob k = some y →
    x = y ∨ (byteArrayOfByteList x ≠ byteArrayOfByteList y ∧
      Address.blake3Pure (byteArrayOfByteList x) = Address.blake3Pure (byteArrayOfByteList y))

theorem sharedReads {shown hidden : VerifyParams} {bytes : ByteArray}
    (valid : ParamsByteListOk shown) (publicBytes : byteArrayOfByteList shown.claim = bytes)
    (receipt : CompiledReceipt hidden (digestWordsOfAddress (Address.blake3Pure bytes))) :
    SharedReads shown hidden bytes := by
  constructor
  · rcases claim_eq_or_claimBytesCollision (p := hidden) receipt.digest with same | col
    · exact .inl (byteArrayOfByteList_inj_of_ok receipt.valid.1 valid.1 (same.trans publicBytes.symm))
    · exact .inr col
  · intro k rt rt' hx hy
    rcases authRoleTableIn_unique_or_collision hx hy with eq | col
    · exact .inl eq
    · exact .inr (genuineRoleTableCollisionAt_of_roleTableCollisionAt valid receipt.valid col)
  · intro k x y hx hy
    obtain ⟨lx, dx⟩ := readAuth_sound hx
    obtain ⟨ly, dy⟩ := readAuth_sound hy
    by_cases he : x = y
    · exact .inl he
    have my := index_consts_mem ly
    obtain ⟨ne, clash⟩ := byteArray_collision_of_byteListOk (receipt.valid.2.1 _ my)
      (valid.2.1 _ (index_consts_mem lx)) (Ne.symm he) (dy.trans dx.symm)
    refine .inr (.inl ⟨y, ?_, ne, clash⟩)
    rw [← PartitionGlue.blake3PureWords_eq_digestWordsOfAddress, dx]
    exact my
  · intro k x y hx hy
    obtain ⟨lx, dx⟩ := readAuth_sound hx
    obtain ⟨ly, dy⟩ := readAuth_sound hy
    by_cases he : x = y
    · exact .inl he
    exact .inr (byteArray_collision_of_byteListOk (valid.2.2.1 _ (index_blobs_mem lx))
      (receipt.valid.2.2.1 _ (index_blobs_mem ly)) he (dx.trans dy.symm))

structure LinkedLeaf (hΩ : VSet.OmegaUniverses.{u}) (shown : VerifyParams)
    (bytes : ByteArray) (d : Digest8) : Prop where
  digest : digestWordsOfAddress (Address.blake3Pure bytes) = digestWordsOfDigest8 d
  proved : IxVMVSetFullLeafConclusion hΩ d
  existsReceipt : ∃ hidden, CompiledReceipt hidden (digestWordsOfDigest8 d)
  shared : ∀ hidden, CompiledReceipt hidden (digestWordsOfDigest8 d) → SharedReads shown hidden bytes

theorem linkedLeaf {hΩ : VSet.OmegaUniverses.{u}} {shown : VerifyParams}
    {bytes : ByteArray} {d : Digest8}
    (valid : ParamsByteListOk shown) (same : byteArrayOfByteList shown.claim = bytes)
    (digest : digestWordsOfAddress (Address.blake3Pure bytes) = digestWordsOfDigest8 d)
    (leaf : IxVMVSetFullLeafConclusion hΩ d) : LinkedLeaf hΩ shown bytes d := by
  refine ⟨digest, leaf, fullLeafReceipt leaf, ?_⟩
  intro hidden receipt
  rw [← digest] at receipt
  exact sharedReads valid same receipt

def LinkedLeaves (hΩ : VSet.OmegaUniverses.{u}) (p : VerifyParams) (binding : ByteArray)
    (ss : List ShardLeafInput) : Prop :=
  ∃ dB, LinkedLeaf hΩ p binding dB ∧
    ∀ s ∈ ss, ∃ dA, LinkedLeaf hΩ s.params s.claimBytes dA ∧
      IxVMVSetFullTwoRunConclusion hΩ dA dB

variable {hΩ : VSet.OmegaUniverses.{u}} {m : Manifest}
    {p : VerifyParams} {binding : ByteArray} {frames : List Frame} {ss : List ShardLeafInput}
    {kA kV : CertiFri.P3.Wire.Key} {idxV : Nat}
    {ch : Log ByteAns → ByteNode → List ByteNode} {n : ByteNode} {depth : Nat} {l : Log ByteAns}

/-- The same reachable nodes witness the single-run and paired conclusions.
No premise quantifies over all possible arrangements of hidden witnesses. -/
theorem linked_of_reachable
    (ok : verifyManifest m p binding frames = some ss)
    (good : ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n depth l)
    (reach : PcdShardedPartitionWitness kA kV idxV ch n depth l binding m.ctx.binding
      (ss.map (fun s => (s.claimBytes, s.claim)))) :
    LinkedLeaves hΩ p binding ss := by
  obtain ⟨gate, _⟩ := verifyManifest_spec ok
  obtain ⟨bindEq, _, shardEq, vp, _⟩ := verifyFrames_spec gate
  obtain ⟨_, ⟨pb, nb, db, lb, rb, vb, cb, hb⟩, paths⟩ := reach
  have bound : IxVMVSetFullLeafConclusion hΩ db :=
    Classical.byContradiction fun bad => good (.inl ⟨pb, nb, db, lb, rb, vb, cb, bad⟩)
  refine ⟨db, linkedLeaf vp.bindOk bindEq hb bound, ?_⟩
  intro s hs
  obtain ⟨_, _, pa, na, da, la, ra, va, ca, ha⟩ :=
    paths (s.claimBytes, s.claim) (List.mem_map_of_mem hs)
  have single : IxVMVSetFullLeafConclusion hΩ da :=
    Classical.byContradiction fun bad => good (.inl ⟨pa, na, da, la, ra, va, ca, bad⟩)
  refine ⟨da, linkedLeaf (vp.shardsValid s hs).1 (shardEq s hs) ha single, ?_⟩
  exact Classical.byContradiction fun bad =>
    good (.inr ⟨pb, pa, nb, na, db, da, lb, rb, vb, cb, la, ra, va, ca, bad⟩)

end IxCCAiur.IxVM.ShardCoherence

#guard_kernel_axioms IxCCAiur.IxVM.ShardCoherence.linked_of_reachable
  [propext, Classical.choice, Quot.sound]
