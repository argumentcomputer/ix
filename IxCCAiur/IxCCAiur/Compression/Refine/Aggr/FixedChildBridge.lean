import IxCCAiur.Compression.Refine.Aggr.FixedVerifiedNode
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMAggrChecks
import IxCCAiur.Compression.Refine.Range.Assembly64
import IxCCAiur.Compression.WireBridge.FixedChildDomain
import Ix.Cert.Aggr.KeyCanonical

/-! # Deterministic bridge from fixed parent children to verifier gates and ROM gap

Connect `FixedParent.Child` (both recursive aggregation children and fixed IxVM
leaves, including range-assembled leaves) to the deployed family gates, batch
policy, entry row check and strong quotient-domain / log-degree upgrades.

For recursive children, key identity against the pinned aggregation key `vkA`
is derived up to an explicit two-element BLAKE3 collision between the recovered
key bytes and `vkA`.

This module also isolates the exact boundary between what follows
deterministically from the compiler and what requires a cryptographic knowledge
assumption in the random-oracle model: concrete `verifyBatchBytesPinned`
acceptance against BLAKE3 cannot imply `Accepts (twoKeyVerifier ...) l n` when
the oracle log fixes a different preprocessed commitment for `TA`.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Refine.Aggr.FixedChildBridge

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.Pinned Ix.Cert.MultiStark.BatchLogDeg23
open Ix.Cert.IxVMBridge (Digest8 ClaimsFor8 claimFp8 batchClaimsFp)
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.MultiStarkAggrPcd
open IxCC.AiurBackend.CompiledSourceLink (digest32OfDigest8)
open StarkWire CompressWrapPure AggregatePure WireBridge
open Refine.Range (Collision64 b2m16BytesToAddr_hash)
open Refine.Aggr.B2M16 (AllowedParams64 b2m16Addr)
open Refine.EndToEnd.CompiledIxVMAggrExtract (BoundClaim)
open Refine.EndToEnd.CompiledIxVMAggrChecks (checkKeys aggr_of_key vm_of_key)
open Refine.EndToEnd.CompiledIxVMAggrExecution (VerifiedNode checkEntry checkChildKey)

/-! ## Upgrading weak pinned verification to strong pinned verification -/

private theorem shapeOkWith_strong_of_domain {S : System Goldilocks Digest}
    {P : Wire.ShardProof}
    (hweak : shapeOkWith (fun _ => 0) S P = true)
    (hdom : shardQuotientDomainOk S P = true) :
    shapeOkWith quotientLog S P = true := by
  simp only [shapeOkWith, shardQuotientDomainOk, Bool.and_eq_true, List.all_eq_true]
    at hweak hdom ⊢
  refine ⟨hweak.1, fun x hx => ?_⟩
  obtain ⟨⟨⟨⟨⟨⟨ht, -⟩, hp⟩, hs1⟩, hs2⟩, hpr⟩, hq⟩ := hweak.2 x hx
  exact ⟨⟨⟨⟨⟨⟨ht, hdom x hx⟩, hp⟩, hs1⟩, hs2⟩, hpr⟩, hq⟩

private theorem verifyBatchPinnedWith_strong_of_domain
    {P : Profile} {init : Cryptix.CertiFRI.P3.ChallengerState} {S : System Goldilocks Digest} {pb : PinnedBatch}
    (hweak : P.verifyBatchPinnedWith (fun _ => 0) init S pb = true)
    (hdom : pb.batch.proofs.all (shardQuotientDomainOk S) = true) :
    P.verifyBatchPinnedWith quotientLog init S pb = true := by
  have hall : ∀ p ∈ pb.batch.proofs.toList, shardQuotientDomainOk S p = true := by
    intro p hp
    exact Array.all_eq_true'.mp hdom p (Array.mem_toList_iff.mp hp)
  have upgrade : ∀ multiArity,
      Cryptix.CertiFRI.Stark.verifyBatchPinnedWith (fun _ => 0) multiArity
        v6InputMmcs v6FriMmcs challenger3V6Batch init S pb = true →
      Cryptix.CertiFRI.Stark.verifyBatchPinnedWith quotientLog multiArity
        v6InputMmcs v6FriMmcs challenger3V6Batch init S pb = true := by
    intro multiArity hw
    unfold Cryptix.CertiFRI.Stark.verifyBatchPinnedWith at hw ⊢
    simp only [Bool.and_eq_true, List.all_eq_true] at hw ⊢
    refine ⟨hw.1, ⟨⟨hw.2.1.1, fun x hx => ?_⟩, hw.2.2⟩⟩
    have hsh := hw.2.1.2 x hx
    unfold shardOkPinnedWith at hsh ⊢
    simp only [Bool.and_eq_true] at hsh ⊢
    have hmem : x.1.2 ∈ pb.batch.proofs.toList := by
      rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
      simp only [List.getElem_zipIdx, List.getElem_zip]
      exact List.getElem_mem _
    exact ⟨⟨⟨⟨shapeOkWith_strong_of_domain hsh.1.1.1.1 (hall _ hmem), hsh.1.1.1.2⟩,
      hsh.1.1.2⟩, hsh.1.2⟩, hsh.2⟩
  unfold Profile.verifyBatchPinnedWith at hweak ⊢
  cases hm : P.multiArity <;> simp only [hm, Bool.false_eq_true, ↓reduceIte] at hweak ⊢ <;>
    exact upgrade _ hweak

/-- Upgrade `verifyBatchBytesPinnedWeak` to the shipped `verifyBatchBytesPinned`
given `batchQuotientDomainOk` on the same proof bytes. Applies to both
aggregation and IxVM keys. -/
theorem verifyBatchBytesPinned_of_weak_domain {vk cb pb : ByteArray} {k : Key}
    (hd : decodeKey vk = some k)
    (hweak : verifyBatchBytesPinnedWeak vk cb pb = true)
    (hdom : WireBridge.batchQuotientDomainOk k pb = true) :
    verifyBatchBytesPinned vk cb pb = true := by
  rw [verifyBatchBytesPinned_eq_q]
  unfold verifyBatchBytesPinnedWeak verifyBatchBytesPinnedQ at hweak
  unfold verifyBatchBytesPinnedQ
  simp only [hd, Bool.and_eq_true] at hweak ⊢
  refine ⟨hweak.1, ?_⟩
  have hv := hweak.2
  unfold Profile.verifyBytesPinnedWith at hv ⊢
  by_cases hzp : (aiurProfile k).zk || !(aiurProfile k).stage1Pinning
  · simp [hzp] at hv
  simp only [hzp, Bool.false_eq_true, ↓reduceIte, hd] at hv ⊢
  cases hs : k.toPinnedSystem with
  | none => simp [hs] at hv
  | some S =>
    simp only [hs] at hv ⊢
    by_cases hf : S.fri ≠ (aiurProfile k).fri
    · simp [hf] at hv
    simp only [hf, ↓reduceIte] at hv ⊢
    cases hc : decodeClaims cb with
    | none => simp [hc] at hv
    | some expected =>
      cases hm : decodeMessages (proofMessagesBytes pb) with
      | none => simp [hc, hm] at hv
      | some msgs =>
        cases hb : decodeBatchPinned pb with
        | none => simp [hc, hm, hb] at hv
        | some batch =>
          simp only [hc, hm, hb, Bool.and_eq_true] at hv ⊢
          simp only [batchQuotientDomainOk, hb, hs] at hdom
          exact ⟨⟨⟨hv.1.1.1, verifyBatchPinnedWith_strong_of_domain hv.1.1.2 hdom⟩,
            hv.1.2⟩, hv.2⟩

/-- Upgrade `verifyBatchBytesPinnedWeak` to `verifyBatchBytesPinned` from the
optional log-degree cap `batchLogDegLeB 23`. -/
theorem verifyBatchBytesPinned_of_weak_log23 {vk cb pb : ByteArray} {k : Key}
    (hd : decodeKey vk = some k)
    (hweak : verifyBatchBytesPinnedWeak vk cb pb = true)
    (hdeg : batchLogDegLeB 23 pb = true) :
    verifyBatchBytesPinned vk cb pb = true := by
  have hkey : keyOk k = true := by
    unfold verifyBatchBytesPinnedWeak verifyBatchBytesPinnedQ at hweak
    simp only [hd, Bool.and_eq_true] at hweak
    exact hweak.1.1
  have hblow := WireBridge.logBlowup_le_of_keyOk hkey
  exact verifyBatchBytesPinned_of_weak_domain hd hweak
    (WireBridge.batchQuotientDomainOk_of_logCap hd hkey (by omega) hdeg)

/-- Strong pinned acceptance yields the deployed `familyGate`. -/
theorem familyGate_of_pinned {vk cb pb : ByteArray} {k : Key} {root : Digest}
    (hd : decodeKey vk = some k) (hr : k.preprocessedCommit = some #[root])
    (hstrong : verifyBatchBytesPinned vk cb pb = true) :
    familyGate (aiurProfile k) k proofMessagesBytes (vk, cb, pb) = true := by
  simp only [verifyBatchBytesPinned, verifyBatchBytesPinnedWith, hd, Bool.and_eq_true] at hstrong
  simp only [familyGate, decide_eq_true_eq]
  refine ⟨⟨root, ?_⟩, ⟨Cryptix.CertiFRI.P3.Encoding.keyedDigest, ?_⟩, hstrong.1.2⟩
  · rw [VerifyBytesPinnedImported.keyWith_eq_self hr, encodeKey_of_decodeKey hd]
  · rw [Profile.verifyBytesPinnedOf_keyedDigest]
    exact hstrong.2

/-- Weak pinned acceptance yields `familyGateWeak` and `batchPolicyOk`. -/
theorem familyGateWeak_of_weak {vk cb pb : ByteArray} {k : Key} {root : Digest}
    (hd : decodeKey vk = some k) (hr : k.preprocessedCommit = some #[root])
    (hweak : verifyBatchBytesPinnedWeak vk cb pb = true) :
    familyGateWeak (aiurProfile k) k proofMessagesBytes (vk, cb, pb) = true ∧
    batchPolicyOk k (proofMessagesBytes pb) pb = true := by
  have hk : vk = encodeKey k := (encodeKey_of_decodeKey hd).symm
  have dec : decodeKey (encodeKey k) = some k := hk ▸ hd
  have hv := verifyBytesPinnedWeakOf_of_verifyBatchBytesPinnedWeak hd dec hweak
  rw [← hk] at hv
  unfold verifyBatchBytesPinnedWeak verifyBatchBytesPinnedQ at hweak
  simp only [hd, Bool.and_eq_true] at hweak
  refine ⟨?_, hweak.1.2⟩
  simp only [familyGateWeak, decide_eq_true_eq]
  exact ⟨⟨root, by rw [VerifyBytesPinnedImported.keyWith_eq_self hr, hk]⟩, ⟨_, hv⟩, hweak.1.2⟩

/-- A weak-accepted aggregate proof whose claims satisfy `BoundClaim` passes
`checkEntry` at the same entry index. -/
theorem checkEntry_of_bound_weak {vk cb pb : ByteArray} {k : Key} {idx : Nat}
    {ad od : Digest32Words}
    (hd : decodeKey vk = some k)
    (hweak : verifyBatchBytesPinnedWeak vk cb pb = true)
    (hclaim : BoundClaim idx (vk, cb, pb) ad od) :
    checkEntry idx (vk, cb, pb) = true := by
  have hk : vk = encodeKey k := (encodeKey_of_decodeKey hd).symm
  have dec : decodeKey (encodeKey k) = some k := hk ▸ hd
  have hv := verifyBytesPinnedWeakOf_of_verifyBatchBytesPinnedWeak hd dec hweak
  obtain ⟨a, b, ⟨row, hdecode, hwords⟩, _, _⟩ := hclaim
  obtain ⟨-, -, _, _, _, _, batch, -, -, -, hcl, -, hb, -, -, hpre, -, -⟩ :=
    Profile.verifyBytesPinnedOf_acceptsWith (qlog := fun _ => 0) hv
  have hpb : pinnedBatchOf pb = batch := by simp [pinnedBatchOf, hb]
  cases hcl.symm.trans hdecode
  simp [checkEntry, hpb, Ix.Cert.IxVMBridge.batchClaimsFp_eq, hpre, hwords,
    Ix.Cert.ProgramBridge.claimFpOf_digestPair]

/-! ## Bridging `FixedParent.Child` to `ByteNode` and verifier gates -/

private theorem byteArray_eq_of_ofBytes_eq {a b : ByteArray}
    (h : ofBytes a.data.toList = ofBytes b.data.toList) : a = b := by
  have hl : a.data.toList = b.data.toList := by
    have : ∀ xs ys : List UInt8, ofBytes xs = ofBytes ys → xs = ys := by
      intro xs
      induction xs with
      | nil =>
        intro ys he
        cases ys with
        | nil => rfl
        | cons _ _ => cases he
      | cons x xs ih =>
        intro ys he
        cases ys with
        | nil => cases he
        | cons y ys =>
          simp only [ofBytes, ByteList.cons.injEq] at he
          exact congrArg₂ List.cons (UInt8.ext he.1) (ih ys he.2)
    exact this a.data.toList b.data.toList h
  exact ByteArray.ext (Array.ext' hl)

private theorem b2m16Addr_eq_of_ne_gives_collision {a b : ByteArray}
    (heq : b2m16Addr a.data.toList = b2m16Addr b.data.toList) (hne : a ≠ b) :
    Collision64 [ofBytes a.data.toList, ofBytes b.data.toList] := by
  refine ⟨ofBytes a.data.toList, by simp, ofBytes b.data.toList, by simp, ?_, ?_⟩
  · intro h
    exact hne (byteArray_eq_of_ofBytes_eq h)
  · exact b2m16BytesToAddr_hash (by
      rw [Refine.Aggr.B2M16.b2m16BytesToAddr_ofBytes, Refine.Aggr.B2M16.b2m16BytesToAddr_ofBytes]
      exact heq)

/-- Deterministic verifier-gate conclusion for a recursive aggregation child
whose key bytes match `vkA`. -/
def RecursiveChildGates (kA kV : Key) (idxA : Nat) (vkA : ByteArray)
    (ad od : Digest32Words) (node : ByteNode) : Prop :=
  node.1 = vkA ∧ node.2.1.size = 160 ∧
  IsAggrNode kA kV node ∧
  BoundClaim idxA node ad od ∧
  (node.2.2.size < 2 ^ 40 →
    verifyBatchBytesPinnedWeak node.1 node.2.1 node.2.2 = true ∧
    familyGateWeak (aiurProfile kA) kA proofMessagesBytes node = true ∧
    batchPolicyOk kA (proofMessagesBytes node.2.2) node.2.2 = true ∧
    checkEntry idxA node = true ∧
    ((WireBridge.batchQuotientDomainOk kA node.2.2 = true ∨
        batchLogDegLeB 23 node.2.2 = true) →
      verifyBatchBytesPinned node.1 node.2.1 node.2.2 = true ∧
      familyGate (aiurProfile kA) kA proofMessagesBytes node = true))

/-- Deterministic verifier-gate conclusion for a whole-batch IxVM leaf child
recovered from a fixed parent (or assembled from a range tree). -/
def LeafChildGates (kA kV : Key) (idxV : Nat) (kb : ByteArray)
    (od : Digest32Words) (node : ByteNode) : Prop :=
  node.1 = kb ∧ IsVmNode kA kV node ∧
  ∃ B : BatchProof, FixedBatch.ReadFacts node.2.1 B ∧
    node.2.2 = FixedBatch.encoded B ∧
    node.2.2.size = ProofDes.szBatch 1 B ∧
    (ProofDes.szBatch 1 B < 2 ^ 40 →
      verifyBatchBytesPinnedWeak node.1 node.2.1 node.2.2 = true ∧
      familyGateWeak (aiurProfile kV) kV proofMessagesBytes node = true ∧
      batchPolicyOk kV (proofMessagesBytes node.2.2) node.2.2 = true ∧
      (∃ d : Digest8, ClaimsFor8 idxV d node.2.1 ∧ od = digest32OfDigest8 d ∧
        batchClaimsFp (pinnedBatchOf node.2.2).batch.preamble = [claimFp8 idxV d]) ∧
      ((WireBridge.batchQuotientDomainOk kV node.2.2 = true ∨
          batchLogDegLeB 23 node.2.2 = true) →
        verifyBatchBytesPinned node.1 node.2.1 node.2.2 = true ∧
        familyGate (aiurProfile kV) kV proofMessagesBytes node = true))

/-- Extract a concrete recursive child `ByteNode` and all deterministic gate
checks from `FixedParent.Child kb ap ad true od`. Either the recovered key
collides under `B2M16` with the pinned aggregation key `vkA`, or it equals
`vkA` and satisfies `RecursiveChildGates`. -/
theorem of_recursive {kb vkA : ByteArray} {ap : AllowedParams64} {ad od : Digest32Words}
    {kA kV : Key} {rootA : Digest} {idxA : Nat}
    (pins : checkKeys kA kV = true)
    (hdecA : decodeKey vkA = some kA) (hrA : kA.preprocessedCommit = some #[rootA])
    (hpinA : ap.selfVkAddr = b2m16Addr vkA.data.toList)
    (hidxA : ap.aggrIdx = idxA)
    (hkSize : vkA.size < 2 ^ 40) (hchkA : checkChildKey vkA 18 = true)
    (hchild : FixedParent.Child kb ap ad true od) :
    ∃ node : ByteNode,
      b2m16Addr node.1.data.toList = b2m16Addr vkA.data.toList ∧
      BoundClaim idxA node ad od ∧
      (Collision64 [ofBytes node.1.data.toList, ofBytes vkA.data.toList] ∨
        RecursiveChildGates kA kV idxA vkA ad od node) := by
  obtain ⟨k, c, p, hdig, hcsize, hclaim, hweak⟩ := hchild
  rw [hpinA] at hdig
  rw [hidxA] at hclaim
  refine ⟨(k, c, p), hdig, hclaim, ?_⟩
  by_cases hk : k = vkA
  · subst k
    right
    refine ⟨rfl, hcsize, aggr_of_key pins (encodeKey_of_decodeKey hdecA).symm, hclaim, ?_⟩
    intro hp
    have hw := hweak hkSize hp hchkA
    obtain ⟨hfgw, hpol⟩ := familyGateWeak_of_weak hdecA hrA hw
    have hentry := checkEntry_of_bound_weak hdecA hw hclaim
    refine ⟨hw, hfgw, hpol, hentry, ?_⟩
    rintro (hdom | hdeg)
    · have hs := verifyBatchBytesPinned_of_weak_domain hdecA hw hdom
      exact ⟨hs, familyGate_of_pinned hdecA hrA hs⟩
    · have hs := verifyBatchBytesPinned_of_weak_log23 hdecA hw hdeg
      exact ⟨hs, familyGate_of_pinned hdecA hrA hs⟩
  · exact .inl (b2m16Addr_eq_of_ne_gives_collision hdig hk)

/-- Extract a concrete IxVM leaf `ByteNode` and all deterministic gate checks
from `FixedParent.Child kb ap ad false od`. -/
theorem of_leaf {kb : ByteArray} {ap : AllowedParams64} {ad od : Digest32Words}
    {kA kV : Key} {rootV : Digest} {idxV : Nat}
    (pins : checkKeys kA kV = true)
    (hdecV : decodeKey kb = some kV) (hrV : kV.preprocessedCommit = some #[rootV])
    (hidxV : ap.verifyIdx = idxV)
    (hchild : FixedParent.Child kb ap ad false od) :
    ap.ixvmVkAddr = b2m16Addr kb.data.toList ∧
    ∃ node : ByteNode, LeafChildGates kA kV idxV kb od node := by
  obtain ⟨hdig, c, B, hread, hsize, hweak⟩ := hchild
  refine ⟨hdig, (kb, c, FixedBatch.encoded B), rfl,
    vm_of_key pins (encodeKey_of_decodeKey hdecV).symm, B, hread, rfl, hsize, ?_⟩
  intro hfit
  obtain ⟨hw, d, hcl, hod, hpre⟩ := hweak hfit
  rw [hidxV] at hcl hpre
  obtain ⟨hfgw, hpol⟩ := familyGateWeak_of_weak hdecV hrV hw
  refine ⟨hw, hfgw, hpol, ⟨d, hcl, hod, hpre⟩, ?_⟩
  rintro (hdom | hdeg)
  · have hs := verifyBatchBytesPinned_of_weak_domain hdecV hw hdom
    exact ⟨hs, familyGate_of_pinned hdecV hrV hs⟩
  · have hs := verifyBatchBytesPinned_of_weak_log23 hdecV hw hdeg
    exact ⟨hs, familyGate_of_pinned hdecV hrV hs⟩

/-! ## Exact bridge to `VerifiedNode` and formal ROM obstruction -/

/-- The deterministic recursive child gates discharge `aggr`, `policy`, and `row`
of `VerifiedNode`. The only remaining obligations to obtain a `VerifiedNode` at
the same oracle log `l` are ROM acceptance (`Accepts`) and extracted witness
validity (`twoKeyGood`), which are cryptographic knowledge obligations. -/
theorem verifiedNode_of_recursive_and_rom
    {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {idxA : Nat} {vkA : ByteArray} {ad od : Digest32Words}
    {l : Log ByteAns} {node : ByteNode}
    (hgates : RecursiveChildGates kA kV idxA vkA ad od node)
    (hsize : node.2.2.size < 2 ^ 40)
    (hacc : Accepts (twoKeyVerifier (aiurProfile kA) (aiurProfile kV)
      kA kV proofMessagesBytes hvA hvV) l node)
    (hgood : twoKeyGood (aiurProfile kA) (aiurProfile kV) kA kV
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV l node) :
    VerifiedNode idxA l node hvA hvV := by
  obtain ⟨_, _, haggr, _, hsmall⟩ := hgates
  obtain ⟨_, _, hpol, hrow, _⟩ := hsmall hsize
  exact ⟨haggr, hacc, hgood, hpol, hrow⟩

/-- **ROM obstruction (exact deterministic-vs-knowledge boundary).**
Even when a recursive child node `n = (vkA, c, p)` satisfies every
deterministic check — `IsAggrNode`, `verifyBatchBytesPinned`, `familyGate`,
`batchPolicyOk`, `checkEntry`, and `BoundClaim` — if the oracle log `l` pins
the fixed-trace Merkle root of `TA` to a digest `dA` distinct from the pinned
commitment `d₀` of `kA` (as happens with probability `1 - 2⁻²⁵⁶` after
`twoKeySetup`), then `Accepts (twoKeyVerifier ...) l n` is **provably false**.
Hence no deterministic theorem can turn concrete in-circuit child acceptance
into `VerifiedNode` without a cryptographic knowledge / key-alignment model. -/
theorem not_accepts_of_oracle_root_mismatch
    {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {vkA : ByteArray} {d₀ dA : Digest} {l : Log ByteAns} {node : ByteNode}
    (hdecA : decodeKey vkA = some kA) (hrA : kA.preprocessedCommit = some #[d₀])
    (hwA : kA.wireOk = true) (hckA : (keyWith kA default).check = true)
    (hkey : node.1 = vkA) (haggr : IsAggrNode kA kV node)
    (hroot : ∀ G : DomainSep.KeyedInput → Digest,
      (∀ x y, l.dlookup x = some y → G x = y) →
      Cryptix.CertiFRI.Merkle.root (baseHasherOf .v6Batch G)
        (fixedMatsF GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA) = dA)
    (hne : dA ≠ d₀) :
    ¬ Accepts (twoKeyVerifier (aiurProfile kA) (aiurProfile kV)
      kA kV proofMessagesBytes hvA hvV) l node := by
  rintro ⟨G, hG, hverd⟩
  have ha : familyIdx kA kV node = some true := haggr
  simp only [twoKeyVerifier, RomVerifier.dispatch, ha, Option.elim, twoKeyVerifiers,
    Bool.cond_true, fixedNodeVerifier, Bool.and_eq_true] at hverd
  have hfc := hverd.1
  unfold fixedCheckOf at hfc
  simp only [Bool.and_eq_true, beq_iff_eq] at hfc
  have hfam : familyDigest kA node.1 = d₀ := by
    have hvk : node.1 = encodeKey (keyWith kA d₀) := by
      rw [hkey, VerifyBytesPinnedImported.keyWith_eq_self hrA]
      exact (encodeKey_of_decodeKey hdecA).symm
    have hspec := familyDigest_spec (k₀ := kA) ⟨d₀, hvk⟩
    have heq := congrArg decodeKey (hspec.symm.trans hvk)
    rw [VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hwA) hckA,
      VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hwA) hckA] at heq
    have hc := congrArg Key.preprocessedCommit (Option.some.inj heq)
    simpa [keyWith] using hc
  dsimp only [familyAttempt] at hfc
  rw [hfam, hroot G hG] at hfc
  exact hne hfc.1

/-- info: 'Refine.Aggr.FixedChildBridge.verifyBatchBytesPinned_of_weak_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyBatchBytesPinned_of_weak_domain

/-- info: 'Refine.Aggr.FixedChildBridge.verifyBatchBytesPinned_of_weak_log23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyBatchBytesPinned_of_weak_log23

/-- info: 'Refine.Aggr.FixedChildBridge.of_recursive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms of_recursive

/-- info: 'Refine.Aggr.FixedChildBridge.of_leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms of_leaf

/-- info: 'Refine.Aggr.FixedChildBridge.verifiedNode_of_recursive_and_rom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifiedNode_of_recursive_and_rom

/-- info: 'Refine.Aggr.FixedChildBridge.not_accepts_of_oracle_root_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_accepts_of_oracle_root_mismatch

end Refine.Aggr.FixedChildBridge
