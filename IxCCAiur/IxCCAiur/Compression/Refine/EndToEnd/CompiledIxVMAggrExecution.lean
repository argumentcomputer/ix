import IxCCAiur.Compression.WireBridge.AggrChildEntry
import IxCCAiur.Compression.WireBridge.ChildWeak
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMAggrLocal
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMAggrWitness

/-! # Aggregation observations from the deployed verifier

Use the accepted node's preamble to recover both digest arguments. Obtain
a decoded step from this very call, then use its slots as the child list.
No externally supplied list of children occurs in the extraction.
-/

set_option autoImplicit false

namespace Refine.EndToEnd.CompiledIxVMAggrExecution

open Aiur Aiur.Generic
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed
open Cryptix.CertiFRI.P3.Wire (Key decodeKey encodeKey PinnedBatch)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.Pinned
open Ix.Cert.IxVMBridge (Digest8 batchClaimsFp batchClaimsFp_eq)
open Ix.Cert.ProgramBridge
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed
open IxCC.AiurBackend.CompiledSourceLink (digest32OfDigest8)
open IxCC.AiurBackend.CompiledVerifierIngress (DigestLink CheckedBatch)
open Refine.EndToEnd.CompiledPcd
open Refine.EndToEnd.CompiledIxVMAggrExtract
open Refine.EndToEnd.CompiledIxVMAggrChecks
open Refine.EndToEnd.CompiledIxVMOuterAggrExtract
open StarkWire CompressWrapPure CompressWrapSpec AggregatePure AggregateSpec

open Refine.EndToEnd.CompiledIxVMAggrE2E

/-- Inspect the pinned proof's decoded row before extracting a source
execution. The single row must name the expected function channel and
entry and carry precisely two eight-word digests. -/
def checkEntry (idx : Nat) (n : ByteNode) : Bool :=
  match batchClaimsFp (pinnedBatchOf n.2.2).batch.preamble with
  | [tag :: i :: ws] => tag == 1 && i == (idx : Fp) && ws.length == 16
  | _ => false

private theorem eight {ws : List Fp} (h : ws.length = 8) :
    ∃ d : Digest8, ws = List.ofFn d := by
  refine ⟨fun i => ws.get (Fin.cast h.symm i), ?_⟩
  apply List.ext_getElem
  · simpa using h
  · intro j h₁ h₂
    rw [List.getElem_ofFn]
    rfl

variable {idx : Nat} {n : ByteNode}

theorem checkEntry_spec (h : checkEntry idx n = true) :
    ∃ a b : Digest8, batchClaimsFp (pinnedBatchOf n.2.2).batch.preamble =
      [claimFpOf idx (tupleWords (digestPair a b))] := by
  unfold checkEntry at h
  split at h
  · rename_i tag i ws heq
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, hlen⟩ := h
    obtain ⟨a, ha⟩ := eight (ws := ws.take 8) (by simp [hlen])
    obtain ⟨b, hb⟩ := eight (ws := ws.drop 8) (by simp [hlen])
    refine ⟨a, b, ?_⟩
    rw [heq, claimFpOf_digestPair, ← ha, ← hb, List.take_append_drop]
  · contradiction

private theorem claims_of_accepted {G : DomainSep.KeyedInput → Digest}
    {k : Key} (hacc : (aiurProfile k).verifyBytesPinnedOf G n.1 n.2.1
      (proofMessagesBytes n.2.2) n.2.2 = true)
    {words : List Fp} (row : batchClaimsFp (pinnedBatchOf n.2.2).batch.preamble =
      [claimFpOf idx words]) : ClaimsForOf idx words n.2.1 := by
  obtain ⟨-, -, _, _, expected, _, pb, -, -, -, hc, -, hb, -, -, hcl, -, -⟩ :=
    Profile.verifyBytesPinnedOf_accepts hacc
  have hpb : pinnedBatchOf n.2.2 = pb := by simp [pinnedBatchOf, hb]
  rw [hpb, batchClaimsFp_eq, hcl] at row
  rcases expected with ⟨_ | ⟨r, _ | ⟨r', rs⟩⟩⟩
  · contradiction
  · exact ⟨r, hc, (List.cons.inj row).1⟩
  · simp at row

variable {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {l : Log ByteAns} {vkA : ByteArray} {source : Generic.Source Fp} {entry : String}

/-- The public row shape, policy and deployed verifier conditions at one
node. These conditions mention neither the private input nor the children. -/
structure VerifiedNode (idx : Nat) (l : Log ByteAns) (n : ByteNode)
    (hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV) : Prop where
  aggr : IsAggrNode kA kV n
  accepted : Accepts (twoKeyVerifier (aiurProfile kA) (aiurProfile kV)
    kA kV proofMessagesBytes hvA hvV) l n
  good : twoKeyGood (aiurProfile kA) (aiurProfile kV) kA kV
    (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV l n
  policy : batchPolicyOk kA (proofMessagesBytes n.2.2) n.2.2 = true
  row : checkEntry idx n = true

/-- Extract the same two digests from the pinned proof and the public bytes.
The dispatched verifier supplies byte acceptance and the extracted field
witness supplies its batch statement. -/
theorem checkedBatch_of_verified
    (hdec : decodeKey vkA = some kA)
    (hchk : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hs : kA.toPinnedSystem = some sysA)
    (h : VerifiedNode idx l n hvA hvV) :
    ∃ a b : Digest8, CheckedBatch kA sysA TA idx a b (byteStmt proofMessagesBytes n) := by
  obtain ⟨sys, hk, _, hr, _, _, _, hchecks, ht⟩ := deployed_family hdec hchk
  obtain rfl : sys = sysA := Option.some.inj (hk.symm.trans hs)
  obtain ⟨hw, htemplate, _, _, _, _, _, _, _, hadm, _⟩ := checked_hyps hchecks ht
  obtain ⟨_, _, hv⟩ := h.accepted
  have ha : familyIdx kA kV n = some true := h.aggr
  simp only [twoKeyVerifier, RomVerifier.dispatch, ha, Option.elim, twoKeyVerifiers,
    Bool.cond_true, fixedNodeVerifier, Bool.and_eq_true, familyGate, decide_eq_true_eq] at hv
  obtain ⟨⟨d, hd⟩, ⟨G, hg⟩, -⟩ := hv.2
  obtain ⟨a, b, row⟩ := checkEntry_spec h.row
  have claims := claims_of_accepted hg row
  rw [hd] at hg
  refine ⟨a, b, hs, hr, hw, htemplate, hadm, ⟨G, d, hg⟩, h.policy, claims, ?_⟩
  exact Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseValidBytes.holds
    (h.good true ha)

open private digest_complete from IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMAggrWitness
open private accepted_slots VerifiedSlot claim_row claimDigest claimDigest_spec fieldWords
  ofBytes_roundtrip from IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterAggrExtract
open RecursionEntryPure

/-- Independent checks on the child key and its admissible public input width.
These checks read neither child claims nor the child proof. -/
def checkChildKey (vk : ByteArray) (width : Nat) : Bool :=
  match decodeKey vk with
  | none => false
  | some k => keyOk k && !keyHasUnsegmentedRom k &&
      WireBridge.keyRowWeightsMirrorOk k && Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk vk &&
      Ix.Cert.MultiStark.KeyBounds.claimLenOk k width

/-- Claims of actual whole-batch children. The recursive case preserves
the parent's allowed-program digest. -/
def ChildClaim (ap : AllowedParams) (ad : Digest32Words) (c : ByteNode) (kind : Nat)
    (dig : Digest32Words) : Prop :=
  (kind = 0 ∧ ∃ d : Digest8, Ix.Cert.IxVMBridge.ClaimsFor8 ap.verifyIdx d c.2.1 ∧
    digest32OfDigest8 d = dig) ∨
  (kind = 1 ∧ BoundClaim ap.aggrIdx c ad dig)

private theorem public_claim {ap : AllowedParams} {ad dig : Digest32Words}
    {kind : Nat} {w : ChildProofWitness} (hk : kind = 0 ∨ kind = 1)
    (h : ChildDigestAccepted kind ap ad w dig) : ChildClaim ap ad (childNode w) kind dig := by
  obtain ⟨c, hc, hch, hv, ha⟩ := h.single_claim
  obtain ⟨r, hr, he⟩ := claim_row h.child hc
  rcases hk with rfl | rfl
  · obtain ⟨hlen, hi, ho⟩ := hv rfl
    refine .inl ⟨rfl, claimDigest c 2, ⟨r, hr, ?_⟩, (claimDigest_spec _ _).trans ho.symm⟩
    rw [he, hlen]
    change (aggrClaimField c 0 : Fp) :: (aggrClaimField c 1 : Fp) :: List.ofFn (claimDigest c 2) = _
    rw [hch, hi, Nat.cast_one]
    rfl
  · obtain ⟨hlen, hi, had, ho⟩ := ha (by decide)
    refine .inr ⟨rfl, claimDigest c 2, claimDigest c 10, ⟨r, hr, ?_⟩,
      (claimDigest_spec _ _).trans had, (claimDigest_spec _ _).trans ho.symm⟩
    rw [he, hlen, claimFpOf_digestPair]
    change (aggrClaimField c 0 : Fp) :: (aggrClaimField c 1 : Fp) ::
      (List.ofFn (claimDigest c 2) ++ List.ofFn (claimDigest c 10)) = _
    rw [hch, hi, Nat.cast_one]

def childWidth (kind : Nat) : Nat := if kind = 0 then 10 else 18

/-- The mirror and the public claim are proved without any child hypothesis.
The key guard upgrades the mirror to the native weak pinned batch verifier. -/
def ChildResult (ap : AllowedParams) (ad : Digest32Words) (c : ByteNode) : Prop :=
  ∃ kind dig, ChildClaim ap ad c kind dig ∧
    aggrVerifyChildBytes kind ap.ixvmVkDigest ap.selfVkDigest
      (ofUInt8List c.1.data.toList) (ofUInt8List c.2.1.data.toList)
      (ofUInt8List c.2.2.data.toList) = 1 ∧
    (checkChildKey c.1 (childWidth kind) = true →
      verifyBatchBytesPinnedWeak c.1 c.2.1 c.2.2 = true)

private theorem verified_child {ap : AllowedParams} {ad : Digest32Words}
    {kind : Nat} {w : ChildProofWitness} (fit : VerifierEntries.childStreamsFit w = true)
    (h : VerifiedSlot ap ad kind w) : ChildResult ap ad (childNode w) := by
  obtain ⟨hk, dig, hd⟩ := h
  have hrun := WireBridge.aggrVerifyChildBytes_of_verifyChildDigest
    (show (verifyChildDigestWithFloor 1 kind ap ad w).ok = 1 by rw [digest_complete hd])
  have vk := hd.child.accepted.valid_keyBytes
  have cl := hd.child.accepted.valid_claimsBytes
  have pb := hd.child.accepted.valid_proofBytes
  have mirror : aggrVerifyChildBytes kind ap.ixvmVkDigest ap.selfVkDigest
      (ofUInt8List (childNode w).1.data.toList) (ofUInt8List (childNode w).2.1.data.toList)
      (ofUInt8List (childNode w).2.2.data.toList) = 1 := by
    simpa only [childNode, byteListToByteArray, List.toList_toArray,
      ofUInt8List_byteListToUInt8List vk, ofUInt8List_byteListToUInt8List cl,
      ofUInt8List_byteListToUInt8List pb] using hrun
  refine ⟨kind, dig, public_claim hk hd, mirror, ?_⟩
  intro check
  unfold checkChildKey at check
  split at check
  · contradiction
  rename_i k hdec
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at check
  obtain ⟨⟨⟨⟨ok, seg⟩, wt⟩, bounds⟩, width⟩ := check
  obtain ⟨c, hc, _, hv, ha⟩ := hd.single_claim
  refine WireBridge.verifyBatchBytesPinnedWeak_of_childAccepted_streamsFit
    ⟨kind, mirror⟩ ?_ ?_ ?_ hdec ok seg wt bounds width
  · simp only [childNode, ofBytes_roundtrip vk, ofBytes_roundtrip cl, ofBytes_roundtrip pb]
    exact fit
  · simp only [childNode, ofBytes_roundtrip cl, hc, aggrOnlyClaim]
  · simp only [childNode, ofBytes_roundtrip cl, hc, aggrOnlyClaim, childWidth]
    split
    · next he => exact (hv he).1
    · next he => exact (ha he).1

open Ix.Cert.Aggr.MultiStarkAggrPcd

/-- A wire child in the deployed key family also satisfies its weak family
gate and batch policy. For a recursive child, derive the next preamble row
check from its verified claim. This does not assert field knowledge. -/
theorem ChildResult.family {ap : AllowedParams} {ad : Digest32Words}
    {k : Key} {root : Digest} (h : ChildResult ap ad n)
    (hk : n.1 = encodeKey k) (hd : decodeKey n.1 = some k)
    (hr : k.preprocessedCommit = some #[root]) :
    ∃ kind dig, ChildClaim ap ad n kind dig ∧
      (checkChildKey n.1 (childWidth kind) = true →
        familyGateWeak (aiurProfile k) k proofMessagesBytes n = true ∧
        batchPolicyOk k (proofMessagesBytes n.2.2) n.2.2 = true ∧
        (kind = 1 → checkEntry ap.aggrIdx n = true)) := by
  obtain ⟨kind, dig, hc, _, verify⟩ := h
  refine ⟨kind, dig, hc, fun ok => ?_⟩
  have weak := verify ok
  have dec : decodeKey (encodeKey k) = some k := hk ▸ hd
  have hv := verifyBytesPinnedWeakOf_of_verifyBatchBytesPinnedWeak hd dec weak
  rw [← hk] at hv
  unfold verifyBatchBytesPinnedWeak verifyBatchBytesPinnedQ at weak
  simp only [hd, Bool.and_eq_true] at weak
  refine ⟨?_, weak.1.2, fun hkind => ?_⟩
  · simp only [familyGateWeak, decide_eq_true_eq]
    exact ⟨⟨root, by rw [VerifyBytesPinnedImported.keyWith_eq_self hr, hk]⟩, ⟨_, hv⟩, weak.1.2⟩
  · rcases hc with ⟨hzero, _⟩ | ⟨_, a, b, ⟨row, hdecode, hwords⟩, _, _⟩
    · omega
    obtain ⟨-, -, _, _, _, _, pb, -, -, -, hcl, -, hb, -, -, hpre, -, -⟩ :=
      Profile.verifyBytesPinnedOf_acceptsWith (qlog := fun _ => 0) hv
    have hpb : pinnedBatchOf n.2.2 = pb := by simp [pinnedBatchOf, hb]
    cases hcl.symm.trans hdecode
    simp [checkEntry, hpb, batchClaimsFp_eq, hpre, hwords, claimFpOf_digestPair]

def WholeBatch (s : AggrStepWitness) : Prop :=
  s.shape < 10 ∨ (13 ≤ s.shape ∧ s.shape ≤ 16) ∨ s.shape = 18

/-- A local execution determines its own child list. All of its whole-batch
slots carry a decoded public claim and a successful child verification. -/
theorem children_of_execution {ad od : Digest32Words} {s : AggrStepWitness}
    (exec : LocalExecution source entry idx n ad od s) (whole : WholeBatch s) :
    ∀ c ∈ slotNodes s, ChildResult (parseAllowedBlob ad s.allowedBytes).val ad c := by
  obtain ⟨a, b, _, rfl, rfl, _, _, _, _, fit, step⟩ := localExecution_iff.mp exec
  obtain ⟨left, right⟩ := accepted_slots step whole
  simp only [VerifierEntries.aggrStreamsFit, Bool.and_eq_true] at fit
  intro c hc
  unfold slotNodes at hc
  split at hc
  · obtain rfl := List.mem_singleton.mp hc
    exact verified_child fit.1.1 left
  · rename_i he
    rcases List.mem_cons.mp hc with rfl | ht
    · exact verified_child fit.1.1 left
    · obtain rfl := List.mem_singleton.mp ht
      exact verified_child fit.1.2 (right (Nat.le_of_not_gt he))

/-- Extract one execution on the actual decoded claim of the deployed
aggregate node. No choice of digests, children or inner validity facts is
supplied by the caller. The shape test gates the whole-batch child result. -/
theorem execution_of_verified
    (hdec : decodeKey vkA = some kA)
    (hchk : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hs : kA.toPinnedSystem = some sysA)
    (link : DigestLink source entry kA sysA TA idx) (unit : link.result = .tuple [])
    (hEntry : CompiledAggrEntrySound source entry)
    (h : VerifiedNode idx l n hvA hvV) :
    ∃ ad od s, LocalExecution source entry idx n ad od s ∧
      (WholeBatch s → ∀ c ∈ slotNodes s,
        ChildResult (parseAllowedBlob ad s.allowedBytes).val ad c) := by
  obtain ⟨a, b, batch⟩ := checkedBatch_of_verified hdec hchk hs h
  obtain ⟨s, he⟩ := localExecution_of_checkedBatch link unit hEntry batch
  exact ⟨_, _, s, he, children_of_execution he⟩

/-- Select a single witness for each verified node at this log. A whole
tree follows when the observations pass the finite graph checks. The domain
equivalence makes the remaining recursive obligation explicit. In particular
the selector is mathematical, not an executable decoder of private inputs.
The finite checks on its values do not prove recursive knowledge. -/
theorem observations_of_deployed
    (hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV)
    (hdec : decodeKey vkA = some kA)
    (hchk : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hs : kA.toPinnedSystem = some sysA)
    (link : DigestLink source entry kA sysA TA idx) (unit : link.result = .tuple [])
    (hEntry : CompiledAggrEntrySound source entry) (l : Log ByteAns) :
    ∃ raw : ByteNode → Option AggrStepWitness,
      (∀ m, (raw m).isSome = true ↔ VerifiedNode idx l m hvA hvV) ∧
      (∀ m s, raw m = some s → ∃ ad od, LocalExecution source entry idx m ad od s ∧
        (WholeBatch s → ∀ c ∈ slotNodes s,
          ChildResult (parseAllowedBlob ad s.allowedBytes).val ad c)) ∧
      ∀ idxV blob d root, checkObserved kA kV idx idxV blob raw d root = true →
        let allow := ofUInt8List blob.data.toList
        let ad := allowedDigest allow
        ∃ od t, BoundClaim idx root ad od ∧ verifyAggregateRoot ad od t = 1 ∧
          SubtreesAccepted ad t ∧ PcdAggrTreeLeavesInPcd8 kA kV idxV
            (children (select allow raw)) root d l ad t := by
  classical
  have pick (m : ByteNode) : ∃ ans : Option AggrStepWitness,
      (ans.isSome = true ↔ VerifiedNode idx l m hvA hvV) ∧
      ∀ s, ans = some s → ∃ ad od, LocalExecution source entry idx m ad od s := by
    by_cases h : VerifiedNode idx l m hvA hvV
    · obtain ⟨ad, od, s, he, _⟩ := execution_of_verified hdec hchk hs link unit hEntry h
      exact ⟨some s, iff_of_true rfl h, fun _ e => Option.some.inj e ▸ ⟨ad, od, he⟩⟩
    · exact ⟨none, by simp [h], fun _ e => nomatch e⟩
  choose raw hdom hexec using pick
  refine ⟨raw, hdom, ?_, fun _ _ _ _ ok => extract_of_observations ok hexec l⟩
  intro m s hr
  obtain ⟨ad, od, he⟩ := hexec m s hr
  exact ⟨ad, od, he, children_of_execution he⟩

/-- The entry-claim check of the tree's verifier (`RecursionPcdDepth.entryClaimOk`) is this file's
`checkEntry`. -/
theorem entryClaimOk_eq_checkEntry (i : Nat) (m : ByteNode) :
    Ix.Cert.Aggr.RecursionPcdDepth.entryClaimOk i m = checkEntry i m := rfl

/-- **An aggregation node the entry-gated tree verifier accepts with a valid extracted witness is
a `VerifiedNode`.** The batch policy is a consequence of acceptance (the gate checks it) and so is
the entry row (`RecursionPcdDepth.twoKeyEntryRecSystem`), so neither is a separate condition on
the node. -/
theorem verifiedNode_of_entry_accepted
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    (ha : IsAggrNode kA kV n)
    (hacc : Accepts (Ix.Cert.Aggr.RecursionPcdDepth.twoKeyEntryRecSystem (aiurProfile kA)
      (aiurProfile kV) kA kV proofMessagesBytes idx hvA hvV children calls).verifier l n)
    (good : twoKeyGood (aiurProfile kA) (aiurProfile kV) kA kV
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV l n) :
    VerifiedNode idx l n hvA hvV := by
  obtain ⟨h₁, h₂⟩ := Ix.Cert.Aggr.RecursionPcdDepth.accepts_twoKeyEntry_iff.mp hacc
  exact ⟨ha, h₁, good, (batchPolicyOk_of_twoKey_accepts h₁).1 ha,
    (entryClaimOk_eq_checkEntry idx n).symm.trans (h₂ ha)⟩

/-- **The execution of every accepted aggregation node of the entry-gated tree.** With the
compiled aggregation entry linked to the key (`DigestLink`) and sound (`CompiledAggrEntrySound`),
every aggregation node the entry-gated verifier accepts with a valid extracted witness has a local
execution on its own decoded claim, whose whole-batch slots carry verified children. Nothing is
assumed of the node beyond acceptance and the validity of its extracted witness: this is the
execution half of the inner-node clause of the knowledge form, proved. -/
theorem execution_of_entry_accepted
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    (hdec : decodeKey vkA = some kA)
    (hchk : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hs : kA.toPinnedSystem = some sysA)
    (link : DigestLink source entry kA sysA TA idx) (unit : link.result = .tuple [])
    (hEntry : CompiledAggrEntrySound source entry)
    (ha : IsAggrNode kA kV n)
    (hacc : Accepts (Ix.Cert.Aggr.RecursionPcdDepth.twoKeyEntryRecSystem (aiurProfile kA)
      (aiurProfile kV) kA kV proofMessagesBytes idx hvA hvV children calls).verifier l n)
    (good : twoKeyGood (aiurProfile kA) (aiurProfile kV) kA kV
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV l n) :
    ∃ ad od s, LocalExecution source entry idx n ad od s ∧
      (WholeBatch s → ∀ c ∈ slotNodes s,
        ChildResult (parseAllowedBlob ad s.allowedBytes).val ad c) :=
  execution_of_verified hdec hchk hs link unit hEntry (verifiedNode_of_entry_accepted ha hacc good)

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrExecution.verifiedNode_of_entry_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifiedNode_of_entry_accepted

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrExecution.execution_of_entry_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms execution_of_entry_accepted

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrExecution.ChildResult.family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ChildResult.family

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrExecution.checkEntry_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkEntry_spec

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrExecution.checkedBatch_of_verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkedBatch_of_verified

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrExecution.children_of_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms children_of_execution

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrExecution.execution_of_verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms execution_of_verified

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrExecution.observations_of_deployed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms observations_of_deployed

end Refine.EndToEnd.CompiledIxVMAggrExecution
