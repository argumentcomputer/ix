import Ix.Cert.Aggr.MultiStarkAggrPcd

set_option autoImplicit false
set_option exponentiation.threshold 300

/-! # Weak-verifier entry-gated two-key recursive system (`Ix.Cert.Aggr.EntryGatedWeak`)

Mirrors `Ix.Cert.Aggr.EntryGatedPcd` and the entry-gated half of `Ix.Cert.Aggr.RecursionPcdDepth`
and `Ix.Cert.Aggr.MultiStarkAggrPcd` for CertiFRI's **weak** pinned byte-level verifier
(`qlog = fun _ => 0`, `Profile.verifyBytesPinnedWeakOf` / `fixedCheckWeakOf`), matching the
in-circuit verifier's `Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak`.

All underlying weak two-key primitives (`familyGateWeak`, `fixedNodeVerifierWeak`,
`twoKeyVerifiersWeak`, `twoKeyVerifierWeak`, `twoKeyRecSystemWeak`,
`batchPolicyOk_of_familyGateWeak`, `logInvalidAcceptedWeak_of_fixedNodeWeak`,
`twoKey_rootKnowledge_tight_weak`, `twoKeyTightErr_sum_bits_123_weak`) and the entry-claim gate
(`entryClaimOk`, `aggrEntryGate`) are reused without duplication from
`Ix.Cert.Aggr.MultiStarkAggrPcd` and `Ix.Cert.Aggr.RecursionPcdDepth`.

No section `variable`s are used; every declaration carries its binders explicitly.

## Main declarations

1. **Entry-gated weak system & acceptance:**
   - `twoKeyEntryRecSystemWeak`: `twoKeyRecSystemWeak` gated by `aggrEntryGate kA kV idxA`,
     checking `entryClaimOk idxA` on aggregation-family (`IsAggrNode`) nodes while leaving IxVM
     (`IsVmNode`) nodes unconstrained.
   - `accepts_twoKeyEntryWeak_iff`, `not_accepts_twoKeyEntryWeak_of_entry`,
     `entryClaimOk_of_accepted_weak`, `entry_weak_accepted_implies_familyGateWeak`,
     `batchPolicyOk_of_twoKeyWeak_accepts`, `not_accepts_twoKeyWeak_of_policy`,
     `familyGateWeak_of_verifyBatchBytesPinnedWeak`, `twoKeyEntryWeak_childKnowledge`.
2. **Weak-verifier leaf facts & `AcceptedSound`:**
   - `facts_of_accepted_weak`, `leafFacts_of_accepted_weak`, `vmChildStatement_of_accepted_weak`,
     `vmChildStatement_of_accepted_good_weak`.
   - `ix_entry_weak_acceptedSound`, `ix_entry_weak_acceptedSound_max`,
     `parametric_entry_weak_acceptedSound_max`, `parametric_entry_weak_acceptedSound_max_of_rel`,
     `parametric_entry_weak_childKnowledge_of_extraction_max`,
     `parametric_entry_weak_childKnowledge_one_max`.
3. **Simultaneous weak knowledge soundness (123 bits, no `ChildKnowledgeAfter`):**
   - `TwoKeyLogInvalidAcceptedWeak`, `twoKeyLogInvalidAcceptedWeak_of_entryWeak_outcome`,
     `prob_entryWeak_invalid_le_of_log`.
   - `twoKeyWeak_sim_knowledge_tight`, `twoKeyEntryRecSystemWeak_sim_knowledge_bits_123`,
     `twoKeyEntryRecSystemWeak_sim_experiment_bits_123`: 123-bit simultaneous
     `LogInvalidAcceptedWith (fun _ => 0)` bounds directly consumable by a relativized-ROM PCD
     composition (`RelativizedRom`) without assuming `ChildKnowledgeAfter`.
4. **Deployed arbitrary-depth 123-bit headlines:**
   - `deployed_entry_weak_pcd_depth_bits_123` (`ChildKnowledgeAfter` interface, mirroring
     `EntryGatedPcd.deployed_entry_parametric_pcd_depth_bits_123`) and
     `deployed_entry_weak_pcd_depth_bits_123_of_extraction` (explicit `ChildExtractionAfter` and
     `AcceptedSound` interface). -/

namespace Ix.Cert.Aggr.EntryGatedWeak

open Ix.Cert.Aggr
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdIx
open Ix.Cert.Aggr.RecursionPinnedTight Ix.Cert.Aggr.RecursionPcdIxTight
open Ix.Cert.Aggr.RecursionPcdDepth Ix.Cert.Aggr.RecursionPcdKinds
open Ix.Cert.Aggr.MultiStarkAggrPcd
open Ix.Cert.MultiStark (Fp MAX_BATCH_ROWS)
open Ix.Cert.MultiStark.Pinned
open Ix.Cert.IxVMBridge (ClaimsFor Digest16 batchClaimsFp claimFp)
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
  Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.GoldilocksExt3
open Cryptix.CertiFRI.P3.VerifyBytesPinnedWeak
open Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase (ExtractedFieldPlainBaseValidBytes)
open Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim (LogInvalidAcceptedWith)
open Cryptix.CertiFRI.P3.TightBound
open Cryptix.CertiFRI.Stark (Profile System)

/-! ## 1. Entry-Gated Weak Recursive System & Acceptance -/

/-- **The weak-verifier tree system with the entry-claim check**: `twoKeyRecSystemWeak`
(`qlog = fun _ => 0`, matching `Pinned.verifyBatchBytesPinnedWeak`) whose verifier also rejects a
node of the aggregation family (`IsAggrNode kA kV`) that carries no `ix_aggr` entry claim at
index `idxA` (`entryClaimOk idxA`). -/
noncomputable def twoKeyEntryRecSystemWeak (PA PV : Profile) (kA kV : Key)
    (msgsOf : ByteArray → ByteArray) (idxA : ℕ)
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA TA) NA vA)
    (hvV : ComputesByteVerifier (fixedCheckWeakOf PV kV sysV TV) NV vV)
    (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) : RecSystem ByteAns ByteNode :=
  (twoKeyRecSystemWeak PA PV kA kV msgsOf hvA hvV children calls).gate (aggrEntryGate kA kV idxA)

/-- The entry-gated weak verifier has query bound `max NA NV`. -/
theorem twoKeyEntryRecSystemWeak_queries (PA PV : Profile) (kA kV : Key)
    (msgsOf : ByteArray → ByteArray) (idxA : ℕ)
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA TA) NA vA)
    (hvV : ComputesByteVerifier (fixedCheckWeakOf PV kV sysV TV) NV vV)
    (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) :
    (twoKeyEntryRecSystemWeak PA PV kA kV msgsOf idxA hvA hvV children calls).verifier.queries =
      max NA NV := by
  change Finset.univ.sup (fun b : Bool =>
    (twoKeyVerifiersWeak PA PV kA kV msgsOf hvA hvV b).queries) = max NA NV
  have huniv : (Finset.univ : Finset Bool) = {true, false} := rfl
  rw [huniv, Finset.sup_insert, Finset.sup_singleton]
  rfl

/-- **What the weak entry-gated verifier accepts**: the nodes `twoKeyVerifierWeak` accepts whose
aggregation-family members carry the entry claim at `idxA`. -/
theorem accepts_twoKeyEntryWeak_iff {PA PV : Profile} {kA kV : Key}
    {msgsOf : ByteArray → ByteArray} {idxA : ℕ}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier (fixedCheckWeakOf PV kV sysV TV) NV vV}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns} {l : Log ByteAns} {n : ByteNode} :
    Accepts (twoKeyEntryRecSystemWeak PA PV kA kV msgsOf idxA hvA hvV children calls).verifier l n ↔
      Accepts (twoKeyVerifierWeak PA PV kA kV msgsOf hvA hvV) l n ∧
        (IsAggrNode kA kV n → entryClaimOk idxA n = true) :=
  (accepts_recSystem_gate (R := twoKeyRecSystemWeak PA PV kA kV msgsOf hvA hvV children calls)
    (g := aggrEntryGate kA kV idxA)).trans (and_congr_right fun _ => aggrEntryGate_eq_true_iff)

/-- **Negative control.** The weak entry-gated verifier accepts, from no log, no node of the
aggregation family that fails the entry-claim check. -/
theorem not_accepts_twoKeyEntryWeak_of_entry {PA PV : Profile} {kA kV : Key}
    {msgsOf : ByteArray → ByteArray} {idxA : ℕ}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier (fixedCheckWeakOf PV kV sysV TV) NV vV}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns} {l : Log ByteAns} {n : ByteNode}
    (ha : IsAggrNode kA kV n) (hno : entryClaimOk idxA n = false) :
    ¬ Accepts (twoKeyEntryRecSystemWeak PA PV kA kV msgsOf idxA hvA hvV children calls).verifier
      l n := fun h => by
  rw [(accepts_twoKeyEntryWeak_iff.mp h).2 ha] at hno
  cases hno

/-- Weak-verifier analogue of `RecursionPcdDepth.entryClaimOk_of_accepted`: a proof accepted by
`Profile.verifyBytesPinnedWeakOf` on the single entry claim `1 :: idx :: ws` with `ws.length = 16`
passes `entryClaimOk idx`. -/
theorem entryClaimOk_of_accepted_weak {P : Profile} {G : DomainSep.KeyedInput → Digest}
    {n : ByteNode} {msgs : ByteArray} {idx : ℕ} {c : Array Goldilocks}
    {ws : List Fp}
    (hacc : P.verifyBytesPinnedWeakOf G n.1 n.2.1 msgs n.2.2 = true)
    (hc : Cryptix.CertiFRI.P3.Wire.decodeClaims n.2.1 = some #[c])
    (hw : c.toList.map Ix.Cert.MultiStark.baseToFp = (1 : Fp) :: (idx : Fp) :: ws)
    (hlen : ws.length = 16) : entryClaimOk idx n = true := by
  obtain ⟨-, -, _, _, _, _, pb, -, -, -, hc', -, hb, -, -, hcl, -, -⟩ :=
    Profile.verifyBytesPinnedOf_acceptsWith (qlog := fun _ => 0) hacc
  have hpb : pinnedBatchOf n.2.2 = pb := by simp [pinnedBatchOf, hb]
  cases hc.symm.trans hc'
  simp [entryClaimOk, hpb, Ix.Cert.IxVMBridge.batchClaimsFp_eq, hcl, hw, hlen]

/-- A node accepted by `twoKeyVerifierWeak` passes `familyGateWeak` for its key family. -/
theorem twoKeyWeak_accepted_implies_familyGateWeak {PA PV : Profile} {kA kV : Key}
    {msgsOf : ByteArray → ByteArray}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier (fixedCheckWeakOf PV kV sysV TV) NV vV}
    {l : Log ByteAns} {n : ByteNode}
    (h : Accepts (twoKeyVerifierWeak PA PV kA kV msgsOf hvA hvV) l n) :
    (IsAggrNode kA kV n → familyGateWeak PA kA msgsOf n = true) ∧
    (IsVmNode kA kV n → familyGateWeak PV kV msgsOf n = true) := by
  obtain ⟨G, -, hv⟩ := h
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · have hi' : familyIdx kA kV n = some true := hi
    simp only [twoKeyVerifierWeak, RomVerifier.dispatch, hi', Option.elim, twoKeyVerifiersWeak,
      Bool.cond_true, fixedNodeVerifierWeak, Bool.and_eq_true] at hv
    exact hv.2
  · have hi' : familyIdx kA kV n = some false := hi
    simp only [twoKeyVerifierWeak, RomVerifier.dispatch, hi', Option.elim, twoKeyVerifiersWeak,
      Bool.cond_false, fixedNodeVerifierWeak, Bool.and_eq_true] at hv
    exact hv.2

/-- Weak-verifier analogue of `RecursionPinned.batchPolicyOk_of_twoKey_accepts`: a node accepted by
`twoKeyVerifierWeak` passes Ix's batch policy for the template of its family. -/
theorem batchPolicyOk_of_twoKeyWeak_accepts {PA PV : Profile} {kA kV : Key}
    {msgsOf : ByteArray → ByteArray}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier (fixedCheckWeakOf PV kV sysV TV) NV vV}
    {l : Log ByteAns} {n : ByteNode}
    (h : Accepts (twoKeyVerifierWeak PA PV kA kV msgsOf hvA hvV) l n) :
    (IsAggrNode kA kV n → batchPolicyOk kA (msgsOf n.2.2) n.2.2 = true) ∧
    (IsVmNode kA kV n → batchPolicyOk kV (msgsOf n.2.2) n.2.2 = true) :=
  let ⟨hA, hV⟩ := twoKeyWeak_accepted_implies_familyGateWeak h
  ⟨fun hi => batchPolicyOk_of_familyGateWeak (hA hi),
    fun hi => batchPolicyOk_of_familyGateWeak (hV hi)⟩

/-- **Negative control.** `twoKeyVerifierWeak` accepts, from no log, no node of the IxVM family
that fails Ix's batch policy. -/
theorem not_accepts_twoKeyWeak_of_policy {PA PV : Profile} {kA kV : Key}
    {msgsOf : ByteArray → ByteArray}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier (fixedCheckWeakOf PV kV sysV TV) NV vV}
    {l : Log ByteAns} {n : ByteNode} (hi : IsVmNode kA kV n)
    (hpol : batchPolicyOk kV (msgsOf n.2.2) n.2.2 = false) :
    ¬ Accepts (twoKeyVerifierWeak PA PV kA kV msgsOf hvA hvV) l n := fun h => by
  rw [(batchPolicyOk_of_twoKeyWeak_accepts h).2 hi] at hpol
  cases hpol

/-- A node accepted by `twoKeyVerifierWeak` outside the IxVM family is an aggregation node. -/
theorem isAggrNode_of_accepts_weak_of_not_isVmNode {PA PV : Profile} {kA kV : Key}
    {msgsOf : ByteArray → ByteArray}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier (fixedCheckWeakOf PV kV sysV TV) NV vV}
    {l : Log ByteAns} {n : ByteNode}
    (hAcc : Accepts (twoKeyVerifierWeak PA PV kA kV msgsOf hvA hvV) l n)
    (hV : ¬ IsVmNode kA kV n) :
    IsAggrNode kA kV n := by
  obtain ⟨G, -, hv⟩ := hAcc
  unfold IsVmNode at hV
  unfold IsAggrNode
  cases hi : familyIdx kA kV n with
  | none => exact absurd hv (by simp [twoKeyVerifierWeak, RomVerifier.dispatch, hi])
  | some b =>
    cases b with
    | true => rfl
    | false => exact absurd hi hV

/-- Every node accepted by `twoKeyEntryRecSystemWeak.verifier` belongs to one of the two key
families (`IsAggrNode` or `IsVmNode`). -/
theorem isAggrNode_or_isVmNode_of_accepts_entryWeak {PA PV : Profile} {kA kV : Key}
    {msgsOf : ByteArray → ByteArray} {idxA : ℕ}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier (fixedCheckWeakOf PV kV sysV TV) NV vV}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns} {l : Log ByteAns} {n : ByteNode}
    (hAcc : Accepts (twoKeyEntryRecSystemWeak PA PV kA kV msgsOf idxA hvA hvV children
      calls).verifier l n) :
    IsAggrNode kA kV n ∨ IsVmNode kA kV n := by
  by_cases hV : IsVmNode kA kV n
  · exact Or.inr hV
  · exact Or.inl (isAggrNode_of_accepts_weak_of_not_isVmNode (accepts_twoKeyEntryWeak_iff.mp hAcc).1
      hV)

/-- **An accepted weak entry-gated node satisfies `familyGateWeak`, `batchPolicyOk`, and (on
aggregation-family nodes) `entryClaimOk`.** -/
theorem entry_weak_accepted_implies_familyGateWeak {PA PV : Profile} {kA kV : Key}
    {msgsOf : ByteArray → ByteArray} {idxA : ℕ}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier (fixedCheckWeakOf PV kV sysV TV) NV vV}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns} {l : Log ByteAns} {n : ByteNode}
    (hAcc : Accepts (twoKeyEntryRecSystemWeak PA PV kA kV msgsOf idxA hvA hvV children
      calls).verifier l n) :
    (IsAggrNode kA kV n →
      familyGateWeak PA kA msgsOf n = true ∧
      batchPolicyOk kA (msgsOf n.2.2) n.2.2 = true ∧
      entryClaimOk idxA n = true) ∧
    (IsVmNode kA kV n →
      familyGateWeak PV kV msgsOf n = true ∧
      batchPolicyOk kV (msgsOf n.2.2) n.2.2 = true) := by
  obtain ⟨hw, hentry⟩ := accepts_twoKeyEntryWeak_iff.mp hAcc
  obtain ⟨hgA, hgV⟩ := twoKeyWeak_accepted_implies_familyGateWeak hw
  exact ⟨fun ha => ⟨hgA ha, batchPolicyOk_of_familyGateWeak (hgA ha), hentry ha⟩,
    fun hv => ⟨hgV hv, batchPolicyOk_of_familyGateWeak (hgV hv)⟩⟩

/-- Every batch accepted by `Pinned.verifyBatchBytesPinnedWeak` on a member of `key`'s family
passes `familyGateWeak` at `key`. -/
theorem familyGateWeak_of_verifyBatchBytesPinnedWeak {key : Key} (hkey : keyOk key = true)
    (hw : key.wireOk = true) (hck : (keyWith key default).check = true) (d : Digest)
    (claimsBytes proofBytes : ByteArray)
    (h : verifyBatchBytesPinnedWeak (encodeKey (keyWith key d)) claimsBytes proofBytes = true) :
    familyGateWeak (aiurProfile key) key proofMessagesBytes
      (encodeKey (keyWith key d), claimsBytes, proofBytes) = true := by
  obtain ⟨-, -, _, -, hbs, -, -, -, -⟩ := keyOk_checks hkey
  have hdec := VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hw) hck d
  unfold verifyBatchBytesPinnedWeak verifyBatchBytesPinnedQ at h
  rw [hdec] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨-, hpol⟩, hv⟩ := h
  rw [aiurProfile_keyWith hbs d] at hv
  have hvOf : (aiurProfile key).verifyBytesPinnedWeakOf Cryptix.CertiFRI.P3.Encoding.keyedDigest
      (encodeKey (keyWith key d)) claimsBytes (proofMessagesBytes proofBytes) proofBytes = true :=
    (Profile.verifyBytesPinnedWeakOf_keyedDigest _ _ _ _ _).trans hv
  have hpol' : batchPolicyOk key (proofMessagesBytes proofBytes) proofBytes = true := hpol
  exact familyGateWeak_eq_true_iff.mpr ⟨⟨d, rfl⟩, ⟨_, hvOf⟩, hpol'⟩

/-- Every batch accepted by `Ix.Cert.MultiStark.verifyBatchBytes` on a member of `key`'s family
passes `familyGateWeak` at `key`. -/
theorem familyGateWeak_of_verifyBatchBytes {key : Key} (hkey : keyOk key = true)
    (hw : key.wireOk = true) (hck : (keyWith key default).check = true) (d : Digest)
    (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat)
    (h : Ix.Cert.MultiStark.verifyBatchBytes (encodeKey (keyWith key d)) claimsBytes proofBytes
      maxLogDeg? = true) :
    familyGateWeak (aiurProfile key) key proofMessagesBytes
      (encodeKey (keyWith key d), claimsBytes, proofBytes) = true := by
  have hs := familyGate_eq_true_iff.mp (familyGate_of_verifyBatchBytes hkey hw hck d claimsBytes
    proofBytes maxLogDeg? h)
  refine familyGateWeak_eq_true_iff.mpr ⟨hs.1, ?_, hs.2.2⟩
  obtain ⟨hpin, -, _, -, hbs, -, -, -, -⟩ := keyOk_checks hkey
  have hdec := VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hw) hck d
  have hwOf := verifyBytesPinnedWeakOf_of_verifyBatchBytes hdec hdec
    (by simpa [keyWith] using hpin) h
  rw [aiurProfile_keyWith hbs d] at hwOf
  exact ⟨Cryptix.CertiFRI.P3.Encoding.keyedDigest, hwOf⟩

/-- **The knowledge form of `twoKeyRecSystemWeak` gives that of `twoKeyEntryRecSystemWeak`**, at
the same extractor and the same errors (`ChildKnowledgeAfter.gate`). -/
theorem twoKeyEntryWeak_childKnowledge {PA PV : Profile} {kA kV : Key}
    {msgsOf : ByteArray → ByteArray} (idxA : ℕ)
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier (fixedCheckWeakOf PV kV sysV TV) NV vV}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    {K : Type} {setup : OracleComp ByteAns K} {Class : AdversaryClass ByteAns K ByteNode}
    {Leaf Holds : ByteNode → Prop} {Witnessed : ByteNode → List ByteNode → Prop} {κ : ℕ → ℕ → ℝ}
    (h : ChildKnowledgeAfter setup
      (twoKeyRecSystemWeak PA PV kA kV msgsOf hvA hvV children calls) Class Leaf Holds
      Witnessed κ) :
    ChildKnowledgeAfter setup
      (twoKeyEntryRecSystemWeak PA PV kA kV msgsOf idxA hvA hvV children calls) Class Leaf Holds
      Witnessed κ :=
  h.gate (aggrEntryGate kA kV idxA)

/-! ## 2. Weak-Verifier Leaf Facts & `AcceptedSound` at `MAX_BATCH_ROWS` -/

/-- Weak-verifier analogue of `Ix.Cert.IxVMBridge.facts_of_accepted`: the deterministic preamble
facts (message policy, `MAX_BATCH_ROWS` row bound, preprocessed heights, two-adicity, lookup-row
budget below `2 ^ 63`, and single claim decoding) for a batch accepted by
`Profile.verifyBytesPinnedWeakOf` (`qlog = fun _ => 0`) with `batchPolicyOk`. -/
theorem facts_of_accepted_weak {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (hks : key.toPinnedSystem = some sys)
    (hroot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hdecK : ∀ d, decodeKey (encodeKey (keyWith key d)) = some (keyWith key d))
    (hfixed : sys.FixedOk)
    {G : DomainSep.KeyedInput → Digest} {e : Digest} {o : ByteArray × ByteArray × ByteArray}
    (hacc : (aiurProfile key).verifyBytesPinnedWeakOf G (encodeKey (keyWith key e))
      o.1 o.2.1 o.2.2 = true)
    (hpol : batchPolicyOk key o.2.1 o.2.2 = true) :
    let pre := (pinnedBatchOf o.2.2).batch.preamble
    messagesOk key pre.headers.size pre.messages = true ∧ batchRowsOk key pre = true ∧
    (∀ q ∈ shardPairs pre, (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
        (sys.circuits.getD q.2.2.1 default).preprocessedHeight) ∧
    (∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ Cryptix.CertiFRI.TwoAdicOps.twoAdicity (F := Goldilocks)) ∧
    Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre + 1 < 2 ^ 63 ∧
    (∀ idx dd, ClaimsFor idx dd o.1 → batchClaimsFp pre = [claimFp idx dd]) := by
  have hsys : ∀ d, (keyWith key d).toPinnedSystem = some (sys.withFixedCommit d) :=
    VerifyBytesPinnedImported.toPinnedSystem_keyWith hks hroot
  have hheights := VerifyBytesPinnedKeyed.heights_of_verifyBytesPinnedOfWith (qlog := fun _ => 0)
    hdecK hsys hacc
  have htwo := VerifyBytesPinnedKeyed.twoAdic_of_verifyBytesPinnedOfWith (qlog := fun _ => 0)
    hdecK hsys hfixed hacc
  obtain ⟨-, -, key', sys', _, _, pb, hk', hs', -, hc, hm, hb, -, hchk, hcl, hms, -⟩ :=
    Profile.verifyBytesPinnedOf_acceptsWith (qlog := fun _ => 0) hacc
  rw [hdecK e] at hk'
  cases hk'
  rw [hsys e] at hs'
  cases hs'
  have hpb : pinnedBatchOf o.2.2 = pb := by simp [pinnedBatchOf, hb]
  simp only [batchPolicyOk, hm, hb, Bool.and_eq_true] at hpol
  obtain ⟨⟨hmsg, hrows⟩, -⟩ := hpol
  simp only [Profile.pinnedBatchCheckOfWith, Profile.pinnedPreambleChecks, Bool.and_eq_true] at hchk
  obtain ⟨-, -, hlk⟩ := Cryptix.CertiFRI.Stark.Admissible.rowBudgetOk_spec hchk.1.2
  have hbs : pinnedBuild key = some sys := by
    unfold Key.toPinnedSystem at hks
    split at hks
    · exact hks
    · cases hks
  refine ⟨?_, ?_, hheights, htwo, ?_, ?_⟩
  · rw [hpb, hms]; exact hmsg
  · rw [hpb]; exact hrows
  · rw [aiurProfile_bounds hbs] at hlk
    have := Ix.Cert.IxVMBridge.lookupRowsBudget_lt sys (aiurSizeBounds key)
    rw [hpb]
    exact lt_of_le_of_lt (Nat.add_le_add_right hlk 1) this
  · rintro idx dd ⟨cc, hdc, hcc⟩
    rw [hc] at hdc
    cases hdc
    rw [hpb, Ix.Cert.IxVMBridge.batchClaimsFp_eq, hcl]
    simp [hcc]

/-- Weak-verifier analogue of `RecursionConsumer.leafFacts_of_accepted`. -/
theorem leafFacts_of_accepted_weak {kV : Key} {sysV : System Goldilocks Digest}
    {TV : FixedTrace Goldilocks} (hks : kV.toPinnedSystem = some sysV)
    (hroot : kV.preprocessedCommit = some #[FixedKeygen.fixedRoot sysV TV])
    (hdecK : ∀ d, decodeKey (encodeKey (keyWith kV d)) = some (keyWith kV d))
    (hfixed : sysV.FixedOk) {n : ByteNode}
    (hfam : ∃ d, n.1 = encodeKey (keyWith kV d))
    (hacc : ∃ G : DomainSep.KeyedInput → Digest,
      (aiurProfile kV).verifyBytesPinnedWeakOf G n.1 n.2.1 (proofMessagesBytes n.2.2) n.2.2 = true)
    (hpol : batchPolicyOk kV (proofMessagesBytes n.2.2) n.2.2 = true) {idx : ℕ} {d : Digest16}
    (hcl : ClaimsFor idx d n.2.1)
    (hs : BatchStatementHoldsFieldPlainBase starkModel sysV TV Goldilocks.toZMod
      (aiurProfile kV).bounds (pinnedBatchOf n.2.2).batch.preamble) :
    LeafFacts kV sysV TV idx d (pinnedBatchOf n.2.2).batch.preamble := by
  obtain ⟨e, he⟩ := hfam
  obtain ⟨G, hG⟩ := hacc
  rw [he] at hG
  obtain ⟨hm, hr, hh, ht, hl, hc⟩ := facts_of_accepted_weak
    (o := (n.2.1, proofMessagesBytes n.2.2, n.2.2)) hks hroot hdecK hfixed hG hpol
  exact ⟨hs, hm, hr, hh, ht, hl, hc idx d hcl⟩

/-- Weak-verifier analogue of `RecursionPcdIx.vmChildStatement_of_accepted`. -/
theorem vmChildStatement_of_accepted_weak {PA : Profile} {vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {idx : ℕ} (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV) {l : Log ByteAns} {c : ByteNode}
    (hacc : Accepts (twoKeyVerifierWeak PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV) l c)
    (hpol : batchPolicyOk kV (proofMessagesBytes c.2.2) c.2.2 = true)
    (hH : VmChildHolds kA kV sysV TV c) :
    VmChildStatement kA kV sysV TV idx c := by
  obtain ⟨hrootV, hdecK, hfixed⟩ := vm_key_facts hdecV hchkV hsV
  intro hV d hcl
  obtain ⟨hfam, hweak, -⟩ :=
    familyGateWeak_eq_true_iff.mp ((twoKeyWeak_accepted_implies_familyGateWeak hacc).2 hV)
  exact leafFacts_of_accepted_weak hsV hrootV hdecK hfixed hfam hweak hpol hcl (hH hV)

/-- Weak-verifier analogue of `RecursionPcdIx.vmChildStatement_of_accepted_good`: on a deployed
IxVM key, an IxVM node accepted by `twoKeyVerifierWeak` with a valid extracted witness
(`twoKeyGood`) satisfies all conjuncts of `LeafFacts` (`VmChildStatement`). -/
theorem vmChildStatement_of_accepted_good_weak {PA : Profile} {vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {idx : ℕ} (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV) {l : Log ByteAns} {c : ByteNode}
    (hacc : Accepts (twoKeyVerifierWeak PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV) l c)
    (hG : twoKeyGood PA (aiurProfile kV) kA kV sysA (sysV.withFixedCommit default) TA TV l c) :
    VmChildStatement kA kV sysV TV idx c := fun hV =>
  vmChildStatement_of_accepted_weak hdecV hchkV hsV hacc
    ((batchPolicyOk_of_twoKeyWeak_accepts hacc).2 hV) (fun hV' => leafHolds_of_good hV' hG) hV

/-- Weak-verifier analogue of `RecursionPcdDepth.ix_entry_acceptedSound`: on a deployed IxVM key,
`AcceptedSound` of `twoKeyEntryRecSystemWeak` for `VmChildStatement` and an arbitrary inner-node
relation `Witnessed` follows from `hwit` on accepted weak aggregation nodes carrying `entryClaimOk`.
-/
theorem ix_entry_weak_acceptedSound {PA : Profile} {vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns} {idx idxA : ℕ}
    {Witnessed : ByteNode → List ByteNode → Prop}
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (hwit : ∀ l n,
      Accepts (twoKeyVerifierWeak PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV) l n →
      (twoKeyRecSystemWeak PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls).Good
        l n → IsAggrNode kA kV n → entryClaimOk idxA n = true → Witnessed n (children l n)) :
    AcceptedSound
      (twoKeyEntryRecSystemWeak PA (aiurProfile kV) kA kV proofMessagesBytes idxA hvA hvV children
        calls)
      (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idx) Witnessed := by
  unfold twoKeyEntryRecSystemWeak
  exact acceptedSound_gate_iff.mpr
    ⟨fun _ _ hAcc _ hG _ => vmChildStatement_of_accepted_good_weak hdecV hchkV hsV hAcc hG,
      fun l n hAcc hg hG hL =>
        let hA := isAggrNode_of_accepts_weak_of_not_isVmNode hAcc hL
        hwit l n hAcc hG hA (aggrEntryGate_eq_true_iff.mp hg hA)⟩

/-- `ix_entry_weak_acceptedSound` at the shipped row cap `rowCap = MAX_BATCH_ROWS` (`2 ^ 39`). -/
theorem ix_entry_weak_acceptedSound_max {PA : Profile} {vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns} {idx idxA : ℕ}
    {Witnessed : ByteNode → List ByteNode → Prop}
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (hwit : ∀ l n,
      Accepts (twoKeyVerifierWeak PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV) l n →
      (twoKeyRecSystemWeak PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls).Good
        l n → IsAggrNode kA kV n → entryClaimOk idxA n = true → Witnessed n (children l n)) :
    AcceptedSound
      (twoKeyEntryRecSystemWeak PA (aiurProfile kV) kA kV proofMessagesBytes idxA hvA hvV children
        calls)
      (IsVmNode kA kV) (VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV idx) Witnessed :=
  let hS := ix_entry_weak_acceptedSound hdecV hchkV hsV hwit
  ⟨fun l n hAcc hG hL hV d hcl => leafFactsWithCap_max_iff.mpr (hS.leaf l n hAcc hG hL hV d hcl),
    hS.inner⟩

/-- **The deterministic part of the weak entry-gated tree at the shipped row cap
(`MAX_BATCH_ROWS`).** Weak-verifier analogue of
`MultiStarkAggrPcd.parametric_entry_acceptedSound_max`: the leaf half is proved from
`vmChildStatement_of_accepted_good_weak` and `leafFactsWithCap_max_iff`, and the inner half is
reduced to `hexec` on accepted weak aggregation-family nodes carrying `entryClaimOk idxA`. -/
theorem parametric_entry_weak_acceptedSound_max {PA : Profile} {vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns} {idx idxA : ℕ}
    {prog : Aiur.Modules.Program Fp}
    {preparedA : Aiur.Modules.Prepared prog}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop}
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (hexec : ∀ l n,
      Accepts (twoKeyVerifierWeak PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV) l n →
      (twoKeyRecSystemWeak PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls).Good
        l n → IsAggrNode kA kV n → entryClaimOk idxA n = true →
      ∃ (value : Aiur.SourceValue Fp) (heap : Aiur.Heap Fp)
        (cs : List (Aiur.Generic.SourceSemantics.Call Fp)),
        preparedA.ObsFn ixAggrEntry (argsOf n.2.1) value heap cs ∧
          execChildren cs (children l n)) :
    AcceptedSound
      (twoKeyEntryRecSystemWeak PA (aiurProfile kV) kA kV proofMessagesBytes idxA hvA hvV children
        calls)
      (IsVmNode kA kV) (VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV idx)
      (AggrWitnessedRelFor preparedA argsOf execChildren kA kV) :=
  ix_entry_weak_acceptedSound_max hdecV hchkV hsV fun l n hAcc hG hA he =>
    let ⟨value, heap, cs, hobs, hch⟩ := hexec l n hAcc hG hA he
    Or.inl ⟨hA, value, heap, cs, hobs, hch⟩

/-- `parametric_entry_weak_acceptedSound_max` discharged from `AggregateExecutionRelFor` on the
weak entry-gated system. -/
theorem parametric_entry_weak_acceptedSound_max_of_rel {PA : Profile} {vkV : ByteArray}
    {kA kV : Key} {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks}
    {NA NV : ℕ} {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns} {idx idxA : ℕ}
    {prog : Aiur.Modules.Program Fp}
    {preparedA : Aiur.Modules.Prepared prog}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop}
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (hAgg : AggregateExecutionRelFor preparedA (IsAggrNode kA kV)
      (twoKeyEntryRecSystemWeak PA (aiurProfile kV) kA kV proofMessagesBytes idxA hvA hvV children
        calls)
      argsOf execChildren) :
    AcceptedSound
      (twoKeyEntryRecSystemWeak PA (aiurProfile kV) kA kV proofMessagesBytes idxA hvA hvV children
        calls)
      (IsVmNode kA kV) (VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV idx)
      (AggrWitnessedRelFor preparedA argsOf execChildren kA kV) :=
  parametric_entry_weak_acceptedSound_max hdecV hchkV hsV fun l n hAcc hG hA he =>
    hAgg.execution l n hA (accepts_twoKeyEntryWeak_iff.mpr ⟨hAcc, fun _ => he⟩) hG

/-- Composes `ChildExtractionAfter` with `parametric_entry_weak_acceptedSound_max` into
`ChildKnowledgeAfter` at the same errors. -/
theorem parametric_entry_weak_childKnowledge_of_extraction_max {PA : Profile} {vkV : ByteArray}
    {kA kV : Key} {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks}
    {NA NV : ℕ} {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns} {idx idxA : ℕ}
    {prog : Aiur.Modules.Program Fp}
    {preparedA : Aiur.Modules.Prepared prog}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop}
    {K : Type} {setup : OracleComp ByteAns K} {Class : AdversaryClass ByteAns K ByteNode}
    {κ : ℕ → ℕ → ℝ}
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (hexec : ∀ l n,
      Accepts (twoKeyVerifierWeak PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV) l n →
      (twoKeyRecSystemWeak PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls).Good
        l n → IsAggrNode kA kV n → entryClaimOk idxA n = true →
      ∃ (value : Aiur.SourceValue Fp) (heap : Aiur.Heap Fp)
        (cs : List (Aiur.Generic.SourceSemantics.Call Fp)),
        preparedA.ObsFn ixAggrEntry (argsOf n.2.1) value heap cs ∧
          execChildren cs (children l n))
    (hE : ChildExtractionAfter setup
      (twoKeyEntryRecSystemWeak PA (aiurProfile kV) kA kV proofMessagesBytes idxA hvA hvV children
        calls)
      Class (IsVmNode kA kV) (VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV idx)
      (AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ) :
    ChildKnowledgeAfter setup
      (twoKeyEntryRecSystemWeak PA (aiurProfile kV) kA kV proofMessagesBytes idxA hvA hvV children
        calls)
      Class (IsVmNode kA kV) (VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV idx)
      (AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ :=
  childKnowledge_of_extraction hE (parametric_entry_weak_acceptedSound_max hdecV hchkV hsV hexec)

/-- Consistency witness: under `hexec`, `ChildKnowledgeAfter` for `twoKeyEntryRecSystemWeak` at
`MAX_BATCH_ROWS` holds at error `1` for every adversary class. -/
theorem parametric_entry_weak_childKnowledge_one_max {PA : Profile} {vkV : ByteArray}
    {kA kV : Key} {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks}
    {NA NV : ℕ} {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns} {idx idxA : ℕ}
    {prog : Aiur.Modules.Program Fp}
    {preparedA : Aiur.Modules.Prepared prog}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop}
    {K : Type} (setup : OracleComp ByteAns K) (Class : AdversaryClass ByteAns K ByteNode)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (hexec : ∀ l n,
      Accepts (twoKeyVerifierWeak PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV) l n →
      (twoKeyRecSystemWeak PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls).Good
        l n → IsAggrNode kA kV n → entryClaimOk idxA n = true →
      ∃ (value : Aiur.SourceValue Fp) (heap : Aiur.Heap Fp)
        (cs : List (Aiur.Generic.SourceSemantics.Call Fp)),
        preparedA.ObsFn ixAggrEntry (argsOf n.2.1) value heap cs ∧
          execChildren cs (children l n)) :
    ChildKnowledgeAfter setup
      (twoKeyEntryRecSystemWeak PA (aiurProfile kV) kA kV proofMessagesBytes idxA hvA hvV children
        calls)
      Class (IsVmNode kA kV) (VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV idx)
      (AggrWitnessedRelFor preparedA argsOf execChildren kA kV) fun _ _ => 1 :=
  childKnowledge_one_of_acceptedSound setup _ Class
    (parametric_entry_weak_acceptedSound_max hdecV hchkV hsV hexec)

/-! ## 3. Simultaneous Weak Knowledge Soundness (123 Bits, No `ChildKnowledgeAfter`) -/

private theorem aiurProfile_shards_le (k : Key) : (aiurProfile k).bounds.shards ≤ 2 ^ 16 := by
  unfold aiurProfile aiurBounds
  cases pinnedBuild k <;> simp [aiurBoundsOf, aiurSizeBounds, Ix.Cert.MultiStark.MAX_BATCH_SHARDS]

/-- On any two deployed imported pinned Aiur keys, the baseline query sum `NS + ND` of the two-key
setup and node verifiers is at most `2 ^ 48`. -/
theorem twoKeyWeak_ns_add_nd_le_pow48
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV) :
    (fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV) +
      max (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) ≤ 2 ^ 48 := by
  obtain ⟨sysA', hsA', -, -, -, -, -, hchkA', htsA⟩ := deployed_family hdecA hchkA
  obtain ⟨sysV', hsV', -, -, -, -, -, hchkV', htsV⟩ := deployed_family hdecV hchkV
  cases Option.some.inj (hsA'.symm.trans hsA)
  cases Option.some.inj (hsV'.symm.trans hsV)
  obtain ⟨hwA, -, hksA, hTA, -, -, -, -, -, -, -, -, -⟩ := checked_hyps hchkA' htsA
  obtain ⟨hwV, -, hksV, hTV, -, -, -, -, -, -, -, -, -⟩ := checked_hyps hchkV' htsV
  have hSA := aiurProfile_shards_le kA
  have hSV := aiurProfile_shards_le kV
  have hNTA := fixedRootQueries_le_of_fixedTraceOk hTA
  have hNTV := fixedRootQueries_le_of_fixedTraceOk hTV
  have hqA := numQueries_lt_of_keyWith_toPinnedSystem hwA hksA
  have hqV := numQueries_lt_of_keyWith_toPinnedSystem hwV hksV
  have hNA : ByteQueries.pinnedBatchQueries (sysA.withFixedCommit default).fri.numQueries
      (aiurProfile kA).bounds.shards ≤ 2304 + 2 ^ 16 * (50721 + 6985 * 2 ^ 16) := by
    rw [ByteQueries.pinnedBatchQueries_eq]
    exact Nat.add_le_add_left (Nat.mul_le_mul hSA (by omega)) 2304
  have hNV : ByteQueries.pinnedBatchQueries (sysV.withFixedCommit default).fri.numQueries
      (aiurProfile kV).bounds.shards ≤ 2304 + 2 ^ 16 * (50721 + 6985 * 2 ^ 16) := by
    rw [ByteQueries.pinnedBatchQueries_eq]
    exact Nat.add_le_add_left (Nat.mul_le_mul hSV (by omega)) 2304
  simp only [nodeQueries]
  omega

/-- Simultaneous weak-verifier bad-log event across the two deployed key families (`kA` and `kV`):
the log `l` holds a completely answered accepting run of either `vA` or `vV` whose corresponding
extracted witness fails `ExtractedFieldPlainBaseValidBytes` at `θ = 569 / 1024`. -/
def TwoKeyLogInvalidAcceptedWeak (kA kV : Key)
    (sysA sysV : System Goldilocks Digest) (TA TV : FixedTrace Goldilocks)
    (vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool) (l : Log ByteAns) : Prop :=
  LogInvalidAcceptedWith (fun _ => 0) (aiurProfile kA) kA vA
    (fun l d pb => ExtractedFieldPlainBaseValidBytes kA (sysA.withFixedCommit default) TA
      (aiurProfile kA).bounds (569 / 1024) l d pb) l ∨
  LogInvalidAcceptedWith (fun _ => 0) (aiurProfile kV) kV vV
    (fun l d pb => ExtractedFieldPlainBaseValidBytes kV (sysV.withFixedCommit default) TV
      (aiurProfile kV).bounds (569 / 1024) l d pb) l

/-- Any node accepted from `l` without a fresh query by `twoKeyVerifierWeak` whose extracted
witness fails `twoKeyGood` witnesses `TwoKeyLogInvalidAcceptedWeak`. -/
theorem twoKeyLogInvalidAcceptedWeak_of_twoKeyWeak_outcome
    {vkA vkV : ByteArray} {kA kV : Key} {msgsOf : ByteArray → ByteArray}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV)
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    {l : Log ByteAns} {n : ByteNode}
    (hacc : Outcome
      ((twoKeyVerifierWeak (aiurProfile kA) (aiurProfile kV) kA kV msgsOf hvA hvV).verifyM n)
      l true l)
    (hbad : ¬ twoKeyGood (aiurProfile kA) (aiurProfile kV) kA kV
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV l n) :
    TwoKeyLogInvalidAcceptedWeak kA kV sysA sysV TA TV vA vV l := by
  obtain ⟨sysA', hsA', -, -, -, -, -, hchkA', htsA⟩ := deployed_family hdecA hchkA
  obtain ⟨sysV', hsV', -, -, -, -, -, hchkV', htsV⟩ := deployed_family hdecV hchkV
  cases Option.some.inj (hsA'.symm.trans hsA)
  cases Option.some.inj (hsV'.symm.trans hsV)
  obtain ⟨hwA, hckA, hksA, -, -, -, -, -, -, -, -, -, -⟩ := checked_hyps hchkA' htsA
  obtain ⟨hwV, hckV, hksV, -, -, -, -, -, -, -, -, -, -⟩ := checked_hyps hchkV' htsV
  obtain ⟨i, hi, hg⟩ := exists_of_not_dispatchGood (idx := familyIdx kA kV)
    (Good := twoKeyGoods (aiurProfile kA) (aiurProfile kV) kA kV
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV) hbad
  have hst' := RomVerifier.dispatch_verifyM
    (V := twoKeyVerifiersWeak (aiurProfile kA) (aiurProfile kV) kA kV msgsOf hvA hvV)
    (Y := ByteAns) hi
  change Outcome ((RomVerifier.dispatch (familyIdx kA kV)
    (twoKeyVerifiersWeak (aiurProfile kA) (aiurProfile kV) kA kV msgsOf hvA hvV)).verifyM n)
    l true l at hacc
  rw [hst'] at hacc
  cases i
  · exact Or.inr (logInvalidAcceptedWeak_of_fixedNodeWeak hvV
      (VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hwV) hckV)
      (VerifyBytesPinnedKeyed.keyWith_toPinnedSystem hksV) hacc hg)
  · exact Or.inl (logInvalidAcceptedWeak_of_fixedNodeWeak hvA
      (VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hwA) hckA)
      (VerifyBytesPinnedKeyed.keyWith_toPinnedSystem hksA) hacc hg)

/-- Any node accepted from `l` without a fresh query by `twoKeyEntryRecSystemWeak.verifier` whose
extracted witness fails `Good` witnesses `TwoKeyLogInvalidAcceptedWeak`. -/
theorem twoKeyLogInvalidAcceptedWeak_of_entryWeak_outcome
    {vkA vkV : ByteArray} {kA kV : Key} {msgsOf : ByteArray → ByteArray} {idxA : ℕ}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV)
    (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    {l : Log ByteAns} {n : ByteNode}
    (hacc : Outcome
      ((twoKeyEntryRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV msgsOf idxA
        hvA hvV children calls).verifier.verifyM n) l true l)
    (hbad : ¬ (twoKeyEntryRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV msgsOf idxA
        hvA hvV children calls).Good l n) :
    TwoKeyLogInvalidAcceptedWeak kA kV sysA sysV TA TV vA vV l := by
  obtain ⟨b, l₁, hb, hpure⟩ := outcome_bind.mp hacc
  obtain ⟨hbt, hl⟩ := hpure
  subst hl
  obtain ⟨rfl, -⟩ := Bool.and_eq_true_iff.mp hbt.symm
  exact twoKeyLogInvalidAcceptedWeak_of_twoKeyWeak_outcome hvA hvV hdecA hchkA hsA hdecV hchkV hsV
    hb hbad

/-- Transfers any upper bound on `TwoKeyLogInvalidAcceptedWeak` to the event that the final log of
`E` holds *any* completely answered accepting run of `twoKeyEntryRecSystemWeak.verifier` whose
extracted witness fails `Good`. -/
theorem prob_entryWeak_invalid_le_of_log
    {vkA vkV : ByteArray} {kA kV : Key} {msgsOf : ByteArray → ByteArray} {idxA : ℕ}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV)
    (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    {A : Type} {E : OracleComp ByteAns A} {B : ℝ}
    (h : prob (fun _ l => TwoKeyLogInvalidAcceptedWeak kA kV sysA sysV TA TV vA vV l) E [] ≤ B) :
    let R := twoKeyEntryRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV msgsOf idxA
      hvA hvV children calls
    prob (fun _ l => ∃ n : ByteNode, Outcome (R.verifier.verifyM n) l true l ∧ ¬ R.Good l n)
      E [] ≤ B :=
  (prob_mono (fun _ _ ⟨_, hacc, hbad⟩ =>
    twoKeyLogInvalidAcceptedWeak_of_entryWeak_outcome hvA hvV children calls
      hdecA hchkA hsA hdecV hchkV hsV hacc hbad) E []).trans h

/-- **Raw simultaneous tight knowledge soundness of the two deployed weak verifiers.** Returns one
shared pair `(vA, vV)` of `ComputesByteVerifier` implementations of `fixedCheckWeakOf` such that,
for every byte-level oracle computation `E` with query bound `Qc` and per-family transcript loads
`Wc`, each family's `LogInvalidAcceptedWith (fun _ => 0)` event is bounded by `keyTightErr`. -/
theorem twoKeyWeak_sim_knowledge_tight
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest) :
    let PA := aiurProfile kA
    let PV := aiurProfile kV
    let sysA' := sysA.withFixedCommit default
    let sysV' := sysV.withFixedCommit default
    (∀ (claimsBytes proofBytes : ByteArray),
      verifyBatchBytesPinnedWeak vkA claimsBytes proofBytes = true →
        PA.verifyBytesPinnedWeakOf Cryptix.CertiFRI.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (proofMessagesBytes proofBytes) proofBytes = true) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool),
      ComputesByteVerifier (fixedCheckWeakOf PA kA sysA' TA) (nodeQueries PA sysA' TA) vA ∧
      ∃ (vV : Digest × PinnedBatch → OracleComp ByteAns Bool),
        ComputesByteVerifier (fixedCheckWeakOf PV kV sysV' TV) (nodeQueries PV sysV' TV) vV ∧
        ∀ (A : Type) (E : OracleComp ByteAns A) (Qc : ℕ) (Wc : Bool → ℕ),
        E.QueryBound Qc →
        (∀ i : Bool, E.QueryCost (twoKeyLoad PA PV i) (Wc i)) →
        prob (fun _ l => LogInvalidAcceptedWith (fun _ => 0) PA kA vA
            (fun l d pb => ExtractedFieldPlainBaseValidBytes kA sysA' TA PA.bounds (569 / 1024)
              l d pb) l) E [] ≤ keyTightErr PA sysA' TA Qc (Wc true) ∧
        prob (fun _ l => LogInvalidAcceptedWith (fun _ => 0) PV kV vV
            (fun l d pb => ExtractedFieldPlainBaseValidBytes kV sysV' TV PV.bounds (569 / 1024)
              l d pb) l) E [] ≤ keyTightErr PV sysV' TV Qc (Wc false) := by
  obtain ⟨sysA', hsA', -, -, -, hdecA', -, hchkA', htsA⟩ := deployed_family hdecA hchkA
  obtain ⟨sysV', hsV', -, -, -, -, -, hchkV', htsV⟩ := deployed_family hdecV hchkV
  cases Option.some.inj (hsA'.symm.trans hsA)
  cases Option.some.inj (hsV'.symm.trans hsV)
  obtain ⟨hwA, hckA, hksA, hTA, hmaA, hblA, hqnA, hqpowA, hcpowA, hadmA, hpinOkA, hmainOkA,
    hplainCA⟩ := checked_hyps hchkA' htsA
  obtain ⟨hwV, hckV, hksV, hTV, hmaV, hblV, hqnV, hqpowV, hcpowV, hadmV, hpinOkV, hmainOkV,
    hplainCV⟩ := checked_hyps hchkV' htsV
  refine ⟨fun c p h => verifyBytesPinnedWeakOf_of_verifyBatchBytesPinnedWeak hdecA hdecA' h, ?_⟩
  obtain ⟨vA, hvA, hA⟩ :=
    verifyBytesPinnedWeak_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tight
      hwA hckA hksA hTA hmaA hblA hqnA hqpowA hcpowA hadmA hpinOkA hmainOkA hplainCA s₀
  obtain ⟨vV, hvV, hV⟩ :=
    verifyBytesPinnedWeak_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tight
      hwV hckV hksV hTV hmaV hblV hqnV hqpowV hcpowV hadmV hpinOkV hmainOkV hplainCV
      s₀
  exact ⟨vA, hvA, vV, hvV, fun A E Qc Wc hQ hW =>
    ⟨hA A E Qc (Wc true) hQ (hW true), hV A E Qc (Wc false) hQ (hW false)⟩⟩

/-- Discharges a pair of `keyTightErr` bounds in the setup+verifier work shape into a single
123-bit bound on `TwoKeyLogInvalidAcceptedWeak`. -/
theorem twoKeyWeak_sim_setup_bits_123_of_tight
    {kA kV : Key} {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {A : Type} {E : OracleComp ByteAns A} {NS' ND' Q : ℕ} {W : Bool → ℕ}
    (hLo : (fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
        fixedRootQueries starkModel (sysV.withFixedCommit default) TV) +
        max (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA)
          (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) ≤ NS' + ND')
    (hHi : NS' + ND' ≤ 2 ^ 48)
    (hA : prob (fun _ l => LogInvalidAcceptedWith (fun _ => 0) (aiurProfile kA) kA vA
        (fun l d pb => ExtractedFieldPlainBaseValidBytes kA (sysA.withFixedCommit default) TA
          (aiurProfile kA).bounds (569 / 1024) l d pb) l) E [] ≤
      keyTightErr (aiurProfile kA) (sysA.withFixedCommit default) TA ((NS' + Q) + ND')
        (NS' * ((aiurProfile kA).bounds.shards + 1) + W true +
          ND' * ((aiurProfile kA).bounds.shards + 1)))
    (hV : prob (fun _ l => LogInvalidAcceptedWith (fun _ => 0) (aiurProfile kV) kV vV
        (fun l d pb => ExtractedFieldPlainBaseValidBytes kV (sysV.withFixedCommit default) TV
          (aiurProfile kV).bounds (569 / 1024) l d pb) l) E [] ≤
      keyTightErr (aiurProfile kV) (sysV.withFixedCommit default) TV ((NS' + Q) + ND')
        (NS' * ((aiurProfile kV).bounds.shards + 1) + W false +
          ND' * ((aiurProfile kV).bounds.shards + 1))) :
    prob (fun _ l => TwoKeyLogInvalidAcceptedWeak kA kV sysA sysV TA TV vA vV l) E [] ≤
      (((NS' + Q) + ND' + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 := by
  have hSA := aiurProfile_shards_le kA
  have hSV := aiurProfile_shards_le kV
  have hSQA := pinnedSQ_le_two_mul_16 (sysA.withFixedCommit default) (aiurProfile kA).bounds
    (fixedRootQueries starkModel (sysA.withFixedCommit default) TA) hSA
  have hSQV := pinnedSQ_le_two_mul_16 (sysV.withFixedCommit default) (aiurProfile kV).bounds
    (fixedRootQueries starkModel (sysV.withFixedCommit default) TV) hSV
  simp only [nodeQueries] at hLo
  have hA124 : prob (fun _ l => LogInvalidAcceptedWith (fun _ => 0) (aiurProfile kA) kA vA
        (fun l d pb => ExtractedFieldPlainBaseValidBytes kA (sysA.withFixedCommit default) TA
          (aiurProfile kA).bounds (569 / 1024) l d pb) l) E [] ≤
      (((NS' + Q) + ND' + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 124 := by
    refine prob_le_of_min_le hA ((simBound_setup_bits_124 (aiurProfile kA).bounds.shards _ _
      NS' ND' Q (W true) hSA hHi (by omega) (by omega)).trans ?_)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (by omega :
      (NS' + Q) + ND' + W true ≤ (NS' + Q) + ND' + max (W true) (W false))
  have hV124 : prob (fun _ l => LogInvalidAcceptedWith (fun _ => 0) (aiurProfile kV) kV vV
        (fun l d pb => ExtractedFieldPlainBaseValidBytes kV (sysV.withFixedCommit default) TV
          (aiurProfile kV).bounds (569 / 1024) l d pb) l) E [] ≤
      (((NS' + Q) + ND' + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 124 := by
    refine prob_le_of_min_le hV ((simBound_setup_bits_124 (aiurProfile kV).bounds.shards _ _
      NS' ND' Q (W false) hSV hHi (by omega) (by omega)).trans ?_)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (by omega :
      (NS' + Q) + ND' + W false ≤ (NS' + Q) + ND' + max (W true) (W false))
  exact (prob_or_le _ _ E []).trans (add_div_two_pow_124_le_123 hA124 hV124)

/-- Discharges a pair of `keyTightErr` bounds on an arbitrary computation `E` (with no lower or
upper bound on `Qc` or `Wc`) into a single 123-bit bound on `TwoKeyLogInvalidAcceptedWeak`. -/
theorem twoKeyWeak_sim_bits_123_of_tight
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    {A : Type} {E : OracleComp ByteAns A} {Qc : ℕ} {Wc : Bool → ℕ}
    (hA : prob (fun _ l => LogInvalidAcceptedWith (fun _ => 0) (aiurProfile kA) kA vA
        (fun l d pb => ExtractedFieldPlainBaseValidBytes kA (sysA.withFixedCommit default) TA
          (aiurProfile kA).bounds (569 / 1024) l d pb) l) E [] ≤
      keyTightErr (aiurProfile kA) (sysA.withFixedCommit default) TA Qc (Wc true))
    (hV : prob (fun _ l => LogInvalidAcceptedWith (fun _ => 0) (aiurProfile kV) kV vV
        (fun l d pb => ExtractedFieldPlainBaseValidBytes kV (sysV.withFixedCommit default) TV
          (aiurProfile kV).bounds (569 / 1024) l d pb) l) E [] ≤
      keyTightErr (aiurProfile kV) (sysV.withFixedCommit default) TV Qc (Wc false)) :
    let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    let ND := max (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA)
      (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV)
    prob (fun _ l => TwoKeyLogInvalidAcceptedWeak kA kV sysA sysV TA TV vA vV l) E [] ≤
      (((NS + Qc) + ND + max (Wc true) (Wc false) : ℕ) : ℝ) / 2 ^ 123 := by
  have hB := twoKeyWeak_ns_add_nd_le_pow48 hdecA hchkA hsA hdecV hchkV hsV
  have hSA := aiurProfile_shards_le kA
  have hSV := aiurProfile_shards_le kV
  have hSQA := pinnedSQ_le_two_mul_16 (sysA.withFixedCommit default) (aiurProfile kA).bounds
    (fixedRootQueries starkModel (sysA.withFixedCommit default) TA) hSA
  have hSQV := pinnedSQ_le_two_mul_16 (sysV.withFixedCommit default) (aiurProfile kV).bounds
    (fixedRootQueries starkModel (sysV.withFixedCommit default) TV) hSV
  simp only [nodeQueries] at hB ⊢
  have hA124 : prob (fun _ l => LogInvalidAcceptedWith (fun _ => 0) (aiurProfile kA) kA vA
        (fun l d pb => ExtractedFieldPlainBaseValidBytes kA (sysA.withFixedCommit default) TA
          (aiurProfile kA).bounds (569 / 1024) l d pb) l) E [] ≤
      (((fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
          fixedRootQueries starkModel (sysV.withFixedCommit default) TV + Qc) +
        max (fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
              ByteQueries.pinnedBatchQueries (sysA.withFixedCommit default).fri.numQueries
                (aiurProfile kA).bounds.shards)
            (fixedRootQueries starkModel (sysV.withFixedCommit default) TV +
              ByteQueries.pinnedBatchQueries (sysV.withFixedCommit default).fri.numQueries
                (aiurProfile kV).bounds.shards) +
        max (Wc true) (Wc false) : ℕ) : ℝ) / 2 ^ 124 := by
    refine prob_le_of_min_le hA ((simBound_bits_124_of_tight (aiurProfile kA).bounds.shards _ _ _
      Qc (Wc true) hSA (by omega) hSQA).trans ?_)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine Nat.cast_le.mpr ?_
    omega
  have hV124 : prob (fun _ l => LogInvalidAcceptedWith (fun _ => 0) (aiurProfile kV) kV vV
        (fun l d pb => ExtractedFieldPlainBaseValidBytes kV (sysV.withFixedCommit default) TV
          (aiurProfile kV).bounds (569 / 1024) l d pb) l) E [] ≤
      (((fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
          fixedRootQueries starkModel (sysV.withFixedCommit default) TV + Qc) +
        max (fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
              ByteQueries.pinnedBatchQueries (sysA.withFixedCommit default).fri.numQueries
                (aiurProfile kA).bounds.shards)
            (fixedRootQueries starkModel (sysV.withFixedCommit default) TV +
              ByteQueries.pinnedBatchQueries (sysV.withFixedCommit default).fri.numQueries
                (aiurProfile kV).bounds.shards) +
        max (Wc true) (Wc false) : ℕ) : ℝ) / 2 ^ 124 := by
    refine prob_le_of_min_le hV ((simBound_bits_124_of_tight (aiurProfile kV).bounds.shards _ _ _
      Qc (Wc false) hSV (by omega) hSQV).trans ?_)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine Nat.cast_le.mpr ?_
    omega
  exact (prob_or_le _ _ E []).trans (add_div_two_pow_124_le_123 hA124 hV124)

/-- **Simultaneous 123-bit weak knowledge soundness for `twoKeyEntryRecSystemWeak` (no
`ChildKnowledgeAfter`).** On two deployed imported pinned Aiur keys, yields a single pair
`(vA, vV)` of `fixedCheckWeakOf` computations satisfying:

1. the `Pinned.verifyBatchBytesPinnedWeak` lift on `vkA`;
2. for every computation `E` with query bound `Qc` and load bounds `Wc`,
   `Pr[TwoKeyLogInvalidAcceptedWeak] ≤ ((NS + Qc) + ND + max (Wc true) (Wc false)) / 2 ^ 123`;
3. for every computation `E` in the setup+verifier work shape (`NS + ND ≤ NS' + ND' ≤ 2 ^ 48`),
   `Pr[TwoKeyLogInvalidAcceptedWeak] ≤ ((NS' + Q) + ND' + max (W true) (W false)) / 2 ^ 123`;
4. for every entry index `idxA`, `children`, and `calls`, `R := twoKeyEntryRecSystemWeak …` has
   `R.verifier.queries = ND` and every completely logged accepting run of `R.verifier.verifyM` on a
   node failing `R.Good` witnesses `TwoKeyLogInvalidAcceptedWeak` (so both bounds directly transfer
   via `prob_entryWeak_invalid_le_of_log` to
   `∃ n, Outcome (R.verifier.verifyM n) l true l ∧ ¬ R.Good l n`).

This theorem does not assume `ChildKnowledgeAfter`; it is directly consumable by a relativized-ROM
PCD composition using a named extractor. -/
theorem twoKeyEntryRecSystemWeak_sim_knowledge_bits_123
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest) :
    let PA := aiurProfile kA
    let PV := aiurProfile kV
    let sysA' := sysA.withFixedCommit default
    let sysV' := sysV.withFixedCommit default
    let NS := fixedRootQueries starkModel sysA' TA + fixedRootQueries starkModel sysV' TV
    let ND := max (nodeQueries PA sysA' TA) (nodeQueries PV sysV' TV)
    (∀ (claimsBytes proofBytes : ByteArray),
      verifyBatchBytesPinnedWeak vkA claimsBytes proofBytes = true →
        PA.verifyBytesPinnedWeakOf Cryptix.CertiFRI.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (proofMessagesBytes proofBytes) proofBytes = true) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA' TA)
        (nodeQueries PA sysA' TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier (fixedCheckWeakOf PV kV sysV' TV)
        (nodeQueries PV sysV' TV) vV),
      (∀ (A : Type) (E : OracleComp ByteAns A) (Qc : ℕ) (Wc : Bool → ℕ),
        E.QueryBound Qc →
        (∀ i : Bool, E.QueryCost (twoKeyLoad PA PV i) (Wc i)) →
        prob (fun _ l => TwoKeyLogInvalidAcceptedWeak kA kV sysA sysV TA TV vA vV l) E [] ≤
          (((NS + Qc) + ND + max (Wc true) (Wc false) : ℕ) : ℝ) / 2 ^ 123) ∧
      (∀ (A : Type) (E : OracleComp ByteAns A) (NS' ND' Q : ℕ) (W : Bool → ℕ),
        NS + ND ≤ NS' + ND' → NS' + ND' ≤ 2 ^ 48 →
        E.QueryBound ((NS' + Q) + ND') →
        (∀ i : Bool, E.QueryCost (twoKeyLoad PA PV i)
          (NS' * ((bif i then PA else PV).bounds.shards + 1) + W i +
            ND' * ((bif i then PA else PV).bounds.shards + 1))) →
        prob (fun _ l => TwoKeyLogInvalidAcceptedWeak kA kV sysA sysV TA TV vA vV l) E [] ≤
          (((NS' + Q) + ND' + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123) ∧
      (∀ (idxA : ℕ) (children : Log ByteAns → ByteNode → List ByteNode)
          (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyEntryRecSystemWeak PA PV kA kV proofMessagesBytes idxA hvA hvV
          children calls
        R.verifier.queries = ND ∧
        ∀ (l : Log ByteAns) (n : ByteNode),
          Outcome (R.verifier.verifyM n) l true l → ¬ R.Good l n →
            TwoKeyLogInvalidAcceptedWeak kA kV sysA sysV TA TV vA vV l) := by
  obtain ⟨hvb, vA, hvA, vV, hvV, htight⟩ :=
    twoKeyWeak_sim_knowledge_tight hdecA hchkA hsA hdecV hchkV hsV s₀
  refine ⟨hvb, vA, hvA, vV, hvV, ?_, ?_, ?_⟩
  · intro A E Qc Wc hQ hW
    obtain ⟨hA, hV⟩ := htight A E Qc Wc hQ hW
    exact twoKeyWeak_sim_bits_123_of_tight hdecA hchkA hsA hdecV hchkV hsV hA hV
  · intro A E NS' ND' Q W hLo hHi hQ hW
    obtain ⟨hA, hV⟩ := htight A E ((NS' + Q) + ND')
      (fun i => NS' * ((bif i then aiurProfile kA else aiurProfile kV).bounds.shards + 1) + W i +
        ND' * ((bif i then aiurProfile kA else aiurProfile kV).bounds.shards + 1)) hQ hW
    exact twoKeyWeak_sim_setup_bits_123_of_tight hLo hHi hA hV
  · intro idxA children calls
    exact ⟨twoKeyEntryRecSystemWeak_queries _ _ _ _ _ _ hvA hvV children calls,
      fun _ _ hacc hbad => twoKeyLogInvalidAcceptedWeak_of_entryWeak_outcome hvA hvV children calls
        hdecA hchkA hsA hdecV hchkV hsV hacc hbad⟩

/-- **Simultaneous 123-bit weak knowledge bound in the root experiment**: directly applies
`twoKeyEntryRecSystemWeak_sim_knowledge_bits_123` to
`experiment R.verifier (afterSetup twoKeySetup adv) root`, bounding the probability that the final
log contains *any* logged accepting weak entry-gated verification whose extracted witness fails
`R.Good` by `((NS + Q) + R.verifier.queries + max (W true) (W false)) / 2 ^ 123`. -/
theorem twoKeyEntryRecSystemWeak_sim_experiment_bits_123
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest) :
    (∀ (claimsBytes proofBytes : ByteArray),
      verifyBatchBytesPinnedWeak vkA claimsBytes proofBytes = true →
        (aiurProfile kA).verifyBytesPinnedWeakOf Cryptix.CertiFRI.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (proofMessagesBytes proofBytes) proofBytes = true) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (idxA : ℕ) (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyEntryRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV
          proofMessagesBytes idxA hvA hvV children calls
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          ∀ W : Bool → ℕ,
          LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries starkModel (sysV.withFixedCommit default) TV
          prob (fun _ l => ∃ n : ByteNode, Outcome (R.verifier.verifyM n) l true l ∧ ¬ R.Good l n)
            (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
              (sysV.withFixedCommit default) TV) adv) root) [] ≤
            (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 := by
  obtain ⟨hvb, vA, hvA, vV, hvV, -, hsetup, hlift⟩ :=
    twoKeyEntryRecSystemWeak_sim_knowledge_bits_123 hdecA hchkA hsA hdecV hchkV hsV s₀
  have hB := twoKeyWeak_ns_add_nd_le_pow48 hdecA hchkA hsA hdecV hchkV hsV
  refine ⟨hvb, vA, hvA, vV, hvV, ?_⟩
  intro idxA children calls R A adv Q hQ root W hW NS
  obtain ⟨hqeq, hlog⟩ := hlift idxA children calls
  have hS : (twoKeySetup (sysA.withFixedCommit default) TA
      (sysV.withFixedCommit default) TV).QueryBound NS :=
    queryBound_pairSetup (queryBound_keygenRootComp .v6Batch _ TA)
      (queryBound_keygenRootComp .v6Batch _ TV)
  have hE := queryBound_experiment R.verifier (queryBound_afterSetup hS hQ) root
  have hL : ∀ i, (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
      (sysV.withFixedCommit default) TV) adv) root).QueryCost
      (twoKeyLoad (aiurProfile kA) (aiurProfile kV) i)
      (NS * ((bif i then aiurProfile kA else aiurProfile kV).bounds.shards + 1) + W i +
        R.verifier.queries * ((bif i then aiurProfile kA else aiurProfile kV).bounds.shards + 1)) :=
    fun i => queryCost_experiment_afterSetup R.verifier hS
      (fun x => Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad_le _ _ x) (hW i) root
  refine (prob_mono (fun _ _ ⟨n, hacc, hbad⟩ => hlog _ n hacc hbad) _ []).trans ?_
  rw [hqeq] at hE hL ⊢
  exact hsetup _ _ NS _ Q W le_rfl hB hE hL

/-! ## 4. Deployed Arbitrary-Depth 123-Bit PCD Headlines -/

/-- **Arbitrary-depth 123-bit bound for the weak entry-gated tree, for any aggregator program.**
Weak-verifier analogue of `EntryGatedPcd.deployed_entry_parametric_pcd_depth_bits_123`: on two
deployed imported pinned keys, for every aggregation entry index `idxA`, every aggregator program
`prog`, and every leaf statement `Holds`, if `ChildKnowledgeAfter` holds of
`twoKeyEntryRecSystemWeak … idxA …` with the program-parametric inner-node relation, then the
probability that the weak entry-gated verifier accepts the root while `TreeFails` holds at depth
`d` is at most
`((NS + Q) + R.verifier.queries + max (W true) (W false)) / 2 ^ 123 + ∑ k < d, κ k Q`.

This headline preserves the `ChildKnowledgeAfter` interface for parity with
`EntryGatedPcd.deployed_entry_parametric_pcd_depth_bits_123`; the relativized-ROM path
(`RelativizedRom`) replaces `ChildKnowledgeAfter` with a named extractor consuming
`twoKeyEntryRecSystemWeak_sim_knowledge_bits_123` directly. -/
theorem deployed_entry_weak_pcd_depth_bits_123 {prog : Aiur.Modules.Program Fp}
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest) :
    (∀ (claimsBytes proofBytes : ByteArray),
      verifyBatchBytesPinnedWeak vkA claimsBytes proofBytes = true →
        (aiurProfile kA).verifyBytesPinnedWeakOf Cryptix.CertiFRI.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (proofMessagesBytes proofBytes) proofBytes = true) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (idxA : ℕ) (preparedA : Aiur.Modules.Prepared prog)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyEntryRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV
          proofMessagesBytes idxA hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode)
          (Holds LeafValid : ByteNode → Prop) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) Holds
          (AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
        (∀ n, IsVmNode kA kV n → Holds n → LeafValid n) →
        ∀ (TreeFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
          (d : ℕ),
        (∀ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode) (l : Log ByteAns) (n₀ : ByteNode),
          (∀ p n, p.length ≤ d → nodeAt ch l n₀ p = some n → Valid l n) →
          (∀ l' n, Valid l' n → IsVmNode kA kV n → LeafValid n) →
          (∀ l' n, Valid l' n → ¬ IsVmNode kA kV n →
            AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l' n)) →
          (∀ l' n, IsVmNode kA kV n → ch l' n = []) →
          ¬ TreeFails ch n₀ d l) →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ,
          LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries starkModel (sysV.withFixedCommit default) TV
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n →
              ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧ TreeFails ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
                ∑ k : Fin d, κ k Q := by
  obtain ⟨sysA', hsA', -, -, -, hdecA', -, hchkA', htsA⟩ := deployed_family hdecA hchkA
  obtain ⟨sysV', hsV', -, -, -, -, -, hchkV', htsV⟩ := deployed_family hdecV hchkV
  cases Option.some.inj (hsA'.symm.trans hsA)
  cases Option.some.inj (hsV'.symm.trans hsV)
  obtain ⟨hwA, hckA, hksA, hTA, hmaA, hblA, hqnA, hqpowA, hcpowA, hadmA, hpinOkA, hmainOkA,
    hplainCA⟩ := checked_hyps hchkA' htsA
  obtain ⟨hwV, hckV, hksV, hTV, hmaV, hblV, hqnV, hqpowV, hcpowV, hadmV, hpinOkV, hmainOkV,
    hplainCV⟩ := checked_hyps hchkV' htsV
  refine ⟨fun c p h => verifyBytesPinnedWeakOf_of_verifyBatchBytesPinnedWeak hdecA hdecA' h, ?_⟩
  obtain ⟨vA, hvA, vV, hvV, H⟩ := twoKey_rootKnowledge_tight_weak proofMessagesBytes hwA hckA hksA
    hTA hmaA hblA hqnA hqpowA hcpowA hadmA hpinOkA hmainOkA hplainCA s₀ hwV hckV hksV hTV hmaV hblV
    hqnV hqpowV hcpowV hadmV hpinOkV hmainOkV hplainCV
  refine ⟨vA, hvA, vV, hvV, ?_⟩
  intro idxA preparedA argsOf execChildren children calls R Class Holds LeafValid κ hK hLeaf
    TreeFails d hNotFails A adv Q hQ root hcl W hW _
  obtain ⟨Valid, ch, h1, h2, h3, hprob⟩ :=
    parametric_aggr_pcd_depth_tight_core_capped_of (R := R)
      ((H children calls).gate (aggrEntryGate kA kV idxA)) hK hLeaf TreeFails d hNotFails adv hQ
      root hcl hW
  have h123 := twoKeyTightErr_sum_bits_123_weak hdecA hchkA hsA hdecV hchkV hsV hvA hvV
    children calls Q W
  exact ⟨Valid, ch, h1, h2, h3, hprob.trans (add_le_add h123 le_rfl)⟩

/-- **Split-hypothesis form of `deployed_entry_weak_pcd_depth_bits_123`**: separates
`ChildKnowledgeAfter` into `ChildExtractionAfter` and the deterministic obligation `AcceptedSound`
(discharged at `MAX_BATCH_ROWS` by `parametric_entry_weak_acceptedSound_max`). The
relativized-ROM path (`RelativizedRom`) replaces `ChildKnowledgeAfter` / `ChildExtractionAfter`
with a named extractor consuming `twoKeyEntryRecSystemWeak_sim_knowledge_bits_123` directly. -/
theorem deployed_entry_weak_pcd_depth_bits_123_of_extraction {prog : Aiur.Modules.Program Fp}
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest) :
    (∀ (claimsBytes proofBytes : ByteArray),
      verifyBatchBytesPinnedWeak vkA claimsBytes proofBytes = true →
        (aiurProfile kA).verifyBytesPinnedWeakOf Cryptix.CertiFRI.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (proofMessagesBytes proofBytes) proofBytes = true) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (idxA : ℕ) (preparedA : Aiur.Modules.Prepared prog)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyEntryRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV
          proofMessagesBytes idxA hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode)
          (Holds LeafValid : ByteNode → Prop) (κ : ℕ → ℕ → ℝ),
        ChildExtractionAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) Holds
          (AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
        AcceptedSound R (IsVmNode kA kV) Holds
          (AggrWitnessedRelFor preparedA argsOf execChildren kA kV) →
        (∀ n, IsVmNode kA kV n → Holds n → LeafValid n) →
        ∀ (TreeFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
          (d : ℕ),
        (∀ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode) (l : Log ByteAns) (n₀ : ByteNode),
          (∀ p n, p.length ≤ d → nodeAt ch l n₀ p = some n → Valid l n) →
          (∀ l' n, Valid l' n → IsVmNode kA kV n → LeafValid n) →
          (∀ l' n, Valid l' n → ¬ IsVmNode kA kV n →
            AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l' n)) →
          (∀ l' n, IsVmNode kA kV n → ch l' n = []) →
          ¬ TreeFails ch n₀ d l) →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ,
          LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries starkModel (sysV.withFixedCommit default) TV
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n →
              ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧ TreeFails ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
                ∑ k : Fin d, κ k Q := by
  obtain ⟨hvb, vA, hvA, vV, hvV, hmain⟩ :=
    deployed_entry_weak_pcd_depth_bits_123 (prog := prog) hdecA hchkA hsA hdecV hchkV hsV s₀
  exact ⟨hvb, vA, hvA, vV, hvV, fun idxA preparedA argsOf execChildren children calls Class Holds
    LeafValid κ hE hS hLeaf TreeFails d hNotFails A adv Q hQ root hcl W hW =>
    hmain idxA preparedA argsOf execChildren children calls Class Holds LeafValid κ
      (childKnowledge_of_extraction hE hS) hLeaf TreeFails d hNotFails A adv Q hQ root hcl W hW⟩

/-! ## 5. Axiom Audit Fences -/

/-- info: 'Ix.Cert.Aggr.EntryGatedWeak.entry_weak_accepted_implies_familyGateWeak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms entry_weak_accepted_implies_familyGateWeak

/-- info: 'Ix.Cert.Aggr.EntryGatedWeak.vmChildStatement_of_accepted_good_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vmChildStatement_of_accepted_good_weak

/-- info: 'Ix.Cert.Aggr.EntryGatedWeak.parametric_entry_weak_acceptedSound_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parametric_entry_weak_acceptedSound_max

/-- info: 'Ix.Cert.Aggr.EntryGatedWeak.parametric_entry_weak_acceptedSound_max_of_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parametric_entry_weak_acceptedSound_max_of_rel

/-- info: 'Ix.Cert.Aggr.EntryGatedWeak.twoKeyWeak_sim_knowledge_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twoKeyWeak_sim_knowledge_tight

/-- info: 'Ix.Cert.Aggr.EntryGatedWeak.twoKeyEntryRecSystemWeak_sim_knowledge_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twoKeyEntryRecSystemWeak_sim_knowledge_bits_123

/-- info: 'Ix.Cert.Aggr.EntryGatedWeak.twoKeyEntryRecSystemWeak_sim_experiment_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twoKeyEntryRecSystemWeak_sim_experiment_bits_123

/-- info: 'Ix.Cert.Aggr.EntryGatedWeak.deployed_entry_weak_pcd_depth_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms deployed_entry_weak_pcd_depth_bits_123

/-- info: 'Ix.Cert.Aggr.EntryGatedWeak.deployed_entry_weak_pcd_depth_bits_123_of_extraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms deployed_entry_weak_pcd_depth_bits_123_of_extraction

end Ix.Cert.Aggr.EntryGatedWeak
