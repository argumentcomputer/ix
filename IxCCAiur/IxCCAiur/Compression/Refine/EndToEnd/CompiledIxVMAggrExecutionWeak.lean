import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMAggrExecution
import IxCCAiur.Compression.Refine.Aggr.FixedTraversal
import IxCCAiur.Compression.Refine.Aggr.Weak
import IxCCAiur.Compression.WireBridge.ChildWeak
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedWeakExtract

/-! # Aggregation observations from the deployed weak pinned verifier

Weak-verifier counterpart of `Refine.EndToEnd.CompiledIxVMAggrExecution` and
`Refine.Aggr.FixedVerifiedNode`. Every inner/child observation and leaf statement
is extracted from CertiFRI's weak pinned verifier (`Profile.verifyBytesPinnedWeakOf` /
`Profile.verifyBytesPinnedWeak`, `qlog = fun _ => 0`, matching simultaneous
`LogInvalidAcceptedWith (fun _ => 0)` extraction) rather than the strong
quotient-domain-bounded `Profile.verifyBytesPinnedOf`.

Reuses `CompiledIxVMAggrExecution` (`checkEntry`, `checkedBatch_of_verified`,
`checkChildKey`, `ChildClaim`, `ChildResult`, `WholeBatch`, `children_of_execution`),
`WireBridge.ChildWeak`, `Refine.Aggr.Weak`, and `Refine.Aggr.FixedTraversal`.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace Refine.EndToEnd.CompiledIxVMAggrExecutionWeak

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed
open Cryptix.CertiFRI.P3.VerifyBytesPinnedWeak
open Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase (ExtractedFieldPlainBaseValidBytes)
open Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim (LogInvalidAcceptedWith)
open Cryptix.CertiFRI.P3.Wire (Key decodeKey encodeKey encodeKey_of_decodeKey PinnedBatch)
open Ix.Cert.MultiStark (Fp MAX_BATCH_ROWS)
open Ix.Cert.MultiStark.Pinned
open Ix.Cert.IxVMBridge (Digest8 Digest16 ClaimsFor ClaimsFor8 claimFp8 batchClaimsFp batchClaimsFp_eq
  lookupRowsBudget_lt)
open Ix.Cert.ProgramBridge
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdIx
open Ix.Cert.Aggr.RecursionPcdDepth
open Ix.Cert.Aggr.MultiStarkAggrPcd
  (familyGateWeak familyGateWeak_eq_true_iff fixedNodeVerifierWeak twoKeyVerifiersWeak
   twoKeyVerifierWeak twoKeyRecSystemWeak verifyBytesPinnedWeakOf_of_verifyBatchBytesPinnedWeak
   logInvalidAcceptedWeak_of_fixedNodeWeak leafFactsWithCap_max_iff)
open IxCC.AiurBackend.CompiledSourceLink (digest32OfDigest8)
open IxCC.AiurBackend.CompiledVerifierIngress (DigestLink CheckedBatch)
open Refine (natV)
open Refine.Aggr (WordsCanon wordsV)
open Refine.EndToEnd.CompiledPcd
open Refine.EndToEnd.CompiledIxVMAggrE2E (PcdAggrTreeLeavesInPcd)
open Refine.EndToEnd.CompiledIxVMAggrExtract
open Refine.EndToEnd.CompiledIxVMAggrChecks
open Refine.EndToEnd.CompiledIxVMAggrExecution
  (checkEntry checkEntry_spec checkedBatch_of_verified checkChildKey ChildClaim childWidth
   ChildResult WholeBatch children_of_execution VerifiedNode entryClaimOk_eq_checkEntry)
open Refine.Aggr.FixedTraversal
open Refine.Aggr.FixedChildBridge
open Refine.Lenient (SampleBound)
open Refine.Range (Collision64)
open StarkWire CompressWrapPure CompressWrapSpec AggregatePure AggregateSpec WireBridge

/-! ## Weak pinned byte-verifier and two-key gate helpers -/

private theorem wordsCanon_of_digest8 (d : Digest8) : WordsCanon (digest32OfDigest8 d) :=
  ⟨ZMod.val_lt (d 0), ZMod.val_lt (d 1), ZMod.val_lt (d 2), ZMod.val_lt (d 3),
   ZMod.val_lt (d 4), ZMod.val_lt (d 5), ZMod.val_lt (d 6), ZMod.val_lt (d 7)⟩

private theorem digestValue_eq_wordsV (d : Digest8) :
    IxVM.Refinement.digest8Value d = wordsV (digest32OfDigest8 d) := by
  change Value.tuple [Value.field (d 0), .field (d 1), .field (d 2), .field (d 3),
    .field (d 4), .field (d 5), .field (d 6), .field (d 7)] = _
  simp only [wordsV, digest32OfDigest8, natV, ZMod.natCast_zmod_val]

private theorem fieldArgsAt_length_le_filter (name : String) (j : Nat) (cs : List (Call Fp)) :
    (Refine.fieldArgsAt name j cs).length ≤ (cs.filter (·.name == name)).length := by
  induction cs with
  | nil => exact Nat.le_refl 0
  | cons c cs ih =>
    unfold Refine.fieldArgsAt at *
    rw [List.filter_cons, List.filterMap_cons]
    by_cases h : c.name = name
    · simp only [h, beq_self_eq_true, ite_true]
      split <;> simp only [List.length_cons] <;> omega
    · simpa only [beq_iff_eq, h, ite_false] using ih

/-- Monotonicity of `Profile.verifyBytesPinnedOf` to `Profile.verifyBytesPinnedWeakOf`
for any byte oracle `G`. -/
theorem verifyBytesPinnedWeakOf_of_verifyBytesPinnedOf {P : Profile}
    {G : DomainSep.KeyedInput → Digest}
    {vkBytes claimsBytes messagesBytes proofBytes : ByteArray}
    (h : P.verifyBytesPinnedOf G vkBytes claimsBytes messagesBytes proofBytes = true) :
    P.verifyBytesPinnedWeakOf G vkBytes claimsBytes messagesBytes proofBytes = true := by
  rw [Profile.verifyBytesPinnedOf_eq_with] at h
  unfold Profile.verifyBytesPinnedWeakOf
  unfold Profile.verifyBytesPinnedOfWith at h ⊢
  revert h
  cases (P.zk || !P.stage1Pinning) <;> simp only [Bool.false_eq_true, ↓reduceIte, imp_self]
  cases decodeKey vkBytes <;> simp only [imp_self]
  rename_i key
  cases key.toPinnedSystem <;> simp only [imp_self]
  rename_i sys
  by_cases hf : sys.fri ≠ P.fri
  · simp only [hf, ne_eq, not_false_eq_true, ↓reduceIte, imp_self]
  simp only [hf, ↓reduceIte]
  cases Wire.decodeClaims claimsBytes <;> cases Wire.decodeMessages messagesBytes <;>
    cases Wire.decodeBatchPinned proofBytes <;> simp only [imp_self]
  simp only [Bool.and_eq_true]
  exact fun h => ⟨⟨⟨h.1.1.1,
    Cryptix.CertiFRI.Exec.Stark.verifyBatchPinnedWith_mono (qlog := Stark.quotientLog)
      (fun _ => Nat.zero_le _) h.1.1.2⟩, h.1.2⟩, h.2⟩

/-- Strong `familyGate` implies `familyGateWeak`. -/
theorem familyGateWeak_of_familyGate {P : Profile} {k₀ : Key}
    {msgsOf : ByteArray → ByteArray} {n : ByteNode}
    (h : familyGate P k₀ msgsOf n = true) :
    familyGateWeak P k₀ msgsOf n = true := by
  simp only [familyGate, decide_eq_true_eq] at h
  obtain ⟨hfam, ⟨G, hG⟩, hpol⟩ := h
  exact familyGateWeak_eq_true_iff.mpr
    ⟨hfam, ⟨G, verifyBytesPinnedWeakOf_of_verifyBytesPinnedOf hG⟩, hpol⟩

/-- Every node accepted by `twoKeyVerifierWeak` passes Ix's batch policy for its key family. -/
theorem batchPolicyOk_of_twoKeyWeak_accepts {PA PV : Profile} {kA kV : Key}
    {msgsOf : ByteArray → ByteArray}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier (fixedCheckWeakOf PV kV sysV TV) NV vV}
    {l : Log ByteAns} {n : ByteNode}
    (h : Accepts (twoKeyVerifierWeak PA PV kA kV msgsOf hvA hvV) l n) :
    (IsAggrNode kA kV n → batchPolicyOk kA (msgsOf n.2.2) n.2.2 = true) ∧
    (IsVmNode kA kV n → batchPolicyOk kV (msgsOf n.2.2) n.2.2 = true) := by
  obtain ⟨G, -, hv⟩ := h
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · have hi' : familyIdx kA kV n = some true := hi
    simp only [twoKeyVerifierWeak, RomVerifier.dispatch, hi', Option.elim, twoKeyVerifiersWeak,
      Bool.cond_true, fixedNodeVerifierWeak, Bool.and_eq_true] at hv
    exact (familyGateWeak_eq_true_iff.mp hv.2).2.2
  · have hi' : familyIdx kA kV n = some false := hi
    simp only [twoKeyVerifierWeak, RomVerifier.dispatch, hi', Option.elim, twoKeyVerifiersWeak,
      Bool.cond_false, fixedNodeVerifierWeak, Bool.and_eq_true] at hv
    exact (familyGateWeak_eq_true_iff.mp hv.2).2.2

/-- A node accepted by `twoKeyVerifierWeak` outside the IxVM family is in the aggregation family. -/
theorem isAggrNode_of_twoKeyWeak_accepts_of_not_isVmNode {PA PV : Profile} {kA kV : Key}
    {msgsOf : ByteArray → ByteArray}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier (fixedCheckWeakOf PV kV sysV TV) NV vV}
    {l : Log ByteAns} {n : ByteNode}
    (h : Accepts (twoKeyVerifierWeak PA PV kA kV msgsOf hvA hvV) l n)
    (hV : ¬ IsVmNode kA kV n) :
    IsAggrNode kA kV n := by
  obtain ⟨G, -, hv⟩ := h
  cases hi : familyIdx kA kV n with
  | none =>
    simp [twoKeyVerifierWeak, RomVerifier.dispatch, hi] at hv
  | some b =>
    cases b with
    | false => exact (hV hi).elim
    | true => exact hi

/-- Negative control: `twoKeyVerifierWeak` rejects any aggregation-family node failing
`batchPolicyOk`. -/
theorem not_accepts_twoKeyWeak_of_policy_aggr {PA PV : Profile} {kA kV : Key}
    {msgsOf : ByteArray → ByteArray}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier (fixedCheckWeakOf PV kV sysV TV) NV vV}
    {l : Log ByteAns} {n : ByteNode}
    (hA : IsAggrNode kA kV n) (hpol : batchPolicyOk kA (msgsOf n.2.2) n.2.2 = false) :
    ¬ Accepts (twoKeyVerifierWeak PA PV kA kV msgsOf hvA hvV) l n := fun h => by
  rw [(batchPolicyOk_of_twoKeyWeak_accepts h).1 hA] at hpol
  cases hpol

/-- Weak-verifier counterpart of `claims_of_accepted`: if `verifyBytesPinnedWeakOf` accepts `n`
and the decoded preamble carries the single entry claim `claimFpOf idx words`, then `n.2.1`
decodes to that claim. -/
theorem claims_of_accepted_weak {G : DomainSep.KeyedInput → Digest}
    {k : Key} {idx : Nat} {n : ByteNode} {words : List Fp}
    (hacc : (aiurProfile k).verifyBytesPinnedWeakOf G n.1 n.2.1
      (proofMessagesBytes n.2.2) n.2.2 = true)
    (row : batchClaimsFp (pinnedBatchOf n.2.2).batch.preamble =
      [claimFpOf idx words]) :
    ClaimsForOf idx words n.2.1 := by
  obtain ⟨-, -, _, _, expected, _, pb, -, -, -, hc, -, hb, -, -, hcl, -, -⟩ :=
    Profile.verifyBytesPinnedOf_acceptsWith (qlog := fun _ => 0) hacc
  have hpb : pinnedBatchOf n.2.2 = pb := by simp [pinnedBatchOf, hb]
  rw [hpb, batchClaimsFp_eq, hcl] at row
  rcases expected with ⟨_ | ⟨r, _ | ⟨r', rs⟩⟩⟩
  · contradiction
  · exact ⟨r, hc, (List.cons.inj row).1⟩
  · simp at row

/-- Weak-verifier counterpart of `RecursionPcdDepth.entryClaimOk_of_accepted`:
when `verifyBytesPinnedWeakOf` accepts single-claim entry bytes `1 :: idx :: ws` with
16 digest words, `checkEntry idx n` holds. -/
theorem checkEntry_of_accepted_weak {P : Profile} {G : DomainSep.KeyedInput → Digest}
    {n : ByteNode} {msgs : ByteArray} {idx : ℕ} {c : Array Goldilocks} {ws : List Fp}
    (hacc : P.verifyBytesPinnedWeakOf G n.1 n.2.1 msgs n.2.2 = true)
    (hc : Wire.decodeClaims n.2.1 = some #[c])
    (hw : c.toList.map Ix.Cert.MultiStark.baseToFp = (1 : Fp) :: (idx : Fp) :: ws)
    (hlen : ws.length = 16) :
    checkEntry idx n = true := by
  obtain ⟨-, -, _, _, expected, _, pb, -, -, -, hc', -, hb, -, -, hcl, -, -⟩ :=
    Profile.verifyBytesPinnedOf_acceptsWith (qlog := fun _ => 0) hacc
  have hpb : pinnedBatchOf n.2.2 = pb := by simp [pinnedBatchOf, hb]
  cases hc.symm.trans hc'
  simp [CompiledIxVMAggrExecution.checkEntry, hpb, batchClaimsFp_eq, hcl, hw, hlen]

/-- Weak-verifier counterpart of `ProgramBridge.batchClaimsFp_of_acceptedOf`. -/
theorem batchClaimsFp_of_acceptedOf_weak {key : Key} {G : DomainSep.KeyedInput → Digest}
    {vk : ByteArray} {o : ByteArray × ByteArray × ByteArray}
    (hacc : (aiurProfile key).verifyBytesPinnedWeakOf G vk o.1 o.2.1 o.2.2 = true)
    {idx : ℕ} {ws : List Fp} (hcl : ClaimsForOf idx ws o.1) :
    batchClaimsFp (pinnedBatchOf o.2.2).batch.preamble = [claimFpOf idx ws] := by
  obtain ⟨-, -, _, _, expected, _, pb, -, -, -, hc, -, hb, -, -, hcl', -, -⟩ :=
    Profile.verifyBytesPinnedOf_acceptsWith (qlog := fun _ => 0) hacc
  have hpb : pinnedBatchOf o.2.2 = pb := by simp [pinnedBatchOf, hb]
  obtain ⟨cc, hdc, hcc⟩ := hcl
  cases hc.symm.trans hdc
  rw [hpb, batchClaimsFp_eq, hcl']
  simp [hcc]

/-- Weak-verifier counterpart of `ProgramBridge.factsOf_accepted`: recovers the message
policy, row bound, preprocessed trace heights, two-adicity bound, lookup-row budget,
and entry-claim equality directly from `verifyBytesPinnedWeakOf` without the
quotient-domain bound. -/
theorem factsOf_accepted_weak {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks}
    (hks : key.toPinnedSystem = some sys)
    (hroot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hdecK : ∀ d, decodeKey (encodeKey (keyWith key d)) = some (keyWith key d))
    (hfixed : sys.FixedOk)
    {G : DomainSep.KeyedInput → Digest} {d : Digest} {o : ByteArray × ByteArray × ByteArray}
    (hacc : (aiurProfile key).verifyBytesPinnedWeakOf G
      (encodeKey (keyWith key d)) o.1 o.2.1 o.2.2 = true)
    (hpol : batchPolicyOk key o.2.1 o.2.2 = true) :
    let pre := (pinnedBatchOf o.2.2).batch.preamble
    messagesOk key pre.headers.size pre.messages = true ∧
    batchRowsOk key pre = true ∧
    (∀ q ∈ shardPairs pre,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
        (sys.circuits.getD q.2.2.1 default).preprocessedHeight) ∧
    (∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks)) ∧
    Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre + 1 < 2 ^ 63 ∧
    (∀ idx ws, ClaimsForOf idx ws o.1 → batchClaimsFp pre = [claimFpOf idx ws]) := by
  have hsys : ∀ e, (keyWith key e).toPinnedSystem = some (sys.withFixedCommit e) :=
    VerifyBytesPinnedImported.toPinnedSystem_keyWith hks hroot
  have hheights := heights_of_verifyBytesPinnedOf_weak hdecK hsys hacc
  have htwo := twoAdic_of_verifyBytesPinnedOf_weak hdecK hsys hfixed hacc
  obtain ⟨-, -, key', sys', expected, msgs, pb, hk', hs', -, -, hm, hb, -, hchk, -, hms, -⟩ :=
    Profile.verifyBytesPinnedOf_acceptsWith (qlog := fun _ => 0) hacc
  cases (hdecK d).symm.trans hk'
  cases (hsys d).symm.trans hs'
  have hpb : pinnedBatchOf o.2.2 = pb := by simp [pinnedBatchOf, hb]
  simp only [batchPolicyOk, hm, hb, Bool.and_eq_true] at hpol
  obtain ⟨⟨hmsg, hrows⟩, -⟩ := hpol
  simp only [Profile.pinnedBatchCheckOfWith, Profile.pinnedPreambleChecks, Bool.and_eq_true] at hchk
  obtain ⟨-, -, hlk⟩ := Stark.Admissible.rowBudgetOk_spec hchk.1.2
  have hbs : pinnedBuild key = some sys := by
    unfold Key.toPinnedSystem at hks
    split at hks
    · exact hks
    · cases hks
  refine ⟨?_, ?_, hheights, htwo, ?_, fun _ _ h => batchClaimsFp_of_acceptedOf_weak hacc h⟩
  · rw [hpb, hms]; exact hmsg
  · rw [hpb]; exact hrows
  · rw [aiurProfile_bounds hbs] at hlk
    rw [hpb]
    exact lt_of_le_of_lt (Nat.add_le_add_right hlk 1) (lookupRowsBudget_lt sys (aiurSizeBounds key))

/-- Weak-verifier counterpart of `RecursionConsumer.leafFacts_of_accepted`. -/
theorem leafFacts_of_accepted_weak {kV : Key} {sysV : System Goldilocks Digest}
    {TV : FixedTrace Goldilocks}
    (hks : kV.toPinnedSystem = some sysV)
    (hroot : kV.preprocessedCommit = some #[FixedKeygen.fixedRoot sysV TV])
    (hdecK : ∀ d, decodeKey (encodeKey (keyWith kV d)) = some (keyWith kV d))
    (hfixed : sysV.FixedOk) {n : ByteNode}
    (hfam : ∃ d, n.1 = encodeKey (keyWith kV d))
    (hacc : ∃ G : DomainSep.KeyedInput → Digest,
      (aiurProfile kV).verifyBytesPinnedWeakOf G n.1 n.2.1
        (proofMessagesBytes n.2.2) n.2.2 = true)
    (hpol : batchPolicyOk kV (proofMessagesBytes n.2.2) n.2.2 = true)
    {idx : ℕ} {d : Digest16} (hcl : ClaimsFor idx d n.2.1)
    (hs : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sysV TV Goldilocks.toZMod
      (aiurProfile kV).bounds (pinnedBatchOf n.2.2).batch.preamble) :
    LeafFacts kV sysV TV idx d (pinnedBatchOf n.2.2).batch.preamble := by
  obtain ⟨e, he⟩ := hfam
  obtain ⟨G, hG⟩ := hacc
  rw [he] at hG
  obtain ⟨hm, hr, hh, ht, hl, hc⟩ := factsOf_accepted_weak
    (o := (n.2.1, proofMessagesBytes n.2.2, n.2.2)) hks hroot hdecK hfixed hG hpol
  exact ⟨hs, hm, hr, hh, ht, hl, hc idx (List.ofFn d) hcl⟩

/-- Weak-verifier counterpart of `RecursionPcdIx.vmChildStatement_of_accepted_good`. -/
theorem vmChildStatement_of_accepted_good_weak {PA : Profile} {vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {idx : ℕ}
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    {l : Log ByteAns} {c : ByteNode}
    (hacc : Accepts (twoKeyVerifierWeak PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV) l c)
    (hG : twoKeyGood PA (aiurProfile kV) kA kV sysA (sysV.withFixedCommit default) TA TV l c) :
    VmChildStatement kA kV sysV TV idx c := by
  obtain ⟨hrootV, hdecK, hfixed⟩ := vm_key_facts hdecV hchkV hsV
  intro hV d hcl
  obtain ⟨G, -, hv⟩ := hacc
  have hV' : familyIdx kA kV c = some false := hV
  simp only [twoKeyVerifierWeak, RomVerifier.dispatch, hV', Option.elim, twoKeyVerifiersWeak,
    Bool.cond_false, fixedNodeVerifierWeak, Bool.and_eq_true] at hv
  obtain ⟨hfam, hweak, hpol⟩ := familyGateWeak_eq_true_iff.mp hv.2
  exact leafFacts_of_accepted_weak hsV hrootV hdecK hfixed hfam hweak hpol hcl
    (leafHolds_of_good hV hG)

/-- Weak-verifier leaf statement at the shipped row cap `MAX_BATCH_ROWS`. -/
theorem vmChildStatementWithCap_max_of_accepted_good_weak {PA : Profile} {vkV : ByteArray}
    {kA kV : Key} {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks}
    {NA NV : ℕ} {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {idx : ℕ}
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    {l : Log ByteAns} {c : ByteNode}
    (hacc : Accepts (twoKeyVerifierWeak PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV) l c)
    (hG : twoKeyGood PA (aiurProfile kV) kA kV sysA (sysV.withFixedCommit default) TA TV l c) :
    Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV idx c :=
  fun hV d hcl => leafFactsWithCap_max_iff.mpr
    (vmChildStatement_of_accepted_good_weak hdecV hchkV hsV hacc hG hV d hcl)

/-- Simultaneous-extraction bridge (aggregation family): if `twoKeyVerifierWeak.verifyM`
accepts `n` from log `l` with no fresh queries and `LogInvalidAcceptedWith (fun _ => 0)`
does not occur for `kA` in `l`, then `twoKeyGood` holds at `(l, n)`. -/
theorem twoKeyGood_of_outcome_not_logInvalid_aggr {PV : Profile} {vkA : ByteArray}
    {kA kV : Key} {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks}
    {NA NV : ℕ} {msgsOf : ByteArray → ByteArray}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA}
    {hvV : ComputesByteVerifier (fixedCheckWeakOf PV kV sysV TV) NV vV}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {l : Log ByteAns} {n : ByteNode}
    (hA : IsAggrNode kA kV n)
    (hout : Outcome ((twoKeyVerifierWeak (aiurProfile kA) PV kA kV msgsOf hvA hvV).verifyM n)
      l true l)
    (hno : ¬ LogInvalidAcceptedWith (fun _ => 0) (aiurProfile kA) kA vA
      (fun l' d pb => ExtractedFieldPlainBaseValidBytes kA (sysA.withFixedCommit default) TA
        (aiurProfile kA).bounds (569 / 1024) l' d pb) l) :
    twoKeyGood (aiurProfile kA) PV kA kV (sysA.withFixedCommit default) sysV TA TV l n := by
  obtain ⟨sysA', hk, -, -, -, -, -, hchecks, ht⟩ := deployed_family hdecA hchkA
  obtain rfl : sysA' = sysA := Option.some.inj (hk.symm.trans hsA)
  obtain ⟨hwA, hckA, hksA, -⟩ := checked_hyps hchecks ht
  have hA' : familyIdx kA kV n = some true := hA
  intro i hi
  cases (hA'.symm.trans hi)
  by_contra hbad
  have hst : Outcome ((fixedNodeVerifierWeak (aiurProfile kA) kA msgsOf hvA).verifyM n)
      l true l := by
    have hd := RomVerifier.dispatch_verifyM
      (V := twoKeyVerifiersWeak (aiurProfile kA) PV kA kV msgsOf hvA hvV) (Y := ByteAns) hA'
    change Outcome ((RomVerifier.dispatch (familyIdx kA kV)
      (twoKeyVerifiersWeak (aiurProfile kA) PV kA kV msgsOf hvA hvV)).verifyM n) l true l at hout
    rwa [hd] at hout
  exact hno (logInvalidAcceptedWeak_of_fixedNodeWeak hvA
    (VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hwA) hckA)
    (VerifyBytesPinnedKeyed.keyWith_toPinnedSystem hksA) hst hbad)

/-- Simultaneous-extraction bridge (IxVM family): if `twoKeyVerifierWeak.verifyM` accepts `n`
from log `l` with no fresh queries and `LogInvalidAcceptedWith (fun _ => 0)` does not occur
for `kV` in `l`, then `twoKeyGood` holds at `(l, n)`. -/
theorem twoKeyGood_of_outcome_not_logInvalid_vm {PA : Profile} {vkV : ByteArray}
    {kA kV : Key} {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks}
    {NA NV : ℕ} {msgsOf : ByteArray → ByteArray}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    {l : Log ByteAns} {n : ByteNode}
    (hV : IsVmNode kA kV n)
    (hout : Outcome ((twoKeyVerifierWeak PA (aiurProfile kV) kA kV msgsOf hvA hvV).verifyM n)
      l true l)
    (hno : ¬ LogInvalidAcceptedWith (fun _ => 0) (aiurProfile kV) kV vV
      (fun l' d pb => ExtractedFieldPlainBaseValidBytes kV (sysV.withFixedCommit default) TV
        (aiurProfile kV).bounds (569 / 1024) l' d pb) l) :
    twoKeyGood PA (aiurProfile kV) kA kV sysA (sysV.withFixedCommit default) TA TV l n := by
  obtain ⟨sysV', hk, -, -, -, -, -, hchecks, ht⟩ := deployed_family hdecV hchkV
  obtain rfl : sysV' = sysV := Option.some.inj (hk.symm.trans hsV)
  obtain ⟨hwV, hckV, hksV, -⟩ := checked_hyps hchecks ht
  have hV' : familyIdx kA kV n = some false := hV
  intro i hi
  cases (hV'.symm.trans hi)
  by_contra hbad
  have hst : Outcome ((fixedNodeVerifierWeak (aiurProfile kV) kV msgsOf hvV).verifyM n)
      l true l := by
    have hd := RomVerifier.dispatch_verifyM
      (V := twoKeyVerifiersWeak PA (aiurProfile kV) kA kV msgsOf hvA hvV) (Y := ByteAns) hV'
    change Outcome ((RomVerifier.dispatch (familyIdx kA kV)
      (twoKeyVerifiersWeak PA (aiurProfile kV) kA kV msgsOf hvA hvV)).verifyM n) l true l at hout
    rwa [hd] at hout
  exact hno (logInvalidAcceptedWeak_of_fixedNodeWeak hvV
    (VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hwV) hckV)
    (VerifyBytesPinnedKeyed.keyWith_toPinnedSystem hksV) hst hbad)

/-! ## Weak checked batch and verified node -/

/-- Weak-verifier counterpart of `CompiledVerifierIngress.CheckedBatch`: uses
`Profile.verifyBytesPinnedWeakOf` (`qlog = fun _ => 0`) in place of strong
`Profile.verifyBytesPinnedOf`. -/
structure CheckedBatchWeak (key : Key) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (index : Nat) (a b : Digest8)
    (bytes : ByteArray × ByteArray × ByteArray) : Prop where
  system : key.toPinnedSystem = some sys
  fixedRoot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]
  wire : key.wireOk = true
  template : (keyWith key default).check = true
  admissible : sys.admissible = true
  accepted : ∃ G d, (aiurProfile key).verifyBytesPinnedWeakOf G (encodeKey (keyWith key d))
    bytes.1 bytes.2.1 bytes.2.2 = true
  policy : batchPolicyOk key bytes.2.1 bytes.2.2 = true
  claims : ClaimsForOf index (tupleWords (digestPair a b)) bytes.1
  statement : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod
    (aiurProfile key).bounds (pinnedBatchOf bytes.2.2).batch.preamble

/-- Every strong `CheckedBatch` weakens to `CheckedBatchWeak`. -/
theorem CheckedBatchWeak.of_strong {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {index : Nat} {a b : Digest8}
    {bytes : ByteArray × ByteArray × ByteArray}
    (h : CheckedBatch key sys T index a b bytes) :
    CheckedBatchWeak key sys T index a b bytes :=
  ⟨h.system, h.fixedRoot, h.wire, h.template, h.admissible,
   let ⟨G, d, hg⟩ := h.accepted; ⟨G, d, verifyBytesPinnedWeakOf_of_verifyBytesPinnedOf hg⟩,
   h.policy, h.claims, h.statement⟩

/-- Build `CheckedBatchWeak` from concrete `Profile.verifyBytesPinnedWeak` acceptance on a
deployed imported key. -/
theorem CheckedBatchWeak.of_verifyBytesPinnedWeak {vk : ByteArray} {key : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {index : Nat} {a b : Digest8} {bytes : ByteArray × ByteArray × ByteArray}
    (hdec : decodeKey vk = some key)
    (hchk : (aiurProfile key).keyChecksPinnedImported .binary vk T false true = true)
    (hs : key.toPinnedSystem = some sys)
    (hacc : (aiurProfile key).verifyBytesPinnedWeak vk bytes.1 bytes.2.1 bytes.2.2 = true)
    (hpol : batchPolicyOk key bytes.2.1 bytes.2.2 = true)
    (hcl : ClaimsForOf index (tupleWords (digestPair a b)) bytes.1)
    (hstmt : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod
      (aiurProfile key).bounds (pinnedBatchOf bytes.2.2).batch.preamble) :
    CheckedBatchWeak key sys T index a b bytes := by
  obtain ⟨sys', hk, -, hr, hkd, hdec', -, hchecks, ht⟩ := deployed_family hdec hchk
  obtain rfl : sys' = sys := Option.some.inj (hk.symm.trans hs)
  obtain ⟨hw, htemplate, -, -, -, -, -, -, -, hadm, -⟩ := checked_hyps hchecks ht
  have haccOf : (aiurProfile key).verifyBytesPinnedWeakOf Cryptix.CertiFRI.P3.Encoding.keyedDigest
      (encodeKey (keyWith key (FixedKeygen.fixedRoot sys' T)))
      bytes.1 bytes.2.1 bytes.2.2 = true := by
    rw [hkd]
    have h1 : (aiurProfile key).verifyBytesPinnedWeakOf Cryptix.CertiFRI.P3.Encoding.keyedDigest
        vk bytes.1 bytes.2.1 bytes.2.2 = true := by
      rwa [Profile.verifyBytesPinnedWeakOf_keyedDigest]
    exact (verifyBytesPinnedOf_congr_key_weak (hdec.trans hdec'.symm)
      bytes.1 bytes.2.1 bytes.2.2).symm.trans h1
  exact ⟨hs, hr, hw, htemplate, hadm, ⟨Cryptix.CertiFRI.P3.Encoding.keyedDigest, _, haccOf⟩,
    hpol, hcl, hstmt⟩

/-- Extract an observed source derivation, valid ROM (`≤ 2^39` entries), and retained
field-argument bound from `CheckedBatchWeak`. -/
theorem CheckedBatchWeak.obs_call {source : Generic.Source Fp} {entry : String}
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {index : Nat} {a b : Digest8} {bytes : ByteArray × ByteArray × ByteArray}
    (link : DigestLink source entry key sys T index)
    (batch : CheckedBatchWeak key sys T index a b bytes) :
    ∃ (r : SourceValue Fp) (t : Heap Fp) (cs : List (Call Fp)),
      ObsFn source.world entry [IxVM.Refinement.digest8Value a, IxVM.Refinement.digest8Value b]
        [] r t cs ∧
      (∃ rom : WidthROM Fp, rom.Valid ∧ rom.entries.length ≤ 2 ^ 39 ∧
        CallsInROM (link.cert.compiled.traceROM rom) cs) ∧
      FieldArgsBoundedOn link.cert.compiled.Retained cs (2 ^ 39) := by
  obtain ⟨G, d, acc⟩ := batch.accepted
  have roundTrip := VerifyBytesPinnedKeyed.decodeKey_keyWith (Wire.Key.wireOk_spec batch.wire)
    batch.template
  obtain ⟨msg, rows, heights, two, budget, claims⟩ := factsOf_accepted_weak batch.system
    batch.fixedRoot roundTrip (Stark.System.admissible_sound batch.admissible).1 acc batch.policy
  obtain ⟨r, t, cs, run, rom, bound⟩ := consumerOf_fieldPlainBase_claimed_obs link
    batch.statement msg rows heights two budget (claims _ _ batch.claims)
  rw [tupleArgs_digestPair] at run
  exact ⟨r, t, cs, run, rom, bound⟩

/-- Weak-verifier counterpart of `CompiledVerifierIngress.unit_call`. -/
theorem CheckedBatchWeak.unit_call {source : Generic.Source Fp} {entry : String}
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {index : Nat} {a b : Digest8} {bytes : ByteArray × ByteArray × ByteArray}
    (link : DigestLink source entry key sys T index)
    (unit : link.result = .tuple [])
    (batch : CheckedBatchWeak key sys T index a b bytes) :
    ∃ heap : Heap Fp, EvalFn source.world entry
      [IxVM.Refinement.digest8Value a, IxVM.Refinement.digest8Value b] [] (.tuple []) heap := by
  obtain ⟨G, d, acc⟩ := batch.accepted
  have roundTrip := VerifyBytesPinnedKeyed.decodeKey_keyWith (Wire.Key.wireOk_spec batch.wire)
    batch.template
  obtain ⟨msg, rows, heights, two, budget, claims⟩ := factsOf_accepted_weak batch.system
    batch.fixedRoot roundTrip (Stark.System.admissible_sound batch.admissible).1 acc batch.policy
  obtain ⟨rom, table, valid, _, size, checked⟩ := memoFacts_of_fieldPlainBase link
    batch.statement msg rows heights two budget (claims _ _ batch.claims)
  have decoded := link.decoded
  rw [unit] at decoded
  obtain ⟨_, heap, _, obs, rep, _⟩ :=
    link.cert.prepared.depth_grouped_activated_native_heap_sound_goldilocks_observed
      link.cert.compiled link.cert.depthCertified link.cert.bitsLe24 link.cert.plan
      link.cert.wellFormedActivation (List.mem_singleton.mpr rfl) valid
      (link.signed _) (link.rooted _) (link.outside _) size checked (link.arguments _) decoded
  cases rep with
  | tuple items =>
    cases items
    exact ⟨heap, (tupleArgs_digestPair a b) ▸ obs.erase⟩

/-- Weak-verifier counterpart of `localExecution_of_checkedBatch`. -/
theorem localExecution_of_checkedBatchWeak
    {source : Generic.Source Fp} {entry : String} {kA : Key}
    {sysA : System Goldilocks Digest} {TA : FixedTrace Goldilocks} {idxA : Nat}
    (link : DigestLink source entry kA sysA TA idxA) (unit : link.result = .tuple [])
    (hEntry : CompiledAggrEntrySound source entry)
    {n : ByteNode} {a b : Digest8}
    (batch : CheckedBatchWeak kA sysA TA idxA a b (byteStmt proofMessagesBytes n)) :
    ∃ s, LocalExecution source entry idxA n (digest32OfDigest8 a) (digest32OfDigest8 b) s := by
  obtain ⟨heap, ev⟩ := batch.unit_call link unit
  exact localExecution_of_eval hEntry batch.claims ev

/-- Weak-verifier counterpart of `CompiledIxVMAggrExecution.VerifiedNode`: the public row shape,
batch policy, extracted base-field validity, and `twoKeyVerifierWeak` acceptance at one node. -/
structure VerifiedNodeWeak {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (idx : Nat) (l : Log ByteAns) (n : ByteNode)
    (hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV) : Prop where
  aggr : IsAggrNode kA kV n
  accepted : Accepts (twoKeyVerifierWeak (aiurProfile kA) (aiurProfile kV)
    kA kV proofMessagesBytes hvA hvV) l n
  good : twoKeyGood (aiurProfile kA) (aiurProfile kV) kA kV
    (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV l n
  policy : batchPolicyOk kA (proofMessagesBytes n.2.2) n.2.2 = true
  row : checkEntry idx n = true

/-- Build `VerifiedNodeWeak` from `twoKeyVerifierWeak` acceptance, `twoKeyGood`, and `checkEntry`.
The batch policy is discharged automatically from `familyGateWeak`. -/
theorem verifiedNodeWeak_of_accepts_good {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {idx : Nat} {l : Log ByteAns} {n : ByteNode}
    (ha : IsAggrNode kA kV n)
    (hacc : Accepts (twoKeyVerifierWeak (aiurProfile kA) (aiurProfile kV)
      kA kV proofMessagesBytes hvA hvV) l n)
    (good : twoKeyGood (aiurProfile kA) (aiurProfile kV) kA kV
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV l n)
    (hrow : checkEntry idx n = true) :
    VerifiedNodeWeak idx l n hvA hvV :=
  ⟨ha, hacc, good, (batchPolicyOk_of_twoKeyWeak_accepts hacc).1 ha, hrow⟩

/-- Weak-verifier counterpart of `verifiedNode_of_entry_accepted`: works on
`(twoKeyRecSystemWeak ...).gate (aggrEntryGate kA kV idx)` directly. -/
theorem verifiedNodeWeak_of_entry_accepted {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    {idx : Nat} {l : Log ByteAns} {n : ByteNode}
    (ha : IsAggrNode kA kV n)
    (hacc : Accepts ((twoKeyRecSystemWeak (aiurProfile kA) (aiurProfile kV)
      kA kV proofMessagesBytes hvA hvV children calls).gate (aggrEntryGate kA kV idx)).verifier l n)
    (good : twoKeyGood (aiurProfile kA) (aiurProfile kV) kA kV
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV l n) :
    VerifiedNodeWeak idx l n hvA hvV := by
  obtain ⟨h₁, hgate⟩ := accepts_recSystem_gate.mp hacc
  exact verifiedNodeWeak_of_accepts_good ha h₁ good
    ((entryClaimOk_eq_checkEntry idx n).symm.trans ((aggrEntryGate_eq_true_iff.mp hgate) ha))

/-- Simultaneous-extraction constructor for `VerifiedNodeWeak`: if `twoKeyVerifierWeak.verifyM`
accepts `n` from log `l` with no fresh queries, `checkEntry idx n = true`, and
`LogInvalidAcceptedWith (fun _ => 0)` does not hold in `l` for `kA`, then `VerifiedNodeWeak`
holds without assuming `twoKeyGood` separately. -/
theorem verifiedNodeWeak_of_outcome_not_logInvalid {vkA : ByteArray}
    {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {idx : Nat} {l : Log ByteAns} {n : ByteNode}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (ha : IsAggrNode kA kV n)
    (hout : Outcome ((twoKeyVerifierWeak (aiurProfile kA) (aiurProfile kV)
      kA kV proofMessagesBytes hvA hvV).verifyM n) l true l)
    (hno : ¬ LogInvalidAcceptedWith (fun _ => 0) (aiurProfile kA) kA vA
      (fun l' d pb => ExtractedFieldPlainBaseValidBytes kA (sysA.withFixedCommit default) TA
        (aiurProfile kA).bounds (569 / 1024) l' d pb) l)
    (hrow : checkEntry idx n = true) :
    VerifiedNodeWeak idx l n hvA hvV :=
  verifiedNodeWeak_of_accepts_good ha (accepts_of_outcome hout)
    (twoKeyGood_of_outcome_not_logInvalid_aggr hdecA hchkA hsA ha hout hno) hrow

/-- Weak-verifier counterpart of `FixedChildBridge.verifiedNode_of_recursive_and_rom`. -/
theorem verifiedNodeWeak_of_recursive_and_rom {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {idxA : Nat} {vkA : ByteArray} {ad od : Digest32Words}
    {l : Log ByteAns} {node : ByteNode}
    (hgates : RecursiveChildGates kA kV idxA vkA ad od node)
    (hsize : node.2.2.size < 2 ^ 40)
    (hacc : Accepts (twoKeyVerifierWeak (aiurProfile kA) (aiurProfile kV)
      kA kV proofMessagesBytes hvA hvV) l node)
    (hgood : twoKeyGood (aiurProfile kA) (aiurProfile kV) kA kV
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV l node) :
    VerifiedNodeWeak idxA l node hvA hvV := by
  obtain ⟨_, _, haggr, _, hsmall⟩ := hgates
  obtain ⟨_, _, hpol, hrow, _⟩ := hsmall hsize
  exact ⟨haggr, hacc, hgood, hpol, hrow⟩

/-- Extract `CheckedBatchWeak` from `VerifiedNodeWeak`. -/
theorem checkedBatchWeak_of_verifiedWeak {vkA : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {idx : Nat} {l : Log ByteAns} {n : ByteNode}
    (hdec : decodeKey vkA = some kA)
    (hchk : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hs : kA.toPinnedSystem = some sysA)
    (h : VerifiedNodeWeak idx l n hvA hvV) :
    ∃ a b : Digest8, CheckedBatchWeak kA sysA TA idx a b (byteStmt proofMessagesBytes n) := by
  obtain ⟨sys, hk, -, hr, -, -, -, hchecks, ht⟩ := deployed_family hdec hchk
  obtain rfl : sys = sysA := Option.some.inj (hk.symm.trans hs)
  obtain ⟨hw, htemplate, -, -, -, -, -, -, -, hadm, -⟩ := checked_hyps hchecks ht
  obtain ⟨_, _, hv⟩ := h.accepted
  have ha : familyIdx kA kV n = some true := h.aggr
  simp only [twoKeyVerifierWeak, RomVerifier.dispatch, ha, Option.elim, twoKeyVerifiersWeak,
    Bool.cond_true, fixedNodeVerifierWeak, Bool.and_eq_true] at hv
  obtain ⟨⟨d, hd⟩, ⟨G, hg⟩, -⟩ := familyGateWeak_eq_true_iff.mp hv.2
  obtain ⟨a, b, row⟩ := checkEntry_spec h.row
  have claims := claims_of_accepted_weak hg row
  rw [hd] at hg
  refine ⟨a, b, hs, hr, hw, htemplate, hadm, ⟨G, d, hg⟩, h.policy, claims, ?_⟩
  exact ExtractedFieldPlainBaseValidBytes.holds (h.good true ha)

/-- Strong `VerifiedNode` yields `CheckedBatchWeak` via
`CompiledIxVMAggrExecution.checkedBatch_of_verified`. -/
theorem checkedBatchWeak_of_verified {vkA : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {idx : Nat} {l : Log ByteAns} {n : ByteNode}
    (hdec : decodeKey vkA = some kA)
    (hchk : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hs : kA.toPinnedSystem = some sysA)
    (h : VerifiedNode idx l n hvA hvV) :
    ∃ a b : Digest8, CheckedBatchWeak kA sysA TA idx a b (byteStmt proofMessagesBytes n) := by
  obtain ⟨a, b, batch⟩ := checkedBatch_of_verified hdec hchk hs h
  exact ⟨a, b, CheckedBatchWeak.of_strong batch⟩

/-! ## Envelope-based weak execution and observations -/

/-- Weak-verifier counterpart of `CompiledIxVMAggrExecution.execution_of_verified`. -/
theorem execution_of_verifiedWeak {vkA : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {source : Generic.Source Fp} {entry : String} {idx : Nat} {l : Log ByteAns} {n : ByteNode}
    (hdec : decodeKey vkA = some kA)
    (hchk : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hs : kA.toPinnedSystem = some sysA)
    (link : DigestLink source entry kA sysA TA idx) (unit : link.result = .tuple [])
    (hEntry : CompiledAggrEntrySound source entry)
    (h : VerifiedNodeWeak idx l n hvA hvV) :
    ∃ ad od s, LocalExecution source entry idx n ad od s ∧
      (WholeBatch s → ∀ c ∈ slotNodes s,
        ChildResult (parseAllowedBlob ad s.allowedBytes).val ad c) := by
  obtain ⟨a, b, batch⟩ := checkedBatchWeak_of_verifiedWeak hdec hchk hs h
  obtain ⟨s, he⟩ := localExecution_of_checkedBatchWeak link unit hEntry batch
  exact ⟨_, _, s, he, children_of_execution he⟩

/-- Weak-verifier counterpart of `CompiledIxVMAggrExecution.execution_of_entry_accepted`. -/
theorem execution_of_entry_acceptedWeak {vkA : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    {source : Generic.Source Fp} {entry : String} {idx : Nat} {l : Log ByteAns} {n : ByteNode}
    (hdec : decodeKey vkA = some kA)
    (hchk : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hs : kA.toPinnedSystem = some sysA)
    (link : DigestLink source entry kA sysA TA idx) (unit : link.result = .tuple [])
    (hEntry : CompiledAggrEntrySound source entry)
    (ha : IsAggrNode kA kV n)
    (hacc : Accepts ((twoKeyRecSystemWeak (aiurProfile kA) (aiurProfile kV)
      kA kV proofMessagesBytes hvA hvV children calls).gate (aggrEntryGate kA kV idx)).verifier l n)
    (good : twoKeyGood (aiurProfile kA) (aiurProfile kV) kA kV
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV l n) :
    ∃ ad od s, LocalExecution source entry idx n ad od s ∧
      (WholeBatch s → ∀ c ∈ slotNodes s,
        ChildResult (parseAllowedBlob ad s.allowedBytes).val ad c) :=
  execution_of_verifiedWeak hdec hchk hs link unit hEntry
    (verifiedNodeWeak_of_entry_accepted ha hacc good)

/-- Weak-verifier counterpart of `CompiledIxVMAggrExecution.observations_of_deployed`. -/
theorem observations_of_deployedWeak {vkA : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {source : Generic.Source Fp} {entry : String} {idx : Nat}
    (hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV)
    (hdec : decodeKey vkA = some kA)
    (hchk : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hs : kA.toPinnedSystem = some sysA)
    (link : DigestLink source entry kA sysA TA idx) (unit : link.result = .tuple [])
    (hEntry : CompiledAggrEntrySound source entry) (l : Log ByteAns) :
    ∃ raw : ByteNode → Option AggrStepWitness,
      (∀ m, (raw m).isSome = true ↔ VerifiedNodeWeak idx l m hvA hvV) ∧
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
      (ans.isSome = true ↔ VerifiedNodeWeak idx l m hvA hvV) ∧
      ∀ s, ans = some s → ∃ ad od, LocalExecution source entry idx m ad od s := by
    by_cases h : VerifiedNodeWeak idx l m hvA hvV
    · obtain ⟨ad, od, s, he, _⟩ := execution_of_verifiedWeak hdec hchk hs link unit hEntry h
      exact ⟨some s, iff_of_true rfl h, fun _ e => Option.some.inj e ▸ ⟨ad, od, he⟩⟩
    · exact ⟨none, by simp [h], fun _ e => nomatch e⟩
  choose raw hdom hexec using pick
  refine ⟨raw, hdom, ?_, fun _ _ _ _ ok => extract_of_observations ok hexec l⟩
  intro m s hr
  obtain ⟨ad, od, he⟩ := hexec m s hr
  exact ⟨ad, od, he, children_of_execution he⟩

/-! ## Weak `ix_aggr` observation extraction and child weak-verifier lift -/

/-- Lift an observed `MultiStark::ix_aggr` execution from `VerifiedNodeWeak` along with its
`WidthROM` (`≤ 2^39`) and conditional `Refine.FieldArgsBounded` bound. -/
theorem extract_aggr_obs_weak {s : Generic.Source Fp} {vkA : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {idx : Nat} {l : Log ByteAns} {n : ByteNode}
    (hdec : decodeKey vkA = some kA)
    (hchk : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hs : kA.toPinnedSystem = some sysA)
    (link : DigestLink s "MultiStark::ix_aggr" kA sysA TA idx)
    (verified : VerifiedNodeWeak idx l n hvA hvV) :
    ∃ ad od r t cs, BoundClaim idx n ad od ∧
      WordsCanon ad ∧ WordsCanon od ∧
      ObsFn s.world "MultiStark::ix_aggr" [wordsV ad, wordsV od] [] r t cs ∧
      (∃ rom : WidthROM Fp, rom.Valid ∧ rom.entries.length ≤ 2 ^ 39 ∧
        CallsInROM (link.cert.compiled.traceROM rom) cs) ∧
      (retainedOkB (Refine.Aggr.FixedVerifiedNode.frequent cs) link.cert = true →
        Refine.FieldArgsBounded cs Refine.callBound) := by
  obtain ⟨a, b, batch⟩ := checkedBatchWeak_of_verifiedWeak hdec hchk hs verified
  obtain ⟨r, t, cs, run, rom, bound⟩ := batch.obs_call link
  rw [digestValue_eq_wordsV, digestValue_eq_wordsV] at run
  refine ⟨digest32OfDigest8 a, digest32OfDigest8 b, r, t, cs,
    ⟨a, b, batch.claims, rfl, rfl⟩, wordsCanon_of_digest8 a, wordsCanon_of_digest8 b,
    run, rom, ?_⟩
  intro retained name hn j
  by_cases short : (cs.filter (·.name == name)).length ≤ Refine.callBound
  · exact (List.dedup_sublist _).length_le.trans
      ((fieldArgsAt_length_le_filter name j cs).trans short)
  have eq : Refine.fieldArgsAt name j cs = SourceSemantics.fieldArgsAt name j cs := by
    unfold Refine.fieldArgsAt SourceSemantics.fieldArgsAt
    congr 1
    funext c
    split_ifs
    · cases c.args[j]? with
      | none => rfl
      | some v => cases v <;> rfl
    · rfl
  rw [eq]
  exact fieldArgsBounded_of_retainedOkB retained bound name
    (List.mem_filter.mpr ⟨hn, decide_eq_true (Nat.lt_of_not_le short)⟩) j

/-- Weak-verifier lift from `WireBridge.ChildWeak` to `verifyBytesPinnedWeakOf keyedDigest`,
`familyGateWeak`, and `batchPolicyOk` under the `< 2^40` key/proof size bounds. -/
theorem child_gatesWeak_of_childAccepted_sizeLt {dV dA : Digest32Words}
    {kb cb pb : ByteArray} {k : Key} {root : Digest} {len : Nat}
    (hacc : ∃ kind : Nat, RecursionEntryPure.aggrVerifyChildBytes kind dV dA
      (ofUInt8List kb.data.toList) (ofUInt8List cb.data.toList)
      (ofUInt8List pb.data.toList) = 1)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hone : (aggrOnlyClaim (readClaims (ofBytes cb.data.toList)).val).ok = 1)
    (hlen : u64ListLen (aggrOnlyClaim (readClaims (ofBytes cb.data.toList)).val).claim = len)
    (hk : decodeKey kb = some k) (hroot : k.preprocessedCommit = some #[root])
    (hkey : keyOk k = true) (hunseg : keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true)
    (hclaim : Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true) :
    verifyBatchBytesPinnedWeak kb cb pb = true ∧
    (aiurProfile k).verifyBytesPinnedWeakOf Cryptix.CertiFRI.P3.Encoding.keyedDigest kb cb
      (proofMessagesBytes pb) pb = true ∧
    familyGateWeak (aiurProfile k) k proofMessagesBytes (kb, cb, pb) = true ∧
    batchPolicyOk k (proofMessagesBytes pb) pb = true := by
  have hweak := WireBridge.verifyBatchBytesPinnedWeak_of_childAccepted_sizeLt
    hacc hkb hpb hone hlen hk hkey hunseg hwt hbounds hclaim
  have hkeq : encodeKey k = kb := encodeKey_of_decodeKey hk
  have hdec' : decodeKey (encodeKey k) = some k := hkeq.symm ▸ hk
  have hv := verifyBytesPinnedWeakOf_of_verifyBatchBytesPinnedWeak hk hdec' hweak
  rw [hkeq] at hv
  obtain ⟨hfg, hpol⟩ := familyGateWeak_of_weak hk hroot hweak
  exact ⟨hweak, hv, hfg, hpol⟩

/-- Bridge from `VerifiedNodeWeak` (for `MultiStarkSource.Aggregate.source`) through
`Refine.Aggr.ix_aggr_children_weakAccepted`: every decoded child call `childDec R cs i`
passes `verifyBatchBytesPinnedWeak` and `familyGateWeak` under the key-level checks. -/
theorem childDec_weakAccepted_of_verifiedWeak {R : Refine.Aggr.RepIface}
    (hG : Refine.Aggr.IxAggrGood R) (hW : Refine.Aggr.WeakLeaf R)
    {vkA : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {idx : Nat} {l : Log ByteAns} {n : ByteNode}
    (hdec : decodeKey vkA = some kA)
    (hchk : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hs : kA.toPinnedSystem = some sysA)
    (link : DigestLink MultiStarkSource.Aggregate.source "MultiStark::ix_aggr" kA sysA TA idx)
    (verified : VerifiedNodeWeak idx l n hvA hvV) :
    ∃ ad od r t cs, BoundClaim idx n ad od ∧
      ObsFn MultiStarkSource.Aggregate.W "MultiStark::ix_aggr" [wordsV ad, wordsV od] [] r t cs ∧
      (retainedOkB (Refine.Aggr.FixedVerifiedNode.frequent cs) link.cert = true →
        ∀ i < (childChecks cs).length, ∃ len : Nat,
          ∀ k, decodeKey (Refine.Aggr.childDec R cs i).1 = some k →
            keyOk k = true → keyHasUnsegmentedRom k = false →
            keyRowWeightsMirrorOk k = true →
            Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk
              (Refine.Aggr.childDec R cs i).1 = true →
            Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true →
            verifyBatchBytesPinnedWeak (Refine.Aggr.childDec R cs i).1
              (Refine.Aggr.childDec R cs i).2.1 (Refine.Aggr.childDec R cs i).2.2 = true ∧
            (∀ root, k.preprocessedCommit = some #[root] →
              familyGateWeak (aiurProfile k) k proofMessagesBytes
                (Refine.Aggr.childDec R cs i) = true ∧
              batchPolicyOk k (proofMessagesBytes (Refine.Aggr.childDec R cs i).2.2)
                (Refine.Aggr.childDec R cs i).2.2 = true)) := by
  obtain ⟨ad, od, r, t, cs, hclaim, -, -, hobs, -, hbound⟩ :=
    extract_aggr_obs_weak hdec hchk hs link verified
  refine ⟨ad, od, r, t, cs, hclaim, hobs, fun hret i hi => ?_⟩
  obtain ⟨len, hlen⟩ := Refine.Aggr.ix_aggr_children_weakAccepted hG hW hobs (hbound hret) i hi
  refine ⟨len, fun k hk hkey hunseg hwt hbounds hcl => ?_⟩
  have hweak := hlen k hk hkey hunseg hwt hbounds hcl
  exact ⟨hweak, fun root hr => familyGateWeak_of_weak hk hr hweak⟩

/-! ## Fixed-key weak extraction and deployed observations -/

/-- Weak-verifier counterpart of `Refine.Aggr.FixedVerifiedNode.extract`. -/
theorem extract_fixed_weak {s : Generic.Source Fp} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {idx : Nat} {l : Log ByteAns} {n : ByteNode}
    (hdec : decodeKey vkA = some kA)
    (hchk : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hs : kA.toPinnedSystem = some sysA)
    (link : DigestLink s "MultiStark::ix_aggr" kA sysA TA idx)
    (code : Refine.Aggr.FixedRangeExecution.check s = true)
    (checks : Refine.Aggr.FixedVerifier.programChecks s kb tbl = true)
    (valid : FixedChild.checkKey kb = true)
    (table : FixedChild.tableFor kb = some tbl)
    (klen : kb.size < 2 ^ 40)
    (verified : VerifiedNodeWeak idx l n hvA hvV) :
    ∃ ad od r t cs, BoundClaim idx n ad od ∧
      ObsFn s.world "MultiStark::ix_aggr" [wordsV ad, wordsV od] [] r t cs ∧
      (∃ rom : WidthROM Fp, rom.Valid ∧ rom.entries.length ≤ 2 ^ 39 ∧
        CallsInROM (link.cert.compiled.traceROM rom) cs) ∧
      (retainedOkB (Refine.Aggr.FixedVerifiedNode.frequent cs) link.cert = true →
        Refine.Aggr.FixedParent.Execution s kb tbl ad od [] r t cs ∧
        (Refine.Aggr.FixedSamples.check cs = true →
          Refine.Aggr.FixedRangeExecution.Observed s kb tbl ad od r t cs)) := by
  obtain ⟨ad, od, r, t, cs, hclaim, ha, ho, run, rom, hbound⟩ :=
    extract_aggr_obs_weak hdec hchk hs link verified
  refine ⟨ad, od, r, t, cs, hclaim, run, rom, fun hret => ?_⟩
  have execution : Refine.Aggr.FixedParent.Execution s kb tbl ad od [] r t cs :=
    ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp code).1).1, checks, valid, table,
      klen, ha, ho, run, hbound hret⟩
  exact ⟨execution, Refine.Aggr.FixedRangeExecution.of_replay code execution⟩

/-- A single static retention check on `Refine.retainedNames` discharges
`retainedOkB (FixedVerifiedNode.frequent cs)` for every trace `cs`. -/
theorem retainedOkB_frequent_of_all {s : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} {cert : CompiledCertOf s entry id}
    (hret : retainedOkB Refine.retainedNames cert = true) (cs : List (Call Fp)) :
    retainedOkB (Refine.Aggr.FixedVerifiedNode.frequent cs) cert = true := by
  simp only [retainedOkB, List.all_eq_true] at hret ⊢
  intro f hf
  exact hret f (List.mem_of_mem_filter hf)

/-- Weak-verifier counterpart of `CompiledIxVMFixedAggrE2E.observations_of_deployed_fixed`. -/
theorem observations_of_deployed_fixedWeak {s : Generic.Source Fp} {kb vkA : ByteArray}
    {tbl : FlatIxvmTables} {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    (hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV)
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (l : Log ByteAns) :
    ∃ (read : StepMap s kb tbl idxA) (traceOf : ByteNode → Option (List (Call Fp))),
      (∀ m, (read m).isSome = true → VerifiedNodeWeak idxA l m hvA hvV) ∧
      (∀ m, VerifiedNodeWeak idxA l m hvA hvV →
        ∃ cs, traceOf m = some cs ∧
          ((∃ step, read m = some step ∧ step.cs = cs) ∨
            retainedOkB (Refine.Aggr.FixedVerifiedNode.frequent cs) linkA.cert = false ∨
            ¬ SampleBound 64 cs)) ∧
      (∀ {d : Nat} {n : ByteNode} {od : Digest32Words},
        TreeClosed (kb := kb) read vkA blob d n od →
        ∃ sum : TreeSummary s,
          (∀ cs ∈ sum.traces, ∃ m step, read m = some step ∧ step.cs = cs) ∧
          (Collision64 sum.hashed ∨ TreeSummaryValid s kb vkA kA kV idxA idxV blob sum)) := by
  classical
  have pick (m : ByteNode) :
      ∃ p : Option (NodeStep s kb tbl idxA m) × Option (List (Call Fp)),
        (p.1.isSome = true → VerifiedNodeWeak idxA l m hvA hvV) ∧
        (VerifiedNodeWeak idxA l m hvA hvV →
          ∃ cs, p.2 = some cs ∧
            ((∃ step, p.1 = some step ∧ step.cs = cs) ∨
              retainedOkB (Refine.Aggr.FixedVerifiedNode.frequent cs) linkA.cert = false ∨
              ¬ SampleBound 64 cs)) := by
    by_cases hver : VerifiedNodeWeak idxA l m hvA hvV
    · obtain ⟨ad, od, r, t, cs, hclaim, -, -, hcont⟩ :=
        extract_fixed_weak P.decA hchkA hsA linkA P.code P.checks P.valid P.table P.kbSize hver
      by_cases hret : retainedOkB (Refine.Aggr.FixedVerifiedNode.frequent cs) linkA.cert = true
      · by_cases hsamp : SampleBound 64 cs
        · have hexec := (hcont hret).1
          let step : NodeStep s kb tbl idxA m :=
            ⟨ad, od, r, t, cs, hclaim, Refine.Aggr.FixedRangeExecution.extract P.code hexec hsamp⟩
          exact ⟨(some step, some cs), fun _ => hver,
            fun _ => ⟨cs, rfl, .inl ⟨step, rfl, rfl⟩⟩⟩
        · exact ⟨(none, some cs), (fun h => by cases h),
            fun _ => ⟨cs, rfl, .inr (.inr hsamp)⟩⟩
      · exact ⟨(none, some cs), (fun h => by cases h),
          fun _ => ⟨cs, rfl, .inr (.inl (Bool.eq_false_iff.mpr hret))⟩⟩
    · exact ⟨(none, none), (fun h => by cases h), fun h => (hver h).elim⟩
  choose picked hspec using pick
  refine ⟨fun m => (picked m).1, fun m => (picked m).2,
    fun m => (hspec m).1, fun m => (hspec m).2, fun hcl => extract_tree P hcl⟩

/-! ## Axiom locks -/

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrExecutionWeak.verifyBytesPinnedWeakOf_of_verifyBytesPinnedOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyBytesPinnedWeakOf_of_verifyBytesPinnedOf

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrExecutionWeak.factsOf_accepted_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms factsOf_accepted_weak

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrExecutionWeak.vmChildStatement_of_accepted_good_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vmChildStatement_of_accepted_good_weak

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrExecutionWeak.checkedBatchWeak_of_verifiedWeak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkedBatchWeak_of_verifiedWeak

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrExecutionWeak.verifiedNodeWeak_of_outcome_not_logInvalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifiedNodeWeak_of_outcome_not_logInvalid

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrExecutionWeak.execution_of_entry_acceptedWeak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms execution_of_entry_acceptedWeak

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrExecutionWeak.observations_of_deployedWeak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms observations_of_deployedWeak

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrExecutionWeak.childDec_weakAccepted_of_verifiedWeak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms childDec_weakAccepted_of_verifiedWeak

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrExecutionWeak.extract_fixed_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extract_fixed_weak

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrExecutionWeak.observations_of_deployed_fixedWeak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms observations_of_deployed_fixedWeak

end Refine.EndToEnd.CompiledIxVMAggrExecutionWeak
