import Ix.Cert.Aggr.RecursionConsumer
import Ix.Cert.Aggr.RecursionPcd

set_option autoImplicit false

/-! # Ix aggregation under the recursive-composition assumption (`Ix.Cert.Aggr.RecursionPcdIx`)

One aggregation step over IxVM leaves: the root is a proof for the deployed aggregation key,
verified against the random oracle; its children are IxVM proofs verified inside the aggregation
circuit with keyed BLAKE3.

* The root's knowledge error is CertiFRI's keyed bound (`ix_root_knowledge`), a theorem in the
  random-oracle model.
* The children's statements rest on the recursive-composition assumption in its soundness form
  (`ChildSoundAfter`) with `Holds c := IsVmNode c → LeafHolds c`: the IxVM verifier instantiated
  with keyed BLAKE3 is sound for the proofs an adversary holding the root's random oracle places
  in a valid aggregation witness. A heuristic, not provable in the random-oracle model.
* `ix_aggregation_consumer_sound_pcd`: for the deployed keys, Pr[root accepted ∧ (some IxVM child
  of the root carries the claim of `verify_claim(dd)` with `¬ ConsumerHolds dd` ∨ some `binding`
  and typing children fail `Consumer2`)] ≤ the root's error + `κ`. No node factor and no
  recursion-heuristic `δ`.
-/

namespace Ix.Cert.Aggr.RecursionPcdIx

open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer
open Ix.Cert.MultiStark.Pinned Ix.Cert.MultiStarkRefinement
open Ix.Cert.IxVMBridge (IxVMLink ClaimsFor Digest8 Consumer2)
open CertiFri.Oracle CertiFri.Oracle.OracleComp CertiFri.Exec.Stark
open CertiFri.P3 CertiFri.P3.ByteOracle CertiFri.P3.ByteLink CertiFri.P3.ByteLinkPinned
  CertiFri.P3.ByteLinkPinnedFixed CertiFri.P3.Wire CertiFri.P3.GoldilocksExt3
open CertiFri.Stark (Profile System)

/-- The statement of a child under the soundness form: an IxVM child has CertiFRI's base-field
statement at the IxVM key's template system. -/
def VmChildHolds (kA kV : Key) (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks)
    (c : ByteNode) : Prop :=
  IsVmNode kA kV c → LeafHolds kV (sysV.withFixedCommit default) TV c

/-- **A valid root whose IxVM children hold has the consumer statement at depth one.** -/
theorem not_consumerFails_of_children {PA : Profile} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns} {b idx : ℕ}
    (L : IxVMLink kV sysV TV idx) (hsV : kV.toPinnedSystem = some sysV)
    (hrootV : kV.preprocessedCommit = some #[FixedKeygen.fixedRoot sysV TV])
    (hdecK : ∀ e, decodeKey (encodeKey (keyWith kV e)) = some (keyWith kV e))
    (hfixed : sysV.FixedOk)
    (hCV : CircuitVerifies
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls) b)
    (hleaf : ∀ l n, ¬ IsAggrNode kA kV n → children l n = [])
    (hpol : ∀ l n, IsAggrNode kA kV n →
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls).Good
        l n →
      ∀ c ∈ children l n, IsVmNode kA kV c →
        batchPolicyOk kV (proofMessagesBytes c.2.2) c.2.2 = true)
    {l : Log ByteAns} {n₀ : ByteNode}
    (hG : (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children
      calls).Good l n₀)
    (hH : ∀ c ∈ children l n₀, VmChildHolds kA kV sysV TV c) :
    ¬ ConsumerFails kA kV idx children n₀ 1 l := by
  set R := twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls
    with hR
  have facts : ∀ (p : List ℕ) (n : ByteNode) (dd : Digest8), p ≠ [] → p.length ≤ 1 →
      nodeAt children l n₀ p = some n → IsVmNode kA kV n → ClaimsFor idx dd n.2.1 →
      LeafFacts kV sysV TV idx dd (pinnedBatchOf n.2.2).batch.preamble := by
    intro p n dd hne hp hn hV hcl
    obtain ⟨q, i, rfl⟩ := exists_snoc_of_ne_nil hne
    have hq : q = [] := by simpa using hp
    subst hq
    obtain ⟨m, hm0, hmem⟩ := nodeAt_snoc (children := children) hn
    simp only [nodeAt, Option.some.injEq] at hm0
    subst hm0
    have hGm : R.Good l n₀ := hG
    have hout := hCV.verifies l n₀ hGm n hmem
    have hAm : IsAggrNode kA kV n₀ := by
      by_contra hna
      have hnil : children l n₀ = [] := hleaf l n₀ hna
      rw [hnil] at hmem
      cases hmem
    obtain ⟨hfam, hacc'⟩ := vm_accepted hV hout
    have hp' := hpol l n₀ hAm hGm n hmem hV
    exact leafFacts_of_accepted hsV hrootV hdecK hfixed hfam hacc' hp' hcl (hH n hmem hV)
  rintro (⟨p, n, dd, hne, hp, hn, hV, hcl, hnot⟩ |
    ⟨pB, pA, nB, nA, dB, dA, hneB, hpB, hnB, hVB, hclB, hneA, hpA, hnA, hVA, hclA, hnot⟩)
  · exact hnot (consumerHolds_of_leafFacts L (facts p n dd hne hp hn hV hcl))
  · exact hnot (consumer2_of_leafFacts L (facts pB nB dB hneB hpB hnB hVB hclB)
      (facts pA nA dA hneA hpA hnA hVA hclA))

/-- **The root's knowledge error from a tree bound.** The tree bound at depth `0`, for the system
with no children and the recursion heuristic at error `0` (which holds when there are no
children), is the knowledge error of the root: the probability that the root is accepted while
its extracted witness is invalid. The verifier and the validity do not depend on the children. -/
theorem rootKnowledge_of_treeBound {PA PV : Profile} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier (fixedCheckOf PV kV sysV TV) NV vV}
    {msgsOf : ByteArray → ByteArray} {κ₀ : ℕ → ℝ}
    (H : ∀ (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
      CircuitVerifies (twoKeyRecSystem PA PV kA kV msgsOf hvA hvV (fun _ _ => []) calls) 0 →
      InCircuitHashesAreOracleQueriesAfter (twoKeySetup sysA TA sysV TV)
        (twoKeyRecSystem PA PV kA kV msgsOf hvA hvV (fun _ _ => []) calls) (fun _ => 0) →
      ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
        (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
        prob (fun r l => r.2 = true ∧ ∃ p : List ℕ, p.length ≤ 0 ∧
            ∃ n, nodeAt (fun _ _ => []) l (root r.1) p = some n ∧
              ¬ (twoKeyRecSystem PA PV kA kV msgsOf hvA hvV (fun _ _ => []) calls).Good l n)
          (experiment (twoKeyVerifier PA PV kA kV msgsOf hvA hvV)
            (afterSetup (twoKeySetup sysA TA sysV TV) adv) root) [] ≤ κ₀ Q)
    (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) :
    RootKnowledgeAfter (twoKeySetup sysA TA sysV TV)
      (twoKeyRecSystem PA PV kA kV msgsOf hvA hvV children calls) κ₀ := by
  intro A adv Q hQ root
  have hCV : CircuitVerifies
      (twoKeyRecSystem PA PV kA kV msgsOf hvA hvV (fun _ _ => []) calls) 0 :=
    ⟨fun _ _ _ => le_rfl, fun _ _ _ _ hc => by cases hc⟩
  have hH : InCircuitHashesAreOracleQueriesAfter (twoKeySetup sysA TA sysV TV)
      (twoKeyRecSystem PA PV kA kV msgsOf hvA hvV (fun _ _ => []) calls) (fun _ => 0) :=
    fun _ _ _ _ _ => (prob_eq_zero_of_outcome fun _ _ _ ⟨_, _, _, hc, _⟩ => by cases hc).le
  refine (prob_mono (fun r l ⟨hacc, hng⟩ => ⟨hacc, [], le_rfl, root r.1, rfl, hng⟩) _ _).trans
    (H calls hCV hH A adv Q hQ root)

/-- **Soundness of Ix aggregation for the IxVM consumer statement, one aggregation step, under the
recursive-composition assumption.**

`vkA`, `vkV` are the deployed aggregation and IxVM key bytes with fixed traces `TA`, `TV`, pinned
systems `sysA`, `sysV`, the checks of `ix_aggregation_consumer_sound`, and the IxVM link `L`.
There are computations `vA`, `vV` of the node checks such that, for the recursive system `R` of
the aggregation circuit, under `AggregateSourceRefines`, `RecursionSourceSound`,
`ChildPolicyRefines` and the recursive-composition assumption in its soundness form for an
adversary class `Class` with error `κ` (`ChildSoundAfter … Class (VmChildHolds …) κ`, a
heuristic): for every adversary of the class that runs after the key generation, reads both roots
and makes at most `Q` queries,

```
Pr[root accepted ∧ (some IxVM child of the root carries the claim of verify_claim(dd) and
     ¬ ConsumerHolds dd ∨ some binding child and typing child fail Consumer2)]
  ≤ ∑ i, twoKeyErr i (NS + ((NS + (Q + N)) + N)) + κ Q
```

The first term is CertiFRI's knowledge error of the root, a theorem in the random-oracle model;
`κ` is the assumed soundness error of the IxVM verifier instantiated with keyed BLAKE3. -/
theorem ix_aggregation_consumer_sound_pcd {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest} {idx : ℕ}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (L : IxVMLink kV sysV TV idx) (s₀ : Digest) :
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kA).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (proofMessagesBytes proofBytes) proofBytes = true) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
        (preparedR : Aiur.Modules.Prepared MultiStark.recursionProgram)
        (argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp))
        (childrenOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
          List ByteNode)
        (callsOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → ByteNode →
          Log ByteAns)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) (b : ℕ),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          hvA hvV children calls
        AggregateSourceRefines preparedA preparedR (IsAggrNode kA kV) R argsOf childrenOf
          callsOf b →
        RecursionSourceSound preparedR →
        ChildPolicyRefines preparedR kA kV R →
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℝ),
        ChildSoundAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (VmChildHolds kA kV sysV TV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries starkModel (sysV.withFixedCommit default) TV
          prob (fun r l => r.2 = true ∧ ConsumerFails kA kV idx R.children (root r.1) 1 l)
            (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
              (sysV.withFixedCommit default) TV) adv) root) [] ≤
            (∑ i, twoKeyErr (aiurProfile kA) (aiurProfile kV) (sysA.withFixedCommit default)
                (sysV.withFixedCommit default) TA TV
                (vmKeyedErr (aiurProfile kV) (sysA.withFixedCommit default)
                  (sysV.withFixedCommit default) TA TV) i
              (NS + ((NS + (Q + R.verifier.queries)) + R.verifier.queries))) + κ Q := by
  obtain ⟨sysA', hsA', hpinA, -, -, -, hcongA, hchkA', htsA⟩ := deployed_family hdecA hchkA
  obtain ⟨sysV', hsV', -, -, -, -, -, hchkV', htsV⟩ := deployed_family hdecV hchkV
  have eA : sysA' = sysA := Option.some.inj (hsA'.symm.trans hsA)
  have eV : sysV' = sysV := Option.some.inj (hsV'.symm.trans hsV)
  subst sysA'
  subst sysV'
  obtain ⟨hwA, hckA, hksA, hTA, hmaA, hblA, hqnA, hqpowA, hcpowA, hadmA, hpinOkA, hmainOkA,
    hplainCA⟩ := checked_hyps hchkA' htsA
  obtain ⟨hwV, hckV, hksV, hTV, hmaV, hblV, hqnV, hqpowV, hcpowV, hadmV, hpinOkV, hmainOkV,
    hplainCV⟩ := checked_hyps hchkV' htsV
  obtain ⟨hrootV, hdecK, hfixed⟩ := vm_key_facts hdecV hchkV hsV
  refine ⟨fun c p m h => (hcongA _ _ c _ p).symm.trans (verifyBatchBytes_pinnedOf hdecA hpinA h),
    ?_⟩
  obtain ⟨vA, hvA, vV, hvV, H⟩ := ix_tree_not_good_le hwA hckA hksA hTA hmaA hblA hqnA hqpowA
    hcpowA hadmA hpinOkA hmainOkA hplainCA s₀ hwV hckV hksV hTV hmaV hblV hqnV hqpowV hcpowV hadmV
    hpinOkV hmainOkV hplainCV
  refine ⟨vA, hvA, vV, hvV, ?_⟩
  intro preparedA preparedR argsOf childrenOf callsOf children calls b R hAgg hRec hPol Class κ hC
    A adv Q hQ root hcl _
  have hCV := circuitVerifies_of_aggregateSourceRefines hAgg hRec
  have h₀ := rootKnowledge_of_treeBound (κ₀ := fun Q => ∑ i, twoKeyErr (aiurProfile kA)
      (aiurProfile kV) (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV
      (vmKeyedErr (aiurProfile kV) (sysA.withFixedCommit default)
        (sysV.withFixedCommit default) TA TV) i
      ((fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
          fixedRootQueries starkModel (sysV.withFixedCommit default) TV) +
        (((fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
          fixedRootQueries starkModel (sysV.withFixedCommit default) TV) +
          (Q + R.verifier.queries)) + R.verifier.queries)))
    (fun calls' hCV' hH' A' adv' Q' hQ' root' => by
      have := H (fun _ _ => []) calls' 0 hCV' (fun _ => 0) hH' A' adv' Q' hQ' root' 0
      refine this.trans (le_of_eq ?_)
      rw [show (nodeBound 0 0 : ℝ) = 1 by simp [nodeBound], one_mul, add_zero]
      rfl) children calls
  refine (prob_le_add_of_outcome
    (E₁ := fun r l => r.2 = true ∧ ¬ R.Good l (root r.1))
    (E₂ := fun r l => r.2 = true ∧ R.Good l (root r.1) ∧
      ∃ c ∈ R.children l (root r.1), ¬ VmChildHolds kA kV sysV TV c)
    fun r l _ ⟨hacc, hE⟩ => ?_).trans (add_le_add (h₀ A adv Q hQ root) (hC A adv Q hQ root hcl))
  by_cases hG : R.Good l (root r.1)
  · refine Or.inr ⟨hacc, hG, ?_⟩
    by_contra hall
    simp only [not_exists, not_and, not_not] at hall
    exact not_consumerFails_of_children L hsV hrootV hdecK hfixed hCV hAgg.leaf (hPol hRec) hG
      hall hE
  · exact Or.inl ⟨hacc, hG⟩

/-- **`ix_aggregation_consumer_sound_pcd` for the Lean-computed IxVM key**, with the IxVM link
from runnable checks (`ixvmLink_formalKey_of_checks`): the certified compilation
`buildExported groups`, the export of the IxVM entry, the key `formalKeyOfCert` computes (which
the deployed bytes `vkV` decode to), the root-message checks `rootChecksB`, and `TV` the fixed
trace of the compiled bytecode; the entry index is `FormalKey.entryIndex`. -/
theorem ix_aggregation_consumer_sound_pcd_formal {vkA vkV : ByteArray} {kA kV : Key}
    {TA : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    {groups : List (String × List String)} {id : String → Except String Nat}
    {cert : IxVM.CompiledCert id} {ex : Aiur.Execution.Export IxVM.F}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hb : Ix.Cert.MultiStark.FormalKey.buildExported groups = .ok ⟨id, cert⟩)
    (hex : IxVM.source.exportExecution [IxVM.entry] = .ok ex)
    (hk : Ix.Cert.MultiStark.FormalKey.formalKeyOfCert cert ex = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hroots : Ix.Cert.IxVMBridge.rootChecksB cert
      (Ix.Cert.MultiStark.FormalKey.callableIndexOf
        (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex))
      Ix.Cert.MultiStark.FormalKey.entryIndex = true)
    {TV : FixedTrace Goldilocks}
    (hTV : TV = Ix.Cert.MultiStark.FixedTables.fixedTrace sysV
      (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val
        (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex)).fixedTables)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (s₀ : Digest) :
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kA).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (proofMessagesBytes proofBytes) proofBytes = true) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
        (preparedR : Aiur.Modules.Prepared MultiStark.recursionProgram)
        (argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp))
        (childrenOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
          List ByteNode)
        (callsOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → ByteNode →
          Log ByteAns)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) (b : ℕ),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          hvA hvV children calls
        AggregateSourceRefines preparedA preparedR (IsAggrNode kA kV) R argsOf childrenOf
          callsOf b →
        RecursionSourceSound preparedR →
        ChildPolicyRefines preparedR kA kV R →
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℝ),
        ChildSoundAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (VmChildHolds kA kV sysV TV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries starkModel (sysV.withFixedCommit default) TV
          prob (fun r l => r.2 = true ∧ ConsumerFails kA kV Ix.Cert.MultiStark.FormalKey.entryIndex
              R.children (root r.1) 1 l)
            (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
              (sysV.withFixedCommit default) TV) adv) root) [] ≤
            (∑ i, twoKeyErr (aiurProfile kA) (aiurProfile kV) (sysA.withFixedCommit default)
                (sysV.withFixedCommit default) TA TV
                (vmKeyedErr (aiurProfile kV) (sysA.withFixedCommit default)
                  (sysV.withFixedCommit default) TA TV) i
              (NS + ((NS + (Q + R.verifier.queries)) + R.verifier.queries))) + κ Q := by
  obtain ⟨sysV', hsV', -, hrootV, -⟩ := deployed_family hdecV hchkV
  have eV : sysV' = sysV := Option.some.inj (hsV'.symm.trans hsV)
  subst sysV'
  have hc : kV.preprocessedCommit.isSome = true := by rw [hrootV]; rfl
  obtain ⟨-, ⟨L⟩⟩ := Ix.Cert.IxVMBridge.ixvmLink_formalKey_of_checks hb hex hk hsV hc hroots
  subst hTV
  exact ix_aggregation_consumer_sound_pcd hdecA hchkA hsA hdecV hchkV hsV L s₀

end Ix.Cert.Aggr.RecursionPcdIx
