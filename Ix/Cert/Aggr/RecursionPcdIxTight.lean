import Ix.Cert.Aggr.RecursionPcdIx
import Ix.Cert.Aggr.RecursionPinnedTight

set_option autoImplicit false

/-! # Ix aggregation under the recursive-composition assumption at the tight root error
(`Ix.Cert.Aggr.RecursionPcdIxTight`)

`ix_aggregation_consumer_sound_pcd` with the root's knowledge error at CertiFRI's tight bound
(`Ix.Cert.Aggr.RecursionPinnedTight.twoKey_rootKnowledge_tight`), for adversaries with a
transcript-load bound.

* `ix_aggregation_consumer_sound_pcd_tight`: the hypotheses of `ix_aggregation_consumer_sound_pcd`,
  and an adversary of the class with at most `Q` queries and transcript loads at most `W true` at
  cap `S_A + 1` and `W false` at cap `S_V + 1` (`LoadBounded (twoKeyLoad …) W`):
  ```
  Pr[root accepted ∧ ConsumerFails kA kV idx R.children root 1]
    ≤ ∑ i, twoKeyTightErr … NS N_D Q W i + κ Q
  ```
  where the error of key `i` is CertiFRI's simultaneous tight bound at `Qc = (NS + Q) + N_D`
  queries and load `NS (S_i + 1) + W i + N_D (S_i + 1)`.
* `ix_aggregation_consumer_sound_pcd_formal_tight`: the same for the Lean-computed IxVM key.
* `ix_aggregation_consumer_sound_pcd_of_tight`, `ix_aggregation_consumer_sound_pcd_formal_of_tight`:
  the statements of `ix_aggregation_consumer_sound_pcd` and `_formal` follow. Every adversary with
  at most `Q` queries has loads `Q (S_i + 1)` (`loadBounded_twoKeyLoad`), at which each key's tight
  error is at most its term of `twoKeyErr` (`keyTightErr_le_keyedBound`): the tight error charges
  `(NS + Q) + N_D` queries, fewer than the queries of the loose bound, and `(S + 10)` field-level
  queries per query, fewer than `c = S + 11`.
-/

namespace Ix.Cert.Aggr.RecursionPcdIxTight

open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdIx
open Ix.Cert.Aggr.RecursionPinnedTight
open Ix.Cert.MultiStark.Pinned Ix.Cert.MultiStarkRefinement
open Ix.Cert.IxVMBridge (IxVMLink ClaimsFor Digest8 Consumer2)
open CertiFri.Oracle CertiFri.Oracle.OracleComp CertiFri.Exec.Stark
open CertiFri.P3 CertiFri.P3.ByteOracle CertiFri.P3.ByteLink CertiFri.P3.ByteLinkPinned
  CertiFri.P3.ByteLinkPinnedFixed CertiFri.P3.Wire CertiFri.P3.GoldilocksExt3
open CertiFri.Stark (Profile System)

/-- **Soundness of Ix aggregation for the IxVM consumer statement, one aggregation step, under the
recursive-composition assumption, at the tight root error.**

The hypotheses and the computations `vA`, `vV` of `ix_aggregation_consumer_sound_pcd`; for every
adversary of the class `Class` that runs after the key generation, reads both roots, makes at most
`Q` queries and has transcript loads at most `W true` at cap `S_A + 1` and `W false` at cap
`S_V + 1`:

```
Pr[root accepted ∧ (some IxVM child of the root carries the claim of verify_claim(dd) and
     ¬ ConsumerHolds dd ∨ some binding child and typing child fail Consumer2)]
  ≤ ∑ i, twoKeyTightErr i NS N_D Q W + κ Q
```

The first term is CertiFRI's simultaneous tight knowledge error of the root, a theorem in the
random-oracle model; `κ` is the assumed soundness error of the IxVM verifier instantiated with keyed
BLAKE3. -/
theorem ix_aggregation_consumer_sound_pcd_tight {vkA vkV : ByteArray} {kA kV : Key}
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
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries starkModel (sysV.withFixedCommit default) TV
          prob (fun r l => r.2 = true ∧ ConsumerFails kA kV idx R.children (root r.1) 1 l)
            (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
              (sysV.withFixedCommit default) TV) adv) root) [] ≤
            (∑ i, twoKeyTightErr (aiurProfile kA) (aiurProfile kV) (sysA.withFixedCommit default)
                (sysV.withFixedCommit default) TA TV NS R.verifier.queries Q W i) + κ Q := by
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
  obtain ⟨vA, hvA, vV, hvV, H⟩ := twoKey_rootKnowledge_tight proofMessagesBytes hwA hckA hksA hTA
    hmaA hblA hqnA hqpowA hcpowA hadmA hpinOkA hmainOkA hplainCA s₀ hwV hckV hksV hTV hmaV hblV
    hqnV hqpowV hcpowV hadmV hpinOkV hmainOkV hplainCV
  refine ⟨vA, hvA, vV, hvV, ?_⟩
  intro preparedA preparedR argsOf childrenOf callsOf children calls b R hAgg hRec hPol Class κ hC
    A adv Q hQ root hcl W hW _
  have hCV := circuitVerifies_of_aggregateSourceRefines hAgg hRec
  refine (prob_le_add_of_outcome
    (E₁ := fun r l => r.2 = true ∧ ¬ R.Good l (root r.1))
    (E₂ := fun r l => r.2 = true ∧ R.Good l (root r.1) ∧
      ∃ c ∈ R.children l (root r.1), ¬ VmChildHolds kA kV sysV TV c)
    fun r l _ ⟨hacc, hE⟩ => ?_).trans
      (add_le_add (H children calls A adv Q W hQ root hW) (hC A adv Q hQ root hcl))
  by_cases hG : R.Good l (root r.1)
  · refine Or.inr ⟨hacc, hG, ?_⟩
    by_contra hall
    simp only [not_exists, not_and, not_not] at hall
    exact not_consumerFails_of_children L hsV hrootV hdecK hfixed hCV hAgg.leaf (hPol hRec) hG
      hall hE
  · exact Or.inl ⟨hacc, hG⟩

/-- **`ix_aggregation_consumer_sound_pcd_tight` for the Lean-computed IxVM key**, with the IxVM
link from runnable checks (`ixvmLink_formalKey_of_checks`), as in
`ix_aggregation_consumer_sound_pcd_formal`. -/
theorem ix_aggregation_consumer_sound_pcd_formal_tight {vkA vkV : ByteArray} {kA kV : Key}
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
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries starkModel (sysV.withFixedCommit default) TV
          prob (fun r l => r.2 = true ∧ ConsumerFails kA kV Ix.Cert.MultiStark.FormalKey.entryIndex
              R.children (root r.1) 1 l)
            (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
              (sysV.withFixedCommit default) TV) adv) root) [] ≤
            (∑ i, twoKeyTightErr (aiurProfile kA) (aiurProfile kV) (sysA.withFixedCommit default)
                (sysV.withFixedCommit default) TA TV NS R.verifier.queries Q W i) + κ Q := by
  obtain ⟨sysV', hsV', -, hrootV, -⟩ := deployed_family hdecV hchkV
  have eV : sysV' = sysV := Option.some.inj (hsV'.symm.trans hsV)
  subst sysV'
  have hc : kV.preprocessedCommit.isSome = true := by rw [hrootV]; rfl
  obtain ⟨-, ⟨L⟩⟩ := Ix.Cert.IxVMBridge.ixvmLink_formalKey_of_checks hb hex hk hsV hc hroots
  subst hTV
  exact ix_aggregation_consumer_sound_pcd_tight hdecA hchkA hsA hdecV hchkV hsV L s₀

/-- **The loose headline from the tight one**: the statement of `ix_aggregation_consumer_sound_pcd`
follows from `ix_aggregation_consumer_sound_pcd_tight` with the same computations `vA`, `vV`.
Every adversary with at most `Q` queries has loads `Q (S_i + 1)` (`loadBounded_twoKeyLoad`), and
at those loads each key's tight error is at most its term of `twoKeyErr`
(`keyTightErr_le_keyedBound`). -/
theorem ix_aggregation_consumer_sound_pcd_of_tight {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest} {idx : ℕ}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (L : IxVMLink kV sysV TV idx) (s₀ : Digest) :
    type_of% (ix_aggregation_consumer_sound_pcd hdecA hchkA hsA hdecV hchkV hsV L s₀) := by
  obtain ⟨hbytes, vA, hvA, vV, hvV, H⟩ :=
    ix_aggregation_consumer_sound_pcd_tight hdecA hchkA hsA hdecV hchkV hsV L s₀
  refine ⟨hbytes, vA, hvA, vV, hvV, ?_⟩
  intro preparedA preparedR argsOf childrenOf callsOf children calls b R hAgg hRec hPol Class κ hC
    A adv Q hQ root hcl NS
  have hNS : NS = fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV := rfl
  have hND : (twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes hvA hvV
      children calls).verifier.queries = R.verifier.queries := rfl
  refine (H preparedA preparedR argsOf childrenOf callsOf children calls b hAgg hRec hPol Class κ
    hC A adv Q hQ root hcl _ (loadBounded_twoKeyLoad _ _ hQ root)).trans
    (add_le_add (Finset.sum_le_sum fun i _ => ?_) le_rfl)
  cases i
  · simp only [twoKeyTightErr, twoKeyErr, vmKeyedErr, Bool.cond_false]
    refine keyTightErr_le_keyedBound ?_ (le_of_eq (by ring))
    simp only [nodeQueries] at *
    omega
  · simp only [twoKeyTightErr, twoKeyErr, Bool.cond_true]
    refine keyTightErr_le_keyedBound ?_ (le_of_eq (by ring))
    simp only [nodeQueries] at *
    omega

/-- **The loose formal headline from the tight one**: the statement of
`ix_aggregation_consumer_sound_pcd_formal`, from `ix_aggregation_consumer_sound_pcd_of_tight`. -/
theorem ix_aggregation_consumer_sound_pcd_formal_of_tight {vkA vkV : ByteArray} {kA kV : Key}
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
    type_of% (ix_aggregation_consumer_sound_pcd_formal hdecA hchkA hsA hdecV hb hex hk hsV hroots
      hTV hchkV s₀) := by
  obtain ⟨sysV', hsV', -, hrootV, -⟩ := deployed_family hdecV hchkV
  have eV : sysV' = sysV := Option.some.inj (hsV'.symm.trans hsV)
  subst sysV'
  have hc : kV.preprocessedCommit.isSome = true := by rw [hrootV]; rfl
  obtain ⟨-, ⟨L⟩⟩ := Ix.Cert.IxVMBridge.ixvmLink_formalKey_of_checks hb hex hk hsV hc hroots
  subst hTV
  exact ix_aggregation_consumer_sound_pcd_of_tight hdecA hchkA hsA hdecV hchkV hsV L s₀

end Ix.Cert.Aggr.RecursionPcdIxTight
