import Ix.Cert.Aggr.MultiStarkAggrPcd

set_option autoImplicit false
set_option exponentiation.threshold 300

/-! # The aggregator headline for the entry-gated tree (IX-2)

`MultiStarkAggrPcd` states its deployed headlines for `twoKeyRecSystem`, whose knowledge form
(`ChildKnowledgeAfter`) speaks of every aggregation-family node the verifier accepts, also of one
whose proof carries no `ix_aggr` entry claim. This file states the 123-bit headline for
`RecursionPcdDepth.twoKeyEntryRecSystem`, the same tree whose verifier also makes the entry-claim
check, for any aggregator program and any aggregation entry index:

* `deployed_entry_parametric_pcd_depth_bits_123`: the statement of
  `handwritten_aggr_parametric_pcd_depth_bits_123` and
  `fixed_ixvm_aggr_parametric_pcd_depth_bits_123` without their two program pins (which do not
  mention the tree: `aggregateProgram_ast_pinned`, `aggregateProgramWithIxvmKeyPure_ast_pinned`,
  `recursionProgram_ast_pinned`), with `twoKeyEntryRecSystem` in place of `twoKeyRecSystem`.

The hypothesis is the knowledge form of the entry-gated tree, which the knowledge form of
`twoKeyRecSystem` implies at the same errors (`RecursionPcdDepth.twoKeyEntry_childKnowledge`); the
event is acceptance of the root by the entry-gated verifier; the bound is unchanged, the check
reading no oracle (`RootKnowledgeAfterLoad.gate`). The theorem is not a corollary of the ungated
headline: its hypothesis is weaker, so it is proved from the same engine
(`parametric_aggr_pcd_depth_tight_core_capped_of`) and the same root error
(`twoKey_rootKnowledge_tight`, `twoKeyTightErr_sum_bits_123`). No existing declaration changes. -/

namespace Ix.Cert.Aggr.EntryGatedPcd

open Ix.Cert.Aggr
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdIx
open Ix.Cert.Aggr.RecursionPinnedTight Ix.Cert.Aggr.RecursionPcdIxTight
open Ix.Cert.Aggr.RecursionPcdDepth Ix.Cert.Aggr.RecursionPcdKinds
open Ix.Cert.Aggr.MultiStarkAggrPcd
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.Pinned
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
  Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.GoldilocksExt3
open Cryptix.CertiFRI.P3.TightBound
open Cryptix.CertiFRI.Stark (Profile System)

/-- **Arbitrary-depth 123-bit bound for the entry-gated tree, for any aggregator program.** On two
deployed imported pinned keys, for every aggregation entry index `idxA`, every aggregator program
`prog` and every leaf statement `Holds`: if the knowledge form holds of the entry-gated tree
`twoKeyEntryRecSystem … idxA …` with the program-parametric inner-node relation, then the
probability that the entry-gated verifier accepts the root while the tree fails at depth `d` is at
most `((NS + Q) + N + max (W true) (W false)) / 2^123 + ∑ k < d, κ k Q`, the bound of
`handwritten_aggr_parametric_pcd_depth_bits_123` and
`fixed_ixvm_aggr_parametric_pcd_depth_bits_123`. -/
theorem deployed_entry_parametric_pcd_depth_bits_123 {prog : Aiur.Modules.Program Fp}
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest) :
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kA).verifyBytesPinnedOf Cryptix.CertiFRI.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (proofMessagesBytes proofBytes) proofBytes = true) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (idxA : ℕ) (preparedA : Aiur.Modules.Prepared prog)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyEntryRecSystem (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          idxA hvA hvV children calls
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
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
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
  refine ⟨fun c p m h => (hcongA _ _ c _ p).symm.trans (verifyBatchBytes_pinnedOf hdecA hpinA h),
    ?_⟩
  obtain ⟨vA, hvA, vV, hvV, H⟩ := twoKey_rootKnowledge_tight proofMessagesBytes hwA hckA hksA hTA
    hmaA hblA hqnA hqpowA hcpowA hadmA hpinOkA hmainOkA hplainCA s₀ hwV hckV hksV hTV hmaV hblV
    hqnV hqpowV hcpowV hadmV hpinOkV hmainOkV hplainCV
  refine ⟨vA, hvA, vV, hvV, ?_⟩
  intro idxA preparedA argsOf execChildren children calls R Class Holds LeafValid κ hK hLeaf
    TreeFails d hNotFails A adv Q hQ root hcl W hW NS
  obtain ⟨Valid, ch, h1, h2, h3, hprob⟩ :=
    parametric_aggr_pcd_depth_tight_core_capped_of (R := R)
      ((H children calls).gate (aggrEntryGate kA kV idxA)) hK hLeaf TreeFails d hNotFails adv hQ
      root hcl hW
  have h123 := twoKeyTightErr_sum_bits_123 hdecA hchkA hsA hdecV hchkV hsV hvA hvV children calls
    Q W
  exact ⟨Valid, ch, h1, h2, h3, hprob.trans (add_le_add h123 le_rfl)⟩

/-- info: 'Ix.Cert.Aggr.EntryGatedPcd.deployed_entry_parametric_pcd_depth_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms deployed_entry_parametric_pcd_depth_bits_123

end Ix.Cert.Aggr.EntryGatedPcd
