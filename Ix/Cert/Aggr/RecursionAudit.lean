import Ix.Cert.Aggr.RecursionBytes
import Ix.Cert.Aggr.RecursionPinned
import Ix.Cert.Aggr.RecursionIx
import Ix.Cert.Aggr.RecursionDeployed
import Ix.Cert.Aggr.KeyCanonical
import Ix.Cert.Aggr.RecursionSim
import Ix.Cert.Aggr.RecursionConsumer
import Ix.Cert.Aggr.RecursionPcdIx
import Ix.Cert.Aggr.RecursionPcdIxTight
import Ix.Cert.Aggr.RecursionPcdDepth
import Ix.Cert.Aggr.RecursionChain

set_option pp.deepTerms true
set_option pp.maxSteps 100000000

set_option autoImplicit false

/-! # Recursion soundness audit surface (`Ix.Cert.Aggr.RecursionAudit`)

Pins the statement of the named recursion assumption (`InCircuitHashesAreOracleQueries`), the
statement of the composition theorem (`prob_tree_not_good_le`), the statement of an IxVM leaf
(`RecursionIx.LeafHolds`, CertiFRI's `BatchStatementHoldsFieldPlainBase`), and the axioms of the
theorems
of `Ix.Cert.Aggr.Recursion`, `RecursionBytes`, `RecursionKeys`, `RecursionPinned`,
`RecursionIx`, `RecursionDeployed`, `RecursionSim` and `RecursionConsumer`: `[propext, Classical.choice,
Quot.sound]` at most, no `sorry`, no custom axiom, no `native_decide`; and the signatures of the
headline theorems (`#check`) and of the consumer event and Props (`#print`).

The headline is `RecursionPcdIxTight.ix_aggregation_consumer_sound_pcd_tight` (CertiFRI's tight root
error; the loose `RecursionPcdIx.ix_aggregation_consumer_sound_pcd` follows from it), under the
recursive-composition assumption `ChildSoundAfter`; trees of any depth are
`RecursionPcdDepth.ix_aggregation_consumer_sound_pcd_depth` under `ChildKnowledgeAfter`, and the
aggregation crossing inside the compression pipeline is `RecursionChain.pipeline_consumer_sound`. The theorems that hypothesise `InCircuitHashesAreOracleQueries` (in
any form) are lemmas: that hypothesis fails for a circuit computing a concrete hash.
-/

/-- info: def Ix.Cert.Aggr.Recursion.InCircuitHashesAreOracleQueries : {X : Type} →
  {Y : X → Type} →
    [DecidableEq X] →
      {Node : Type} → [(x : X) → Fintype (Y x)] → Ix.Cert.Aggr.Recursion.RecSystem Y Node → (ℕ → ℝ) → Prop :=
fun {X} {Y} [DecidableEq X] {Node} [(x : X) → Fintype (Y x)] R δ =>
  ∀ (A : Type) (adv : CertiFri.Oracle.OracleComp Y A) (Q : ℕ),
    adv.QueryBound Q →
      ∀ (out : A → Node),
        CertiFri.Oracle.OracleComp.prob
            (fun r l =>
              Ix.Cert.Aggr.Recursion.Accepts R.verifier l (out r.1) ∧
                R.Good l (out r.1) ∧
                  ∃ c ∈ R.children l (out r.1), ¬Ix.Cert.Aggr.Recursion.CallsLogged (R.calls l (out r.1) c) l)
            (Ix.Cert.Aggr.Recursion.experiment R.verifier adv out) [] ≤
          δ Q -/
#guard_msgs (whitespace := lax) in #print Ix.Cert.Aggr.Recursion.InCircuitHashesAreOracleQueries

/-- info: @Ix.Cert.Aggr.Recursion.prob_tree_not_good_le : ∀ {X : Type} {Y : X → Type} [inst : DecidableEq X] {Node : Type}
  [inst_1 : (x : X) → Fintype (Y x)] [∀ (x : X), Nonempty (Y x)] [Inhabited Node]
  (R : Ix.Cert.Aggr.Recursion.RecSystem Y Node) {b : ℕ},
  Ix.Cert.Aggr.Recursion.CircuitVerifies R b →
    ∀ {κ δ : ℕ → ℝ},
      Ix.Cert.Aggr.Recursion.KnowledgeSound R.verifier R.Good κ →
        Ix.Cert.Aggr.Recursion.InCircuitHashesAreOracleQueries R δ →
          ∀ {A : Type} (adv : CertiFri.Oracle.OracleComp Y A) {Q : ℕ},
            adv.QueryBound Q →
              ∀ (root : A → Node) (d : ℕ),
                CertiFri.Oracle.OracleComp.prob
                    (fun r l =>
                      r.2 = true ∧
                        ∃ p,
                          p.length ≤ d ∧
                            ∃ n, Ix.Cert.Aggr.Recursion.nodeAt R.children l (root r.1) p = some n ∧ ¬R.Good l n)
                    (Ix.Cert.Aggr.Recursion.experiment R.verifier adv root) [] ≤
                  ↑(Ix.Cert.Aggr.Recursion.nodeBound b d) * (κ (Q + R.verifier.queries) + δ (Q + R.verifier.queries)) -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.Recursion.prob_tree_not_good_le

/-- info: 'Ix.Cert.Aggr.Recursion.prob_tree_not_good_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.prob_tree_not_good_le
/-- info: 'Ix.Cert.Aggr.Recursion.prob_tree_not_holds_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.prob_tree_not_holds_le
/-- info: 'Ix.Cert.Aggr.Recursion.prob_le_experiment_logged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.prob_le_experiment_logged
/-- info: 'Ix.Cert.Aggr.Recursion.exists_bad_of_not_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.exists_bad_of_not_good
/-- info: 'Ix.Cert.Aggr.Recursion.prob_logged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.prob_logged
/-- info: 'Ix.Cert.Aggr.Recursion.length_paths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.length_paths
/-- info: 'Ix.Cert.Aggr.Recursion.chain_tree_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.chain_tree_bound
/-- info: 'Ix.Cert.Aggr.Recursion.not_inCircuitHashesAreOracleQueries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.not_inCircuitHashesAreOracleQueries
/-- info: 'Ix.Cert.Aggr.Recursion.experiment_ofComputes' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.experiment_ofComputes
/-- info: 'Ix.Cert.Aggr.Recursion.accepts_ofComputes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.accepts_ofComputes

/-! ## Keys generated with the oracle, the two-key tree, and the Ix-level theorem -/

/-- info: 'Ix.Cert.Aggr.Recursion.prob_tree_not_good_le_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.prob_tree_not_good_le_after
/-- info: 'Ix.Cert.Aggr.Recursion.knowledgeSoundAfter_fixedNode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.knowledgeSoundAfter_fixedNode
/-- info: 'Ix.Cert.Aggr.RecursionPinned.keyedKnowledgeBound_v6_569' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionPinned.keyedKnowledgeBound_v6_569
/-- info: 'Ix.Cert.Aggr.RecursionPinned.knowledgeSoundAfter_keyed_v6_569' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionPinned.knowledgeSoundAfter_keyed_v6_569
/-- info: 'Ix.Cert.Aggr.RecursionPinned.twoKey_tree_not_good_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionPinned.twoKey_tree_not_good_le
/-- info: 'Ix.Cert.Aggr.RecursionPinned.vmKeyedBound_v6_569' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionPinned.vmKeyedBound_v6_569
/-- info: 'Ix.Cert.Aggr.RecursionPinned.ix_tree_not_good_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionPinned.ix_tree_not_good_le
/-- info: 'Ix.Cert.Aggr.RecursionIx.circuitVerifies_of_aggregateSourceRefines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionIx.circuitVerifies_of_aggregateSourceRefines
section LeafStatement

open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionIx
open CertiFri.Exec.Stark CertiFri.P3 CertiFri.P3.ByteLinkPinned CertiFri.P3.Wire
open CertiFri.Stark (System)

/-- The statement of an IxVM leaf is CertiFRI's plain field statement with base-field tables. -/
example (kV : Key) (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks)
    (n : ByteNode) :
    LeafHolds kV sysV TV n =
      BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sysV TV Goldilocks.toZMod
        (Ix.Cert.MultiStark.Pinned.aiurProfile kV).bounds (pinnedBatchOf n.2.2).batch.preamble :=
  rfl

end LeafStatement

/-- info: 'Ix.Cert.Aggr.RecursionIx.leafHolds_of_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionIx.leafHolds_of_good
/-- info: 'Ix.Cert.Aggr.RecursionIx.checked_hyps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionIx.checked_hyps
/-- info: 'Ix.Cert.Aggr.RecursionIx.ix_aggregation_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionIx.ix_aggregation_sound
/-- info: 'Ix.Cert.Aggr.Recursion.prob_tree_not_good_le_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.prob_tree_not_good_le_sim
/-- info: 'Ix.Cert.Aggr.Recursion.prob_tree_not_good_le_sim_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.prob_tree_not_good_le_sim_after
/-- info: 'Ix.Cert.Aggr.Recursion.knowledgeSound_of_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.knowledgeSound_of_sim

/-! ## The deployed key bytes -/

/-- info: 'Ix.Cert.Aggr.RecursionDeployed.keyChecksPinnedImported_false_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionDeployed.keyChecksPinnedImported_false_false
/-- info: 'Ix.Cert.Aggr.RecursionDeployed.keyChecksPinnedImported_of_ixVerify' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionDeployed.keyChecksPinnedImported_of_ixVerify
/-- info: 'Ix.Cert.Aggr.RecursionDeployed.deployed_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionDeployed.deployed_family
/-- info: 'Ix.Cert.Aggr.RecursionDeployed.twoKeySetup_keyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionDeployed.twoKeySetup_keyed
/-- info: 'Ix.Cert.Aggr.RecursionDeployed.ix_aggregation_sound_deployed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionDeployed.ix_aggregation_sound_deployed

/-! ## The key decoder is canonical -/

/-- info: 'CertiFri.P3.Wire.encodeKey_of_decodeKey' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CertiFri.P3.Wire.encodeKey_of_decodeKey
/-- info: 'CertiFri.P3.Wire.decodeKey_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms CertiFri.P3.Wire.decodeKey_injective
/-- info: 'Ix.Cert.Aggr.KeyCanonical.vk_eq_encodeKey_keyWith' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.KeyCanonical.vk_eq_encodeKey_keyWith

/-! ## The IxVM consumer statement at every leaf -/

/-- info: 'Ix.Cert.Aggr.RecursionConsumer.nodeAt_snoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionConsumer.nodeAt_snoc
/-- info: 'Ix.Cert.Aggr.RecursionConsumer.leafFacts_of_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionConsumer.leafFacts_of_accepted
/-- info: 'Ix.Cert.Aggr.RecursionConsumer.exists_bad_of_consumerFails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionConsumer.exists_bad_of_consumerFails
/-- info: 'Ix.Cert.Aggr.RecursionConsumer.ix_aggregation_consumer_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionConsumer.ix_aggregation_consumer_sound
/-- info: 'Ix.Cert.Aggr.RecursionConsumer.ix_aggregation_consumer_sound_sim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionConsumer.ix_aggregation_consumer_sound_sim

/-! ## Signatures of the headline theorems -/

/-- info: @Ix.Cert.Aggr.RecursionIx.ix_aggregation_sound : ∀ {kA kV : CertiFri.P3.Wire.Key}
  {sysA sysV : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {TA TV : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  Ix.Cert.MultiStark.Pinned.keyOk kA = true →
    (Ix.Cert.MultiStark.Pinned.aiurProfile kA).keyChecksPinned CertiFri.Stark.Preset.binary kA TA false true = true →
      (Ix.Cert.MultiStark.Pinned.templateKey kA).toPinnedSystem = some sysA →
        Ix.Cert.MultiStark.Pinned.keyOk kV = true →
          (Ix.Cert.MultiStark.Pinned.aiurProfile kV).keyChecksPinned CertiFri.Stark.Preset.binary kV TV false true =
              true →
            (Ix.Cert.MultiStark.Pinned.templateKey kV).toPinnedSystem = some sysV →
              ∀ (s₀ : CertiFri.P3.Digest),
                MultiStark.aggregateDigest = Ix.Cert.Aggr.pinnedAggregateDigest ∧
                  (∀ (d : CertiFri.P3.Digest) (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option ℕ),
                      Ix.Cert.MultiStark.verifyBatchBytes
                            (CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith kA d)) claimsBytes
                            proofBytes maxLogDeg? =
                          true →
                        (Ix.Cert.MultiStark.Pinned.aiurProfile kA).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest
                            (CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith kA d)) claimsBytes
                            (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes =
                          true) ∧
                    (∀ (d : CertiFri.P3.Digest) (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option ℕ),
                        Ix.Cert.MultiStark.verifyBatchBytes
                              (CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith kV d)) claimsBytes
                              proofBytes maxLogDeg? =
                            true →
                          (Ix.Cert.MultiStark.Pinned.aiurProfile kV).verifyBytesPinnedOf
                              CertiFri.P3.Encoding.keyedDigest
                              (CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith kV d)) claimsBytes
                              (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes =
                            true) ∧
                      ∃ vA,
                        ∃ (hvA :
                          CertiFri.P3.ByteLink.ComputesByteVerifier
                            (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kA) kA
                              sysA TA)
                            (Ix.Cert.Aggr.RecursionPinned.nodeQueries (Ix.Cert.MultiStark.Pinned.aiurProfile kA) sysA
                              TA)
                            vA),
                          ∃ vV,
                            ∃ (hvV :
                              CertiFri.P3.ByteLink.ComputesByteVerifier
                                (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                                  kV sysV TV)
                                (Ix.Cert.Aggr.RecursionPinned.nodeQueries (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                                  sysV TV)
                                vV),
                              ∀ (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
                                (preparedR : Aiur.Modules.Prepared MultiStark.recursionProgram)
                                (argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp))
                                (childrenOf :
                                  List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
                                    List Ix.Cert.Aggr.Recursion.ByteNode)
                                (callsOf :
                                  List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
                                    Ix.Cert.Aggr.Recursion.ByteNode →
                                      CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns)
                                (children :
                                  CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns →
                                    Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode)
                                (calls :
                                  CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns →
                                    Ix.Cert.Aggr.Recursion.ByteNode →
                                      Ix.Cert.Aggr.Recursion.ByteNode →
                                        CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns)
                                (b : ℕ),
                                have R :=
                                  Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem
                                    (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                    (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
                                    Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV children calls;
                                Ix.Cert.Aggr.RecursionIx.AggregateSourceRefines preparedA preparedR
                                    (Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV) R argsOf childrenOf callsOf b →
                                  Ix.Cert.MultiStarkRefinement.RecursionSourceSound preparedR →
                                    ∀ (δ : ℕ → ℝ),
                                      Ix.Cert.Aggr.Recursion.InCircuitHashesAreOracleQueriesAfter
                                          (Ix.Cert.Aggr.RecursionPinned.twoKeySetup sysA TA sysV TV) R δ →
                                        ∀ (A : Type)
                                          (adv :
                                            CertiFri.P3.Digest × CertiFri.P3.Digest →
                                              CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                          (Q : ℕ),
                                          (∀ (k : CertiFri.P3.Digest × CertiFri.P3.Digest), (adv k).QueryBound Q) →
                                            ∀
                                              (root :
                                                (CertiFri.P3.Digest × CertiFri.P3.Digest) × A →
                                                  Ix.Cert.Aggr.Recursion.ByteNode)
                                              (d : ℕ),
                                              have NS :=
                                                CertiFri.Exec.Stark.fixedRootQueries
                                                    CertiFri.P3.GoldilocksExt3.starkModel sysA TA +
                                                  CertiFri.Exec.Stark.fixedRootQueries
                                                    CertiFri.P3.GoldilocksExt3.starkModel sysV TV;
                                              CertiFri.Oracle.OracleComp.prob
                                                  (fun r l =>
                                                    r.2 = true ∧
                                                      ∃ p,
                                                        p.length ≤ d ∧
                                                          ∃ n,
                                                            Ix.Cert.Aggr.Recursion.nodeAt R.children l (root r.1) p =
                                                                some n ∧
                                                              Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV n ∧
                                                                ¬Ix.Cert.Aggr.RecursionIx.LeafHolds kV sysV TV n)
                                                  (Ix.Cert.Aggr.Recursion.experiment R.verifier
                                                    (Ix.Cert.Aggr.Recursion.afterSetup
                                                      (Ix.Cert.Aggr.RecursionPinned.twoKeySetup sysA TA sysV TV) adv)
                                                    root)
                                                  [] ≤
                                                ↑(Ix.Cert.Aggr.Recursion.nodeBound b d) *
                                                  (∑ i,
                                                      Ix.Cert.Aggr.RecursionPinned.twoKeyErr
                                                        (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                                        (Ix.Cert.MultiStark.Pinned.aiurProfile kV) sysA sysV TA TV
                                                        (Ix.Cert.Aggr.RecursionPinned.vmKeyedErr
                                                          (Ix.Cert.MultiStark.Pinned.aiurProfile kV) sysA sysV TA TV)
                                                        i (NS + (NS + (Q + R.verifier.queries) + R.verifier.queries)) +
                                                    δ (NS + (Q + R.verifier.queries))) -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionIx.ix_aggregation_sound
/-- info: @Ix.Cert.Aggr.RecursionDeployed.ix_aggregation_sound_deployed : ∀ {vkA vkV : ByteArray} {kA kV : CertiFri.P3.Wire.Key}
  {TA TV : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
  CertiFri.P3.Wire.decodeKey vkA = some kA →
    (Ix.Cert.MultiStark.Pinned.aiurProfile kA).keyChecksPinnedImported CertiFri.Stark.Preset.binary vkA TA false true =
        true →
      CertiFri.P3.Wire.decodeKey vkV = some kV →
        (Ix.Cert.MultiStark.Pinned.aiurProfile kV).keyChecksPinnedImported CertiFri.Stark.Preset.binary vkV TV false
              true =
            true →
          ∀ (s₀ : CertiFri.P3.Digest),
            ∃ sysA sysV,
              kA.toPinnedSystem = some sysA ∧
                kV.toPinnedSystem = some sysV ∧
                  kA.params.stage1Pinning = true ∧
                    kV.params.stage1Pinning = true ∧
                      CertiFri.P3.ByteLinkPinnedFixed.keyWith kA (CertiFri.P3.FixedKeygen.fixedRoot sysA TA) = kA ∧
                        CertiFri.P3.ByteLinkPinnedFixed.keyWith kV (CertiFri.P3.FixedKeygen.fixedRoot sysV TV) = kV ∧
                          (Ix.Cert.MultiStark.Pinned.aiurProfile kA).keyChecksPinned CertiFri.Stark.Preset.binary kA TA
                                false true =
                              true ∧
                            (Ix.Cert.MultiStark.Pinned.aiurProfile kV).keyChecksPinned CertiFri.Stark.Preset.binary kV
                                  TV false true =
                                true ∧
                              (Ix.Cert.MultiStark.Pinned.templateKey kA).toPinnedSystem =
                                  some (sysA.withFixedCommit default) ∧
                                (Ix.Cert.MultiStark.Pinned.templateKey kV).toPinnedSystem =
                                    some (sysV.withFixedCommit default) ∧
                                  (∀ (k : CertiFri.P3.Digest × CertiFri.P3.Digest)
                                      (s : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns),
                                      (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA
                                              (sysV.withFixedCommit default) TV).Outcome
                                          [] k s →
                                        (∀ (x : CertiFri.P3.DomainSep.KeyedInput)
                                            (y : CertiFri.P3.ByteOracle.ByteAns x),
                                            List.dlookup x s = some y → CertiFri.P3.Encoding.keyedDigest x = y) →
                                          CertiFri.P3.ByteLinkPinnedFixed.keyWith kA k.1 = kA ∧
                                            CertiFri.P3.ByteLinkPinnedFixed.keyWith kV k.2 = kV) ∧
                                    MultiStark.aggregateDigest = Ix.Cert.Aggr.pinnedAggregateDigest ∧
                                      (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option ℕ),
                                          Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? =
                                              true →
                                            (Ix.Cert.MultiStark.Pinned.aiurProfile kA).verifyBytesPinnedOf
                                                CertiFri.P3.Encoding.keyedDigest (CertiFri.P3.Wire.encodeKey kA)
                                                claimsBytes (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes)
                                                proofBytes =
                                              true) ∧
                                        (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option ℕ),
                                            Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? =
                                                true →
                                              (Ix.Cert.MultiStark.Pinned.aiurProfile kV).verifyBytesPinnedOf
                                                  CertiFri.P3.Encoding.keyedDigest (CertiFri.P3.Wire.encodeKey kV)
                                                  claimsBytes (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes)
                                                  proofBytes =
                                                true) ∧
                                          ∃ vA,
                                            ∃ (hvA :
                                              CertiFri.P3.ByteLink.ComputesByteVerifier
                                                (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf
                                                  (Ix.Cert.MultiStark.Pinned.aiurProfile kA) kA
                                                  (sysA.withFixedCommit default) TA)
                                                (Ix.Cert.Aggr.RecursionPinned.nodeQueries
                                                  (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                                  (sysA.withFixedCommit default) TA)
                                                vA),
                                              ∃ vV,
                                                ∃ (hvV :
                                                  CertiFri.P3.ByteLink.ComputesByteVerifier
                                                    (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf
                                                      (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV
                                                      (sysV.withFixedCommit default) TV)
                                                    (Ix.Cert.Aggr.RecursionPinned.nodeQueries
                                                      (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                                                      (sysV.withFixedCommit default) TV)
                                                    vV),
                                                  ∀ (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
                                                    (preparedR : Aiur.Modules.Prepared MultiStark.recursionProgram)
                                                    (argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp))
                                                    (childrenOf :
                                                      List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
                                                        List Ix.Cert.Aggr.Recursion.ByteNode)
                                                    (callsOf :
                                                      List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
                                                        Ix.Cert.Aggr.Recursion.ByteNode →
                                                          CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns)
                                                    (children :
                                                      CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns →
                                                        Ix.Cert.Aggr.Recursion.ByteNode →
                                                          List Ix.Cert.Aggr.Recursion.ByteNode)
                                                    (calls :
                                                      CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns →
                                                        Ix.Cert.Aggr.Recursion.ByteNode →
                                                          Ix.Cert.Aggr.Recursion.ByteNode →
                                                            CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns)
                                                    (b : ℕ),
                                                    have R :=
                                                      Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem
                                                        (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                                        (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
                                                        Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV children
                                                        calls;
                                                    Ix.Cert.Aggr.RecursionIx.AggregateSourceRefines preparedA preparedR
                                                        (Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV) R argsOf childrenOf
                                                        callsOf b →
                                                      Ix.Cert.MultiStarkRefinement.RecursionSourceSound preparedR →
                                                        ∀ (δ : ℕ → ℝ),
                                                          Ix.Cert.Aggr.Recursion.InCircuitHashesAreOracleQueriesAfter
                                                              (Ix.Cert.Aggr.RecursionPinned.twoKeySetup
                                                                (sysA.withFixedCommit default) TA
                                                                (sysV.withFixedCommit default) TV)
                                                              R δ →
                                                            ∀ (A : Type)
                                                              (adv :
                                                                CertiFri.P3.Digest × CertiFri.P3.Digest →
                                                                  CertiFri.Oracle.OracleComp
                                                                    CertiFri.P3.ByteOracle.ByteAns A)
                                                              (Q : ℕ),
                                                              (∀ (k : CertiFri.P3.Digest × CertiFri.P3.Digest),
                                                                  (adv k).QueryBound Q) →
                                                                ∀
                                                                  (root :
                                                                    (CertiFri.P3.Digest × CertiFri.P3.Digest) × A →
                                                                      Ix.Cert.Aggr.Recursion.ByteNode)
                                                                  (d : ℕ),
                                                                  have NS :=
                                                                    CertiFri.Exec.Stark.fixedRootQueries
                                                                        CertiFri.P3.GoldilocksExt3.starkModel
                                                                        (sysA.withFixedCommit default) TA +
                                                                      CertiFri.Exec.Stark.fixedRootQueries
                                                                        CertiFri.P3.GoldilocksExt3.starkModel
                                                                        (sysV.withFixedCommit default) TV;
                                                                  CertiFri.Oracle.OracleComp.prob
                                                                      (fun r l =>
                                                                        r.2 = true ∧
                                                                          ∃ p,
                                                                            p.length ≤ d ∧
                                                                              ∃ n,
                                                                                Ix.Cert.Aggr.Recursion.nodeAt R.children
                                                                                      l (root r.1) p =
                                                                                    some n ∧
                                                                                  Ix.Cert.Aggr.RecursionIx.IsVmNode kA
                                                                                      kV n ∧
                                                                                    ¬Ix.Cert.Aggr.RecursionIx.LeafHolds
                                                                                        kV
                                                                                        (sysV.withFixedCommit default)
                                                                                        TV n)
                                                                      (Ix.Cert.Aggr.Recursion.experiment R.verifier
                                                                        (Ix.Cert.Aggr.Recursion.afterSetup
                                                                          (Ix.Cert.Aggr.RecursionPinned.twoKeySetup
                                                                            (sysA.withFixedCommit default) TA
                                                                            (sysV.withFixedCommit default) TV)
                                                                          adv)
                                                                        root)
                                                                      [] ≤
                                                                    ↑(Ix.Cert.Aggr.Recursion.nodeBound b d) *
                                                                      (∑ i,
                                                                          Ix.Cert.Aggr.RecursionPinned.twoKeyErr
                                                                            (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                                                            (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                                                                            (sysA.withFixedCommit default)
                                                                            (sysV.withFixedCommit default) TA TV
                                                                            (Ix.Cert.Aggr.RecursionPinned.vmKeyedErr
                                                                              (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                                                                              (sysA.withFixedCommit default)
                                                                              (sysV.withFixedCommit default) TA TV)
                                                                            i
                                                                            (NS +
                                                                              (NS + (Q + R.verifier.queries) +
                                                                                R.verifier.queries)) +
                                                                        δ (NS + (Q + R.verifier.queries))) -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionDeployed.ix_aggregation_sound_deployed
/-- info: @Ix.Cert.Aggr.RecursionDeployed.keyChecksPinnedImported_of_ixVerify : ∀
  {vk claimsBytes proofBytes sourceBytes : ByteArray} {key : CertiFri.P3.Wire.Key},
  CertiFri.P3.Wire.decodeKey vk = some key →
    Ix.Cert.MultiStark.Pinned.ixVerifyAccepts vk claimsBytes proofBytes = true →
      Ix.Cert.MultiStark.FixedTables.programKeyCheck vk sourceBytes = true →
        Ix.Cert.MultiStark.Pinned.noFixedOk key = false →
          ∃ sys src,
            Ix.Cert.MultiStark.FixedTables.Source.ofBytes sourceBytes = some src ∧
              key.toPinnedSystem = some sys ∧
                (Ix.Cert.MultiStark.Pinned.aiurProfile key).keyChecksPinnedImported CertiFri.Stark.Preset.binary vk
                    (Ix.Cert.MultiStark.FixedTables.fixedTrace sys src.fixedTables) false true =
                  true -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionDeployed.keyChecksPinnedImported_of_ixVerify
/-- info: @Ix.Cert.Aggr.Recursion.prob_tree_not_good_le_sim_after : ∀ {X : Type} {Y : X → Type} [inst : DecidableEq X]
  {Node : Type} [inst_1 : (x : X) → Fintype (Y x)] (R : Ix.Cert.Aggr.Recursion.RecSystem Y Node) {b : ℕ},
  Ix.Cert.Aggr.Recursion.CircuitVerifies R b →
    ∀ {K : Type} (setup : CertiFri.Oracle.OracleComp Y K) {κ δ : ℕ → ℝ},
      Ix.Cert.Aggr.Recursion.KnowledgeSoundSimAfter setup R.verifier R.Good κ →
        Ix.Cert.Aggr.Recursion.InCircuitHashesAreOracleQueriesSimAfter setup R δ →
          ∀ {A : Type} (adv : K → CertiFri.Oracle.OracleComp Y A) {Q : ℕ},
            (∀ (k : K), (adv k).QueryBound Q) →
              ∀ (root : K × A → Node),
                CertiFri.Oracle.OracleComp.prob
                    (fun r l =>
                      r.2 = true ∧
                        ∃ p n, Ix.Cert.Aggr.Recursion.nodeAt R.children l (root r.1) p = some n ∧ ¬R.Good l n)
                    (Ix.Cert.Aggr.Recursion.experiment R.verifier (Ix.Cert.Aggr.Recursion.afterSetup setup adv) root)
                    [] ≤
                  κ (Q + R.verifier.queries) + δ (Q + R.verifier.queries) -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.Recursion.prob_tree_not_good_le_sim_after
/-- info: @Ix.Cert.Aggr.RecursionConsumer.ix_aggregation_consumer_sound : ∀ {vkA vkV : ByteArray} {kA kV : CertiFri.P3.Wire.Key}
  {TA TV : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks}
  {sysA sysV : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest} {idx : ℕ},
  CertiFri.P3.Wire.decodeKey vkA = some kA →
    (Ix.Cert.MultiStark.Pinned.aiurProfile kA).keyChecksPinnedImported CertiFri.Stark.Preset.binary vkA TA false true =
        true →
      kA.toPinnedSystem = some sysA →
        CertiFri.P3.Wire.decodeKey vkV = some kV →
          (Ix.Cert.MultiStark.Pinned.aiurProfile kV).keyChecksPinnedImported CertiFri.Stark.Preset.binary vkV TV false
                true =
              true →
            kV.toPinnedSystem = some sysV →
              ∀ (L : Ix.Cert.IxVMBridge.IxVMLink kV sysV TV idx) (s₀ : CertiFri.P3.Digest),
                (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option ℕ),
                    Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
                      (Ix.Cert.MultiStark.Pinned.aiurProfile kA).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest
                          (CertiFri.P3.Wire.encodeKey kA) claimsBytes
                          (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes =
                        true) ∧
                  ∃ vA,
                    ∃ (hvA :
                      CertiFri.P3.ByteLink.ComputesByteVerifier
                        (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kA) kA
                          (sysA.withFixedCommit default) TA)
                        (Ix.Cert.Aggr.RecursionPinned.nodeQueries (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                          (sysA.withFixedCommit default) TA)
                        vA),
                      ∃ vV,
                        ∃ (hvV :
                          CertiFri.P3.ByteLink.ComputesByteVerifier
                            (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV
                              (sysV.withFixedCommit default) TV)
                            (Ix.Cert.Aggr.RecursionPinned.nodeQueries (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                              (sysV.withFixedCommit default) TV)
                            vV),
                          ∀ (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
                            (preparedR : Aiur.Modules.Prepared MultiStark.recursionProgram)
                            (argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp))
                            (childrenOf :
                              List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
                                List Ix.Cert.Aggr.Recursion.ByteNode)
                            (callsOf :
                              List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
                                Ix.Cert.Aggr.Recursion.ByteNode → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns)
                            (children :
                              CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns →
                                Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode)
                            (calls :
                              CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns →
                                Ix.Cert.Aggr.Recursion.ByteNode →
                                  Ix.Cert.Aggr.Recursion.ByteNode → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns)
                            (b : ℕ),
                            have R :=
                              Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
                                Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV children calls;
                            Ix.Cert.Aggr.RecursionIx.AggregateSourceRefines preparedA preparedR
                                (Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV) R argsOf childrenOf callsOf b →
                              Ix.Cert.MultiStarkRefinement.RecursionSourceSound preparedR →
                                Ix.Cert.Aggr.RecursionConsumer.ChildPolicyRefines preparedR kA kV R →
                                  ∀ (δ : ℕ → ℝ),
                                    Ix.Cert.Aggr.Recursion.InCircuitHashesAreOracleQueriesAfter
                                        (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA
                                          (sysV.withFixedCommit default) TV)
                                        R δ →
                                      ∀ (A : Type)
                                        (adv :
                                          CertiFri.P3.Digest × CertiFri.P3.Digest →
                                            CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                        (Q : ℕ),
                                        (∀ (k : CertiFri.P3.Digest × CertiFri.P3.Digest), (adv k).QueryBound Q) →
                                          ∀
                                            (root :
                                              (CertiFri.P3.Digest × CertiFri.P3.Digest) × A →
                                                Ix.Cert.Aggr.Recursion.ByteNode)
                                            (d : ℕ),
                                            have NS :=
                                              CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel
                                                  (sysA.withFixedCommit default) TA +
                                                CertiFri.Exec.Stark.fixedRootQueries
                                                  CertiFri.P3.GoldilocksExt3.starkModel (sysV.withFixedCommit default)
                                                  TV;
                                            CertiFri.Oracle.OracleComp.prob
                                                (fun r l =>
                                                  r.2 = true ∧
                                                    Ix.Cert.Aggr.RecursionConsumer.ConsumerFails kA kV idx R.children
                                                      (root r.1) d l)
                                                (Ix.Cert.Aggr.Recursion.experiment R.verifier
                                                  (Ix.Cert.Aggr.Recursion.afterSetup
                                                    (Ix.Cert.Aggr.RecursionPinned.twoKeySetup
                                                      (sysA.withFixedCommit default) TA (sysV.withFixedCommit default)
                                                      TV)
                                                    adv)
                                                  root)
                                                [] ≤
                                              ↑(Ix.Cert.Aggr.Recursion.nodeBound b d) *
                                                (∑ i,
                                                    Ix.Cert.Aggr.RecursionPinned.twoKeyErr
                                                      (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                                      (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                                                      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA
                                                      TV
                                                      (Ix.Cert.Aggr.RecursionPinned.vmKeyedErr
                                                        (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                                                        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA
                                                        TV)
                                                      i (NS + (NS + (Q + R.verifier.queries) + R.verifier.queries)) +
                                                  δ (NS + (Q + R.verifier.queries))) -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionConsumer.ix_aggregation_consumer_sound
/-- info: @Ix.Cert.Aggr.RecursionConsumer.ix_aggregation_consumer_sound_sim : ∀ {vkV : ByteArray} {kA kV : CertiFri.P3.Wire.Key}
  {TA TV : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks}
  {sysA sysV : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest} {idx : ℕ},
  CertiFri.P3.Wire.decodeKey vkV = some kV →
    (Ix.Cert.MultiStark.Pinned.aiurProfile kV).keyChecksPinnedImported CertiFri.Stark.Preset.binary vkV TV false true =
        true →
      kV.toPinnedSystem = some sysV →
        ∀ (L : Ix.Cert.IxVMBridge.IxVMLink kV sysV TV idx) {NA NV : ℕ}
          {vA vV :
            CertiFri.P3.Digest × CertiFri.P3.Wire.PinnedBatch →
              CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns Bool}
          (hvA :
            CertiFri.P3.ByteLink.ComputesByteVerifier
              (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kA) kA
                (sysA.withFixedCommit default) TA)
              NA vA)
          (hvV :
            CertiFri.P3.ByteLink.ComputesByteVerifier
              (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV
                (sysV.withFixedCommit default) TV)
              NV vV)
          (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
          (preparedR : Aiur.Modules.Prepared MultiStark.recursionProgram)
          (argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp))
          (childrenOf :
            List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode)
          (callsOf :
            List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
              Ix.Cert.Aggr.Recursion.ByteNode → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns)
          (children :
            CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns →
              Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode)
          (calls :
            CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns →
              Ix.Cert.Aggr.Recursion.ByteNode →
                Ix.Cert.Aggr.Recursion.ByteNode → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns)
          (b : ℕ),
          Ix.Cert.Aggr.RecursionIx.AggregateSourceRefines preparedA preparedR
              (Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV)
              (Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV
                children calls)
              argsOf childrenOf callsOf b →
            Ix.Cert.MultiStarkRefinement.RecursionSourceSound preparedR →
              Ix.Cert.Aggr.RecursionConsumer.ChildPolicyRefines preparedR kA kV
                  (Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                    (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA
                    hvV children calls) →
                ∀ {κ δ : ℕ → ℝ},
                  Ix.Cert.Aggr.Recursion.KnowledgeSoundSimAfter
                      (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA
                        (sysV.withFixedCommit default) TV)
                      (Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                          (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV Ix.Cert.MultiStark.Pinned.proofMessagesBytes
                          hvA hvV children calls).verifier
                      (Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                          (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV Ix.Cert.MultiStark.Pinned.proofMessagesBytes
                          hvA hvV children calls).Good
                      κ →
                    Ix.Cert.Aggr.Recursion.InCircuitHashesAreOracleQueriesSimAfter
                        (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA
                          (sysV.withFixedCommit default) TV)
                        (Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                          (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV Ix.Cert.MultiStark.Pinned.proofMessagesBytes
                          hvA hvV children calls)
                        δ →
                      ∀ {A : Type}
                        (adv :
                          CertiFri.P3.Digest × CertiFri.P3.Digest →
                            CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                        {Q : ℕ},
                        (∀ (k : CertiFri.P3.Digest × CertiFri.P3.Digest), (adv k).QueryBound Q) →
                          ∀ (root : (CertiFri.P3.Digest × CertiFri.P3.Digest) × A → Ix.Cert.Aggr.Recursion.ByteNode)
                            (d : ℕ),
                            have R :=
                              Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
                                Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV children calls;
                            CertiFri.Oracle.OracleComp.prob
                                (fun r l =>
                                  r.2 = true ∧
                                    Ix.Cert.Aggr.RecursionConsumer.ConsumerFails kA kV idx R.children (root r.1) d l)
                                (Ix.Cert.Aggr.Recursion.experiment R.verifier
                                  (Ix.Cert.Aggr.Recursion.afterSetup
                                    (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA
                                      (sysV.withFixedCommit default) TV)
                                    adv)
                                  root)
                                [] ≤
                              κ (Q + R.verifier.queries) + δ (Q + R.verifier.queries) -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionConsumer.ix_aggregation_consumer_sound_sim
/-- info: def Ix.Cert.Aggr.RecursionConsumer.ConsumerFails : CertiFri.P3.Wire.Key →
  CertiFri.P3.Wire.Key →
    ℕ →
      (CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns →
          Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode) →
        Ix.Cert.Aggr.Recursion.ByteNode → ℕ → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns → Prop :=
fun kA kV idx children n₀ d l =>
  (∃ p n dd,
      p ≠ [] ∧
        p.length ≤ d ∧
          Ix.Cert.Aggr.Recursion.nodeAt children l n₀ p = some n ∧
            Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV n ∧
              Ix.Cert.IxVMBridge.ClaimsFor idx dd n.2.1 ∧ ¬Ix.Cert.Aggr.RecursionConsumer.ConsumerHolds dd) ∨
    ∃ pB pA nB nA dB dA,
      pB ≠ [] ∧
        pB.length ≤ d ∧
          Ix.Cert.Aggr.Recursion.nodeAt children l n₀ pB = some nB ∧
            Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV nB ∧
              Ix.Cert.IxVMBridge.ClaimsFor idx dB nB.2.1 ∧
                pA ≠ [] ∧
                  pA.length ≤ d ∧
                    Ix.Cert.Aggr.Recursion.nodeAt children l n₀ pA = some nA ∧
                      Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV nA ∧
                        Ix.Cert.IxVMBridge.ClaimsFor idx dA nA.2.1 ∧ ¬Ix.Cert.IxVMBridge.Consumer2 dA dB -/
#guard_msgs (whitespace := lax) in #print Ix.Cert.Aggr.RecursionConsumer.ConsumerFails
/-- info: def Ix.Cert.Aggr.RecursionConsumer.ChildPolicyRefines : Aiur.Modules.Prepared MultiStark.recursionProgram →
  CertiFri.P3.Wire.Key →
    CertiFri.P3.Wire.Key →
      Ix.Cert.Aggr.Recursion.RecSystem CertiFri.P3.ByteOracle.ByteAns Ix.Cert.Aggr.Recursion.ByteNode → Prop :=
fun preparedR kA kV R =>
  Ix.Cert.MultiStarkRefinement.RecursionSourceSound preparedR →
    ∀ (l : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns) (n : Ix.Cert.Aggr.Recursion.ByteNode),
      Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n →
        R.Good l n →
          ∀ c ∈ R.children l n,
            Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV c →
              Ix.Cert.MultiStark.Pinned.batchPolicyOk kV (Ix.Cert.MultiStark.Pinned.proofMessagesBytes c.2.2) c.2.2 =
                true -/
#guard_msgs (whitespace := lax) in #print Ix.Cert.Aggr.RecursionConsumer.ChildPolicyRefines
/-- info: def Ix.Cert.Aggr.RecursionConsumer.ConsumerHolds : Ix.Cert.IxVMBridge.Digest8 → Prop :=
fun d =>
  ∀ (P : List (Aiur.Generic.SourceSemantics.Call IxVM.F) → Ix.Cert.IxVMBridge.Digest8 → Prop),
    IxVM.Refinement.CircuitSound P →
      ∃ value heap calls,
        Aiur.Generic.SourceSemantics.ObsFn IxVM.source.world IxVM.Refinement.verifyClaim [IxVM.Refinement.digestValue d]
            [] value heap calls ∧
          P calls d -/
#guard_msgs (whitespace := lax) in #print Ix.Cert.Aggr.RecursionConsumer.ConsumerHolds
/-- info: @Ix.Cert.Aggr.RecursionConsumer.ix_aggregation_consumer_sound_formal : ∀ {vkA vkV : ByteArray}
  {kA kV : CertiFri.P3.Wire.Key} {TA : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks}
  {sysA sysV : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest} {groups : List (String × List String)}
  {id : String → Except String ℕ} {cert : IxVM.CompiledCert id} {ex : Aiur.Execution.Export IxVM.F},
  CertiFri.P3.Wire.decodeKey vkA = some kA →
    (Ix.Cert.MultiStark.Pinned.aiurProfile kA).keyChecksPinnedImported CertiFri.Stark.Preset.binary vkA TA false true =
        true →
      kA.toPinnedSystem = some sysA →
        CertiFri.P3.Wire.decodeKey vkV = some kV →
          Ix.Cert.MultiStark.FormalKey.buildExported groups = Except.ok ⟨id, cert⟩ →
            IxVM.source.exportExecution [IxVM.entry] = Except.ok ex →
              Ix.Cert.MultiStark.FormalKey.formalKeyOfCert cert ex = Except.ok kV →
                kV.toPinnedSystem = some sysV →
                  Ix.Cert.IxVMBridge.rootChecksB cert
                        (Ix.Cert.MultiStark.FormalKey.callableIndexOf
                          (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex))
                        Ix.Cert.MultiStark.FormalKey.entryIndex =
                      true →
                    ∀ {TV : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
                      TV =
                          Ix.Cert.MultiStark.FixedTables.fixedTrace sysV
                            (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val
                                (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex)).fixedTables →
                        (Ix.Cert.MultiStark.Pinned.aiurProfile kV).keyChecksPinnedImported CertiFri.Stark.Preset.binary
                              vkV TV false true =
                            true →
                          ∀ (s₀ : CertiFri.P3.Digest),
                            (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option ℕ),
                                Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
                                  (Ix.Cert.MultiStark.Pinned.aiurProfile kA).verifyBytesPinnedOf
                                      CertiFri.P3.Encoding.keyedDigest (CertiFri.P3.Wire.encodeKey kA) claimsBytes
                                      (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes =
                                    true) ∧
                              ∃ vA,
                                ∃ (hvA :
                                  CertiFri.P3.ByteLink.ComputesByteVerifier
                                    (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf
                                      (Ix.Cert.MultiStark.Pinned.aiurProfile kA) kA (sysA.withFixedCommit default) TA)
                                    (Ix.Cert.Aggr.RecursionPinned.nodeQueries (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                      (sysA.withFixedCommit default) TA)
                                    vA),
                                  ∃ vV,
                                    ∃ (hvV :
                                      CertiFri.P3.ByteLink.ComputesByteVerifier
                                        (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf
                                          (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV (sysV.withFixedCommit default)
                                          TV)
                                        (Ix.Cert.Aggr.RecursionPinned.nodeQueries
                                          (Ix.Cert.MultiStark.Pinned.aiurProfile kV) (sysV.withFixedCommit default) TV)
                                        vV),
                                      ∀ (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
                                        (preparedR : Aiur.Modules.Prepared MultiStark.recursionProgram)
                                        (argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp))
                                        (childrenOf :
                                          List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
                                            List Ix.Cert.Aggr.Recursion.ByteNode)
                                        (callsOf :
                                          List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
                                            Ix.Cert.Aggr.Recursion.ByteNode →
                                              CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns)
                                        (children :
                                          CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns →
                                            Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode)
                                        (calls :
                                          CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns →
                                            Ix.Cert.Aggr.Recursion.ByteNode →
                                              Ix.Cert.Aggr.Recursion.ByteNode →
                                                CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns)
                                        (b : ℕ),
                                        have R :=
                                          Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem
                                            (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                            (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
                                            Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV children calls;
                                        Ix.Cert.Aggr.RecursionIx.AggregateSourceRefines preparedA preparedR
                                            (Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV) R argsOf childrenOf callsOf b →
                                          Ix.Cert.MultiStarkRefinement.RecursionSourceSound preparedR →
                                            Ix.Cert.Aggr.RecursionConsumer.ChildPolicyRefines preparedR kA kV R →
                                              ∀ (δ : ℕ → ℝ),
                                                Ix.Cert.Aggr.Recursion.InCircuitHashesAreOracleQueriesAfter
                                                    (Ix.Cert.Aggr.RecursionPinned.twoKeySetup
                                                      (sysA.withFixedCommit default) TA (sysV.withFixedCommit default)
                                                      TV)
                                                    R δ →
                                                  ∀ (A : Type)
                                                    (adv :
                                                      CertiFri.P3.Digest × CertiFri.P3.Digest →
                                                        CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                                    (Q : ℕ),
                                                    (∀ (k : CertiFri.P3.Digest × CertiFri.P3.Digest),
                                                        (adv k).QueryBound Q) →
                                                      ∀
                                                        (root :
                                                          (CertiFri.P3.Digest × CertiFri.P3.Digest) × A →
                                                            Ix.Cert.Aggr.Recursion.ByteNode)
                                                        (d : ℕ),
                                                        have NS :=
                                                          CertiFri.Exec.Stark.fixedRootQueries
                                                              CertiFri.P3.GoldilocksExt3.starkModel
                                                              (sysA.withFixedCommit default) TA +
                                                            CertiFri.Exec.Stark.fixedRootQueries
                                                              CertiFri.P3.GoldilocksExt3.starkModel
                                                              (sysV.withFixedCommit default) TV;
                                                        CertiFri.Oracle.OracleComp.prob
                                                            (fun r l =>
                                                              r.2 = true ∧
                                                                Ix.Cert.Aggr.RecursionConsumer.ConsumerFails kA kV
                                                                  Ix.Cert.MultiStark.FormalKey.entryIndex R.children
                                                                  (root r.1) d l)
                                                            (Ix.Cert.Aggr.Recursion.experiment R.verifier
                                                              (Ix.Cert.Aggr.Recursion.afterSetup
                                                                (Ix.Cert.Aggr.RecursionPinned.twoKeySetup
                                                                  (sysA.withFixedCommit default) TA
                                                                  (sysV.withFixedCommit default) TV)
                                                                adv)
                                                              root)
                                                            [] ≤
                                                          ↑(Ix.Cert.Aggr.Recursion.nodeBound b d) *
                                                            (∑ i,
                                                                Ix.Cert.Aggr.RecursionPinned.twoKeyErr
                                                                  (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                                                  (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                                                                  (sysA.withFixedCommit default)
                                                                  (sysV.withFixedCommit default) TA TV
                                                                  (Ix.Cert.Aggr.RecursionPinned.vmKeyedErr
                                                                    (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                                                                    (sysA.withFixedCommit default)
                                                                    (sysV.withFixedCommit default) TA TV)
                                                                  i
                                                                  (NS +
                                                                    (NS + (Q + R.verifier.queries) +
                                                                      R.verifier.queries)) +
                                                              δ (NS + (Q + R.verifier.queries))) -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionConsumer.ix_aggregation_consumer_sound_formal
/-- info: 'Ix.Cert.Aggr.RecursionConsumer.ix_aggregation_consumer_sound_formal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionConsumer.ix_aggregation_consumer_sound_formal

/-! ## Signatures of the IxVM bridge theorems the consumer statement uses -/

/-- info: @Ix.Cert.IxVMBridge.ixvm_two_run_soundness_end_to_end : ∀ {vkBytes : ByteArray} {key : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks} {idx : ℕ} (L : Ix.Cert.IxVMBridge.IxVMLink key sys T idx),
  CertiFri.P3.Wire.decodeKey vkBytes = some key →
    Ix.Cert.MultiStark.Pinned.keyOk key = true →
      Ix.Cert.MultiStark.Pinned.keyedBaseOk key = true →
        Ix.Cert.MultiStark.Pinned.keyedPlainOk key = true →
          Ix.Cert.MultiStark.Pinned.noFixedOk key = false →
            key.toPinnedSystem = some sys →
              CertiFri.Exec.Stark.fixedTraceOk sys T = true →
                key.preprocessedCommit = some #[CertiFri.P3.FixedKeygen.fixedRoot sys T] →
                  key.params.logBlowup = 2 →
                    128 ≤ key.params.numQueries →
                      key.params.queryPowBits = 20 →
                        ∀ (s₀ : CertiFri.P3.Digest),
                          (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option ℕ),
                              Ix.Cert.MultiStark.verifyBatchBytes vkBytes claimsBytes proofBytes maxLogDeg? = true →
                                Ix.Cert.MultiStark.Pinned.batchPolicyOk key
                                      (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes =
                                    true ∧
                                  (Ix.Cert.MultiStark.Pinned.aiurProfile key).verifyBytesPinnedOf
                                      CertiFri.P3.Encoding.keyedDigest vkBytes claimsBytes
                                      (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes =
                                    true) ∧
                            (∀ (G : CertiFri.P3.DomainSep.KeyedInput → CertiFri.P3.Digest)
                                (claimsBytes messagesBytes proofBytes : ByteArray),
                                (Ix.Cert.MultiStark.Pinned.aiurProfile key).verifyBytesPinnedOf G vkBytes claimsBytes
                                    messagesBytes proofBytes =
                                  (Ix.Cert.MultiStark.Pinned.aiurProfile key).verifyBytesPinnedOf G
                                    (CertiFri.P3.Wire.encodeKey key) claimsBytes messagesBytes proofBytes) ∧
                              CertiFri.P3.ByteLinkPinnedFixed.keyWith key (CertiFri.P3.FixedKeygen.fixedRoot sys T) =
                                  key ∧
                                have P := Ix.Cert.MultiStark.Pinned.aiurProfile key;
                                have N := CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT :=
                                  CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T;
                                have SQ :=
                                  P.bounds.shards *
                                    CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                                ∃ verifyM,
                                  CertiFri.P3.ByteLink.ComputesByteVerifier
                                      (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf P key sys T) (NT + N) verifyM ∧
                                    ∀ (A : Type)
                                      (adv : ByteArray → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                      (Q W : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                        (∀ (vk : ByteArray),
                                            CertiFri.Oracle.OracleComp.QueryCost
                                              (CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch
                                                (P.bounds.shards + 1))
                                              (adv vk) W) →
                                          ∀ (outB outA : A → ByteArray × ByteArray × ByteArray),
                                            CertiFri.Oracle.OracleComp.prob
                                                (fun out l =>
                                                  Ix.Cert.IxVMBridge.AcceptedIn key l out.1.1 (outB out.1.2.1) ∧
                                                    Ix.Cert.IxVMBridge.AcceptedIn key l out.1.1 (outA out.1.2.1) ∧
                                                      ∃ dB dA,
                                                        Ix.Cert.IxVMBridge.ClaimsFor idx dB (outB out.1.2.1).1 ∧
                                                          Ix.Cert.IxVMBridge.ClaimsFor idx dA (outA out.1.2.1).1 ∧
                                                            ¬Ix.Cert.IxVMBridge.Consumer2 dA dB)
                                                (Ix.Cert.IxVMBridge.twoBatchExperiment verifyM key sys T adv outB outA)
                                                [] ≤
                                              CertiFri.P3.TightBound.tightBound P.bounds.shards NT N SQ Q W +
                                                CertiFri.P3.TightBound.tightBound P.bounds.shards NT N SQ (Q + (NT + N))
                                                  (W + (NT + N) * (P.bounds.shards + 1)) -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.IxVMBridge.ixvm_two_run_soundness_end_to_end
/-- info: @Ix.Cert.IxVMBridge.ixvmLink_formalKey : ∀ {groups : List (String × List String)} {id : String → Except String ℕ}
  {cert : IxVM.CompiledCert id} {ex : Aiur.Execution.Export IxVM.F} {key : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  Ix.Cert.MultiStark.FormalKey.buildExported groups = Except.ok ⟨id, cert⟩ →
    IxVM.source.exportExecution [IxVM.entry] = Except.ok ex →
      Ix.Cert.MultiStark.FormalKey.formalKeyOfCert cert ex = Except.ok key →
        key.toPinnedSystem = some sys →
          key.preprocessedCommit.isSome = true →
            ∀
              (R :
                Ix.Cert.IxVMBridge.RootFacts cert
                  (Ix.Cert.MultiStark.FormalKey.callableIndexOf (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex))
                  Ix.Cert.MultiStark.FormalKey.entryIndex),
              have T :=
                Ix.Cert.MultiStark.FixedTables.fixedTrace sys
                  (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val
                      (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex)).fixedTables;
              key.preprocessedCommit = some #[CertiFri.P3.FixedKeygen.fixedRoot sys T] ∧
                Nonempty (Ix.Cert.IxVMBridge.IxVMLink key sys T Ix.Cert.MultiStark.FormalKey.entryIndex) -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.IxVMBridge.ixvmLink_formalKey
/-- info: @Ix.Cert.IxVMBridge.ixvmLink_formalKey_of_checks : ∀ {groups : List (String × List String)}
  {id : String → Except String ℕ} {cert : IxVM.CompiledCert id} {ex : Aiur.Execution.Export IxVM.F}
  {key : CertiFri.P3.Wire.Key} {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest},
  Ix.Cert.MultiStark.FormalKey.buildExported groups = Except.ok ⟨id, cert⟩ →
    IxVM.source.exportExecution [IxVM.entry] = Except.ok ex →
      Ix.Cert.MultiStark.FormalKey.formalKeyOfCert cert ex = Except.ok key →
        key.toPinnedSystem = some sys →
          key.preprocessedCommit.isSome = true →
            Ix.Cert.IxVMBridge.rootChecksB cert
                  (Ix.Cert.MultiStark.FormalKey.callableIndexOf (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex))
                  Ix.Cert.MultiStark.FormalKey.entryIndex =
                true →
              have T :=
                Ix.Cert.MultiStark.FixedTables.fixedTrace sys
                  (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val
                      (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex)).fixedTables;
              key.preprocessedCommit = some #[CertiFri.P3.FixedKeygen.fixedRoot sys T] ∧
                Nonempty (Ix.Cert.IxVMBridge.IxVMLink key sys T Ix.Cert.MultiStark.FormalKey.entryIndex) -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.IxVMBridge.ixvmLink_formalKey_of_checks
/-- info: @Ix.Cert.IxVMBridge.consumer_of_fieldPlainBase : ∀ {key : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks} {idx : ℕ} (L : Ix.Cert.IxVMBridge.IxVMLink key sys T idx)
  {B : CertiFri.Stark.BatchBounds} {pre : CertiFri.Stark.BatchPreamble CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {d : Ix.Cert.IxVMBridge.Digest8},
  CertiFri.Exec.Stark.BatchStatementHoldsFieldPlainBase CertiFri.P3.GoldilocksExt3.starkModel sys T
      CertiFri.P3.Goldilocks.toZMod B pre →
    Ix.Cert.MultiStark.Pinned.messagesOk key pre.headers.size pre.messages = true →
      Ix.Cert.MultiStark.Pinned.batchRowsOk key pre = true →
        (∀ q ∈ CertiFri.Exec.Stark.shardPairs pre,
            (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
              2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight) →
          (∀ q ∈ CertiFri.Exec.Stark.shardPairs pre,
              q.2.1.logDegrees.getD q.2.2.2 0 ≤ CertiFri.TwoAdicOps.twoAdicity CertiFri.P3.Goldilocks) →
            CertiFri.Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre + 1 < 2 ^ 63 →
              Ix.Cert.IxVMBridge.batchClaimsFp pre = [Ix.Cert.IxVMBridge.claimFp idx d] →
                ∀ (P : List (Aiur.Generic.SourceSemantics.Call IxVM.F) → Ix.Cert.IxVMBridge.Digest8 → Prop),
                  IxVM.Refinement.CircuitSound P →
                    ∃ value heap calls,
                      Aiur.Generic.SourceSemantics.ObsFn IxVM.source.world IxVM.Refinement.verifyClaim
                          [IxVM.Refinement.digestValue d] [] value heap calls ∧
                        P calls d -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.IxVMBridge.consumer_of_fieldPlainBase
/-- info: @Ix.Cert.IxVMBridge.consumer2_of_fieldPlainBase : ∀ {key : CertiFri.P3.Wire.Key}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks} {idx : ℕ} (L : Ix.Cert.IxVMBridge.IxVMLink key sys T idx),
  IxVM.Consistency.CircuitComposed →
    ∀ {B : CertiFri.Stark.BatchBounds}
      {preB preA : CertiFri.Stark.BatchPreamble CertiFri.P3.Goldilocks CertiFri.P3.Digest}
      {dB dA : Ix.Cert.IxVMBridge.Digest8},
      CertiFri.Exec.Stark.BatchStatementHoldsFieldPlainBase CertiFri.P3.GoldilocksExt3.starkModel sys T
          CertiFri.P3.Goldilocks.toZMod B preB →
        CertiFri.Exec.Stark.BatchStatementHoldsFieldPlainBase CertiFri.P3.GoldilocksExt3.starkModel sys T
            CertiFri.P3.Goldilocks.toZMod B preA →
          Ix.Cert.MultiStark.Pinned.messagesOk key preB.headers.size preB.messages = true ∧
              Ix.Cert.MultiStark.Pinned.batchRowsOk key preB = true ∧
                (∀ q ∈ CertiFri.Exec.Stark.shardPairs preB,
                    (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
                      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight) ∧
                  (∀ q ∈ CertiFri.Exec.Stark.shardPairs preB,
                      q.2.1.logDegrees.getD q.2.2.2 0 ≤ CertiFri.TwoAdicOps.twoAdicity CertiFri.P3.Goldilocks) ∧
                    CertiFri.Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys preB + 1 < 2 ^ 63 ∧
                      Ix.Cert.IxVMBridge.batchClaimsFp preB = [Ix.Cert.IxVMBridge.claimFp idx dB] →
            Ix.Cert.MultiStark.Pinned.messagesOk key preA.headers.size preA.messages = true ∧
                Ix.Cert.MultiStark.Pinned.batchRowsOk key preA = true ∧
                  (∀ q ∈ CertiFri.Exec.Stark.shardPairs preA,
                      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
                        2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight) ∧
                    (∀ q ∈ CertiFri.Exec.Stark.shardPairs preA,
                        q.2.1.logDegrees.getD q.2.2.2 0 ≤ CertiFri.TwoAdicOps.twoAdicity CertiFri.P3.Goldilocks) ∧
                      CertiFri.Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys preA + 1 < 2 ^ 63 ∧
                        Ix.Cert.IxVMBridge.batchClaimsFp preA = [Ix.Cert.IxVMBridge.claimFp idx dA] →
              Ix.Cert.IxVMBridge.Consumer2 dA dB -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.IxVMBridge.consumer2_of_fieldPlainBase

/-! ## The recursive-composition assumption and the headline -/

/-- info: def Ix.Cert.Aggr.Recursion.ChildSoundAfter : {X : Type} →
  {Y : X → Type} →
    [DecidableEq X] →
      {Node : Type} →
        [(x : X) → Fintype (Y x)] →
          {K : Type} →
            CertiFri.Oracle.OracleComp Y K →
              Ix.Cert.Aggr.Recursion.RecSystem Y Node →
                Ix.Cert.Aggr.Recursion.AdversaryClass Y K Node → (Node → Prop) → (ℕ → ℝ) → Prop :=
fun {X} {Y} [DecidableEq X] {Node} [(x : X) → Fintype (Y x)] {K} setup R Class Holds κ =>
  ∀ (A : Type) (adv : K → CertiFri.Oracle.OracleComp Y A) (Q : ℕ),
    (∀ (k : K), (adv k).QueryBound Q) →
      ∀ (root : K × A → Node),
        Class A adv root →
          CertiFri.Oracle.OracleComp.prob
              (fun r l => r.2 = true ∧ R.Good l (root r.1) ∧ ∃ c ∈ R.children l (root r.1), ¬Holds c)
              (Ix.Cert.Aggr.Recursion.experiment R.verifier (Ix.Cert.Aggr.Recursion.afterSetup setup adv) root) [] ≤
            κ Q -/
#guard_msgs (whitespace := lax) in #print Ix.Cert.Aggr.Recursion.ChildSoundAfter
/-- info: def Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter : {X : Type} →
  {Y : X → Type} →
    [DecidableEq X] →
      {Node : Type} →
        [(x : X) → Fintype (Y x)] →
          {K : Type} →
            CertiFri.Oracle.OracleComp Y K →
              Ix.Cert.Aggr.Recursion.RecSystem Y Node →
                Ix.Cert.Aggr.Recursion.AdversaryClass Y K Node →
                  (Node → Prop) → (Node → Prop) → (Node → List Node → Prop) → (ℕ → ℕ → ℝ) → Prop :=
fun {X} {Y} [DecidableEq X] {Node} [(x : X) → Fintype (Y x)] {K} setup R Class Leaf Holds Witnessed κ =>
  ∀ (A : Type) (adv : K → CertiFri.Oracle.OracleComp Y A) (Q : ℕ),
    (∀ (k : K), (adv k).QueryBound Q) →
      ∀ (root : K × A → Node),
        Class A adv root →
          ∃ Valid children,
            (∀ (l : CertiFri.Oracle.Log Y) (n : Node), Valid l n → Leaf n → Holds n) ∧
              (∀ (l : CertiFri.Oracle.Log Y) (n : Node), Valid l n → ¬Leaf n → Witnessed n (children l n)) ∧
                (∀ (l : CertiFri.Oracle.Log Y) (n : Node), R.Good l n → Valid l n ∧ children l n = R.children l n) ∧
                  ∀ (k : ℕ),
                    CertiFri.Oracle.OracleComp.prob
                        (fun r l =>
                          r.2 = true ∧
                            R.Good l (root r.1) ∧
                              (∀ (p : List ℕ),
                                  p.length ≤ k →
                                    ∀ (m : Node),
                                      Ix.Cert.Aggr.Recursion.nodeAt children l (root r.1) p = some m → Valid l m) ∧
                                ∃ p,
                                  p.length = k + 1 ∧
                                    ∃ m, Ix.Cert.Aggr.Recursion.nodeAt children l (root r.1) p = some m ∧ ¬Valid l m)
                        (Ix.Cert.Aggr.Recursion.experiment R.verifier (Ix.Cert.Aggr.Recursion.afterSetup setup adv)
                          root)
                        [] ≤
                      κ k Q -/
#guard_msgs (whitespace := lax) in #print Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter
/-- info: @[reducible] def Ix.Cert.Aggr.Recursion.AdversaryClass : {X : Type} → (X → Type) → Type → Type → Type 1 :=
fun {X} Y K Node => (A : Type) → (K → CertiFri.Oracle.OracleComp Y A) → (K × A → Node) → Prop -/
#guard_msgs (whitespace := lax) in #print Ix.Cert.Aggr.Recursion.AdversaryClass
/-- info: @Ix.Cert.Aggr.Recursion.prob_children_not_holds_le : ∀ {X : Type} {Y : X → Type} [inst : DecidableEq X] {Node : Type}
  [inst_1 : (x : X) → Fintype (Y x)] {K : Type} {setup : CertiFri.Oracle.OracleComp Y K}
  {R : Ix.Cert.Aggr.Recursion.RecSystem Y Node} {Class : Ix.Cert.Aggr.Recursion.AdversaryClass Y K Node}
  {Holds : Node → Prop} {κ₀ κ : ℕ → ℝ},
  Ix.Cert.Aggr.Recursion.RootKnowledgeAfter setup R κ₀ →
    Ix.Cert.Aggr.Recursion.ChildSoundAfter setup R Class Holds κ →
      ∀ {A : Type} (adv : K → CertiFri.Oracle.OracleComp Y A) {Q : ℕ},
        (∀ (k : K), (adv k).QueryBound Q) →
          ∀ (root : K × A → Node),
            Class A adv root →
              CertiFri.Oracle.OracleComp.prob (fun r l => r.2 = true ∧ ∃ c ∈ R.children l (root r.1), ¬Holds c)
                  (Ix.Cert.Aggr.Recursion.experiment R.verifier (Ix.Cert.Aggr.Recursion.afterSetup setup adv) root) [] ≤
                κ₀ Q + κ Q -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.Recursion.prob_children_not_holds_le
/-- info: @Ix.Cert.Aggr.Recursion.prob_leaves_not_holds_le : ∀ {X : Type} {Y : X → Type} [inst : DecidableEq X] {Node : Type}
  [inst_1 : (x : X) → Fintype (Y x)] [∀ (x : X), Nonempty (Y x)] {K : Type} {setup : CertiFri.Oracle.OracleComp Y K}
  {R : Ix.Cert.Aggr.Recursion.RecSystem Y Node} {Class : Ix.Cert.Aggr.Recursion.AdversaryClass Y K Node}
  {Leaf Holds : Node → Prop} {Witnessed : Node → List Node → Prop} {κ₀ : ℕ → ℝ} {κ : ℕ → ℕ → ℝ},
  Ix.Cert.Aggr.Recursion.RootKnowledgeAfter setup R κ₀ →
    Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter setup R Class Leaf Holds Witnessed κ →
      ∀ {A : Type} (adv : K → CertiFri.Oracle.OracleComp Y A) {Q : ℕ},
        (∀ (k : K), (adv k).QueryBound Q) →
          ∀ (root : K × A → Node),
            Class A adv root →
              ∀ (d : ℕ),
                ∃ Valid children,
                  (∀ (l : CertiFri.Oracle.Log Y) (n : Node), Valid l n → ¬Leaf n → Witnessed n (children l n)) ∧
                    (∀ (l : CertiFri.Oracle.Log Y) (n : Node), R.Good l n → children l n = R.children l n) ∧
                      CertiFri.Oracle.OracleComp.prob
                          (fun r l =>
                            r.2 = true ∧
                              ∃ p,
                                p ≠ [] ∧
                                  p.length ≤ d ∧
                                    ∃ m,
                                      Ix.Cert.Aggr.Recursion.nodeAt children l (root r.1) p = some m ∧
                                        Leaf m ∧ ¬Holds m)
                          (Ix.Cert.Aggr.Recursion.experiment R.verifier (Ix.Cert.Aggr.Recursion.afterSetup setup adv)
                            root)
                          [] ≤
                        κ₀ Q + ∑ k, κ (↑k) Q -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.Recursion.prob_leaves_not_holds_le
/-- info: @Ix.Cert.Aggr.Recursion.childSound_of_forall : ∀ {X : Type} {Y : X → Type} [inst : DecidableEq X] {Node : Type}
  [inst_1 : (x : X) → Fintype (Y x)] [∀ (x : X), Nonempty (Y x)] {K : Type} (setup : CertiFri.Oracle.OracleComp Y K)
  (R : Ix.Cert.Aggr.Recursion.RecSystem Y Node) (Class : Ix.Cert.Aggr.Recursion.AdversaryClass Y K Node)
  (Holds : Node → Prop),
  (∀ (l : CertiFri.Oracle.Log Y) (n : Node), R.Good l n → ∀ c ∈ R.children l n, Holds c) →
    Ix.Cert.Aggr.Recursion.ChildSoundAfter setup R Class Holds fun x => 0 -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.Recursion.childSound_of_forall
/-- info: Ix.Cert.Aggr.Recursion.not_childSound_acceptAll : ¬Ix.Cert.Aggr.Recursion.ChildSoundAfter
    (CertiFri.Oracle.OracleComp.pure ()) Ix.Cert.Aggr.Recursion.falseChild
    (Ix.Cert.Aggr.Recursion.allAdversaries Unit Bool) (fun b => b = true) fun x => 0 -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.Recursion.not_childSound_acceptAll
/-- info: @Ix.Cert.Aggr.RecursionPcdIx.ix_aggregation_consumer_sound_pcd : ∀ {vkA vkV : ByteArray} {kA kV : CertiFri.P3.Wire.Key}
  {TA TV : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks}
  {sysA sysV : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest} {idx : ℕ},
  CertiFri.P3.Wire.decodeKey vkA = some kA →
    (Ix.Cert.MultiStark.Pinned.aiurProfile kA).keyChecksPinnedImported CertiFri.Stark.Preset.binary vkA TA false true =
        true →
      kA.toPinnedSystem = some sysA →
        CertiFri.P3.Wire.decodeKey vkV = some kV →
          (Ix.Cert.MultiStark.Pinned.aiurProfile kV).keyChecksPinnedImported CertiFri.Stark.Preset.binary vkV TV false
                true =
              true →
            kV.toPinnedSystem = some sysV →
              ∀ (L : Ix.Cert.IxVMBridge.IxVMLink kV sysV TV idx) (s₀ : CertiFri.P3.Digest),
                (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option ℕ),
                    Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
                      (Ix.Cert.MultiStark.Pinned.aiurProfile kA).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest
                          (CertiFri.P3.Wire.encodeKey kA) claimsBytes
                          (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes =
                        true) ∧
                  ∃ vA,
                    ∃ (hvA :
                      CertiFri.P3.ByteLink.ComputesByteVerifier
                        (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kA) kA
                          (sysA.withFixedCommit default) TA)
                        (Ix.Cert.Aggr.RecursionPinned.nodeQueries (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                          (sysA.withFixedCommit default) TA)
                        vA),
                      ∃ vV,
                        ∃ (hvV :
                          CertiFri.P3.ByteLink.ComputesByteVerifier
                            (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV
                              (sysV.withFixedCommit default) TV)
                            (Ix.Cert.Aggr.RecursionPinned.nodeQueries (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                              (sysV.withFixedCommit default) TV)
                            vV),
                          ∀ (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
                            (preparedR : Aiur.Modules.Prepared MultiStark.recursionProgram)
                            (argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp))
                            (childrenOf :
                              List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
                                List Ix.Cert.Aggr.Recursion.ByteNode)
                            (callsOf :
                              List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
                                Ix.Cert.Aggr.Recursion.ByteNode → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns)
                            (children :
                              CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns →
                                Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode)
                            (calls :
                              CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns →
                                Ix.Cert.Aggr.Recursion.ByteNode →
                                  Ix.Cert.Aggr.Recursion.ByteNode → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns)
                            (b : ℕ),
                            have R :=
                              Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
                                Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV children calls;
                            Ix.Cert.Aggr.RecursionIx.AggregateSourceRefines preparedA preparedR
                                (Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV) R argsOf childrenOf callsOf b →
                              Ix.Cert.MultiStarkRefinement.RecursionSourceSound preparedR →
                                Ix.Cert.Aggr.RecursionConsumer.ChildPolicyRefines preparedR kA kV R →
                                  ∀
                                    (Class :
                                      Ix.Cert.Aggr.Recursion.AdversaryClass CertiFri.P3.ByteOracle.ByteAns
                                        (CertiFri.P3.Digest × CertiFri.P3.Digest) Ix.Cert.Aggr.Recursion.ByteNode)
                                    (κ : ℕ → ℝ),
                                    Ix.Cert.Aggr.Recursion.ChildSoundAfter
                                        (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA
                                          (sysV.withFixedCommit default) TV)
                                        R Class (Ix.Cert.Aggr.RecursionPcdIx.VmChildHolds kA kV sysV TV) κ →
                                      ∀ (A : Type)
                                        (adv :
                                          CertiFri.P3.Digest × CertiFri.P3.Digest →
                                            CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                        (Q : ℕ),
                                        (∀ (k : CertiFri.P3.Digest × CertiFri.P3.Digest), (adv k).QueryBound Q) →
                                          ∀
                                            (root :
                                              (CertiFri.P3.Digest × CertiFri.P3.Digest) × A →
                                                Ix.Cert.Aggr.Recursion.ByteNode),
                                            Class A adv root →
                                              have NS :=
                                                CertiFri.Exec.Stark.fixedRootQueries
                                                    CertiFri.P3.GoldilocksExt3.starkModel (sysA.withFixedCommit default)
                                                    TA +
                                                  CertiFri.Exec.Stark.fixedRootQueries
                                                    CertiFri.P3.GoldilocksExt3.starkModel (sysV.withFixedCommit default)
                                                    TV;
                                              CertiFri.Oracle.OracleComp.prob
                                                  (fun r l =>
                                                    r.2 = true ∧
                                                      Ix.Cert.Aggr.RecursionConsumer.ConsumerFails kA kV idx R.children
                                                        (root r.1) 1 l)
                                                  (Ix.Cert.Aggr.Recursion.experiment R.verifier
                                                    (Ix.Cert.Aggr.Recursion.afterSetup
                                                      (Ix.Cert.Aggr.RecursionPinned.twoKeySetup
                                                        (sysA.withFixedCommit default) TA (sysV.withFixedCommit default)
                                                        TV)
                                                      adv)
                                                    root)
                                                  [] ≤
                                                ∑ i,
                                                    Ix.Cert.Aggr.RecursionPinned.twoKeyErr
                                                      (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                                      (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                                                      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA
                                                      TV
                                                      (Ix.Cert.Aggr.RecursionPinned.vmKeyedErr
                                                        (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                                                        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA
                                                        TV)
                                                      i (NS + (NS + (Q + R.verifier.queries) + R.verifier.queries)) +
                                                  κ Q -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionPcdIx.ix_aggregation_consumer_sound_pcd
/-- info: 'Ix.Cert.Aggr.Recursion.prob_children_not_holds_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.prob_children_not_holds_le
/-- info: 'Ix.Cert.Aggr.Recursion.prob_leaves_not_holds_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.prob_leaves_not_holds_le
/-- info: 'Ix.Cert.Aggr.Recursion.childSound_of_forall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.childSound_of_forall
/-- info: 'Ix.Cert.Aggr.Recursion.not_childSound_acceptAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.not_childSound_acceptAll
/-- info: 'Ix.Cert.Aggr.RecursionPcdIx.rootKnowledge_of_treeBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionPcdIx.rootKnowledge_of_treeBound
/-- info: 'Ix.Cert.Aggr.RecursionPcdIx.not_consumerFails_of_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionPcdIx.not_consumerFails_of_children
/-- info: 'Ix.Cert.Aggr.RecursionPcdIx.ix_aggregation_consumer_sound_pcd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionPcdIx.ix_aggregation_consumer_sound_pcd
/-- info: @Ix.Cert.Aggr.RecursionPcdIx.ix_aggregation_consumer_sound_pcd_formal : ∀ {vkA vkV : ByteArray}
  {kA kV : CertiFri.P3.Wire.Key} {TA : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks}
  {sysA sysV : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest} {groups : List (String × List String)}
  {id : String → Except String ℕ} {cert : IxVM.CompiledCert id} {ex : Aiur.Execution.Export IxVM.F},
  CertiFri.P3.Wire.decodeKey vkA = some kA →
    (Ix.Cert.MultiStark.Pinned.aiurProfile kA).keyChecksPinnedImported CertiFri.Stark.Preset.binary vkA TA false true =
        true →
      kA.toPinnedSystem = some sysA →
        CertiFri.P3.Wire.decodeKey vkV = some kV →
          Ix.Cert.MultiStark.FormalKey.buildExported groups = Except.ok ⟨id, cert⟩ →
            IxVM.source.exportExecution [IxVM.entry] = Except.ok ex →
              Ix.Cert.MultiStark.FormalKey.formalKeyOfCert cert ex = Except.ok kV →
                kV.toPinnedSystem = some sysV →
                  Ix.Cert.IxVMBridge.rootChecksB cert
                        (Ix.Cert.MultiStark.FormalKey.callableIndexOf
                          (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex))
                        Ix.Cert.MultiStark.FormalKey.entryIndex =
                      true →
                    ∀ {TV : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
                      TV =
                          Ix.Cert.MultiStark.FixedTables.fixedTrace sysV
                            (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val
                                (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex)).fixedTables →
                        (Ix.Cert.MultiStark.Pinned.aiurProfile kV).keyChecksPinnedImported CertiFri.Stark.Preset.binary
                              vkV TV false true =
                            true →
                          ∀ (s₀ : CertiFri.P3.Digest),
                            (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option ℕ),
                                Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
                                  (Ix.Cert.MultiStark.Pinned.aiurProfile kA).verifyBytesPinnedOf
                                      CertiFri.P3.Encoding.keyedDigest (CertiFri.P3.Wire.encodeKey kA) claimsBytes
                                      (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes =
                                    true) ∧
                              ∃ vA,
                                ∃ (hvA :
                                  CertiFri.P3.ByteLink.ComputesByteVerifier
                                    (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf
                                      (Ix.Cert.MultiStark.Pinned.aiurProfile kA) kA (sysA.withFixedCommit default) TA)
                                    (Ix.Cert.Aggr.RecursionPinned.nodeQueries (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                      (sysA.withFixedCommit default) TA)
                                    vA),
                                  ∃ vV,
                                    ∃ (hvV :
                                      CertiFri.P3.ByteLink.ComputesByteVerifier
                                        (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf
                                          (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV (sysV.withFixedCommit default)
                                          TV)
                                        (Ix.Cert.Aggr.RecursionPinned.nodeQueries
                                          (Ix.Cert.MultiStark.Pinned.aiurProfile kV) (sysV.withFixedCommit default) TV)
                                        vV),
                                      ∀ (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
                                        (preparedR : Aiur.Modules.Prepared MultiStark.recursionProgram)
                                        (argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp))
                                        (childrenOf :
                                          List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
                                            List Ix.Cert.Aggr.Recursion.ByteNode)
                                        (callsOf :
                                          List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
                                            Ix.Cert.Aggr.Recursion.ByteNode →
                                              CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns)
                                        (children :
                                          CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns →
                                            Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode)
                                        (calls :
                                          CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns →
                                            Ix.Cert.Aggr.Recursion.ByteNode →
                                              Ix.Cert.Aggr.Recursion.ByteNode →
                                                CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns)
                                        (b : ℕ),
                                        have R :=
                                          Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem
                                            (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                            (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
                                            Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV children calls;
                                        Ix.Cert.Aggr.RecursionIx.AggregateSourceRefines preparedA preparedR
                                            (Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV) R argsOf childrenOf callsOf b →
                                          Ix.Cert.MultiStarkRefinement.RecursionSourceSound preparedR →
                                            Ix.Cert.Aggr.RecursionConsumer.ChildPolicyRefines preparedR kA kV R →
                                              ∀
                                                (Class :
                                                  Ix.Cert.Aggr.Recursion.AdversaryClass CertiFri.P3.ByteOracle.ByteAns
                                                    (CertiFri.P3.Digest × CertiFri.P3.Digest)
                                                    Ix.Cert.Aggr.Recursion.ByteNode)
                                                (κ : ℕ → ℝ),
                                                Ix.Cert.Aggr.Recursion.ChildSoundAfter
                                                    (Ix.Cert.Aggr.RecursionPinned.twoKeySetup
                                                      (sysA.withFixedCommit default) TA (sysV.withFixedCommit default)
                                                      TV)
                                                    R Class (Ix.Cert.Aggr.RecursionPcdIx.VmChildHolds kA kV sysV TV) κ →
                                                  ∀ (A : Type)
                                                    (adv :
                                                      CertiFri.P3.Digest × CertiFri.P3.Digest →
                                                        CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                                    (Q : ℕ),
                                                    (∀ (k : CertiFri.P3.Digest × CertiFri.P3.Digest),
                                                        (adv k).QueryBound Q) →
                                                      ∀
                                                        (root :
                                                          (CertiFri.P3.Digest × CertiFri.P3.Digest) × A →
                                                            Ix.Cert.Aggr.Recursion.ByteNode),
                                                        Class A adv root →
                                                          have NS :=
                                                            CertiFri.Exec.Stark.fixedRootQueries
                                                                CertiFri.P3.GoldilocksExt3.starkModel
                                                                (sysA.withFixedCommit default) TA +
                                                              CertiFri.Exec.Stark.fixedRootQueries
                                                                CertiFri.P3.GoldilocksExt3.starkModel
                                                                (sysV.withFixedCommit default) TV;
                                                          CertiFri.Oracle.OracleComp.prob
                                                              (fun r l =>
                                                                r.2 = true ∧
                                                                  Ix.Cert.Aggr.RecursionConsumer.ConsumerFails kA kV
                                                                    Ix.Cert.MultiStark.FormalKey.entryIndex R.children
                                                                    (root r.1) 1 l)
                                                              (Ix.Cert.Aggr.Recursion.experiment R.verifier
                                                                (Ix.Cert.Aggr.Recursion.afterSetup
                                                                  (Ix.Cert.Aggr.RecursionPinned.twoKeySetup
                                                                    (sysA.withFixedCommit default) TA
                                                                    (sysV.withFixedCommit default) TV)
                                                                  adv)
                                                                root)
                                                              [] ≤
                                                            ∑ i,
                                                                Ix.Cert.Aggr.RecursionPinned.twoKeyErr
                                                                  (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                                                  (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                                                                  (sysA.withFixedCommit default)
                                                                  (sysV.withFixedCommit default) TA TV
                                                                  (Ix.Cert.Aggr.RecursionPinned.vmKeyedErr
                                                                    (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                                                                    (sysA.withFixedCommit default)
                                                                    (sysV.withFixedCommit default) TA TV)
                                                                  i
                                                                  (NS +
                                                                    (NS + (Q + R.verifier.queries) +
                                                                      R.verifier.queries)) +
                                                              κ Q -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionPcdIx.ix_aggregation_consumer_sound_pcd_formal
/-- info: 'Ix.Cert.Aggr.RecursionPcdIx.ix_aggregation_consumer_sound_pcd_formal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionPcdIx.ix_aggregation_consumer_sound_pcd_formal

/-! ## Tight root error, depth, and the finite-sample-space leaf crossing -/

/-- info: def Ix.Cert.Aggr.RecursionChain.VmChildAccepted : CertiFri.P3.Wire.Key → Ix.Cert.Aggr.Recursion.ByteNode → Prop :=
fun kV n =>
  (∃ d, n.1 = CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith kV d)) ∧
    (Ix.Cert.MultiStark.Pinned.aiurProfile kV).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest n.1 n.2.1
          (Ix.Cert.MultiStark.Pinned.proofMessagesBytes n.2.2) n.2.2 =
        true ∧
      Ix.Cert.MultiStark.Pinned.batchPolicyOk kV (Ix.Cert.MultiStark.Pinned.proofMessagesBytes n.2.2) n.2.2 = true -/
#guard_msgs (whitespace := lax) in #print Ix.Cert.Aggr.RecursionChain.VmChildAccepted
/-- info: @[reducible] def Ix.Cert.Aggr.RecursionChain.ksLeaf : {Ω : Type} →
  Ix.Cert.Crypto.Setting Ω →
    CertiFri.P3.Wire.Key →
      CertiFri.P3.Wire.Key →
        CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest →
          CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks → Ix.Cert.Crypto.KsSpec Ω :=
fun {Ω} S kA kV sysV TV =>
  { setting := S, Stmt := List Ix.Cert.Aggr.Recursion.ByteNode, Proof := Unit, Rep := Unit, Wit := Unit,
    verify := fun x cs x_1 =>
      ∀ c ∈ cs, Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV c → Ix.Cert.Aggr.RecursionChain.VmChildAccepted kV c,
    repValid := fun x x_1 => True,
    rel := fun x cs x_1 => ∀ c ∈ cs, Ix.Cert.Aggr.RecursionPcdIx.VmChildHolds kA kV sysV TV c } -/
#guard_msgs (whitespace := lax) in #print Ix.Cert.Aggr.RecursionChain.ksLeaf
/-- info: def Ix.Cert.Aggr.RecursionChain.consumerFailsList : CertiFri.P3.Wire.Key →
  CertiFri.P3.Wire.Key → ℕ → List Ix.Cert.Aggr.Recursion.ByteNode → Prop :=
fun kA kV idx cs =>
  (∃ n ∈ cs,
      ∃ dd,
        Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV n ∧
          Ix.Cert.IxVMBridge.ClaimsFor idx dd n.2.1 ∧ ¬Ix.Cert.Aggr.RecursionConsumer.ConsumerHolds dd) ∨
    ∃ nB ∈ cs,
      ∃ nA ∈ cs,
        ∃ dB dA,
          Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV nB ∧
            Ix.Cert.IxVMBridge.ClaimsFor idx dB nB.2.1 ∧
              Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV nA ∧
                Ix.Cert.IxVMBridge.ClaimsFor idx dA nA.2.1 ∧ ¬Ix.Cert.IxVMBridge.Consumer2 dA dB -/
#guard_msgs (whitespace := lax) in #print Ix.Cert.Aggr.RecursionChain.consumerFailsList
/-- info: def Ix.Cert.Crypto.KnowledgeSoundAgainst : {Ω : Type} →
  [Fintype Ω] → (K : Ix.Cert.Crypto.KsSpec Ω) → (K.Adv → Prop) → ℝ → Prop :=
fun {Ω} [Fintype Ω] K 𝒜 ε => ∀ (A : K.Adv), 𝒜 A → K.Algebraic A → ∃ E, Ix.Cert.Crypto.prob (K.FailEvent A E) ≤ ε -/
#guard_msgs (whitespace := lax) in #print Ix.Cert.Crypto.KnowledgeSoundAgainst
/-- info: @Ix.Cert.Aggr.RecursionChain.not_consumerFailsList_of_holds : ∀ {kA kV : CertiFri.P3.Wire.Key}
  {sysV : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {TV : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks} {idx : ℕ}
  (L : Ix.Cert.IxVMBridge.IxVMLink kV sysV TV idx),
  kV.toPinnedSystem = some sysV →
    kV.preprocessedCommit = some #[CertiFri.P3.FixedKeygen.fixedRoot sysV TV] →
      (∀ (e : CertiFri.P3.Digest),
          CertiFri.P3.Wire.decodeKey (CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith kV e)) =
            some (CertiFri.P3.ByteLinkPinnedFixed.keyWith kV e)) →
        sysV.FixedOk →
          ∀ {cs : List Ix.Cert.Aggr.Recursion.ByteNode},
            (∀ c ∈ cs, Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV c → Ix.Cert.Aggr.RecursionChain.VmChildAccepted kV c) →
              (∀ c ∈ cs, Ix.Cert.Aggr.RecursionPcdIx.VmChildHolds kA kV sysV TV c) →
                ¬Ix.Cert.Aggr.RecursionChain.consumerFailsList kA kV idx cs -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionChain.not_consumerFailsList_of_holds
/-- info: @Ix.Cert.Aggr.RecursionChain.leaf_consumer_sound : ∀ {Ω : Type} [inst : Fintype Ω] {kA kV : CertiFri.P3.Wire.Key}
  {sysV : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {TV : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks} {idx : ℕ}
  (L : Ix.Cert.IxVMBridge.IxVMLink kV sysV TV idx),
  kV.toPinnedSystem = some sysV →
    kV.preprocessedCommit = some #[CertiFri.P3.FixedKeygen.fixedRoot sysV TV] →
      (∀ (e : CertiFri.P3.Digest),
          CertiFri.P3.Wire.decodeKey (CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith kV e)) =
            some (CertiFri.P3.ByteLinkPinnedFixed.keyWith kV e)) →
        sysV.FixedOk →
          ∀ (Kr : Ix.Cert.Crypto.KsSpec Ω) (childrenOf : Kr.Stmt → Kr.Wit → List Ix.Cert.Aggr.Recursion.ByteNode),
            (∀ (ω : Ω) (x : Kr.Stmt) (w : Kr.Wit),
                Kr.rel ω x w →
                  ∀ c ∈ childrenOf x w,
                    Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV c → Ix.Cert.Aggr.RecursionChain.VmChildAccepted kV c) →
              ∀ {𝒜r : Kr.Adv → Prop} {εr : ℝ},
                Ix.Cert.Crypto.KnowledgeSoundAgainst Kr 𝒜r εr →
                  ∀ {𝒜l : (Ix.Cert.Aggr.RecursionChain.ksLeaf Kr.setting kA kV sysV TV).Adv → Prop} {εl : ℝ},
                    Ix.Cert.Crypto.KnowledgeSoundAgainst (Ix.Cert.Aggr.RecursionChain.ksLeaf Kr.setting kA kV sysV TV)
                        𝒜l εl →
                      ∀ (A : Kr.Adv),
                        𝒜r A →
                          Kr.Algebraic A →
                            (∀ (E : Kr.Stmt × Kr.Proof × Kr.Rep → Kr.Wit),
                                𝒜l (Ix.Cert.Aggr.RecursionChain.leafAdv Kr kA kV sysV TV childrenOf A E)) →
                              ∃ E,
                                (Ix.Cert.Crypto.prob fun ω =>
                                    Kr.verify ω (Ix.Cert.Crypto.Adversary.output A ω).1
                                        (Ix.Cert.Crypto.Adversary.output A ω).2.1 ∧
                                      (¬Kr.rel ω (Ix.Cert.Crypto.Adversary.output A ω).1
                                            (E (Ix.Cert.Crypto.Adversary.output A ω)) ∨
                                        Ix.Cert.Aggr.RecursionChain.consumerFailsList kA kV idx
                                          (childrenOf (Ix.Cert.Crypto.Adversary.output A ω).1
                                            (E (Ix.Cert.Crypto.Adversary.output A ω))))) ≤
                                  εr + εl -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionChain.leaf_consumer_sound
/-- info: @Ix.Cert.Aggr.RecursionChain.pipeline_consumer_sound : ∀ {Ω : Type} [inst : Fintype Ω] {kA kV : CertiFri.P3.Wire.Key}
  {sysV : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {TV : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks} {idx : ℕ}
  (L : Ix.Cert.IxVMBridge.IxVMLink kV sysV TV idx),
  kV.toPinnedSystem = some sysV →
    kV.preprocessedCommit = some #[CertiFri.P3.FixedKeygen.fixedRoot sysV TV] →
      (∀ (e : CertiFri.P3.Digest),
          CertiFri.P3.Wire.decodeKey (CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith kV e)) =
            some (CertiFri.P3.ByteLinkPinnedFixed.keyWith kV e)) →
        sysV.FixedOk →
          ∀ (Kr : Ix.Cert.Crypto.KsSpec Ω) (childrenOf : Kr.Stmt → Kr.Wit → List Ix.Cert.Aggr.Recursion.ByteNode),
            (∀ (ω : Ω) (x : Kr.Stmt) (w : Kr.Wit),
                Kr.rel ω x w →
                  ∀ c ∈ childrenOf x w,
                    Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV c → Ix.Cert.Aggr.RecursionChain.VmChildAccepted kV c) →
              ∀ {𝒜r : Kr.Adv → Prop} {εr : ℝ},
                Ix.Cert.Crypto.KnowledgeSoundAgainst Kr 𝒜r εr →
                  ∀ {𝒜l : (Ix.Cert.Aggr.RecursionChain.ksLeaf Kr.setting kA kV sysV TV).Adv → Prop} {εl : ℝ},
                    Ix.Cert.Crypto.KnowledgeSoundAgainst (Ix.Cert.Aggr.RecursionChain.ksLeaf Kr.setting kA kV sysV TV)
                        𝒜l εl →
                      ∀ (A : Kr.Adv),
                        𝒜r A →
                          Kr.Algebraic A →
                            (∀ (E : Kr.Stmt × Kr.Proof × Kr.Rep → Kr.Wit),
                                𝒜l (Ix.Cert.Aggr.RecursionChain.leafAdv Kr kA kV sysV TV childrenOf A E)) →
                              ∀ {T C : Ω → Prop} {ε : ℝ},
                                (Ix.Cert.Crypto.prob fun ω => T ω ∧ ¬C ω) ≤ ε →
                                  (∀ (ω : Ω),
                                      C ω →
                                        Kr.verify ω (Ix.Cert.Crypto.Adversary.output A ω).1
                                          (Ix.Cert.Crypto.Adversary.output A ω).2.1) →
                                    ∃ E,
                                      (Ix.Cert.Crypto.prob fun ω =>
                                          T ω ∧
                                            (¬C ω ∨
                                              ¬Kr.rel ω (Ix.Cert.Crypto.Adversary.output A ω).1
                                                    (E (Ix.Cert.Crypto.Adversary.output A ω)) ∨
                                                Ix.Cert.Aggr.RecursionChain.consumerFailsList kA kV idx
                                                  (childrenOf (Ix.Cert.Crypto.Adversary.output A ω).1
                                                    (E (Ix.Cert.Crypto.Adversary.output A ω))))) ≤
                                        ε + (εr + εl) -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionChain.pipeline_consumer_sound
/-- info: @Ix.Cert.Aggr.RecursionChain.ksLeaf_knowledgeSound_honest : ∀ {Ω : Type} [inst : Fintype Ω]
  (S : Ix.Cert.Crypto.Setting Ω) (kA kV : CertiFri.P3.Wire.Key)
  (sysV : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest)
  (TV : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks),
  Ix.Cert.Crypto.KnowledgeSoundAgainst (Ix.Cert.Aggr.RecursionChain.ksLeaf S kA kV sysV TV)
    (Ix.Cert.Aggr.RecursionChain.ksLeaf S kA kV sysV TV).HonestAdversary 0 -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionChain.ksLeaf_knowledgeSound_honest
/-- info: @Ix.Cert.Aggr.RecursionChain.not_ksLeaf_knowledgeSound_all : ∀ {Ω : Type} [inst : Fintype Ω] [Nonempty Ω]
  (S : Ix.Cert.Crypto.Setting Ω) (kA kV : CertiFri.P3.Wire.Key)
  (sysV : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest)
  (TV : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks) (cs : List Ix.Cert.Aggr.Recursion.ByteNode),
  (∀ c ∈ cs, Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV c → Ix.Cert.Aggr.RecursionChain.VmChildAccepted kV c) →
    (∃ c ∈ cs, ¬Ix.Cert.Aggr.RecursionPcdIx.VmChildHolds kA kV sysV TV c) →
      ∀ {ε : ℝ},
        ε < 1 →
          ¬Ix.Cert.Crypto.KnowledgeSoundAgainst (Ix.Cert.Aggr.RecursionChain.ksLeaf S kA kV sysV TV) (fun x => True) ε -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionChain.not_ksLeaf_knowledgeSound_all
/-- info: 'Ix.Cert.Aggr.RecursionChain.pipeline_consumer_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionChain.pipeline_consumer_sound
/-- info: 'Ix.Cert.Aggr.RecursionChain.not_ksLeaf_knowledgeSound_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionChain.not_ksLeaf_knowledgeSound_all
/-- info: def Ix.Cert.Aggr.RecursionPcdDepth.AggrWitnessed : Aiur.Modules.Prepared MultiStark.aggregateProgram →
  (ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)) →
    (List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode) →
      CertiFri.P3.Wire.Key →
        CertiFri.P3.Wire.Key → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode → Prop :=
fun preparedA argsOf childrenOf kA kV n cs =>
  (Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n ∧
      ∃ value heap calls,
        preparedA.ObsFn Ix.Cert.Aggr.ixAggrEntry (argsOf n.2.1) value heap calls ∧ childrenOf calls = cs) ∨
    ¬Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n ∧ cs = [] -/
#guard_msgs (whitespace := lax) in #print Ix.Cert.Aggr.RecursionPcdDepth.AggrWitnessed
/-- info: def Ix.Cert.Aggr.RecursionPcdDepth.AggregateExecRefines : Aiur.Modules.Prepared MultiStark.aggregateProgram →
  Aiur.Modules.Prepared MultiStark.recursionProgram →
    CertiFri.P3.Wire.Key →
      CertiFri.P3.Wire.Key →
        Ix.Cert.Aggr.Recursion.RomVerifier CertiFri.P3.ByteOracle.ByteAns Ix.Cert.Aggr.Recursion.ByteNode →
          (List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode) →
            (List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
                Ix.Cert.Aggr.Recursion.ByteNode → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns) →
              Prop :=
fun preparedA preparedR kA kV V childrenOf callsOf =>
  Ix.Cert.MultiStarkRefinement.RecursionSourceSound preparedR →
    ∀ (args : List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)) (value : Aiur.SourceValue Ix.Cert.MultiStark.Fp)
      (heap : Aiur.Heap Ix.Cert.MultiStark.Fp) (calls : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp)),
      preparedA.ObsFn Ix.Cert.Aggr.ixAggrEntry args value heap calls →
        ∀ c ∈ childrenOf calls,
          (V.verifyM c).Outcome (callsOf calls c) true (callsOf calls c) ∧
            (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV c →
              Ix.Cert.MultiStark.Pinned.batchPolicyOk kV (Ix.Cert.MultiStark.Pinned.proofMessagesBytes c.2.2) c.2.2 =
                true) -/
#guard_msgs (whitespace := lax) in #print Ix.Cert.Aggr.RecursionPcdDepth.AggregateExecRefines
/-- info: @Ix.Cert.Aggr.RecursionPcdDepth.ix_aggregation_consumer_sound_pcd_depth : ∀ {vkA vkV : ByteArray}
  {kA kV : CertiFri.P3.Wire.Key} {TA TV : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks}
  {sysA sysV : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest} {idx : ℕ},
  CertiFri.P3.Wire.decodeKey vkA = some kA →
    (Ix.Cert.MultiStark.Pinned.aiurProfile kA).keyChecksPinnedImported CertiFri.Stark.Preset.binary vkA TA false true =
        true →
      kA.toPinnedSystem = some sysA →
        CertiFri.P3.Wire.decodeKey vkV = some kV →
          (Ix.Cert.MultiStark.Pinned.aiurProfile kV).keyChecksPinnedImported CertiFri.Stark.Preset.binary vkV TV false
                true =
              true →
            kV.toPinnedSystem = some sysV →
              ∀ (L : Ix.Cert.IxVMBridge.IxVMLink kV sysV TV idx) (s₀ : CertiFri.P3.Digest),
                (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option ℕ),
                    Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
                      (Ix.Cert.MultiStark.Pinned.aiurProfile kA).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest
                          (CertiFri.P3.Wire.encodeKey kA) claimsBytes
                          (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes =
                        true) ∧
                  ∃ vA,
                    ∃ (hvA :
                      CertiFri.P3.ByteLink.ComputesByteVerifier
                        (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kA) kA
                          (sysA.withFixedCommit default) TA)
                        (Ix.Cert.Aggr.RecursionPinned.nodeQueries (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                          (sysA.withFixedCommit default) TA)
                        vA),
                      ∃ vV,
                        ∃ (hvV :
                          CertiFri.P3.ByteLink.ComputesByteVerifier
                            (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV
                              (sysV.withFixedCommit default) TV)
                            (Ix.Cert.Aggr.RecursionPinned.nodeQueries (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                              (sysV.withFixedCommit default) TV)
                            vV),
                          ∀ (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
                            (preparedR : Aiur.Modules.Prepared MultiStark.recursionProgram)
                            (argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp))
                            (childrenOf :
                              List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
                                List Ix.Cert.Aggr.Recursion.ByteNode)
                            (callsOf :
                              List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
                                Ix.Cert.Aggr.Recursion.ByteNode → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns)
                            (children :
                              CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns →
                                Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode)
                            (calls :
                              CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns →
                                Ix.Cert.Aggr.Recursion.ByteNode →
                                  Ix.Cert.Aggr.Recursion.ByteNode → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns),
                            have R :=
                              Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
                                Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV children calls;
                            Ix.Cert.Aggr.RecursionPcdDepth.AggregateExecRefines preparedA preparedR kA kV R.verifier
                                childrenOf callsOf →
                              Ix.Cert.MultiStarkRefinement.RecursionSourceSound preparedR →
                                ∀
                                  (Class :
                                    Ix.Cert.Aggr.Recursion.AdversaryClass CertiFri.P3.ByteOracle.ByteAns
                                      (CertiFri.P3.Digest × CertiFri.P3.Digest) Ix.Cert.Aggr.Recursion.ByteNode)
                                  (κ : ℕ → ℕ → ℝ),
                                  Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter
                                      (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA
                                        (sysV.withFixedCommit default) TV)
                                      R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV)
                                      (Ix.Cert.Aggr.RecursionPcdIx.VmChildHolds kA kV sysV TV)
                                      (Ix.Cert.Aggr.RecursionPcdDepth.AggrWitnessed preparedA argsOf childrenOf kA kV)
                                      κ →
                                    ∀ (A : Type)
                                      (adv :
                                        CertiFri.P3.Digest × CertiFri.P3.Digest →
                                          CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                      (Q : ℕ),
                                      (∀ (k : CertiFri.P3.Digest × CertiFri.P3.Digest), (adv k).QueryBound Q) →
                                        ∀
                                          (root :
                                            (CertiFri.P3.Digest × CertiFri.P3.Digest) × A →
                                              Ix.Cert.Aggr.Recursion.ByteNode),
                                          Class A adv root →
                                            ∀ (d : ℕ),
                                              have NS :=
                                                CertiFri.Exec.Stark.fixedRootQueries
                                                    CertiFri.P3.GoldilocksExt3.starkModel (sysA.withFixedCommit default)
                                                    TA +
                                                  CertiFri.Exec.Stark.fixedRootQueries
                                                    CertiFri.P3.GoldilocksExt3.starkModel (sysV.withFixedCommit default)
                                                    TV;
                                              ∃ Valid ch,
                                                (∀ (l : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns)
                                                    (n : Ix.Cert.Aggr.Recursion.ByteNode),
                                                    Valid l n →
                                                      ¬Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV n →
                                                        Ix.Cert.Aggr.RecursionPcdDepth.AggrWitnessed preparedA argsOf
                                                          childrenOf kA kV n (ch l n)) ∧
                                                  (∀ (l : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns)
                                                      (n : Ix.Cert.Aggr.Recursion.ByteNode),
                                                      R.Good l n →
                                                        ¬Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV n →
                                                          ch l n = R.children l n) ∧
                                                    (∀ (l : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns)
                                                        (n : Ix.Cert.Aggr.Recursion.ByteNode),
                                                        Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV n → ch l n = []) ∧
                                                      CertiFri.Oracle.OracleComp.prob
                                                          (fun r l =>
                                                            r.2 = true ∧
                                                              Ix.Cert.Aggr.RecursionConsumer.ConsumerFails kA kV idx ch
                                                                (root r.1) d l)
                                                          (Ix.Cert.Aggr.Recursion.experiment R.verifier
                                                            (Ix.Cert.Aggr.Recursion.afterSetup
                                                              (Ix.Cert.Aggr.RecursionPinned.twoKeySetup
                                                                (sysA.withFixedCommit default) TA
                                                                (sysV.withFixedCommit default) TV)
                                                              adv)
                                                            root)
                                                          [] ≤
                                                        ∑ i,
                                                            Ix.Cert.Aggr.RecursionPinned.twoKeyErr
                                                              (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                                              (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                                                              (sysA.withFixedCommit default)
                                                              (sysV.withFixedCommit default) TA TV
                                                              (Ix.Cert.Aggr.RecursionPinned.vmKeyedErr
                                                                (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                                                                (sysA.withFixedCommit default)
                                                                (sysV.withFixedCommit default) TA TV)
                                                              i
                                                              (NS +
                                                                (NS + (Q + R.verifier.queries) + R.verifier.queries)) +
                                                          ∑ k, κ (↑k) Q -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionPcdDepth.ix_aggregation_consumer_sound_pcd_depth
/-- info: @Ix.Cert.Aggr.RecursionPcdDepth.ix_consumer_depth_le : ∀ {PA : CertiFri.Stark.Profile} {kA kV : CertiFri.P3.Wire.Key}
  {sysA sysV : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {TA TV : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks} {NA NV : ℕ}
  {vA vV :
    CertiFri.P3.Digest × CertiFri.P3.Wire.PinnedBatch → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns Bool}
  {hvA : CertiFri.P3.ByteLink.ComputesByteVerifier (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf PA kA sysA TA) NA vA}
  {hvV :
    CertiFri.P3.ByteLink.ComputesByteVerifier
      (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV
        (sysV.withFixedCommit default) TV)
      NV vV}
  {idx : ℕ} {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram}
  {preparedR : Aiur.Modules.Prepared MultiStark.recursionProgram}
  {argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)}
  {childrenOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode}
  {callsOf :
    List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
      Ix.Cert.Aggr.Recursion.ByteNode → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns}
  {childrenR :
    CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns →
      Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode}
  {callsR :
    CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns →
      Ix.Cert.Aggr.Recursion.ByteNode →
        Ix.Cert.Aggr.Recursion.ByteNode → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns}
  {K : Type} {setup : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns K}
  {Class : Ix.Cert.Aggr.Recursion.AdversaryClass CertiFri.P3.ByteOracle.ByteAns K Ix.Cert.Aggr.Recursion.ByteNode}
  {κ₀ : ℕ → ℝ} {κ : ℕ → ℕ → ℝ} (L : Ix.Cert.IxVMBridge.IxVMLink kV sysV TV idx),
  kV.toPinnedSystem = some sysV →
    kV.preprocessedCommit = some #[CertiFri.P3.FixedKeygen.fixedRoot sysV TV] →
      (∀ (e : CertiFri.P3.Digest),
          CertiFri.P3.Wire.decodeKey (CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith kV e)) =
            some (CertiFri.P3.ByteLinkPinnedFixed.keyWith kV e)) →
        sysV.FixedOk →
          Ix.Cert.Aggr.RecursionPcdDepth.AggregateExecRefines preparedA preparedR kA kV
              (Ix.Cert.Aggr.RecursionPinned.twoKeyVerifier PA (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
                Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV)
              childrenOf callsOf →
            Ix.Cert.MultiStarkRefinement.RecursionSourceSound preparedR →
              Ix.Cert.Aggr.Recursion.RootKnowledgeAfter setup
                  (Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem PA (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
                    Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV childrenR callsR)
                  κ₀ →
                Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter setup
                    (Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem PA (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
                      Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV childrenR callsR)
                    Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV)
                    (Ix.Cert.Aggr.RecursionPcdIx.VmChildHolds kA kV sysV TV)
                    (Ix.Cert.Aggr.RecursionPcdDepth.AggrWitnessed preparedA argsOf childrenOf kA kV) κ →
                  ∀ {A : Type} (adv : K → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A) {Q : ℕ},
                    (∀ (k : K), (adv k).QueryBound Q) →
                      ∀ (root : K × A → Ix.Cert.Aggr.Recursion.ByteNode),
                        Class A adv root →
                          ∀ (d : ℕ),
                            ∃ Valid children,
                              (∀ (l : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns)
                                  (n : Ix.Cert.Aggr.Recursion.ByteNode),
                                  Valid l n →
                                    ¬Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV n →
                                      Ix.Cert.Aggr.RecursionPcdDepth.AggrWitnessed preparedA argsOf childrenOf kA kV n
                                        (children l n)) ∧
                                (∀ (l : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns)
                                    (n : Ix.Cert.Aggr.Recursion.ByteNode),
                                    (Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem PA
                                            (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
                                            Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV childrenR callsR).Good
                                        l n →
                                      ¬Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV n → children l n = childrenR l n) ∧
                                  (∀ (l : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns)
                                      (n : Ix.Cert.Aggr.Recursion.ByteNode),
                                      Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV n → children l n = []) ∧
                                    CertiFri.Oracle.OracleComp.prob
                                        (fun r l =>
                                          r.2 = true ∧
                                            Ix.Cert.Aggr.RecursionConsumer.ConsumerFails kA kV idx children (root r.1) d
                                              l)
                                        (Ix.Cert.Aggr.Recursion.experiment
                                          (Ix.Cert.Aggr.RecursionPinned.twoKeyVerifier PA
                                            (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
                                            Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV)
                                          (Ix.Cert.Aggr.Recursion.afterSetup setup adv) root)
                                        [] ≤
                                      κ₀ Q + ∑ k, κ (↑k) Q -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionPcdDepth.ix_consumer_depth_le
/-- info: @Ix.Cert.Aggr.RecursionPcdDepth.ix_consumer_one_le : ∀ {PA : CertiFri.Stark.Profile} {kA kV : CertiFri.P3.Wire.Key}
  {sysA sysV : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {TA TV : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks} {NA NV : ℕ}
  {vA vV :
    CertiFri.P3.Digest × CertiFri.P3.Wire.PinnedBatch → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns Bool}
  {hvA : CertiFri.P3.ByteLink.ComputesByteVerifier (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf PA kA sysA TA) NA vA}
  {hvV :
    CertiFri.P3.ByteLink.ComputesByteVerifier
      (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV
        (sysV.withFixedCommit default) TV)
      NV vV}
  {idx : ℕ} {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram}
  {preparedR : Aiur.Modules.Prepared MultiStark.recursionProgram}
  {argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)}
  {childrenOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode}
  {callsOf :
    List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
      Ix.Cert.Aggr.Recursion.ByteNode → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns}
  {childrenR :
    CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns →
      Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode}
  {callsR :
    CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns →
      Ix.Cert.Aggr.Recursion.ByteNode →
        Ix.Cert.Aggr.Recursion.ByteNode → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns}
  {K : Type} {setup : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns K}
  {Class : Ix.Cert.Aggr.Recursion.AdversaryClass CertiFri.P3.ByteOracle.ByteAns K Ix.Cert.Aggr.Recursion.ByteNode}
  {κ₀ : ℕ → ℝ} {κ : ℕ → ℕ → ℝ} (L : Ix.Cert.IxVMBridge.IxVMLink kV sysV TV idx),
  kV.toPinnedSystem = some sysV →
    kV.preprocessedCommit = some #[CertiFri.P3.FixedKeygen.fixedRoot sysV TV] →
      (∀ (e : CertiFri.P3.Digest),
          CertiFri.P3.Wire.decodeKey (CertiFri.P3.Wire.encodeKey (CertiFri.P3.ByteLinkPinnedFixed.keyWith kV e)) =
            some (CertiFri.P3.ByteLinkPinnedFixed.keyWith kV e)) →
        sysV.FixedOk →
          Ix.Cert.Aggr.RecursionPcdDepth.AggregateExecRefines preparedA preparedR kA kV
              (Ix.Cert.Aggr.RecursionPinned.twoKeyVerifier PA (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
                Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV)
              childrenOf callsOf →
            Ix.Cert.MultiStarkRefinement.RecursionSourceSound preparedR →
              (∀ (l : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns) (n : Ix.Cert.Aggr.Recursion.ByteNode),
                  ¬Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n → childrenR l n = []) →
                Ix.Cert.Aggr.Recursion.RootKnowledgeAfter setup
                    (Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem PA (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
                      Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV childrenR callsR)
                    κ₀ →
                  Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter setup
                      (Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem PA (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
                        Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV childrenR callsR)
                      Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV)
                      (Ix.Cert.Aggr.RecursionPcdIx.VmChildHolds kA kV sysV TV)
                      (Ix.Cert.Aggr.RecursionPcdDepth.AggrWitnessed preparedA argsOf childrenOf kA kV) κ →
                    ∀ {A : Type} (adv : K → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A) {Q : ℕ},
                      (∀ (k : K), (adv k).QueryBound Q) →
                        ∀ (root : K × A → Ix.Cert.Aggr.Recursion.ByteNode),
                          Class A adv root →
                            CertiFri.Oracle.OracleComp.prob
                                (fun r l =>
                                  r.2 = true ∧
                                    Ix.Cert.Aggr.RecursionConsumer.ConsumerFails kA kV idx childrenR (root r.1) 1 l)
                                (Ix.Cert.Aggr.Recursion.experiment
                                  (Ix.Cert.Aggr.RecursionPinned.twoKeyVerifier PA
                                    (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
                                    Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV)
                                  (Ix.Cert.Aggr.Recursion.afterSetup setup adv) root)
                                [] ≤
                              κ₀ Q + κ 0 Q -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionPcdDepth.ix_consumer_one_le
/-- info: @Ix.Cert.Aggr.RecursionPcdDepth.childSound_of_childKnowledge : ∀ {X : Type} {Y : X → Type} [inst : DecidableEq X]
  {Node : Type} [inst_1 : (x : X) → Fintype (Y x)] {K : Type} {setup : CertiFri.Oracle.OracleComp Y K}
  {R : Ix.Cert.Aggr.Recursion.RecSystem Y Node} {Class : Ix.Cert.Aggr.Recursion.AdversaryClass Y K Node}
  {Leaf Holds : Node → Prop} {Witnessed : Node → List Node → Prop} {κ : ℕ → ℕ → ℝ},
  Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter setup R Class Leaf Holds Witnessed κ →
    (∀ (n : Node), ¬Leaf n → Holds n) → Ix.Cert.Aggr.Recursion.ChildSoundAfter setup R Class Holds (κ 0) -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionPcdDepth.childSound_of_childKnowledge
/-- info: @Ix.Cert.Aggr.RecursionPcdDepth.childKnowledge_of_forall : ∀ {X : Type} {Y : X → Type} [inst : DecidableEq X]
  {Node : Type} [inst_1 : (x : X) → Fintype (Y x)] [∀ (x : X), Nonempty (Y x)] {K : Type}
  (setup : CertiFri.Oracle.OracleComp Y K) (R : Ix.Cert.Aggr.Recursion.RecSystem Y Node)
  (Class : Ix.Cert.Aggr.Recursion.AdversaryClass Y K Node) (Leaf Holds : Node → Prop)
  (Witnessed : Node → List Node → Prop),
  (∀ (l : CertiFri.Oracle.Log Y) (n : Node), R.Good l n → Leaf n → Holds n) →
    (∀ (l : CertiFri.Oracle.Log Y) (n : Node), R.Good l n → ¬Leaf n → Witnessed n (R.children l n)) →
      (∀ (l : CertiFri.Oracle.Log Y) (n : Node), R.Good l n → ∀ c ∈ R.children l n, R.Good l c) →
        Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter setup R Class Leaf Holds Witnessed fun x x_1 => 0 -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionPcdDepth.childKnowledge_of_forall
/-- info: Ix.Cert.Aggr.RecursionPcdDepth.falseChild_childKnowledge : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter
  (CertiFri.Oracle.OracleComp.pure ()) Ix.Cert.Aggr.Recursion.falseChild
  (Ix.Cert.Aggr.Recursion.allAdversaries Unit Bool) (fun b => b = false) (fun b => b = false) (fun x cs => cs = [false])
  fun x x_1 => 0 -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionPcdDepth.falseChild_childKnowledge
/-- info: @Ix.Cert.Aggr.RecursionPcdDepth.ixChildKnowledge_of_closed : ∀ {PA : CertiFri.Stark.Profile}
  {kA kV : CertiFri.P3.Wire.Key} {sysA sysV : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {TA TV : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks} {NA NV : ℕ}
  {vA vV :
    CertiFri.P3.Digest × CertiFri.P3.Wire.PinnedBatch → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns Bool}
  {hvA : CertiFri.P3.ByteLink.ComputesByteVerifier (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf PA kA sysA TA) NA vA}
  {hvV :
    CertiFri.P3.ByteLink.ComputesByteVerifier
      (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV
        (sysV.withFixedCommit default) TV)
      NV vV}
  {children :
    CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns →
      Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode}
  {calls :
    CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns →
      Ix.Cert.Aggr.Recursion.ByteNode →
        Ix.Cert.Aggr.Recursion.ByteNode → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns}
  {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram}
  {preparedR : Aiur.Modules.Prepared MultiStark.recursionProgram}
  {argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)}
  {childrenOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode}
  {callsOf :
    List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
      Ix.Cert.Aggr.Recursion.ByteNode → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns}
  {b : ℕ} {K : Type} (setup : CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns K)
  (Class : Ix.Cert.Aggr.Recursion.AdversaryClass CertiFri.P3.ByteOracle.ByteAns K Ix.Cert.Aggr.Recursion.ByteNode),
  Ix.Cert.Aggr.RecursionIx.AggregateSourceRefines preparedA preparedR (Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV)
      (Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem PA (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
        Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV children calls)
      argsOf childrenOf callsOf b →
    (∀ (l : CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns) (n : Ix.Cert.Aggr.Recursion.ByteNode),
        (Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem PA (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
                Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV children calls).Good
            l n →
          ∀ c ∈ children l n,
            (Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem PA (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
                  Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV children calls).Good
              l c) →
      Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter setup
        (Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem PA (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
          Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV children calls)
        Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.RecursionPcdIx.VmChildHolds kA kV sysV TV)
        (Ix.Cert.Aggr.RecursionPcdDepth.AggrWitnessed preparedA argsOf childrenOf kA kV) fun x x_1 => 0 -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionPcdDepth.ixChildKnowledge_of_closed
/-- info: @Ix.Cert.Aggr.RecursionPcdDepth.not_childKnowledge_leafChild : ∀ {κ : ℕ → ℕ → ℝ},
  κ 0 0 < 1 →
    ¬Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (CertiFri.Oracle.OracleComp.pure ())
        Ix.Cert.Aggr.RecursionPcdDepth.leafChild (Ix.Cert.Aggr.Recursion.allAdversaries Unit Bool) (fun b => b = false)
        (fun x => False) (fun x x_1 => True) κ -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionPcdDepth.not_childKnowledge_leafChild
/-- info: @Ix.Cert.Aggr.RecursionPcdDepth.childPolicyRefines_of_execRefines : ∀
  {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram}
  {preparedR : Aiur.Modules.Prepared MultiStark.recursionProgram} {kA kV : CertiFri.P3.Wire.Key}
  {R : Ix.Cert.Aggr.Recursion.RecSystem CertiFri.P3.ByteOracle.ByteAns Ix.Cert.Aggr.Recursion.ByteNode}
  {argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)}
  {childrenOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode}
  {callsOf :
    List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
      Ix.Cert.Aggr.Recursion.ByteNode → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns}
  {b : ℕ},
  Ix.Cert.Aggr.RecursionIx.AggregateSourceRefines preparedA preparedR (Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV) R
      argsOf childrenOf callsOf b →
    Ix.Cert.Aggr.RecursionPcdDepth.AggregateExecRefines preparedA preparedR kA kV R.verifier childrenOf callsOf →
      Ix.Cert.Aggr.RecursionConsumer.ChildPolicyRefines preparedR kA kV R -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionPcdDepth.childPolicyRefines_of_execRefines
/-- info: 'Ix.Cert.Aggr.RecursionPcdDepth.ix_aggregation_consumer_sound_pcd_depth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionPcdDepth.ix_aggregation_consumer_sound_pcd_depth
/-- info: 'Ix.Cert.Aggr.RecursionPcdDepth.not_childKnowledge_leafChild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionPcdDepth.not_childKnowledge_leafChild
/-- info: 'Ix.Cert.Aggr.RecursionPcdDepth.ixChildKnowledge_of_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionPcdDepth.ixChildKnowledge_of_closed
/-- info: def Ix.Cert.Aggr.Recursion.LoadBounded : {X : Type} →
  {Y : X → Type} → {Node ι K : Type} → (ι → X → ℕ) → (ι → ℕ) → Ix.Cert.Aggr.Recursion.AdversaryClass Y K Node :=
fun {X} {Y} {Node ι K} wt W x adv x_1 => ∀ (i : ι) (k : K), CertiFri.Oracle.OracleComp.QueryCost (wt i) (adv k) (W i) -/
#guard_msgs (whitespace := lax) in #print Ix.Cert.Aggr.Recursion.LoadBounded
/-- info: def Ix.Cert.Aggr.Recursion.RootKnowledgeAfterLoad : {X : Type} →
  {Y : X → Type} →
    [DecidableEq X] →
      {Node : Type} →
        [(x : X) → Fintype (Y x)] →
          {K ι : Type} →
            CertiFri.Oracle.OracleComp Y K →
              Ix.Cert.Aggr.Recursion.RecSystem Y Node → (ι → X → ℕ) → (ℕ → (ι → ℕ) → ℝ) → Prop :=
fun {X} {Y} [DecidableEq X] {Node} [(x : X) → Fintype (Y x)] {K ι} setup R wt κ₀ =>
  ∀ (A : Type) (adv : K → CertiFri.Oracle.OracleComp Y A) (Q : ℕ) (W : ι → ℕ),
    (∀ (k : K), (adv k).QueryBound Q) →
      ∀ (root : K × A → Node),
        Ix.Cert.Aggr.Recursion.LoadBounded wt W A adv root →
          CertiFri.Oracle.OracleComp.prob (fun r l => r.2 = true ∧ ¬R.Good l (root r.1))
              (Ix.Cert.Aggr.Recursion.experiment R.verifier (Ix.Cert.Aggr.Recursion.afterSetup setup adv) root) [] ≤
            κ₀ Q W -/
#guard_msgs (whitespace := lax) in #print Ix.Cert.Aggr.Recursion.RootKnowledgeAfterLoad
/-- info: def Ix.Cert.Aggr.RecursionPinnedTight.simBound : ℕ → ℕ → ℕ → ℕ → ℝ :=
fun NT SQ Qc Wc =>
  ↑(5 * Qc + SQ) / 2 ^ 128 + 3 * ↑(Wc + Qc * 9 + SQ + NT) ^ 2 / 2 ^ 257 +
    CertiFri.P3.ByteLinkHybrid.hybridLossCost (Wc + Qc * 9) Qc -/
#guard_msgs (whitespace := lax) in #print Ix.Cert.Aggr.RecursionPinnedTight.simBound
/-- info: def Ix.Cert.Aggr.RecursionPinnedTight.keyTightErr : CertiFri.Stark.Profile →
  CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest →
    CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks → ℕ → ℕ → ℝ :=
fun P sys T Qc Wc =>
  Ix.Cert.Aggr.RecursionPinnedTight.simBound
    (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T)
    (P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32) Qc Wc -/
#guard_msgs (whitespace := lax) in #print Ix.Cert.Aggr.RecursionPinnedTight.keyTightErr
/-- info: def Ix.Cert.Aggr.RecursionPinnedTight.twoKeyTightErr : CertiFri.Stark.Profile →
  CertiFri.Stark.Profile →
    CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest →
      CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest →
        CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks →
          CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks → ℕ → ℕ → ℕ → (Bool → ℕ) → Bool → ℝ :=
fun PA PV sysA sysV TA TV NS ND Q W b =>
  have P := bif b then PA else PV;
  Ix.Cert.Aggr.RecursionPinnedTight.keyTightErr P (bif b then sysA else sysV) (bif b then TA else TV) (NS + Q + ND)
    (NS * (P.bounds.shards + 1) + W b + ND * (P.bounds.shards + 1)) -/
#guard_msgs (whitespace := lax) in #print Ix.Cert.Aggr.RecursionPinnedTight.twoKeyTightErr
/-- info: def Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad : CertiFri.Stark.Profile →
  CertiFri.Stark.Profile → Bool → CertiFri.P3.DomainSep.KeyedInput → ℕ :=
fun PA PV b =>
  CertiFri.P3.TranscriptSim.transcriptLoad CertiFri.P3.DomainSep.v6Batch ((bif b then PA else PV).bounds.shards + 1) -/
#guard_msgs (whitespace := lax) in #print Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad
/-- info: @Ix.Cert.Aggr.RecursionPinnedTight.twoKey_rootKnowledge_tight : ∀ {PA PV : CertiFri.Stark.Profile}
  {kA kV : CertiFri.P3.Wire.Key} {sysA sysV : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {TA TV : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks} (msgsOf : ByteArray → ByteArray),
  kA.wireOk = true →
    (CertiFri.P3.ByteLinkPinnedFixed.keyWith kA default).check = true →
      (CertiFri.P3.ByteLinkPinnedFixed.keyWith kA default).toPinnedSystem = some sysA →
        CertiFri.Exec.Stark.fixedTraceOk sysA TA = true →
          PA.multiArity = false →
            PA.fri.logBlowup = 2 →
              128 ≤ PA.fri.numQueries →
                PA.fri.queryPowBits = 20 →
                  PA.fri.commitPowBits ≤ 64 →
                    sysA.admissible = true →
                      CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 5 PA.bounds sysA = true →
                        CertiFri.Stark.Admissible.mainWidthOk sysA = true →
                          CertiFri.Stark.Admissible.constraintsPlainOk sysA = true →
                            ∀ (s₀ : CertiFri.P3.Digest),
                              kV.wireOk = true →
                                (CertiFri.P3.ByteLinkPinnedFixed.keyWith kV default).check = true →
                                  (CertiFri.P3.ByteLinkPinnedFixed.keyWith kV default).toPinnedSystem = some sysV →
                                    CertiFri.Exec.Stark.fixedTraceOk sysV TV = true →
                                      PV.multiArity = false →
                                        PV.fri.logBlowup = 2 →
                                          128 ≤ PV.fri.numQueries →
                                            PV.fri.queryPowBits = 20 →
                                              PV.fri.commitPowBits ≤ 64 →
                                                sysV.admissible = true →
                                                  CertiFri.Stark.Admissible.pinningOk CertiFri.P3.Goldilocks.order 3 5
                                                        PV.bounds sysV =
                                                      true →
                                                    CertiFri.Stark.Admissible.mainWidthOk sysV = true →
                                                      CertiFri.Stark.Admissible.constraintsPlainOk sysV = true →
                                                        ∃ vA,
                                                          ∃ (hvA :
                                                            CertiFri.P3.ByteLink.ComputesByteVerifier
                                                              (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf PA kA sysA
                                                                TA)
                                                              (Ix.Cert.Aggr.RecursionPinned.nodeQueries PA sysA TA) vA),
                                                            ∃ vV,
                                                              ∃ (hvV :
                                                                CertiFri.P3.ByteLink.ComputesByteVerifier
                                                                  (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf PV kV
                                                                    sysV TV)
                                                                  (Ix.Cert.Aggr.RecursionPinned.nodeQueries PV sysV TV)
                                                                  vV),
                                                                ∀
                                                                  (children :
                                                                    CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns →
                                                                      Ix.Cert.Aggr.Recursion.ByteNode →
                                                                        List Ix.Cert.Aggr.Recursion.ByteNode)
                                                                  (calls :
                                                                    CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns →
                                                                      Ix.Cert.Aggr.Recursion.ByteNode →
                                                                        Ix.Cert.Aggr.Recursion.ByteNode →
                                                                          CertiFri.Oracle.Log
                                                                            CertiFri.P3.ByteOracle.ByteAns),
                                                                  Ix.Cert.Aggr.Recursion.RootKnowledgeAfterLoad
                                                                    (Ix.Cert.Aggr.RecursionPinned.twoKeySetup sysA TA
                                                                      sysV TV)
                                                                    (Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem PA PV
                                                                      kA kV msgsOf hvA hvV children calls)
                                                                    (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad PA PV)
                                                                    fun Q W =>
                                                                    ∑ i,
                                                                      Ix.Cert.Aggr.RecursionPinnedTight.twoKeyTightErr
                                                                        PA PV sysA sysV TA TV
                                                                        (CertiFri.Exec.Stark.fixedRootQueries
                                                                            CertiFri.P3.GoldilocksExt3.starkModel sysA
                                                                            TA +
                                                                          CertiFri.Exec.Stark.fixedRootQueries
                                                                            CertiFri.P3.GoldilocksExt3.starkModel sysV
                                                                            TV)
                                                                        (Ix.Cert.Aggr.RecursionPinned.twoKeyVerifier PA
                                                                            PV kA kV msgsOf hvA hvV).queries
                                                                        Q W i -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionPinnedTight.twoKey_rootKnowledge_tight
/-- info: Ix.Cert.Aggr.RecursionPinnedTight.loadBounded_twoKeyLoad : ∀ (PA PV : CertiFri.Stark.Profile) {K A : Type}
  {adv : K → CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A} {Q : ℕ},
  (∀ (k : K), (adv k).QueryBound Q) →
    ∀ (root : K × A → Ix.Cert.Aggr.Recursion.ByteNode),
      Ix.Cert.Aggr.Recursion.LoadBounded (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad PA PV)
        (fun b => Q * ((bif b then PA else PV).bounds.shards + 1)) A adv root -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionPinnedTight.loadBounded_twoKeyLoad
/-- info: @Ix.Cert.Aggr.RecursionPinnedTight.keyTightErr_le_keyedBound : ∀ {P : CertiFri.Stark.Profile}
  {sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest}
  {T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks} {Qc Wc X : ℕ},
  Qc ≤
      CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T + X +
        (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T +
          CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards) →
    Wc ≤ Qc * (P.bounds.shards + 1) →
      Ix.Cert.Aggr.RecursionPinnedTight.keyTightErr P sys T Qc Wc ≤ Ix.Cert.Aggr.RecursionPinned.keyedBound P sys T X -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionPinnedTight.keyTightErr_le_keyedBound
/-- info: Ix.Cert.Aggr.RecursionPinnedTight.keyTightErr_le_of_le_pow : ∀ (P : CertiFri.Stark.Profile)
  (sys : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest)
  (T : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks) (Qc Wc k : ℕ),
  CertiFri.P3.TightBound.tightQueries P.bounds.shards
            (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T)
            (CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards) Qc Wc +
          P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32 +
        CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T ≤
      2 ^ k →
    Ix.Cert.Aggr.RecursionPinnedTight.keyTightErr P sys T Qc Wc ≤
      ↑(5 *
                (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T + Qc +
                  (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T +
                    CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards)) +
              P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32) /
          2 ^ 128 +
        7 * 2 ^ k *
            ↑(CertiFri.P3.TightBound.tightQueries P.bounds.shards
                    (CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T)
                    (CertiFri.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards) Qc Wc +
                  P.bounds.shards * CertiFri.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32 +
                CertiFri.Exec.Stark.fixedRootQueries CertiFri.P3.GoldilocksExt3.starkModel sys T) /
          2 ^ 257 -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionPinnedTight.keyTightErr_le_of_le_pow
/-- info: @Ix.Cert.Aggr.Recursion.loadBounded_of_queryBound : ∀ {X : Type} {Y : X → Type} {Node ι K A : Type} {wt : ι → X → ℕ}
  {B : ι → ℕ},
  (∀ (i : ι) (x : X), wt i x ≤ B i) →
    ∀ {adv : K → CertiFri.Oracle.OracleComp Y A} {Q : ℕ},
      (∀ (k : K), (adv k).QueryBound Q) →
        ∀ (root : K × A → Node), Ix.Cert.Aggr.Recursion.LoadBounded wt (fun i => Q * B i) A adv root -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.Recursion.loadBounded_of_queryBound
/-- info: @Ix.Cert.Aggr.Recursion.rootKnowledgeAfter_of_load : ∀ {X : Type} {Y : X → Type} [inst : DecidableEq X] {Node : Type}
  [inst_1 : (x : X) → Fintype (Y x)] {K ι : Type} {setup : CertiFri.Oracle.OracleComp Y K}
  {R : Ix.Cert.Aggr.Recursion.RecSystem Y Node} {wt : ι → X → ℕ} {κ₀ : ℕ → (ι → ℕ) → ℝ},
  Ix.Cert.Aggr.Recursion.RootKnowledgeAfterLoad setup R wt κ₀ →
    ∀ {B : ι → ℕ},
      (∀ (i : ι) (x : X), wt i x ≤ B i) →
        Ix.Cert.Aggr.Recursion.RootKnowledgeAfter setup R fun Q => κ₀ Q fun i => Q * B i -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.Recursion.rootKnowledgeAfter_of_load
/-- info: @Ix.Cert.Aggr.RecursionPcdIxTight.ix_aggregation_consumer_sound_pcd_tight : ∀ {vkA vkV : ByteArray}
  {kA kV : CertiFri.P3.Wire.Key} {TA TV : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks}
  {sysA sysV : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest} {idx : ℕ},
  CertiFri.P3.Wire.decodeKey vkA = some kA →
    (Ix.Cert.MultiStark.Pinned.aiurProfile kA).keyChecksPinnedImported CertiFri.Stark.Preset.binary vkA TA false true =
        true →
      kA.toPinnedSystem = some sysA →
        CertiFri.P3.Wire.decodeKey vkV = some kV →
          (Ix.Cert.MultiStark.Pinned.aiurProfile kV).keyChecksPinnedImported CertiFri.Stark.Preset.binary vkV TV false
                true =
              true →
            kV.toPinnedSystem = some sysV →
              ∀ (L : Ix.Cert.IxVMBridge.IxVMLink kV sysV TV idx) (s₀ : CertiFri.P3.Digest),
                (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option ℕ),
                    Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
                      (Ix.Cert.MultiStark.Pinned.aiurProfile kA).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest
                          (CertiFri.P3.Wire.encodeKey kA) claimsBytes
                          (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes =
                        true) ∧
                  ∃ vA,
                    ∃ (hvA :
                      CertiFri.P3.ByteLink.ComputesByteVerifier
                        (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kA) kA
                          (sysA.withFixedCommit default) TA)
                        (Ix.Cert.Aggr.RecursionPinned.nodeQueries (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                          (sysA.withFixedCommit default) TA)
                        vA),
                      ∃ vV,
                        ∃ (hvV :
                          CertiFri.P3.ByteLink.ComputesByteVerifier
                            (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV
                              (sysV.withFixedCommit default) TV)
                            (Ix.Cert.Aggr.RecursionPinned.nodeQueries (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                              (sysV.withFixedCommit default) TV)
                            vV),
                          ∀ (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
                            (preparedR : Aiur.Modules.Prepared MultiStark.recursionProgram)
                            (argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp))
                            (childrenOf :
                              List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
                                List Ix.Cert.Aggr.Recursion.ByteNode)
                            (callsOf :
                              List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
                                Ix.Cert.Aggr.Recursion.ByteNode → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns)
                            (children :
                              CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns →
                                Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode)
                            (calls :
                              CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns →
                                Ix.Cert.Aggr.Recursion.ByteNode →
                                  Ix.Cert.Aggr.Recursion.ByteNode → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns)
                            (b : ℕ),
                            have R :=
                              Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
                                Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV children calls;
                            Ix.Cert.Aggr.RecursionIx.AggregateSourceRefines preparedA preparedR
                                (Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV) R argsOf childrenOf callsOf b →
                              Ix.Cert.MultiStarkRefinement.RecursionSourceSound preparedR →
                                Ix.Cert.Aggr.RecursionConsumer.ChildPolicyRefines preparedR kA kV R →
                                  ∀
                                    (Class :
                                      Ix.Cert.Aggr.Recursion.AdversaryClass CertiFri.P3.ByteOracle.ByteAns
                                        (CertiFri.P3.Digest × CertiFri.P3.Digest) Ix.Cert.Aggr.Recursion.ByteNode)
                                    (κ : ℕ → ℝ),
                                    Ix.Cert.Aggr.Recursion.ChildSoundAfter
                                        (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA
                                          (sysV.withFixedCommit default) TV)
                                        R Class (Ix.Cert.Aggr.RecursionPcdIx.VmChildHolds kA kV sysV TV) κ →
                                      ∀ (A : Type)
                                        (adv :
                                          CertiFri.P3.Digest × CertiFri.P3.Digest →
                                            CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                        (Q : ℕ),
                                        (∀ (k : CertiFri.P3.Digest × CertiFri.P3.Digest), (adv k).QueryBound Q) →
                                          ∀
                                            (root :
                                              (CertiFri.P3.Digest × CertiFri.P3.Digest) × A →
                                                Ix.Cert.Aggr.Recursion.ByteNode),
                                            Class A adv root →
                                              ∀ (W : Bool → ℕ),
                                                Ix.Cert.Aggr.Recursion.LoadBounded
                                                    (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad
                                                      (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                                      (Ix.Cert.MultiStark.Pinned.aiurProfile kV))
                                                    W A adv root →
                                                  have NS :=
                                                    CertiFri.Exec.Stark.fixedRootQueries
                                                        CertiFri.P3.GoldilocksExt3.starkModel
                                                        (sysA.withFixedCommit default) TA +
                                                      CertiFri.Exec.Stark.fixedRootQueries
                                                        CertiFri.P3.GoldilocksExt3.starkModel
                                                        (sysV.withFixedCommit default) TV;
                                                  CertiFri.Oracle.OracleComp.prob
                                                      (fun r l =>
                                                        r.2 = true ∧
                                                          Ix.Cert.Aggr.RecursionConsumer.ConsumerFails kA kV idx
                                                            R.children (root r.1) 1 l)
                                                      (Ix.Cert.Aggr.Recursion.experiment R.verifier
                                                        (Ix.Cert.Aggr.Recursion.afterSetup
                                                          (Ix.Cert.Aggr.RecursionPinned.twoKeySetup
                                                            (sysA.withFixedCommit default) TA
                                                            (sysV.withFixedCommit default) TV)
                                                          adv)
                                                        root)
                                                      [] ≤
                                                    ∑ i,
                                                        Ix.Cert.Aggr.RecursionPinnedTight.twoKeyTightErr
                                                          (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                                          (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                                                          (sysA.withFixedCommit default) (sysV.withFixedCommit default)
                                                          TA TV NS R.verifier.queries Q W i +
                                                      κ Q -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionPcdIxTight.ix_aggregation_consumer_sound_pcd_tight
/-- info: @Ix.Cert.Aggr.RecursionPcdIxTight.ix_aggregation_consumer_sound_pcd_formal_tight : ∀ {vkA vkV : ByteArray}
  {kA kV : CertiFri.P3.Wire.Key} {TA : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks}
  {sysA sysV : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest} {groups : List (String × List String)}
  {id : String → Except String ℕ} {cert : IxVM.CompiledCert id} {ex : Aiur.Execution.Export IxVM.F},
  CertiFri.P3.Wire.decodeKey vkA = some kA →
    (Ix.Cert.MultiStark.Pinned.aiurProfile kA).keyChecksPinnedImported CertiFri.Stark.Preset.binary vkA TA false true =
        true →
      kA.toPinnedSystem = some sysA →
        CertiFri.P3.Wire.decodeKey vkV = some kV →
          Ix.Cert.MultiStark.FormalKey.buildExported groups = Except.ok ⟨id, cert⟩ →
            IxVM.source.exportExecution [IxVM.entry] = Except.ok ex →
              Ix.Cert.MultiStark.FormalKey.formalKeyOfCert cert ex = Except.ok kV →
                kV.toPinnedSystem = some sysV →
                  Ix.Cert.IxVMBridge.rootChecksB cert
                        (Ix.Cert.MultiStark.FormalKey.callableIndexOf
                          (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex))
                        Ix.Cert.MultiStark.FormalKey.entryIndex =
                      true →
                    ∀ {TV : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
                      TV =
                          Ix.Cert.MultiStark.FixedTables.fixedTrace sysV
                            (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val
                                (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex)).fixedTables →
                        (Ix.Cert.MultiStark.Pinned.aiurProfile kV).keyChecksPinnedImported CertiFri.Stark.Preset.binary
                              vkV TV false true =
                            true →
                          ∀ (s₀ : CertiFri.P3.Digest),
                            (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option ℕ),
                                Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
                                  (Ix.Cert.MultiStark.Pinned.aiurProfile kA).verifyBytesPinnedOf
                                      CertiFri.P3.Encoding.keyedDigest (CertiFri.P3.Wire.encodeKey kA) claimsBytes
                                      (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes =
                                    true) ∧
                              ∃ vA,
                                ∃ (hvA :
                                  CertiFri.P3.ByteLink.ComputesByteVerifier
                                    (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf
                                      (Ix.Cert.MultiStark.Pinned.aiurProfile kA) kA (sysA.withFixedCommit default) TA)
                                    (Ix.Cert.Aggr.RecursionPinned.nodeQueries (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                      (sysA.withFixedCommit default) TA)
                                    vA),
                                  ∃ vV,
                                    ∃ (hvV :
                                      CertiFri.P3.ByteLink.ComputesByteVerifier
                                        (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf
                                          (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV (sysV.withFixedCommit default)
                                          TV)
                                        (Ix.Cert.Aggr.RecursionPinned.nodeQueries
                                          (Ix.Cert.MultiStark.Pinned.aiurProfile kV) (sysV.withFixedCommit default) TV)
                                        vV),
                                      ∀ (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
                                        (preparedR : Aiur.Modules.Prepared MultiStark.recursionProgram)
                                        (argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp))
                                        (childrenOf :
                                          List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
                                            List Ix.Cert.Aggr.Recursion.ByteNode)
                                        (callsOf :
                                          List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
                                            Ix.Cert.Aggr.Recursion.ByteNode →
                                              CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns)
                                        (children :
                                          CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns →
                                            Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode)
                                        (calls :
                                          CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns →
                                            Ix.Cert.Aggr.Recursion.ByteNode →
                                              Ix.Cert.Aggr.Recursion.ByteNode →
                                                CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns)
                                        (b : ℕ),
                                        have R :=
                                          Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem
                                            (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                            (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
                                            Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV children calls;
                                        Ix.Cert.Aggr.RecursionIx.AggregateSourceRefines preparedA preparedR
                                            (Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV) R argsOf childrenOf callsOf b →
                                          Ix.Cert.MultiStarkRefinement.RecursionSourceSound preparedR →
                                            Ix.Cert.Aggr.RecursionConsumer.ChildPolicyRefines preparedR kA kV R →
                                              ∀
                                                (Class :
                                                  Ix.Cert.Aggr.Recursion.AdversaryClass CertiFri.P3.ByteOracle.ByteAns
                                                    (CertiFri.P3.Digest × CertiFri.P3.Digest)
                                                    Ix.Cert.Aggr.Recursion.ByteNode)
                                                (κ : ℕ → ℝ),
                                                Ix.Cert.Aggr.Recursion.ChildSoundAfter
                                                    (Ix.Cert.Aggr.RecursionPinned.twoKeySetup
                                                      (sysA.withFixedCommit default) TA (sysV.withFixedCommit default)
                                                      TV)
                                                    R Class (Ix.Cert.Aggr.RecursionPcdIx.VmChildHolds kA kV sysV TV) κ →
                                                  ∀ (A : Type)
                                                    (adv :
                                                      CertiFri.P3.Digest × CertiFri.P3.Digest →
                                                        CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                                    (Q : ℕ),
                                                    (∀ (k : CertiFri.P3.Digest × CertiFri.P3.Digest),
                                                        (adv k).QueryBound Q) →
                                                      ∀
                                                        (root :
                                                          (CertiFri.P3.Digest × CertiFri.P3.Digest) × A →
                                                            Ix.Cert.Aggr.Recursion.ByteNode),
                                                        Class A adv root →
                                                          ∀ (W : Bool → ℕ),
                                                            Ix.Cert.Aggr.Recursion.LoadBounded
                                                                (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad
                                                                  (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                                                  (Ix.Cert.MultiStark.Pinned.aiurProfile kV))
                                                                W A adv root →
                                                              have NS :=
                                                                CertiFri.Exec.Stark.fixedRootQueries
                                                                    CertiFri.P3.GoldilocksExt3.starkModel
                                                                    (sysA.withFixedCommit default) TA +
                                                                  CertiFri.Exec.Stark.fixedRootQueries
                                                                    CertiFri.P3.GoldilocksExt3.starkModel
                                                                    (sysV.withFixedCommit default) TV;
                                                              CertiFri.Oracle.OracleComp.prob
                                                                  (fun r l =>
                                                                    r.2 = true ∧
                                                                      Ix.Cert.Aggr.RecursionConsumer.ConsumerFails kA kV
                                                                        Ix.Cert.MultiStark.FormalKey.entryIndex
                                                                        R.children (root r.1) 1 l)
                                                                  (Ix.Cert.Aggr.Recursion.experiment R.verifier
                                                                    (Ix.Cert.Aggr.Recursion.afterSetup
                                                                      (Ix.Cert.Aggr.RecursionPinned.twoKeySetup
                                                                        (sysA.withFixedCommit default) TA
                                                                        (sysV.withFixedCommit default) TV)
                                                                      adv)
                                                                    root)
                                                                  [] ≤
                                                                ∑ i,
                                                                    Ix.Cert.Aggr.RecursionPinnedTight.twoKeyTightErr
                                                                      (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                                                      (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                                                                      (sysA.withFixedCommit default)
                                                                      (sysV.withFixedCommit default) TA TV NS
                                                                      R.verifier.queries Q W i +
                                                                  κ Q -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionPcdIxTight.ix_aggregation_consumer_sound_pcd_formal_tight
/-- info: @Ix.Cert.Aggr.RecursionPcdIxTight.ix_aggregation_consumer_sound_pcd_of_tight : ∀ {vkA vkV : ByteArray}
  {kA kV : CertiFri.P3.Wire.Key} {TA TV : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks}
  {sysA sysV : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest} {idx : ℕ},
  CertiFri.P3.Wire.decodeKey vkA = some kA →
    (Ix.Cert.MultiStark.Pinned.aiurProfile kA).keyChecksPinnedImported CertiFri.Stark.Preset.binary vkA TA false true =
        true →
      kA.toPinnedSystem = some sysA →
        CertiFri.P3.Wire.decodeKey vkV = some kV →
          (Ix.Cert.MultiStark.Pinned.aiurProfile kV).keyChecksPinnedImported CertiFri.Stark.Preset.binary vkV TV false
                true =
              true →
            kV.toPinnedSystem = some sysV →
              ∀ (L : Ix.Cert.IxVMBridge.IxVMLink kV sysV TV idx) (s₀ : CertiFri.P3.Digest),
                (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option ℕ),
                    Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
                      (Ix.Cert.MultiStark.Pinned.aiurProfile kA).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest
                          (CertiFri.P3.Wire.encodeKey kA) claimsBytes
                          (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes =
                        true) ∧
                  ∃ vA,
                    ∃ (hvA :
                      CertiFri.P3.ByteLink.ComputesByteVerifier
                        (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kA) kA
                          (sysA.withFixedCommit default) TA)
                        (Ix.Cert.Aggr.RecursionPinned.nodeQueries (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                          (sysA.withFixedCommit default) TA)
                        vA),
                      ∃ vV,
                        ∃ (hvV :
                          CertiFri.P3.ByteLink.ComputesByteVerifier
                            (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV
                              (sysV.withFixedCommit default) TV)
                            (Ix.Cert.Aggr.RecursionPinned.nodeQueries (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                              (sysV.withFixedCommit default) TV)
                            vV),
                          ∀ (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
                            (preparedR : Aiur.Modules.Prepared MultiStark.recursionProgram)
                            (argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp))
                            (childrenOf :
                              List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
                                List Ix.Cert.Aggr.Recursion.ByteNode)
                            (callsOf :
                              List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
                                Ix.Cert.Aggr.Recursion.ByteNode → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns)
                            (children :
                              CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns →
                                Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode)
                            (calls :
                              CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns →
                                Ix.Cert.Aggr.Recursion.ByteNode →
                                  Ix.Cert.Aggr.Recursion.ByteNode → CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns)
                            (b : ℕ),
                            have R :=
                              Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
                                Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV children calls;
                            Ix.Cert.Aggr.RecursionIx.AggregateSourceRefines preparedA preparedR
                                (Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV) R argsOf childrenOf callsOf b →
                              Ix.Cert.MultiStarkRefinement.RecursionSourceSound preparedR →
                                Ix.Cert.Aggr.RecursionConsumer.ChildPolicyRefines preparedR kA kV R →
                                  ∀
                                    (Class :
                                      Ix.Cert.Aggr.Recursion.AdversaryClass CertiFri.P3.ByteOracle.ByteAns
                                        (CertiFri.P3.Digest × CertiFri.P3.Digest) Ix.Cert.Aggr.Recursion.ByteNode)
                                    (κ : ℕ → ℝ),
                                    Ix.Cert.Aggr.Recursion.ChildSoundAfter
                                        (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA
                                          (sysV.withFixedCommit default) TV)
                                        R Class (Ix.Cert.Aggr.RecursionPcdIx.VmChildHolds kA kV sysV TV) κ →
                                      ∀ (A : Type)
                                        (adv :
                                          CertiFri.P3.Digest × CertiFri.P3.Digest →
                                            CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                        (Q : ℕ),
                                        (∀ (k : CertiFri.P3.Digest × CertiFri.P3.Digest), (adv k).QueryBound Q) →
                                          ∀
                                            (root :
                                              (CertiFri.P3.Digest × CertiFri.P3.Digest) × A →
                                                Ix.Cert.Aggr.Recursion.ByteNode),
                                            Class A adv root →
                                              have NS :=
                                                CertiFri.Exec.Stark.fixedRootQueries
                                                    CertiFri.P3.GoldilocksExt3.starkModel (sysA.withFixedCommit default)
                                                    TA +
                                                  CertiFri.Exec.Stark.fixedRootQueries
                                                    CertiFri.P3.GoldilocksExt3.starkModel (sysV.withFixedCommit default)
                                                    TV;
                                              CertiFri.Oracle.OracleComp.prob
                                                  (fun r l =>
                                                    r.2 = true ∧
                                                      Ix.Cert.Aggr.RecursionConsumer.ConsumerFails kA kV idx R.children
                                                        (root r.1) 1 l)
                                                  (Ix.Cert.Aggr.Recursion.experiment R.verifier
                                                    (Ix.Cert.Aggr.Recursion.afterSetup
                                                      (Ix.Cert.Aggr.RecursionPinned.twoKeySetup
                                                        (sysA.withFixedCommit default) TA (sysV.withFixedCommit default)
                                                        TV)
                                                      adv)
                                                    root)
                                                  [] ≤
                                                ∑ i,
                                                    Ix.Cert.Aggr.RecursionPinned.twoKeyErr
                                                      (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                                      (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                                                      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA
                                                      TV
                                                      (Ix.Cert.Aggr.RecursionPinned.vmKeyedErr
                                                        (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                                                        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA
                                                        TV)
                                                      i (NS + (NS + (Q + R.verifier.queries) + R.verifier.queries)) +
                                                  κ Q -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionPcdIxTight.ix_aggregation_consumer_sound_pcd_of_tight
/-- info: @Ix.Cert.Aggr.RecursionPcdIxTight.ix_aggregation_consumer_sound_pcd_formal_of_tight : ∀ {vkA vkV : ByteArray}
  {kA kV : CertiFri.P3.Wire.Key} {TA : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks}
  {sysA sysV : CertiFri.Stark.System CertiFri.P3.Goldilocks CertiFri.P3.Digest} {groups : List (String × List String)}
  {id : String → Except String ℕ} {cert : IxVM.CompiledCert id} {ex : Aiur.Execution.Export IxVM.F},
  CertiFri.P3.Wire.decodeKey vkA = some kA →
    (Ix.Cert.MultiStark.Pinned.aiurProfile kA).keyChecksPinnedImported CertiFri.Stark.Preset.binary vkA TA false true =
        true →
      kA.toPinnedSystem = some sysA →
        CertiFri.P3.Wire.decodeKey vkV = some kV →
          Ix.Cert.MultiStark.FormalKey.buildExported groups = Except.ok ⟨id, cert⟩ →
            IxVM.source.exportExecution [IxVM.entry] = Except.ok ex →
              Ix.Cert.MultiStark.FormalKey.formalKeyOfCert cert ex = Except.ok kV →
                kV.toPinnedSystem = some sysV →
                  Ix.Cert.IxVMBridge.rootChecksB cert
                        (Ix.Cert.MultiStark.FormalKey.callableIndexOf
                          (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex))
                        Ix.Cert.MultiStark.FormalKey.entryIndex =
                      true →
                    ∀ {TV : CertiFri.Exec.Stark.FixedTrace CertiFri.P3.Goldilocks},
                      TV =
                          Ix.Cert.MultiStark.FixedTables.fixedTrace sysV
                            (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val
                                (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex)).fixedTables →
                        (Ix.Cert.MultiStark.Pinned.aiurProfile kV).keyChecksPinnedImported CertiFri.Stark.Preset.binary
                              vkV TV false true =
                            true →
                          ∀ (s₀ : CertiFri.P3.Digest),
                            (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option ℕ),
                                Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
                                  (Ix.Cert.MultiStark.Pinned.aiurProfile kA).verifyBytesPinnedOf
                                      CertiFri.P3.Encoding.keyedDigest (CertiFri.P3.Wire.encodeKey kA) claimsBytes
                                      (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes =
                                    true) ∧
                              ∃ vA,
                                ∃ (hvA :
                                  CertiFri.P3.ByteLink.ComputesByteVerifier
                                    (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf
                                      (Ix.Cert.MultiStark.Pinned.aiurProfile kA) kA (sysA.withFixedCommit default) TA)
                                    (Ix.Cert.Aggr.RecursionPinned.nodeQueries (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                      (sysA.withFixedCommit default) TA)
                                    vA),
                                  ∃ vV,
                                    ∃ (hvV :
                                      CertiFri.P3.ByteLink.ComputesByteVerifier
                                        (CertiFri.P3.ByteLinkPinnedFixed.fixedCheckOf
                                          (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV (sysV.withFixedCommit default)
                                          TV)
                                        (Ix.Cert.Aggr.RecursionPinned.nodeQueries
                                          (Ix.Cert.MultiStark.Pinned.aiurProfile kV) (sysV.withFixedCommit default) TV)
                                        vV),
                                      ∀ (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
                                        (preparedR : Aiur.Modules.Prepared MultiStark.recursionProgram)
                                        (argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp))
                                        (childrenOf :
                                          List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
                                            List Ix.Cert.Aggr.Recursion.ByteNode)
                                        (callsOf :
                                          List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
                                            Ix.Cert.Aggr.Recursion.ByteNode →
                                              CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns)
                                        (children :
                                          CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns →
                                            Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode)
                                        (calls :
                                          CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns →
                                            Ix.Cert.Aggr.Recursion.ByteNode →
                                              Ix.Cert.Aggr.Recursion.ByteNode →
                                                CertiFri.Oracle.Log CertiFri.P3.ByteOracle.ByteAns)
                                        (b : ℕ),
                                        have R :=
                                          Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem
                                            (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                            (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
                                            Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV children calls;
                                        Ix.Cert.Aggr.RecursionIx.AggregateSourceRefines preparedA preparedR
                                            (Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV) R argsOf childrenOf callsOf b →
                                          Ix.Cert.MultiStarkRefinement.RecursionSourceSound preparedR →
                                            Ix.Cert.Aggr.RecursionConsumer.ChildPolicyRefines preparedR kA kV R →
                                              ∀
                                                (Class :
                                                  Ix.Cert.Aggr.Recursion.AdversaryClass CertiFri.P3.ByteOracle.ByteAns
                                                    (CertiFri.P3.Digest × CertiFri.P3.Digest)
                                                    Ix.Cert.Aggr.Recursion.ByteNode)
                                                (κ : ℕ → ℝ),
                                                Ix.Cert.Aggr.Recursion.ChildSoundAfter
                                                    (Ix.Cert.Aggr.RecursionPinned.twoKeySetup
                                                      (sysA.withFixedCommit default) TA (sysV.withFixedCommit default)
                                                      TV)
                                                    R Class (Ix.Cert.Aggr.RecursionPcdIx.VmChildHolds kA kV sysV TV) κ →
                                                  ∀ (A : Type)
                                                    (adv :
                                                      CertiFri.P3.Digest × CertiFri.P3.Digest →
                                                        CertiFri.Oracle.OracleComp CertiFri.P3.ByteOracle.ByteAns A)
                                                    (Q : ℕ),
                                                    (∀ (k : CertiFri.P3.Digest × CertiFri.P3.Digest),
                                                        (adv k).QueryBound Q) →
                                                      ∀
                                                        (root :
                                                          (CertiFri.P3.Digest × CertiFri.P3.Digest) × A →
                                                            Ix.Cert.Aggr.Recursion.ByteNode),
                                                        Class A adv root →
                                                          have NS :=
                                                            CertiFri.Exec.Stark.fixedRootQueries
                                                                CertiFri.P3.GoldilocksExt3.starkModel
                                                                (sysA.withFixedCommit default) TA +
                                                              CertiFri.Exec.Stark.fixedRootQueries
                                                                CertiFri.P3.GoldilocksExt3.starkModel
                                                                (sysV.withFixedCommit default) TV;
                                                          CertiFri.Oracle.OracleComp.prob
                                                              (fun r l =>
                                                                r.2 = true ∧
                                                                  Ix.Cert.Aggr.RecursionConsumer.ConsumerFails kA kV
                                                                    Ix.Cert.MultiStark.FormalKey.entryIndex R.children
                                                                    (root r.1) 1 l)
                                                              (Ix.Cert.Aggr.Recursion.experiment R.verifier
                                                                (Ix.Cert.Aggr.Recursion.afterSetup
                                                                  (Ix.Cert.Aggr.RecursionPinned.twoKeySetup
                                                                    (sysA.withFixedCommit default) TA
                                                                    (sysV.withFixedCommit default) TV)
                                                                  adv)
                                                                root)
                                                              [] ≤
                                                            ∑ i,
                                                                Ix.Cert.Aggr.RecursionPinned.twoKeyErr
                                                                  (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                                                  (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                                                                  (sysA.withFixedCommit default)
                                                                  (sysV.withFixedCommit default) TA TV
                                                                  (Ix.Cert.Aggr.RecursionPinned.vmKeyedErr
                                                                    (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                                                                    (sysA.withFixedCommit default)
                                                                    (sysV.withFixedCommit default) TA TV)
                                                                  i
                                                                  (NS +
                                                                    (NS + (Q + R.verifier.queries) +
                                                                      R.verifier.queries)) +
                                                              κ Q -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionPcdIxTight.ix_aggregation_consumer_sound_pcd_formal_of_tight
/-- info: 'Ix.Cert.Aggr.RecursionPcdIxTight.ix_aggregation_consumer_sound_pcd_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionPcdIxTight.ix_aggregation_consumer_sound_pcd_tight
/-- info: 'Ix.Cert.Aggr.RecursionPcdIxTight.ix_aggregation_consumer_sound_pcd_formal_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionPcdIxTight.ix_aggregation_consumer_sound_pcd_formal_tight
/-- info: 'Ix.Cert.Aggr.RecursionPcdIxTight.ix_aggregation_consumer_sound_pcd_of_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionPcdIxTight.ix_aggregation_consumer_sound_pcd_of_tight
/-- info: 'Ix.Cert.Aggr.RecursionPcdIxTight.ix_aggregation_consumer_sound_pcd_formal_of_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionPcdIxTight.ix_aggregation_consumer_sound_pcd_formal_of_tight
/-- info: 'Ix.Cert.Aggr.RecursionPinnedTight.twoKey_rootKnowledge_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionPinnedTight.twoKey_rootKnowledge_tight
