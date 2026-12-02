import Ix.Cert.Aggr.RecursionBytes
import Ix.Cert.Aggr.RecursionPinned
import Ix.Cert.Aggr.RecursionIx
import Ix.Cert.Aggr.RecursionDeployed
import Ix.Cert.Aggr.KeyCanonical
import Ix.Cert.Aggr.RecursionSim

/-! # Recursion soundness audit surface (`Ix.Cert.Aggr.RecursionAudit`)

Pins the statement of the named recursion assumption (`InCircuitHashesAreOracleQueries`), the
statement of the composition theorem (`prob_tree_not_good_le`), the statement of an IxVM leaf
(`RecursionIx.LeafHolds`, CertiFRI's `BatchStatementHoldsFieldPlainBase`), and the axioms of the
theorems
of `Ix.Cert.Aggr.Recursion`, `RecursionBytes`, `RecursionKeys`, `RecursionPinned`,
`RecursionIx` and `RecursionDeployed`: `[propext, Classical.choice, Quot.sound]` at most, no `sorry`, no custom
axiom, no `native_decide`.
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

/-- info: 'Ix.Cert.Aggr.KeyCanonical.encodeKey_of_decodeKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.KeyCanonical.encodeKey_of_decodeKey
/-- info: 'Ix.Cert.Aggr.KeyCanonical.decodeKey_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.KeyCanonical.decodeKey_injective
/-- info: 'Ix.Cert.Aggr.KeyCanonical.vk_eq_encodeKey_keyWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.KeyCanonical.vk_eq_encodeKey_keyWith
