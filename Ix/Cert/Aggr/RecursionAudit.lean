import Ix.Cert.Aggr.RecursionBytes
import Ix.Cert.Aggr.RecursionPinned
import Ix.Cert.Aggr.RecursionIx
import Ix.Cert.Aggr.RecursionDeployed
import Ix.Cert.Aggr.KeyCanonical
import Ix.Cert.Aggr.RecursionConsumer
import Ix.Cert.Aggr.RecursionPcdIx
import Ix.Cert.Aggr.RecursionPcdIxTight
import Ix.Cert.Aggr.RecursionPcdDepth


set_option pp.deepTerms true
set_option pp.maxSteps 100000000

set_option autoImplicit false

/-! # Recursion soundness audit surface (`Ix.Cert.Aggr.RecursionAudit`)

Pins the statement of an IxVM leaf (`RecursionIx.LeafHolds`, CertiFRI's
`BatchStatementHoldsFieldPlainBase`), the axioms of the theorems of `Ix.Cert.Aggr.Recursion`,
`RecursionBytes`, `RecursionKeys`, `RecursionPinned`, `RecursionIx`, `RecursionDeployed` and
`RecursionConsumer`: `[propext, Classical.choice, Quot.sound]` at most, no `sorry`, no custom
axiom, no `native_decide`; and the signatures of the headline theorems (`#check`) and of the
consumer event and Props (`#print`).

The headline is `RecursionPcdIxTight.ix_aggregation_consumer_sound_pcd_tight` (CertiFRI's tight root
error; the loose `RecursionPcdIx.ix_aggregation_consumer_sound_pcd` follows from it), under the
recursive-composition assumption `ChildSoundAfter`; trees of any depth are
`RecursionPcdDepth.ix_aggregation_consumer_sound_pcd_depth` under `ChildKnowledgeAfter`, and the
aggregation crossing inside the compression pipeline is `RecursionChain.pipeline_consumer_sound`
(locked in `RecursionChainAudit`).

## Negative result

`InCircuitHashesAreOracleQueries` (pinned below) asks that the hash evaluations of a valid
witness's circuit be the oracle's logged answers. `not_inCircuitHashesAreOracleQueries` refutes it
below error `1` as soon as a circuit table holds a value the oracle was not asked for, which is
what a circuit evaluating keyed BLAKE3 produces; it is a refuted shape, not an assumption of any
theorem here.
-/

/-- info: def Ix.Cert.Aggr.Recursion.InCircuitHashesAreOracleQueries : {X : Type} →
  {Y : X → Type} →
    [DecidableEq X] →
      {Node : Type} → [(x : X) → Fintype (Y x)] → Ix.Cert.Aggr.Recursion.RecSystem Y Node → (ℕ → ℝ) → Prop :=
fun {X} {Y} [DecidableEq X] {Node} [(x : X) → Fintype (Y x)] R δ =>
  ∀ (A : Type) (adv : Cryptix.CertiFRI.Oracle.OracleComp Y A) (Q : ℕ),
    adv.QueryBound Q →
      ∀ (out : A → Node),
        Cryptix.CertiFRI.Oracle.OracleComp.prob
            (fun r l =>
              Ix.Cert.Aggr.Recursion.Accepts R.verifier l (out r.1) ∧
                R.Good l (out r.1) ∧
                  ∃ c ∈ R.children l (out r.1), ¬Ix.Cert.Aggr.Recursion.CallsLogged (R.calls l (out r.1) c) l)
            (Ix.Cert.Aggr.Recursion.experiment R.verifier adv out) [] ≤
          δ Q -/
#guard_msgs (whitespace := lax) in #print Ix.Cert.Aggr.Recursion.InCircuitHashesAreOracleQueries
/-- info: @Ix.Cert.Aggr.Recursion.not_inCircuitHashesAreOracleQueries : ∀ {δ : ℕ → ℝ},
  Ix.Cert.Aggr.Recursion.InCircuitHashesAreOracleQueries Ix.Cert.Aggr.Recursion.unloggedCall δ → 1 ≤ δ 0 -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.Recursion.not_inCircuitHashesAreOracleQueries

/-- info: 'Ix.Cert.Aggr.Recursion.prob_le_experiment_logged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.prob_le_experiment_logged
/-- info: 'Ix.Cert.Aggr.Recursion.prob_logged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.prob_logged
/-- info: 'Ix.Cert.Aggr.Recursion.not_inCircuitHashesAreOracleQueries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.not_inCircuitHashesAreOracleQueries
/-- info: 'Ix.Cert.Aggr.Recursion.experiment_ofComputes' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.experiment_ofComputes
/-- info: 'Ix.Cert.Aggr.Recursion.accepts_ofComputes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.accepts_ofComputes

/-! ## Keys generated with the oracle and the two-key verifier -/

/-- info: 'Ix.Cert.Aggr.Recursion.prob_root_not_good_le_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.prob_root_not_good_le_after
/-- info: 'Ix.Cert.Aggr.Recursion.rootKnowledgeAfter_of_knowledgeSoundAfter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.rootKnowledgeAfter_of_knowledgeSoundAfter
/-- info: 'Ix.Cert.Aggr.Recursion.knowledgeSoundAfter_fixedNode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.knowledgeSoundAfter_fixedNode
/-- info: 'Ix.Cert.Aggr.RecursionPinned.keyedKnowledgeBound_v6_569' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionPinned.keyedKnowledgeBound_v6_569
/-- info: 'Ix.Cert.Aggr.RecursionPinned.knowledgeSoundAfter_keyed_v6_569' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionPinned.knowledgeSoundAfter_keyed_v6_569
/-- info: 'Ix.Cert.Aggr.RecursionPinned.twoKey_knowledgeSoundAfter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionPinned.twoKey_knowledgeSoundAfter
/-- info: 'Ix.Cert.Aggr.RecursionPinned.vmKeyedBound_v6_569' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionPinned.vmKeyedBound_v6_569
/-- info: 'Ix.Cert.Aggr.RecursionPinned.ix_knowledgeSoundAfter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionPinned.ix_knowledgeSoundAfter

section LeafStatement

open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionIx
open Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.ByteLinkPinned Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.Stark (System)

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
/-- info: 'Ix.Cert.Aggr.RecursionIx.checked_hyps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionIx.checked_hyps

/-! ## The deployed key bytes -/

/-- info: 'Ix.Cert.Aggr.RecursionDeployed.keyChecksPinnedImported_false_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionDeployed.keyChecksPinnedImported_false_false
/-- info: 'Ix.Cert.Aggr.RecursionDeployed.keyChecksPinnedImported_of_ixVerify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionDeployed.keyChecksPinnedImported_of_ixVerify
/-- info: 'Ix.Cert.Aggr.RecursionDeployed.deployed_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionDeployed.deployed_family
/-- info: 'Ix.Cert.Aggr.RecursionDeployed.twoKeySetup_keyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionDeployed.twoKeySetup_keyed

/-! ## The key decoder is canonical -/

/-- info: 'Cryptix.CertiFRI.P3.Wire.encodeKey_of_decodeKey' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cryptix.CertiFRI.P3.Wire.encodeKey_of_decodeKey
/-- info: 'Cryptix.CertiFRI.P3.Wire.decodeKey_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cryptix.CertiFRI.P3.Wire.decodeKey_injective
/-- info: 'Ix.Cert.Aggr.KeyCanonical.vk_eq_encodeKey_keyWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.KeyCanonical.vk_eq_encodeKey_keyWith

/-! ## The IxVM consumer statement of a leaf -/

/-- info: 'Ix.Cert.Aggr.RecursionConsumer.nodeAt_snoc' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionConsumer.nodeAt_snoc
/-- info: 'Ix.Cert.Aggr.RecursionConsumer.leafFacts_of_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionConsumer.leafFacts_of_accepted

/-! ## The deployed-key checks and the consumer event -/

/-- info: @Ix.Cert.Aggr.RecursionDeployed.keyChecksPinnedImported_of_ixVerify : ∀
  {vk claimsBytes proofBytes sourceBytes : ByteArray} {key : Cryptix.CertiFRI.P3.Wire.Key},
  Cryptix.CertiFRI.P3.Wire.decodeKey vk = some key →
    Ix.Cert.MultiStark.Pinned.ixVerifyAccepts vk claimsBytes proofBytes = true →
      Ix.Cert.MultiStark.FixedTables.programKeyCheck vk sourceBytes = true →
        Ix.Cert.MultiStark.Pinned.noFixedOk key = false →
          ∃ sys src,
            Ix.Cert.MultiStark.FixedTables.Source.ofBytes sourceBytes = some src ∧
              key.toPinnedSystem = some sys ∧
                (Ix.Cert.MultiStark.Pinned.aiurProfile key).keyChecksPinnedImported Cryptix.CertiFRI.Stark.Preset.binary vk
                    (Ix.Cert.MultiStark.FixedTables.fixedTrace sys src.fixedTables) false true =
                  true -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionDeployed.keyChecksPinnedImported_of_ixVerify
/-- info: def Ix.Cert.Aggr.RecursionConsumer.ConsumerFails : Cryptix.CertiFRI.P3.Wire.Key →
  Cryptix.CertiFRI.P3.Wire.Key →
    ℕ →
      (Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns →
          Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode) →
        Ix.Cert.Aggr.Recursion.ByteNode → ℕ → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Prop :=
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
/-- info: def Ix.Cert.Aggr.RecursionConsumer.ConsumerHolds : Ix.Cert.IxVMBridge.Digest16 → Prop :=
fun d =>
  ∀ (P : List (Aiur.Generic.SourceSemantics.Call IxVM_A.F) → Ix.Cert.IxVMBridge.Digest16 → Prop),
    IxVM.Refinement.CircuitSound P →
      ∃ value heap calls,
        Aiur.Generic.SourceSemantics.ObsFn IxVM_A.source.world IxVM.Refinement.verifyClaim [IxVM.Refinement.digestValue d]
            [] value heap calls ∧
          P calls d -/
#guard_msgs (whitespace := lax) in #print Ix.Cert.Aggr.RecursionConsumer.ConsumerHolds

/-! ## Signatures of the IxVM bridge theorems the consumer statement uses -/

/-- info: @Ix.Cert.IxVMBridge.ixvm_two_run_soundness_end_to_end : ∀ {vkBytes : ByteArray} {key : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {idx : ℕ} (L : Ix.Cert.IxVMBridge.IxVMLink key sys T idx),
  Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes = some key →
    Ix.Cert.MultiStark.Pinned.keyOk key = true →
      Ix.Cert.MultiStark.Pinned.keyedBaseOk key = true →
        Ix.Cert.MultiStark.Pinned.keyedPlainOk key = true →
          Ix.Cert.MultiStark.Pinned.noFixedOk key = false →
            key.toPinnedSystem = some sys →
              Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sys T = true →
                key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T] →
                  key.params.logBlowup = 2 →
                    128 ≤ key.params.numQueries →
                      key.params.queryPowBits = 20 →
                        ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                          (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option ℕ),
                              Ix.Cert.MultiStark.verifyBatchBytes vkBytes claimsBytes proofBytes maxLogDeg? = true →
                                Ix.Cert.MultiStark.Pinned.batchPolicyOk key
                                      (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes =
                                    true ∧
                                  (Ix.Cert.MultiStark.Pinned.aiurProfile key).verifyBytesPinnedOf
                                      Cryptix.CertiFRI.P3.Encoding.keyedDigest vkBytes claimsBytes
                                      (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes =
                                    true) ∧
                            (∀ (G : Cryptix.CertiFRI.P3.DomainSep.KeyedInput → Cryptix.CertiFRI.P3.Digest)
                                (claimsBytes messagesBytes proofBytes : ByteArray),
                                (Ix.Cert.MultiStark.Pinned.aiurProfile key).verifyBytesPinnedOf G vkBytes claimsBytes
                                    messagesBytes proofBytes =
                                  (Ix.Cert.MultiStark.Pinned.aiurProfile key).verifyBytesPinnedOf G
                                    (Cryptix.CertiFRI.P3.Wire.encodeKey key) claimsBytes messagesBytes proofBytes) ∧
                              Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith key (Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T) =
                                  key ∧
                                have P := Ix.Cert.MultiStark.Pinned.aiurProfile key;
                                have N := Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards;
                                have NT :=
                                  Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T;
                                have SQ :=
                                  P.bounds.shards *
                                    Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32;
                                ∃ verifyM,
                                  Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf P key sys T) (NT + N) verifyM ∧
                                    ∀ (A : Type)
                                      (adv : ByteArray → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                      (Q W : ℕ),
                                      (∀ (vk : ByteArray), (adv vk).QueryBound Q) →
                                        (∀ (vk : ByteArray),
                                            Cryptix.CertiFRI.Oracle.OracleComp.QueryCost
                                              (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch
                                                (P.bounds.shards + 1))
                                              (adv vk) W) →
                                          ∀ (outB outA : A → ByteArray × ByteArray × ByteArray),
                                            Cryptix.CertiFRI.Oracle.OracleComp.prob
                                                (fun out l =>
                                                  Ix.Cert.IxVMBridge.AcceptedIn key l out.1.1 (outB out.1.2.1) ∧
                                                    Ix.Cert.IxVMBridge.AcceptedIn key l out.1.1 (outA out.1.2.1) ∧
                                                      ∃ dB dA,
                                                        Ix.Cert.IxVMBridge.ClaimsFor idx dB (outB out.1.2.1).1 ∧
                                                          Ix.Cert.IxVMBridge.ClaimsFor idx dA (outA out.1.2.1).1 ∧
                                                            ¬Ix.Cert.IxVMBridge.Consumer2 dA dB)
                                                (Ix.Cert.IxVMBridge.twoBatchExperiment verifyM key sys T adv outB outA)
                                                [] ≤
                                              Cryptix.CertiFRI.P3.TightBound.tightBound P.bounds.shards NT N SQ Q W +
                                                Cryptix.CertiFRI.P3.TightBound.tightBound P.bounds.shards NT N SQ (Q + (NT + N))
                                                  (W + (NT + N) * (P.bounds.shards + 1)) -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.IxVMBridge.ixvm_two_run_soundness_end_to_end
/--
info: @Ix.Cert.IxVMBridge.ixvmLink_formalKey : ∀ {groups : List (String × List String)} {id : String → Except String ℕ}
  {cert : IxVM_A.CompiledCert id} {ex : Aiur.Execution.Export IxVM_A.F} {key : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  Ix.Cert.MultiStark.FormalKey.buildExported groups = Except.ok ⟨id, cert⟩ →
    IxVM_A.source.exportExecution [IxVM_A.entry] = Except.ok ex →
      Ix.Cert.MultiStark.FormalKey.formalKeyOfCert cert ex = Except.ok key →
        key.toPinnedSystem = some sys →
          ∀
            (R :
              Ix.Cert.IxVMBridge.RootFacts cert
                (Ix.Cert.MultiStark.FormalKey.callableIndexOf (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex))
                Ix.Cert.MultiStark.FormalKey.entryIndex),
            have T :=
              Ix.Cert.MultiStark.FixedTables.fixedTrace sys
                (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val
                    (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex)).fixedTables;
            key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T] ∧
              Nonempty (Ix.Cert.IxVMBridge.IxVMLink key sys T Ix.Cert.MultiStark.FormalKey.entryIndex)
-/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.IxVMBridge.ixvmLink_formalKey
/--
info: @Ix.Cert.IxVMBridge.ixvmLink_formalKey_of_checks : ∀ {groups : List (String × List String)}
  {id : String → Except String ℕ} {cert : IxVM_A.CompiledCert id} {ex : Aiur.Execution.Export IxVM_A.F}
  {key : Cryptix.CertiFRI.P3.Wire.Key} {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest},
  Ix.Cert.MultiStark.FormalKey.buildExported groups = Except.ok ⟨id, cert⟩ →
    IxVM_A.source.exportExecution [IxVM_A.entry] = Except.ok ex →
      Ix.Cert.MultiStark.FormalKey.formalKeyOfCert cert ex = Except.ok key →
        key.toPinnedSystem = some sys →
          Ix.Cert.IxVMBridge.rootChecksB cert
                (Ix.Cert.MultiStark.FormalKey.callableIndexOf (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex))
                Ix.Cert.MultiStark.FormalKey.entryIndex =
              true →
            have T :=
              Ix.Cert.MultiStark.FixedTables.fixedTrace sys
                (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val
                    (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex)).fixedTables;
            key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T] ∧
              Nonempty (Ix.Cert.IxVMBridge.IxVMLink key sys T Ix.Cert.MultiStark.FormalKey.entryIndex)
-/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.IxVMBridge.ixvmLink_formalKey_of_checks
/-- info: @Ix.Cert.IxVMBridge.consumer_of_fieldPlainBase : ∀ {key : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {idx : ℕ} (L : Ix.Cert.IxVMBridge.IxVMLink key sys T idx)
  {B : Cryptix.CertiFRI.Stark.BatchBounds} {pre : Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {d : Ix.Cert.IxVMBridge.Digest16},
  Cryptix.CertiFRI.Exec.Stark.BatchStatementHoldsFieldPlainBase Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T
      Cryptix.CertiFRI.P3.Goldilocks.toZMod B pre →
    Ix.Cert.MultiStark.Pinned.messagesOk key pre.headers.size pre.messages = true →
      Ix.Cert.MultiStark.Pinned.batchRowsOk key pre = true →
        (∀ q ∈ Cryptix.CertiFRI.Exec.Stark.shardPairs pre,
            (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
              2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight) →
          (∀ q ∈ Cryptix.CertiFRI.Exec.Stark.shardPairs pre,
              q.2.1.logDegrees.getD q.2.2.2 0 ≤ Cryptix.CertiFRI.TwoAdicOps.twoAdicity Cryptix.CertiFRI.P3.Goldilocks) →
            Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre + 1 < 2 ^ 63 →
              Ix.Cert.IxVMBridge.batchClaimsFp pre = [Ix.Cert.IxVMBridge.claimFp idx d] →
                ∀ (P : List (Aiur.Generic.SourceSemantics.Call IxVM_A.F) → Ix.Cert.IxVMBridge.Digest16 → Prop),
                  IxVM.Refinement.CircuitSound P →
                    ∃ value heap calls,
                      Aiur.Generic.SourceSemantics.ObsFn IxVM_A.source.world IxVM.Refinement.verifyClaim
                          [IxVM.Refinement.digestValue d] [] value heap calls ∧
                        P calls d -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.IxVMBridge.consumer_of_fieldPlainBase
/-- info: @Ix.Cert.IxVMBridge.consumer2_of_fieldPlainBase : ∀ {key : Cryptix.CertiFRI.P3.Wire.Key}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {idx : ℕ} (L : Ix.Cert.IxVMBridge.IxVMLink key sys T idx),
  IxVM.Consistency.CircuitComposed →
    ∀ {B : Cryptix.CertiFRI.Stark.BatchBounds}
      {preB preA : Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
      {dB dA : Ix.Cert.IxVMBridge.Digest16},
      Cryptix.CertiFRI.Exec.Stark.BatchStatementHoldsFieldPlainBase Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T
          Cryptix.CertiFRI.P3.Goldilocks.toZMod B preB →
        Cryptix.CertiFRI.Exec.Stark.BatchStatementHoldsFieldPlainBase Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T
            Cryptix.CertiFRI.P3.Goldilocks.toZMod B preA →
          Ix.Cert.MultiStark.Pinned.messagesOk key preB.headers.size preB.messages = true ∧
              Ix.Cert.MultiStark.Pinned.batchRowsOk key preB = true ∧
                (∀ q ∈ Cryptix.CertiFRI.Exec.Stark.shardPairs preB,
                    (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
                      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight) ∧
                  (∀ q ∈ Cryptix.CertiFRI.Exec.Stark.shardPairs preB,
                      q.2.1.logDegrees.getD q.2.2.2 0 ≤ Cryptix.CertiFRI.TwoAdicOps.twoAdicity Cryptix.CertiFRI.P3.Goldilocks) ∧
                    Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys preB + 1 < 2 ^ 63 ∧
                      Ix.Cert.IxVMBridge.batchClaimsFp preB = [Ix.Cert.IxVMBridge.claimFp idx dB] →
            Ix.Cert.MultiStark.Pinned.messagesOk key preA.headers.size preA.messages = true ∧
                Ix.Cert.MultiStark.Pinned.batchRowsOk key preA = true ∧
                  (∀ q ∈ Cryptix.CertiFRI.Exec.Stark.shardPairs preA,
                      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
                        2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight) ∧
                    (∀ q ∈ Cryptix.CertiFRI.Exec.Stark.shardPairs preA,
                        q.2.1.logDegrees.getD q.2.2.2 0 ≤ Cryptix.CertiFRI.TwoAdicOps.twoAdicity Cryptix.CertiFRI.P3.Goldilocks) ∧
                      Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys preA + 1 < 2 ^ 63 ∧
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
            Cryptix.CertiFRI.Oracle.OracleComp Y K →
              Ix.Cert.Aggr.Recursion.RecSystem Y Node →
                Ix.Cert.Aggr.Recursion.AdversaryClass Y K Node → (Node → Prop) → (ℕ → ℝ) → Prop :=
fun {X} {Y} [DecidableEq X] {Node} [(x : X) → Fintype (Y x)] {K} setup R Class Holds κ =>
  ∀ (A : Type) (adv : K → Cryptix.CertiFRI.Oracle.OracleComp Y A) (Q : ℕ),
    (∀ (k : K), (adv k).QueryBound Q) →
      ∀ (root : K × A → Node),
        Class A adv root →
          Cryptix.CertiFRI.Oracle.OracleComp.prob
              (fun r l => r.2 = true ∧ R.Good l (root r.1) ∧ ∃ c ∈ R.children l (root r.1), ¬Holds c)
              (Ix.Cert.Aggr.Recursion.experiment R.verifier (Ix.Cert.Aggr.Recursion.afterSetup setup adv) root) [] ≤
            κ Q -/
#guard_msgs (whitespace := lax) in #print Ix.Cert.Aggr.Recursion.ChildSoundAfter
/--
info: def Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter : {X : Type} →
  {Y : X → Type} →
    [DecidableEq X] →
      {Node : Type} →
        [(x : X) → Fintype (Y x)] →
          {K : Type} →
            Cryptix.CertiFRI.Oracle.OracleComp Y K →
              Ix.Cert.Aggr.Recursion.RecSystem Y Node →
                Ix.Cert.Aggr.Recursion.AdversaryClass Y K Node →
                  (Node → Prop) → (Node → Prop) → (Node → List Node → Prop) → (ℕ → ℕ → ℝ) → Prop :=
fun {X} {Y} [DecidableEq X] {Node} [(x : X) → Fintype (Y x)] {K} setup R Class Leaf Holds Witnessed κ =>
  ∀ (A : Type) (adv : K → Cryptix.CertiFRI.Oracle.OracleComp Y A) (Q : ℕ),
    (∀ (k : K), (adv k).QueryBound Q) →
      ∀ (root : K × A → Node),
        Class A adv root →
          ∃ Valid children,
            (∀ (l : Cryptix.CertiFRI.Oracle.Log Y) (n : Node), Valid l n → Leaf n → Holds n) ∧
              (∀ (l : Cryptix.CertiFRI.Oracle.Log Y) (n : Node), Valid l n → ¬Leaf n → Witnessed n (children l n)) ∧
                (∀ (l : Cryptix.CertiFRI.Oracle.Log Y) (n : Node),
                    Ix.Cert.Aggr.Recursion.Accepts R.verifier l n →
                      R.Good l n → Valid l n ∧ children l n = R.children l n) ∧
                  ∀ (k : ℕ),
                    Cryptix.CertiFRI.Oracle.OracleComp.prob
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
                      κ k Q
-/
#guard_msgs (whitespace := lax) in #print Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter
/-- info: @[reducible] def Ix.Cert.Aggr.Recursion.AdversaryClass : {X : Type} → (X → Type) → Type → Type → Type 1 :=
fun {X} Y K Node => (A : Type) → (K → Cryptix.CertiFRI.Oracle.OracleComp Y A) → (K × A → Node) → Prop -/
#guard_msgs (whitespace := lax) in #print Ix.Cert.Aggr.Recursion.AdversaryClass
/-- info: @Ix.Cert.Aggr.Recursion.prob_children_not_holds_le : ∀ {X : Type} {Y : X → Type} [inst : DecidableEq X] {Node : Type}
  [inst_1 : (x : X) → Fintype (Y x)] {K : Type} {setup : Cryptix.CertiFRI.Oracle.OracleComp Y K}
  {R : Ix.Cert.Aggr.Recursion.RecSystem Y Node} {Class : Ix.Cert.Aggr.Recursion.AdversaryClass Y K Node}
  {Holds : Node → Prop} {κ₀ κ : ℕ → ℝ},
  Ix.Cert.Aggr.Recursion.RootKnowledgeAfter setup R κ₀ →
    Ix.Cert.Aggr.Recursion.ChildSoundAfter setup R Class Holds κ →
      ∀ {A : Type} (adv : K → Cryptix.CertiFRI.Oracle.OracleComp Y A) {Q : ℕ},
        (∀ (k : K), (adv k).QueryBound Q) →
          ∀ (root : K × A → Node),
            Class A adv root →
              Cryptix.CertiFRI.Oracle.OracleComp.prob (fun r l => r.2 = true ∧ ∃ c ∈ R.children l (root r.1), ¬Holds c)
                  (Ix.Cert.Aggr.Recursion.experiment R.verifier (Ix.Cert.Aggr.Recursion.afterSetup setup adv) root) [] ≤
                κ₀ Q + κ Q -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.Recursion.prob_children_not_holds_le
/--
info: @Ix.Cert.Aggr.Recursion.prob_leaves_not_holds_le : ∀ {X : Type} {Y : X → Type} [inst : DecidableEq X] {Node : Type}
  [inst_1 : (x : X) → Fintype (Y x)] [∀ (x : X), Nonempty (Y x)] {K : Type} {setup : Cryptix.CertiFRI.Oracle.OracleComp Y K}
  {R : Ix.Cert.Aggr.Recursion.RecSystem Y Node} {Class : Ix.Cert.Aggr.Recursion.AdversaryClass Y K Node}
  {Leaf Holds : Node → Prop} {Witnessed : Node → List Node → Prop} {κ₀ : ℕ → ℝ} {κ : ℕ → ℕ → ℝ},
  Ix.Cert.Aggr.Recursion.RootKnowledgeAfter setup R κ₀ →
    Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter setup R Class Leaf Holds Witnessed κ →
      ∀ {A : Type} (adv : K → Cryptix.CertiFRI.Oracle.OracleComp Y A) {Q : ℕ},
        (∀ (k : K), (adv k).QueryBound Q) →
          ∀ (root : K × A → Node),
            Class A adv root →
              ∀ (d : ℕ),
                ∃ Valid children,
                  (∀ (l : Cryptix.CertiFRI.Oracle.Log Y) (n : Node), Valid l n → ¬Leaf n → Witnessed n (children l n)) ∧
                    (∀ (l : Cryptix.CertiFRI.Oracle.Log Y) (n : Node),
                        Ix.Cert.Aggr.Recursion.Accepts R.verifier l n → R.Good l n → children l n = R.children l n) ∧
                      Cryptix.CertiFRI.Oracle.OracleComp.prob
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
                        κ₀ Q + ∑ k, κ (↑k) Q
-/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.Recursion.prob_leaves_not_holds_le
/-- info: @Ix.Cert.Aggr.Recursion.childSound_of_forall : ∀ {X : Type} {Y : X → Type} [inst : DecidableEq X] {Node : Type}
  [inst_1 : (x : X) → Fintype (Y x)] [∀ (x : X), Nonempty (Y x)] {K : Type} (setup : Cryptix.CertiFRI.Oracle.OracleComp Y K)
  (R : Ix.Cert.Aggr.Recursion.RecSystem Y Node) (Class : Ix.Cert.Aggr.Recursion.AdversaryClass Y K Node)
  (Holds : Node → Prop),
  (∀ (l : Cryptix.CertiFRI.Oracle.Log Y) (n : Node), R.Good l n → ∀ c ∈ R.children l n, Holds c) →
    Ix.Cert.Aggr.Recursion.ChildSoundAfter setup R Class Holds fun x => 0 -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.Recursion.childSound_of_forall
/-- info: Ix.Cert.Aggr.Recursion.not_childSound_acceptAll : ¬Ix.Cert.Aggr.Recursion.ChildSoundAfter
    (Cryptix.CertiFRI.Oracle.OracleComp.pure ()) Ix.Cert.Aggr.Recursion.falseChild
    (Ix.Cert.Aggr.Recursion.allAdversaries Unit Bool) (fun b => b = true) fun x => 0 -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.Recursion.not_childSound_acceptAll
/--
info: @Ix.Cert.Aggr.RecursionPcdIx.ix_aggregation_consumer_sound_pcd : ∀ {vkA vkV : ByteArray} {kA kV : Cryptix.CertiFRI.P3.Wire.Key}
  {TA TV : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks}
  {sysA sysV : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest} {idx : ℕ},
  Cryptix.CertiFRI.P3.Wire.decodeKey vkA = some kA →
    (Ix.Cert.MultiStark.Pinned.aiurProfile kA).keyChecksPinnedImported Cryptix.CertiFRI.Stark.Preset.binary vkA TA false true =
        true →
      kA.toPinnedSystem = some sysA →
        Cryptix.CertiFRI.P3.Wire.decodeKey vkV = some kV →
          (Ix.Cert.MultiStark.Pinned.aiurProfile kV).keyChecksPinnedImported Cryptix.CertiFRI.Stark.Preset.binary vkV TV false
                true =
              true →
            kV.toPinnedSystem = some sysV →
              ∀ (L : Ix.Cert.IxVMBridge.IxVMLink kV sysV TV idx) (s₀ : Cryptix.CertiFRI.P3.Digest),
                (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option ℕ),
                    Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
                      (Ix.Cert.MultiStark.Pinned.aiurProfile kA).verifyBytesPinnedOf Cryptix.CertiFRI.P3.Encoding.keyedDigest
                          (Cryptix.CertiFRI.P3.Wire.encodeKey kA) claimsBytes
                          (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes =
                        true) ∧
                  ∃ vA,
                    ∃ (hvA :
                      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                        (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kA) kA
                          (sysA.withFixedCommit default) TA)
                        (Ix.Cert.Aggr.RecursionPinned.nodeQueries (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                          (sysA.withFixedCommit default) TA)
                        vA),
                      ∃ vV,
                        ∃ (hvV :
                          Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                            (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV
                              (sysV.withFixedCommit default) TV)
                            (Ix.Cert.Aggr.RecursionPinned.nodeQueries (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                              (sysV.withFixedCommit default) TV)
                            vV),
                          ∀
                            (children :
                              Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns →
                                Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode)
                            (calls :
                              Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns →
                                Ix.Cert.Aggr.Recursion.ByteNode →
                                  Ix.Cert.Aggr.Recursion.ByteNode → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns),
                            have R :=
                              Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
                                Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV children calls;
                            ∀
                              (Class :
                                Ix.Cert.Aggr.Recursion.AdversaryClass Cryptix.CertiFRI.P3.ByteOracle.ByteAns
                                  (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) Ix.Cert.Aggr.Recursion.ByteNode)
                              (κ : ℕ → ℝ),
                              Ix.Cert.Aggr.Recursion.ChildSoundAfter
                                  (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA
                                    (sysV.withFixedCommit default) TV)
                                  R Class (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idx) κ →
                                ∀ (A : Type)
                                  (adv :
                                    Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest →
                                      Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                  (Q : ℕ),
                                  (∀ (k : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest), (adv k).QueryBound Q) →
                                    ∀
                                      (root :
                                        (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A →
                                          Ix.Cert.Aggr.Recursion.ByteNode),
                                      Class A adv root →
                                        have NS :=
                                          Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                              (sysA.withFixedCommit default) TA +
                                            Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                              (sysV.withFixedCommit default) TV;
                                        Cryptix.CertiFRI.Oracle.OracleComp.prob
                                            (fun r l =>
                                              r.2 = true ∧
                                                Ix.Cert.Aggr.RecursionConsumer.ConsumerFails kA kV idx R.children
                                                  (root r.1) 1 l)
                                            (Ix.Cert.Aggr.Recursion.experiment R.verifier
                                              (Ix.Cert.Aggr.Recursion.afterSetup
                                                (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default)
                                                  TA (sysV.withFixedCommit default) TV)
                                                adv)
                                              root)
                                            [] ≤
                                          ∑ i,
                                              Ix.Cert.Aggr.RecursionPinned.twoKeyErr
                                                (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                                (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                                                (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV
                                                (Ix.Cert.Aggr.RecursionPinned.vmKeyedErr
                                                  (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                                                  (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV)
                                                i (NS + (NS + (Q + R.verifier.queries) + R.verifier.queries)) +
                                            κ Q
-/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionPcdIx.ix_aggregation_consumer_sound_pcd
/-- info: 'Ix.Cert.Aggr.Recursion.prob_children_not_holds_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.prob_children_not_holds_le
/-- info: 'Ix.Cert.Aggr.Recursion.prob_leaves_not_holds_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.prob_leaves_not_holds_le
/-- info: 'Ix.Cert.Aggr.Recursion.childSound_of_forall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.childSound_of_forall
/-- info: 'Ix.Cert.Aggr.Recursion.not_childSound_acceptAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.not_childSound_acceptAll
/-- info: def Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement : Cryptix.CertiFRI.P3.Wire.Key →
  Cryptix.CertiFRI.P3.Wire.Key →
    Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest →
      Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks → ℕ → Ix.Cert.Aggr.Recursion.ByteNode → Prop :=
fun kA kV sysV TV idx c =>
  Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV c →
    ∀ (d : Ix.Cert.IxVMBridge.Digest16),
      Ix.Cert.IxVMBridge.ClaimsFor idx d c.2.1 →
        Ix.Cert.Aggr.RecursionConsumer.LeafFacts kV sysV TV idx d
          (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf c.2.2).batch.preamble -/
#guard_msgs (whitespace := lax) in #print Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement
/-- info: @Ix.Cert.Aggr.RecursionPcdIx.not_consumerFails_of_statements : ∀ {kA kV : Cryptix.CertiFRI.P3.Wire.Key}
  {sysV : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {TV : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {idx : ℕ}
  (L : Ix.Cert.IxVMBridge.IxVMLink kV sysV TV idx)
  {children :
    Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns →
      Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode}
  {l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns} {n₀ : Ix.Cert.Aggr.Recursion.ByteNode},
  (∀ c ∈ children l n₀, Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idx c) →
    ¬Ix.Cert.Aggr.RecursionConsumer.ConsumerFails kA kV idx children n₀ 1 l -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionPcdIx.not_consumerFails_of_statements
/-- info: 'Ix.Cert.Aggr.RecursionPcdIx.not_consumerFails_of_statements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionPcdIx.not_consumerFails_of_statements
/-- info: @Ix.Cert.Aggr.RecursionPcdIx.prob_consumerFails_one_le : ∀ {K : Type}
  {setup : Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns K}
  {R : Ix.Cert.Aggr.Recursion.RecSystem Cryptix.CertiFRI.P3.ByteOracle.ByteAns Ix.Cert.Aggr.Recursion.ByteNode}
  {Class : Ix.Cert.Aggr.Recursion.AdversaryClass Cryptix.CertiFRI.P3.ByteOracle.ByteAns K Ix.Cert.Aggr.Recursion.ByteNode}
  {kA kV : Cryptix.CertiFRI.P3.Wire.Key} {sysV : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {TV : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {idx : ℕ}
  (L : Ix.Cert.IxVMBridge.IxVMLink kV sysV TV idx) {κ₀ κ : ℕ → ℝ},
  Ix.Cert.Aggr.Recursion.RootKnowledgeAfter setup R κ₀ →
    Ix.Cert.Aggr.Recursion.ChildSoundAfter setup R Class
        (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idx) κ →
      ∀ {A : Type} (adv : K → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A) {Q : ℕ},
        (∀ (k : K), (adv k).QueryBound Q) →
          ∀ (root : K × A → Ix.Cert.Aggr.Recursion.ByteNode),
            Class A adv root →
              Cryptix.CertiFRI.Oracle.OracleComp.prob
                  (fun r l =>
                    r.2 = true ∧ Ix.Cert.Aggr.RecursionConsumer.ConsumerFails kA kV idx R.children (root r.1) 1 l)
                  (Ix.Cert.Aggr.Recursion.experiment R.verifier (Ix.Cert.Aggr.Recursion.afterSetup setup adv) root) [] ≤
                κ₀ Q + κ Q -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionPcdIx.prob_consumerFails_one_le
/-- info: 'Ix.Cert.Aggr.RecursionPcdIx.prob_consumerFails_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionPcdIx.prob_consumerFails_one_le
/-- info: 'Ix.Cert.Aggr.RecursionPcdIx.ix_aggregation_consumer_sound_pcd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionPcdIx.ix_aggregation_consumer_sound_pcd
/--
info: @Ix.Cert.Aggr.RecursionPcdIx.ix_aggregation_consumer_sound_pcd_formal : ∀ {vkA vkV : ByteArray}
  {kA kV : Cryptix.CertiFRI.P3.Wire.Key} {TA : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks}
  {sysA sysV : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest} {groups : List (String × List String)}
  {id : String → Except String ℕ} {cert : IxVM_A.CompiledCert id} {ex : Aiur.Execution.Export IxVM_A.F},
  Cryptix.CertiFRI.P3.Wire.decodeKey vkA = some kA →
    (Ix.Cert.MultiStark.Pinned.aiurProfile kA).keyChecksPinnedImported Cryptix.CertiFRI.Stark.Preset.binary vkA TA false true =
        true →
      kA.toPinnedSystem = some sysA →
        Cryptix.CertiFRI.P3.Wire.decodeKey vkV = some kV →
          Ix.Cert.MultiStark.FormalKey.buildExported groups = Except.ok ⟨id, cert⟩ →
            IxVM_A.source.exportExecution [IxVM_A.entry] = Except.ok ex →
              Ix.Cert.MultiStark.FormalKey.formalKeyOfCert cert ex = Except.ok kV →
                kV.toPinnedSystem = some sysV →
                  Ix.Cert.IxVMBridge.rootChecksB cert
                        (Ix.Cert.MultiStark.FormalKey.callableIndexOf
                          (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex))
                        Ix.Cert.MultiStark.FormalKey.entryIndex =
                      true →
                    ∀ {TV : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
                      TV =
                          Ix.Cert.MultiStark.FixedTables.fixedTrace sysV
                            (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val
                                (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex)).fixedTables →
                        (Ix.Cert.MultiStark.Pinned.aiurProfile kV).keyChecksPinnedImported Cryptix.CertiFRI.Stark.Preset.binary
                              vkV TV false true =
                            true →
                          ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                            (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option ℕ),
                                Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
                                  (Ix.Cert.MultiStark.Pinned.aiurProfile kA).verifyBytesPinnedOf
                                      Cryptix.CertiFRI.P3.Encoding.keyedDigest (Cryptix.CertiFRI.P3.Wire.encodeKey kA) claimsBytes
                                      (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes =
                                    true) ∧
                              ∃ vA,
                                ∃ (hvA :
                                  Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf
                                      (Ix.Cert.MultiStark.Pinned.aiurProfile kA) kA (sysA.withFixedCommit default) TA)
                                    (Ix.Cert.Aggr.RecursionPinned.nodeQueries (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                      (sysA.withFixedCommit default) TA)
                                    vA),
                                  ∃ vV,
                                    ∃ (hvV :
                                      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                        (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf
                                          (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV (sysV.withFixedCommit default)
                                          TV)
                                        (Ix.Cert.Aggr.RecursionPinned.nodeQueries
                                          (Ix.Cert.MultiStark.Pinned.aiurProfile kV) (sysV.withFixedCommit default) TV)
                                        vV),
                                      ∀
                                        (children :
                                          Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns →
                                            Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode)
                                        (calls :
                                          Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns →
                                            Ix.Cert.Aggr.Recursion.ByteNode →
                                              Ix.Cert.Aggr.Recursion.ByteNode →
                                                Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns),
                                        have R :=
                                          Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem
                                            (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                            (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
                                            Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV children calls;
                                        ∀
                                          (Class :
                                            Ix.Cert.Aggr.Recursion.AdversaryClass Cryptix.CertiFRI.P3.ByteOracle.ByteAns
                                              (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) Ix.Cert.Aggr.Recursion.ByteNode)
                                          (κ : ℕ → ℝ),
                                          Ix.Cert.Aggr.Recursion.ChildSoundAfter
                                              (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default)
                                                TA (sysV.withFixedCommit default) TV)
                                              R Class
                                              (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV
                                                Ix.Cert.MultiStark.FormalKey.entryIndex)
                                              κ →
                                            ∀ (A : Type)
                                              (adv :
                                                Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest →
                                                  Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                              (Q : ℕ),
                                              (∀ (k : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest), (adv k).QueryBound Q) →
                                                ∀
                                                  (root :
                                                    (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A →
                                                      Ix.Cert.Aggr.Recursion.ByteNode),
                                                  Class A adv root →
                                                    have NS :=
                                                      Cryptix.CertiFRI.Exec.Stark.fixedRootQueries
                                                          Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                                          (sysA.withFixedCommit default) TA +
                                                        Cryptix.CertiFRI.Exec.Stark.fixedRootQueries
                                                          Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                                          (sysV.withFixedCommit default) TV;
                                                    Cryptix.CertiFRI.Oracle.OracleComp.prob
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
                                                              (NS + (Q + R.verifier.queries) + R.verifier.queries)) +
                                                        κ Q
-/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionPcdIx.ix_aggregation_consumer_sound_pcd_formal
/-- info: 'Ix.Cert.Aggr.RecursionPcdIx.ix_aggregation_consumer_sound_pcd_formal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionPcdIx.ix_aggregation_consumer_sound_pcd_formal

/-! ## Tight root error, depth, and the finite-sample-space leaf crossing -/

/-- info: def Ix.Cert.Aggr.RecursionPcdDepth.AggrWitnessed : Aiur.Modules.Prepared MultiStark.aggregateProgram →
  (ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)) →
    (List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode) →
      Cryptix.CertiFRI.P3.Wire.Key →
        Cryptix.CertiFRI.P3.Wire.Key → Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode → Prop :=
fun preparedA argsOf childrenOf kA kV n cs =>
  (Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n ∧
      ∃ value heap calls,
        preparedA.ObsFn Ix.Cert.Aggr.ixAggrEntry (argsOf n.2.1) value heap calls ∧ childrenOf calls = cs) ∨
    ¬Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n ∧ cs = [] -/
#guard_msgs (whitespace := lax) in #print Ix.Cert.Aggr.RecursionPcdDepth.AggrWitnessed
/-- info: def Ix.Cert.Aggr.RecursionIx.childCheckName : String :=
"Aggregation::aggr_verify_child" -/
#guard_msgs (whitespace := lax) in #print Ix.Cert.Aggr.RecursionIx.childCheckName
/-- info: def Ix.Cert.Aggr.RecursionIx.childChecks : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
  List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) :=
fun cs => List.filter (fun x => x.name == Ix.Cert.Aggr.RecursionIx.childCheckName) cs -/
#guard_msgs (whitespace := lax) in #print Ix.Cert.Aggr.RecursionIx.childChecks
/-- info: def Ix.Cert.Aggr.RecursionIx.decodedChildren : (List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
    ℕ → Ix.Cert.Aggr.Recursion.ByteNode) →
  List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode :=
fun dec cs => List.map (dec cs) (List.range (Ix.Cert.Aggr.RecursionIx.childChecks cs).length) -/
#guard_msgs (whitespace := lax) in #print Ix.Cert.Aggr.RecursionIx.decodedChildren
/-- info: def Ix.Cert.Aggr.RecursionIx.ChildArgsDecode : Aiur.Modules.Prepared MultiStark.aggregateProgram →
  (List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → ℕ → Ix.Cert.Aggr.Recursion.ByteNode) →
    (List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode) → Prop :=
fun preparedA dec childrenOf =>
  ∀ (args : List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)) (value : Aiur.SourceValue Ix.Cert.MultiStark.Fp)
    (heap : Aiur.Heap Ix.Cert.MultiStark.Fp) (cs : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp)),
    preparedA.ObsFn Ix.Cert.Aggr.ixAggrEntry args value heap cs →
      childrenOf cs = Ix.Cert.Aggr.RecursionIx.decodedChildren dec cs -/
#guard_msgs (whitespace := lax) in #print Ix.Cert.Aggr.RecursionIx.ChildArgsDecode
/--
info: structure Ix.Cert.Aggr.RecursionIx.AggregateExecution (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
  (isAggr : Ix.Cert.Aggr.Recursion.ByteNode → Prop)
  (R : Ix.Cert.Aggr.Recursion.RecSystem Cryptix.CertiFRI.P3.ByteOracle.ByteAns Ix.Cert.Aggr.Recursion.ByteNode)
  (argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp))
  (childrenOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode) :
  Prop
number of parameters: 5
fields:
  Ix.Cert.Aggr.RecursionIx.AggregateExecution.leaf : ∀ (l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns)
      (n : Ix.Cert.Aggr.Recursion.ByteNode), ¬isAggr n → R.children l n = []
  Ix.Cert.Aggr.RecursionIx.AggregateExecution.execution : ∀ (l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns)
      (n : Ix.Cert.Aggr.Recursion.ByteNode),
      isAggr n →
        Ix.Cert.Aggr.Recursion.Accepts R.verifier l n →
          R.Good l n →
            ∃ value heap cs,
              preparedA.ObsFn Ix.Cert.Aggr.ixAggrEntry (argsOf n.2.1) value heap cs ∧ R.children l n = childrenOf cs
constructor:
  Ix.Cert.Aggr.RecursionIx.AggregateExecution.mk {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram}
    {isAggr : Ix.Cert.Aggr.Recursion.ByteNode → Prop}
    {R : Ix.Cert.Aggr.Recursion.RecSystem Cryptix.CertiFRI.P3.ByteOracle.ByteAns Ix.Cert.Aggr.Recursion.ByteNode}
    {argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)}
    {childrenOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode}
    (leaf :
      ∀ (l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns) (n : Ix.Cert.Aggr.Recursion.ByteNode),
        ¬isAggr n → R.children l n = [])
    (execution :
      ∀ (l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns) (n : Ix.Cert.Aggr.Recursion.ByteNode),
        isAggr n →
          Ix.Cert.Aggr.Recursion.Accepts R.verifier l n →
            R.Good l n →
              ∃ value heap cs,
                preparedA.ObsFn Ix.Cert.Aggr.ixAggrEntry (argsOf n.2.1) value heap cs ∧
                  R.children l n = childrenOf cs) :
    Ix.Cert.Aggr.RecursionIx.AggregateExecution preparedA isAggr R argsOf childrenOf
-/
#guard_msgs (whitespace := lax) in #print Ix.Cert.Aggr.RecursionIx.AggregateExecution
/--
info: @Ix.Cert.Aggr.RecursionPcdDepth.ix_aggregation_consumer_sound_pcd_depth : ∀ {vkA vkV : ByteArray}
  {kA kV : Cryptix.CertiFRI.P3.Wire.Key} {TA TV : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks}
  {sysA sysV : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest} {idx : ℕ},
  Cryptix.CertiFRI.P3.Wire.decodeKey vkA = some kA →
    (Ix.Cert.MultiStark.Pinned.aiurProfile kA).keyChecksPinnedImported Cryptix.CertiFRI.Stark.Preset.binary vkA TA false true =
        true →
      kA.toPinnedSystem = some sysA →
        Cryptix.CertiFRI.P3.Wire.decodeKey vkV = some kV →
          (Ix.Cert.MultiStark.Pinned.aiurProfile kV).keyChecksPinnedImported Cryptix.CertiFRI.Stark.Preset.binary vkV TV false
                true =
              true →
            kV.toPinnedSystem = some sysV →
              ∀ (L : Ix.Cert.IxVMBridge.IxVMLink kV sysV TV idx) (s₀ : Cryptix.CertiFRI.P3.Digest),
                (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option ℕ),
                    Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
                      (Ix.Cert.MultiStark.Pinned.aiurProfile kA).verifyBytesPinnedOf Cryptix.CertiFRI.P3.Encoding.keyedDigest
                          (Cryptix.CertiFRI.P3.Wire.encodeKey kA) claimsBytes
                          (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes =
                        true) ∧
                  ∃ vA,
                    ∃ (hvA :
                      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                        (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kA) kA
                          (sysA.withFixedCommit default) TA)
                        (Ix.Cert.Aggr.RecursionPinned.nodeQueries (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                          (sysA.withFixedCommit default) TA)
                        vA),
                      ∃ vV,
                        ∃ (hvV :
                          Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                            (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV
                              (sysV.withFixedCommit default) TV)
                            (Ix.Cert.Aggr.RecursionPinned.nodeQueries (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                              (sysV.withFixedCommit default) TV)
                            vV),
                          ∀ (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
                            (argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp))
                            (childrenOf :
                              List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
                                List Ix.Cert.Aggr.Recursion.ByteNode)
                            (children :
                              Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns →
                                Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode)
                            (calls :
                              Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns →
                                Ix.Cert.Aggr.Recursion.ByteNode →
                                  Ix.Cert.Aggr.Recursion.ByteNode → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns),
                            have R :=
                              Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
                                Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV children calls;
                            ∀
                              (Class :
                                Ix.Cert.Aggr.Recursion.AdversaryClass Cryptix.CertiFRI.P3.ByteOracle.ByteAns
                                  (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) Ix.Cert.Aggr.Recursion.ByteNode)
                              (κ : ℕ → ℕ → ℝ),
                              Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter
                                  (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA
                                    (sysV.withFixedCommit default) TV)
                                  R Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV)
                                  (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idx)
                                  (Ix.Cert.Aggr.RecursionPcdDepth.AggrWitnessed preparedA argsOf childrenOf kA kV) κ →
                                ∀ (A : Type)
                                  (adv :
                                    Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest →
                                      Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                  (Q : ℕ),
                                  (∀ (k : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest), (adv k).QueryBound Q) →
                                    ∀
                                      (root :
                                        (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A →
                                          Ix.Cert.Aggr.Recursion.ByteNode),
                                      Class A adv root →
                                        ∀ (d : ℕ),
                                          have NS :=
                                            Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                                (sysA.withFixedCommit default) TA +
                                              Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                                (sysV.withFixedCommit default) TV;
                                          ∃ Valid ch,
                                            (∀ (l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns)
                                                (n : Ix.Cert.Aggr.Recursion.ByteNode),
                                                Valid l n →
                                                  ¬Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV n →
                                                    Ix.Cert.Aggr.RecursionPcdDepth.AggrWitnessed preparedA argsOf
                                                      childrenOf kA kV n (ch l n)) ∧
                                              (∀ (l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns)
                                                  (n : Ix.Cert.Aggr.Recursion.ByteNode),
                                                  Ix.Cert.Aggr.Recursion.Accepts R.verifier l n →
                                                    R.Good l n →
                                                      ¬Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV n →
                                                        ch l n = R.children l n) ∧
                                                (∀ (l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns)
                                                    (n : Ix.Cert.Aggr.Recursion.ByteNode),
                                                    Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV n → ch l n = []) ∧
                                                  Cryptix.CertiFRI.Oracle.OracleComp.prob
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
                                                          (sysA.withFixedCommit default) (sysV.withFixedCommit default)
                                                          TA TV
                                                          (Ix.Cert.Aggr.RecursionPinned.vmKeyedErr
                                                            (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                                                            (sysA.withFixedCommit default)
                                                            (sysV.withFixedCommit default) TA TV)
                                                          i
                                                          (NS + (NS + (Q + R.verifier.queries) + R.verifier.queries)) +
                                                      ∑ k, κ (↑k) Q
-/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionPcdDepth.ix_aggregation_consumer_sound_pcd_depth
/--
info: @Ix.Cert.Aggr.RecursionPcdDepth.ix_consumer_depth_le : ∀ {PA : Cryptix.CertiFRI.Stark.Profile} {kA kV : Cryptix.CertiFRI.P3.Wire.Key}
  {sysA sysV : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {TA TV : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {NA NV : ℕ}
  {vA vV :
    Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Wire.PinnedBatch → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns Bool}
  {hvA : Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf PA kA sysA TA) NA vA}
  {hvV :
    Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV
        (sysV.withFixedCommit default) TV)
      NV vV}
  {idx : ℕ} {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram}
  {argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)}
  {childrenOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode}
  {childrenR :
    Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns →
      Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode}
  {callsR :
    Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns →
      Ix.Cert.Aggr.Recursion.ByteNode →
        Ix.Cert.Aggr.Recursion.ByteNode → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns}
  {K : Type} {setup : Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns K}
  {Class : Ix.Cert.Aggr.Recursion.AdversaryClass Cryptix.CertiFRI.P3.ByteOracle.ByteAns K Ix.Cert.Aggr.Recursion.ByteNode}
  {κ₀ : ℕ → ℝ} {κ : ℕ → ℕ → ℝ} (L : Ix.Cert.IxVMBridge.IxVMLink kV sysV TV idx),
  Ix.Cert.Aggr.Recursion.RootKnowledgeAfter setup
      (Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem PA (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
        Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV childrenR callsR)
      κ₀ →
    Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter setup
        (Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem PA (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
          Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV childrenR callsR)
        Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV) (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idx)
        (Ix.Cert.Aggr.RecursionPcdDepth.AggrWitnessed preparedA argsOf childrenOf kA kV) κ →
      ∀ {A : Type} (adv : K → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A) {Q : ℕ},
        (∀ (k : K), (adv k).QueryBound Q) →
          ∀ (root : K × A → Ix.Cert.Aggr.Recursion.ByteNode),
            Class A adv root →
              ∀ (d : ℕ),
                ∃ Valid children,
                  (∀ (l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns) (n : Ix.Cert.Aggr.Recursion.ByteNode),
                      Valid l n →
                        ¬Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV n →
                          Ix.Cert.Aggr.RecursionPcdDepth.AggrWitnessed preparedA argsOf childrenOf kA kV n
                            (children l n)) ∧
                    (∀ (l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns) (n : Ix.Cert.Aggr.Recursion.ByteNode),
                        Ix.Cert.Aggr.Recursion.Accepts
                            (Ix.Cert.Aggr.RecursionPinned.twoKeyVerifier PA (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                              kA kV Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV)
                            l n →
                          (Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem PA (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA
                                  kV Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV childrenR callsR).Good
                              l n →
                            ¬Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV n → children l n = childrenR l n) ∧
                      (∀ (l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns) (n : Ix.Cert.Aggr.Recursion.ByteNode),
                          Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV n → children l n = []) ∧
                        Cryptix.CertiFRI.Oracle.OracleComp.prob
                            (fun r l =>
                              r.2 = true ∧
                                Ix.Cert.Aggr.RecursionConsumer.ConsumerFails kA kV idx children (root r.1) d l)
                            (Ix.Cert.Aggr.Recursion.experiment
                              (Ix.Cert.Aggr.RecursionPinned.twoKeyVerifier PA (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                                kA kV Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV)
                              (Ix.Cert.Aggr.Recursion.afterSetup setup adv) root)
                            [] ≤
                          κ₀ Q + ∑ k, κ (↑k) Q
-/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionPcdDepth.ix_consumer_depth_le
/-- info: @Ix.Cert.Aggr.RecursionPcdDepth.ix_consumer_one_le : ∀ {PA : Cryptix.CertiFRI.Stark.Profile} {kA kV : Cryptix.CertiFRI.P3.Wire.Key}
  {sysA sysV : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {TA TV : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {NA NV : ℕ}
  {vA vV :
    Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Wire.PinnedBatch → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns Bool}
  {hvA : Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf PA kA sysA TA) NA vA}
  {hvV :
    Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV
        (sysV.withFixedCommit default) TV)
      NV vV}
  {idx : ℕ} {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram}
  {argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)}
  {childrenOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode}
  {childrenR :
    Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns →
      Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode}
  {callsR :
    Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns →
      Ix.Cert.Aggr.Recursion.ByteNode →
        Ix.Cert.Aggr.Recursion.ByteNode → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns}
  {K : Type} {setup : Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns K}
  {Class : Ix.Cert.Aggr.Recursion.AdversaryClass Cryptix.CertiFRI.P3.ByteOracle.ByteAns K Ix.Cert.Aggr.Recursion.ByteNode}
  {κ₀ : ℕ → ℝ} {κ : ℕ → ℕ → ℝ} (L : Ix.Cert.IxVMBridge.IxVMLink kV sysV TV idx),
  (∀ (l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns) (n : Ix.Cert.Aggr.Recursion.ByteNode),
      ¬Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV n → childrenR l n = []) →
    Ix.Cert.Aggr.Recursion.RootKnowledgeAfter setup
        (Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem PA (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
          Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV childrenR callsR)
        κ₀ →
      Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter setup
          (Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem PA (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
            Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV childrenR callsR)
          Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV)
          (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idx)
          (Ix.Cert.Aggr.RecursionPcdDepth.AggrWitnessed preparedA argsOf childrenOf kA kV) κ →
        ∀ {A : Type} (adv : K → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A) {Q : ℕ},
          (∀ (k : K), (adv k).QueryBound Q) →
            ∀ (root : K × A → Ix.Cert.Aggr.Recursion.ByteNode),
              Class A adv root →
                Cryptix.CertiFRI.Oracle.OracleComp.prob
                    (fun r l =>
                      r.2 = true ∧ Ix.Cert.Aggr.RecursionConsumer.ConsumerFails kA kV idx childrenR (root r.1) 1 l)
                    (Ix.Cert.Aggr.Recursion.experiment
                      (Ix.Cert.Aggr.RecursionPinned.twoKeyVerifier PA (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
                        Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV)
                      (Ix.Cert.Aggr.Recursion.afterSetup setup adv) root)
                    [] ≤
                  κ₀ Q + κ 0 Q -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionPcdDepth.ix_consumer_one_le
/--
info: @Ix.Cert.Aggr.RecursionPcdDepth.childSound_of_childKnowledge : ∀ {X : Type} {Y : X → Type} [inst : DecidableEq X]
  {Node : Type} [inst_1 : (x : X) → Fintype (Y x)] [∀ (x : X), Nonempty (Y x)] {K : Type}
  {setup : Cryptix.CertiFRI.Oracle.OracleComp Y K} {R : Ix.Cert.Aggr.Recursion.RecSystem Y Node}
  {Class : Ix.Cert.Aggr.Recursion.AdversaryClass Y K Node} {Leaf Holds : Node → Prop}
  {Witnessed : Node → List Node → Prop} {κ : ℕ → ℕ → ℝ},
  Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter setup R Class Leaf Holds Witnessed κ →
    (∀ (n : Node), ¬Leaf n → Holds n) → Ix.Cert.Aggr.Recursion.ChildSoundAfter setup R Class Holds (κ 0)
-/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionPcdDepth.childSound_of_childKnowledge
/--
info: @Ix.Cert.Aggr.RecursionPcdDepth.childKnowledge_of_forall : ∀ {X : Type} {Y : X → Type} [inst : DecidableEq X]
  {Node : Type} [inst_1 : (x : X) → Fintype (Y x)] [∀ (x : X), Nonempty (Y x)] {K : Type}
  (setup : Cryptix.CertiFRI.Oracle.OracleComp Y K) (R : Ix.Cert.Aggr.Recursion.RecSystem Y Node)
  (Class : Ix.Cert.Aggr.Recursion.AdversaryClass Y K Node) (Leaf Holds : Node → Prop)
  (Witnessed : Node → List Node → Prop),
  (∀ (l : Cryptix.CertiFRI.Oracle.Log Y) (n : Node),
      Ix.Cert.Aggr.Recursion.Accepts R.verifier l n → R.Good l n → Leaf n → Holds n) →
    (∀ (l : Cryptix.CertiFRI.Oracle.Log Y) (n : Node),
        Ix.Cert.Aggr.Recursion.Accepts R.verifier l n → R.Good l n → ¬Leaf n → Witnessed n (R.children l n)) →
      (∀ (l : Cryptix.CertiFRI.Oracle.Log Y) (n : Node),
          Ix.Cert.Aggr.Recursion.Accepts R.verifier l n →
            R.Good l n → ∀ c ∈ R.children l n, Ix.Cert.Aggr.Recursion.Accepts R.verifier l c ∧ R.Good l c) →
        Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter setup R Class Leaf Holds Witnessed fun x x_1 => 0
-/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionPcdDepth.childKnowledge_of_forall
/-- info: Ix.Cert.Aggr.RecursionPcdDepth.falseChild_childKnowledge : Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter
  (Cryptix.CertiFRI.Oracle.OracleComp.pure ()) Ix.Cert.Aggr.Recursion.falseChild
  (Ix.Cert.Aggr.Recursion.allAdversaries Unit Bool) (fun b => b = false) (fun b => b = false) (fun x cs => cs = [false])
  fun x x_1 => 0 -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionPcdDepth.falseChild_childKnowledge
/--
info: @Ix.Cert.Aggr.RecursionPcdDepth.ixChildKnowledge_of_closed : ∀ {PA : Cryptix.CertiFRI.Stark.Profile}
  {kA kV : Cryptix.CertiFRI.P3.Wire.Key} {sysA sysV : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {TA TV : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {NA NV : ℕ}
  {vA vV :
    Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Wire.PinnedBatch → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns Bool}
  {hvA : Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf PA kA sysA TA) NA vA}
  {hvV :
    Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV
        (sysV.withFixedCommit default) TV)
      NV vV}
  {children :
    Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns →
      Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode}
  {calls :
    Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns →
      Ix.Cert.Aggr.Recursion.ByteNode →
        Ix.Cert.Aggr.Recursion.ByteNode → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns}
  {idx : ℕ} {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram}
  {argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)}
  {childrenOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode}
  {K : Type} (setup : Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns K)
  (Class : Ix.Cert.Aggr.Recursion.AdversaryClass Cryptix.CertiFRI.P3.ByteOracle.ByteAns K Ix.Cert.Aggr.Recursion.ByteNode),
  Ix.Cert.Aggr.RecursionIx.AggregateExecution preparedA (Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV)
      (Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem PA (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
        Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV children calls)
      argsOf childrenOf →
    (∀ (l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns) (n : Ix.Cert.Aggr.Recursion.ByteNode),
        Ix.Cert.Aggr.Recursion.Accepts
            (Ix.Cert.Aggr.RecursionPinned.twoKeyVerifier PA (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
              Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV)
            l n →
          (Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem PA (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
                  Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV children calls).Good
              l n →
            Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV n →
              Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idx n) →
      (∀ (l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns) (n : Ix.Cert.Aggr.Recursion.ByteNode),
          Ix.Cert.Aggr.Recursion.Accepts
              (Ix.Cert.Aggr.RecursionPinned.twoKeyVerifier PA (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
                Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV)
              l n →
            (Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem PA (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
                    Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV children calls).Good
                l n →
              ∀ c ∈ children l n,
                Ix.Cert.Aggr.Recursion.Accepts
                    (Ix.Cert.Aggr.RecursionPinned.twoKeyVerifier PA (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
                      Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV)
                    l c ∧
                  (Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem PA (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
                        Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV children calls).Good
                    l c) →
        Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter setup
          (Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem PA (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
            Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV children calls)
          Class (Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV)
          (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idx)
          (Ix.Cert.Aggr.RecursionPcdDepth.AggrWitnessed preparedA argsOf childrenOf kA kV) fun x x_1 => 0
-/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionPcdDepth.ixChildKnowledge_of_closed
/-- info: @Ix.Cert.Aggr.RecursionPcdDepth.not_childKnowledge_leafChild : ∀ {κ : ℕ → ℕ → ℝ},
  κ 0 0 < 1 →
    ¬Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter (Cryptix.CertiFRI.Oracle.OracleComp.pure ())
        Ix.Cert.Aggr.RecursionPcdDepth.leafChild (Ix.Cert.Aggr.Recursion.allAdversaries Unit Bool) (fun b => b = false)
        (fun x => False) (fun x x_1 => True) κ -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionPcdDepth.not_childKnowledge_leafChild
/-- info: @Ix.Cert.Aggr.RecursionIx.not_childArgsDecode_of_ne : ∀ {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram}
  {dec : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → ℕ → Ix.Cert.Aggr.Recursion.ByteNode}
  {childrenOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode}
  {args : List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)} {value : Aiur.SourceValue Ix.Cert.MultiStark.Fp}
  {heap : Aiur.Heap Ix.Cert.MultiStark.Fp} {cs : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp)},
  preparedA.ObsFn Ix.Cert.Aggr.ixAggrEntry args value heap cs →
    childrenOf cs ≠ Ix.Cert.Aggr.RecursionIx.decodedChildren dec cs →
      ¬Ix.Cert.Aggr.RecursionIx.ChildArgsDecode preparedA dec childrenOf -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionIx.not_childArgsDecode_of_ne
/-- info: @Ix.Cert.Aggr.RecursionIx.not_childArgsDecode_nil : ∀ {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram}
  {dec : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → ℕ → Ix.Cert.Aggr.Recursion.ByteNode}
  {args : List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)} {value : Aiur.SourceValue Ix.Cert.MultiStark.Fp}
  {heap : Aiur.Heap Ix.Cert.MultiStark.Fp} {cs : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp)},
  preparedA.ObsFn Ix.Cert.Aggr.ixAggrEntry args value heap cs →
    (∃ c ∈ cs, c.name = Ix.Cert.Aggr.RecursionIx.childCheckName) →
      ¬Ix.Cert.Aggr.RecursionIx.ChildArgsDecode preparedA dec fun x => [] -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionIx.not_childArgsDecode_nil
/-- info: @Ix.Cert.Aggr.RecursionIx.length_childrenOf_of_childArgsDecode : ∀
  {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram}
  {dec : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → ℕ → Ix.Cert.Aggr.Recursion.ByteNode}
  {childrenOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode},
  Ix.Cert.Aggr.RecursionIx.ChildArgsDecode preparedA dec childrenOf →
    ∀ {args : List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)} {value : Aiur.SourceValue Ix.Cert.MultiStark.Fp}
      {heap : Aiur.Heap Ix.Cert.MultiStark.Fp} {cs : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp)},
      preparedA.ObsFn Ix.Cert.Aggr.ixAggrEntry args value heap cs →
        (childrenOf cs).length = (Ix.Cert.Aggr.RecursionIx.childChecks cs).length -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionIx.length_childrenOf_of_childArgsDecode
/-- info: @Ix.Cert.Aggr.Recursion.not_childSound_all_of_constant : ∀ {X : Type} {Y : X → Type} [inst : DecidableEq X]
  {Node : Type} [inst_1 : (x : X) → Fintype (Y x)] [∀ (x : X), Nonempty (Y x)] {K : Type}
  {setup : Cryptix.CertiFRI.Oracle.OracleComp Y K} {R : Ix.Cert.Aggr.Recursion.RecSystem Y Node} {Holds : Node → Prop}
  {κ : ℕ → ℝ} {A : Type} (a : A) {Q : ℕ},
  κ Q < 1 →
    ∀ (root : K × A → Node),
      (∀ (r : (K × A) × Bool) (l : Cryptix.CertiFRI.Oracle.Log Y),
          (Ix.Cert.Aggr.Recursion.experiment R.verifier
                  (Ix.Cert.Aggr.Recursion.afterSetup setup fun x => Cryptix.CertiFRI.Oracle.OracleComp.pure a) root).Outcome
              [] r l →
            r.2 = true ∧ R.Good l (root r.1) ∧ ∃ c ∈ R.children l (root r.1), ¬Holds c) →
        ¬Ix.Cert.Aggr.Recursion.ChildSoundAfter setup R (Ix.Cert.Aggr.Recursion.allAdversaries K Node) Holds κ -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.Recursion.not_childSound_all_of_constant
/-- info: 'Ix.Cert.Aggr.RecursionIx.not_childArgsDecode_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionIx.not_childArgsDecode_of_ne
/-- info: 'Ix.Cert.Aggr.RecursionIx.not_childArgsDecode_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionIx.not_childArgsDecode_nil
/-- info: 'Ix.Cert.Aggr.RecursionIx.length_childrenOf_of_childArgsDecode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionIx.length_childrenOf_of_childArgsDecode
/-- info: 'Ix.Cert.Aggr.Recursion.not_childSound_all_of_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.not_childSound_all_of_constant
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
fun {X} {Y} {Node ι K} wt W x adv x_1 => ∀ (i : ι) (k : K), Cryptix.CertiFRI.Oracle.OracleComp.QueryCost (wt i) (adv k) (W i) -/
#guard_msgs (whitespace := lax) in #print Ix.Cert.Aggr.Recursion.LoadBounded
/-- info: def Ix.Cert.Aggr.Recursion.RootKnowledgeAfterLoad : {X : Type} →
  {Y : X → Type} →
    [DecidableEq X] →
      {Node : Type} →
        [(x : X) → Fintype (Y x)] →
          {K ι : Type} →
            Cryptix.CertiFRI.Oracle.OracleComp Y K →
              Ix.Cert.Aggr.Recursion.RecSystem Y Node → (ι → X → ℕ) → (ℕ → (ι → ℕ) → ℝ) → Prop :=
fun {X} {Y} [DecidableEq X] {Node} [(x : X) → Fintype (Y x)] {K ι} setup R wt κ₀ =>
  ∀ (A : Type) (adv : K → Cryptix.CertiFRI.Oracle.OracleComp Y A) (Q : ℕ) (W : ι → ℕ),
    (∀ (k : K), (adv k).QueryBound Q) →
      ∀ (root : K × A → Node),
        Ix.Cert.Aggr.Recursion.LoadBounded wt W A adv root →
          Cryptix.CertiFRI.Oracle.OracleComp.prob (fun r l => r.2 = true ∧ ¬R.Good l (root r.1))
              (Ix.Cert.Aggr.Recursion.experiment R.verifier (Ix.Cert.Aggr.Recursion.afterSetup setup adv) root) [] ≤
            κ₀ Q W -/
#guard_msgs (whitespace := lax) in #print Ix.Cert.Aggr.Recursion.RootKnowledgeAfterLoad
/-- info: def Ix.Cert.Aggr.RecursionPinnedTight.simBound : ℕ → ℕ → ℕ → ℕ → ℝ :=
fun NT SQ Qc Wc =>
  ↑(5 * Qc + SQ) / 2 ^ 128 + 3 * ↑(Wc + Qc * 9 + SQ + NT) ^ 2 / 2 ^ 257 +
    Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLossCost (Wc + Qc * 9) Qc -/
#guard_msgs (whitespace := lax) in #print Ix.Cert.Aggr.RecursionPinnedTight.simBound
/-- info: def Ix.Cert.Aggr.RecursionPinnedTight.keyTightErr : Cryptix.CertiFRI.Stark.Profile →
  Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest →
    Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks → ℕ → ℕ → ℝ :=
fun P sys T Qc Wc =>
  Ix.Cert.Aggr.RecursionPinnedTight.simBound
    (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T)
    (P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32) Qc Wc -/
#guard_msgs (whitespace := lax) in #print Ix.Cert.Aggr.RecursionPinnedTight.keyTightErr
/-- info: def Ix.Cert.Aggr.RecursionPinnedTight.twoKeyTightErr : Cryptix.CertiFRI.Stark.Profile →
  Cryptix.CertiFRI.Stark.Profile →
    Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest →
      Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest →
        Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks →
          Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks → ℕ → ℕ → ℕ → (Bool → ℕ) → Bool → ℝ :=
fun PA PV sysA sysV TA TV NS ND Q W b =>
  have P := bif b then PA else PV;
  Ix.Cert.Aggr.RecursionPinnedTight.keyTightErr P (bif b then sysA else sysV) (bif b then TA else TV) (NS + Q + ND)
    (NS * (P.bounds.shards + 1) + W b + ND * (P.bounds.shards + 1)) -/
#guard_msgs (whitespace := lax) in #print Ix.Cert.Aggr.RecursionPinnedTight.twoKeyTightErr
/-- info: def Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad : Cryptix.CertiFRI.Stark.Profile →
  Cryptix.CertiFRI.Stark.Profile → Bool → Cryptix.CertiFRI.P3.DomainSep.KeyedInput → ℕ :=
fun PA PV b =>
  Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad Cryptix.CertiFRI.P3.DomainSep.v6Batch ((bif b then PA else PV).bounds.shards + 1) -/
#guard_msgs (whitespace := lax) in #print Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad
/-- info: @Ix.Cert.Aggr.RecursionPinnedTight.twoKey_rootKnowledge_tight : ∀ {PA PV : Cryptix.CertiFRI.Stark.Profile}
  {kA kV : Cryptix.CertiFRI.P3.Wire.Key} {sysA sysV : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {TA TV : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks} (msgsOf : ByteArray → ByteArray),
  kA.wireOk = true →
    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith kA default).check = true →
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith kA default).toPinnedSystem = some sysA →
        Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sysA TA = true →
          PA.multiArity = false →
            PA.fri.logBlowup = 2 →
              128 ≤ PA.fri.numQueries →
                PA.fri.queryPowBits = 20 →
                  PA.fri.commitPowBits ≤ 64 →
                    sysA.admissible = true →
                      Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5 PA.bounds sysA = true →
                        Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sysA = true →
                          Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysA = true →
                            ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                              kV.wireOk = true →
                                (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith kV default).check = true →
                                  (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith kV default).toPinnedSystem = some sysV →
                                    Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sysV TV = true →
                                      PV.multiArity = false →
                                        PV.fri.logBlowup = 2 →
                                          128 ≤ PV.fri.numQueries →
                                            PV.fri.queryPowBits = 20 →
                                              PV.fri.commitPowBits ≤ 64 →
                                                sysV.admissible = true →
                                                  Cryptix.CertiFRI.Stark.Admissible.pinningOk Cryptix.CertiFRI.P3.Goldilocks.order 3 5
                                                        PV.bounds sysV =
                                                      true →
                                                    Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sysV = true →
                                                      Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysV = true →
                                                        ∃ vA,
                                                          ∃ (hvA :
                                                            Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                                              (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf PA kA sysA
                                                                TA)
                                                              (Ix.Cert.Aggr.RecursionPinned.nodeQueries PA sysA TA) vA),
                                                            ∃ vV,
                                                              ∃ (hvV :
                                                                Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                                                  (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf PV kV
                                                                    sysV TV)
                                                                  (Ix.Cert.Aggr.RecursionPinned.nodeQueries PV sysV TV)
                                                                  vV),
                                                                ∀
                                                                  (children :
                                                                    Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns →
                                                                      Ix.Cert.Aggr.Recursion.ByteNode →
                                                                        List Ix.Cert.Aggr.Recursion.ByteNode)
                                                                  (calls :
                                                                    Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns →
                                                                      Ix.Cert.Aggr.Recursion.ByteNode →
                                                                        Ix.Cert.Aggr.Recursion.ByteNode →
                                                                          Cryptix.CertiFRI.Oracle.Log
                                                                            Cryptix.CertiFRI.P3.ByteOracle.ByteAns),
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
                                                                        (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries
                                                                            Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysA
                                                                            TA +
                                                                          Cryptix.CertiFRI.Exec.Stark.fixedRootQueries
                                                                            Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysV
                                                                            TV)
                                                                        (Ix.Cert.Aggr.RecursionPinned.twoKeyVerifier PA
                                                                            PV kA kV msgsOf hvA hvV).queries
                                                                        Q W i -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionPinnedTight.twoKey_rootKnowledge_tight
/-- info: Ix.Cert.Aggr.RecursionPinnedTight.loadBounded_twoKeyLoad : ∀ (PA PV : Cryptix.CertiFRI.Stark.Profile) {K A : Type}
  {adv : K → Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A} {Q : ℕ},
  (∀ (k : K), (adv k).QueryBound Q) →
    ∀ (root : K × A → Ix.Cert.Aggr.Recursion.ByteNode),
      Ix.Cert.Aggr.Recursion.LoadBounded (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad PA PV)
        (fun b => Q * ((bif b then PA else PV).bounds.shards + 1)) A adv root -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionPinnedTight.loadBounded_twoKeyLoad
/-- info: @Ix.Cert.Aggr.RecursionPinnedTight.keyTightErr_le_keyedBound : ∀ {P : Cryptix.CertiFRI.Stark.Profile}
  {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
  {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {Qc Wc X : ℕ},
  Qc ≤
      Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T + X +
        (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T +
          Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards) →
    Wc ≤ Qc * (P.bounds.shards + 1) →
      Ix.Cert.Aggr.RecursionPinnedTight.keyTightErr P sys T Qc Wc ≤ Ix.Cert.Aggr.RecursionPinned.keyedBound P sys T X -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionPinnedTight.keyTightErr_le_keyedBound
/-- info: Ix.Cert.Aggr.RecursionPinnedTight.keyTightErr_le_of_le_pow : ∀ (P : Cryptix.CertiFRI.Stark.Profile)
  (sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest)
  (T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks) (Qc Wc k : ℕ),
  Cryptix.CertiFRI.P3.TightBound.tightQueries P.bounds.shards
            (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T)
            (Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards) Qc Wc +
          P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32 +
        Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T ≤
      2 ^ k →
    Ix.Cert.Aggr.RecursionPinnedTight.keyTightErr P sys T Qc Wc ≤
      ↑(5 *
                (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T + Qc +
                  (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T +
                    Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards)) +
              P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32) /
          2 ^ 128 +
        7 * 2 ^ k *
            ↑(Cryptix.CertiFRI.P3.TightBound.tightQueries P.bounds.shards
                    (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T)
                    (Cryptix.CertiFRI.P3.ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards) Qc Wc +
                  P.bounds.shards * Cryptix.CertiFRI.Exec.Stark.shardQueriesPinnedSponge sys P.bounds.toBounds 32 +
                Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sys T) /
          2 ^ 257 -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionPinnedTight.keyTightErr_le_of_le_pow
/-- info: @Ix.Cert.Aggr.Recursion.loadBounded_of_queryBound : ∀ {X : Type} {Y : X → Type} {Node ι K A : Type} {wt : ι → X → ℕ}
  {B : ι → ℕ},
  (∀ (i : ι) (x : X), wt i x ≤ B i) →
    ∀ {adv : K → Cryptix.CertiFRI.Oracle.OracleComp Y A} {Q : ℕ},
      (∀ (k : K), (adv k).QueryBound Q) →
        ∀ (root : K × A → Node), Ix.Cert.Aggr.Recursion.LoadBounded wt (fun i => Q * B i) A adv root -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.Recursion.loadBounded_of_queryBound
/-- info: @Ix.Cert.Aggr.Recursion.rootKnowledgeAfter_of_load : ∀ {X : Type} {Y : X → Type} [inst : DecidableEq X] {Node : Type}
  [inst_1 : (x : X) → Fintype (Y x)] {K ι : Type} {setup : Cryptix.CertiFRI.Oracle.OracleComp Y K}
  {R : Ix.Cert.Aggr.Recursion.RecSystem Y Node} {wt : ι → X → ℕ} {κ₀ : ℕ → (ι → ℕ) → ℝ},
  Ix.Cert.Aggr.Recursion.RootKnowledgeAfterLoad setup R wt κ₀ →
    ∀ {B : ι → ℕ},
      (∀ (i : ι) (x : X), wt i x ≤ B i) →
        Ix.Cert.Aggr.Recursion.RootKnowledgeAfter setup R fun Q => κ₀ Q fun i => Q * B i -/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.Recursion.rootKnowledgeAfter_of_load
/--
info: @Ix.Cert.Aggr.RecursionPcdIxTight.ix_aggregation_consumer_sound_pcd_tight : ∀ {vkA vkV : ByteArray}
  {kA kV : Cryptix.CertiFRI.P3.Wire.Key} {TA TV : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks}
  {sysA sysV : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest} {idx : ℕ},
  Cryptix.CertiFRI.P3.Wire.decodeKey vkA = some kA →
    (Ix.Cert.MultiStark.Pinned.aiurProfile kA).keyChecksPinnedImported Cryptix.CertiFRI.Stark.Preset.binary vkA TA false true =
        true →
      kA.toPinnedSystem = some sysA →
        Cryptix.CertiFRI.P3.Wire.decodeKey vkV = some kV →
          (Ix.Cert.MultiStark.Pinned.aiurProfile kV).keyChecksPinnedImported Cryptix.CertiFRI.Stark.Preset.binary vkV TV false
                true =
              true →
            kV.toPinnedSystem = some sysV →
              ∀ (L : Ix.Cert.IxVMBridge.IxVMLink kV sysV TV idx) (s₀ : Cryptix.CertiFRI.P3.Digest),
                (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option ℕ),
                    Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
                      (Ix.Cert.MultiStark.Pinned.aiurProfile kA).verifyBytesPinnedOf Cryptix.CertiFRI.P3.Encoding.keyedDigest
                          (Cryptix.CertiFRI.P3.Wire.encodeKey kA) claimsBytes
                          (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes =
                        true) ∧
                  ∃ vA,
                    ∃ (hvA :
                      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                        (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kA) kA
                          (sysA.withFixedCommit default) TA)
                        (Ix.Cert.Aggr.RecursionPinned.nodeQueries (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                          (sysA.withFixedCommit default) TA)
                        vA),
                      ∃ vV,
                        ∃ (hvV :
                          Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                            (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV
                              (sysV.withFixedCommit default) TV)
                            (Ix.Cert.Aggr.RecursionPinned.nodeQueries (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                              (sysV.withFixedCommit default) TV)
                            vV),
                          ∀
                            (children :
                              Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns →
                                Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode)
                            (calls :
                              Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns →
                                Ix.Cert.Aggr.Recursion.ByteNode →
                                  Ix.Cert.Aggr.Recursion.ByteNode → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns),
                            have R :=
                              Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
                                Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV children calls;
                            ∀
                              (Class :
                                Ix.Cert.Aggr.Recursion.AdversaryClass Cryptix.CertiFRI.P3.ByteOracle.ByteAns
                                  (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) Ix.Cert.Aggr.Recursion.ByteNode)
                              (κ : ℕ → ℝ),
                              Ix.Cert.Aggr.Recursion.ChildSoundAfter
                                  (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA
                                    (sysV.withFixedCommit default) TV)
                                  R Class (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idx) κ →
                                ∀ (A : Type)
                                  (adv :
                                    Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest →
                                      Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                  (Q : ℕ),
                                  (∀ (k : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest), (adv k).QueryBound Q) →
                                    ∀
                                      (root :
                                        (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A →
                                          Ix.Cert.Aggr.Recursion.ByteNode),
                                      Class A adv root →
                                        ∀ (W : Bool → ℕ),
                                          Ix.Cert.Aggr.Recursion.LoadBounded
                                              (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad
                                                (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                                (Ix.Cert.MultiStark.Pinned.aiurProfile kV))
                                              W A adv root →
                                            have NS :=
                                              Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                                  (sysA.withFixedCommit default) TA +
                                                Cryptix.CertiFRI.Exec.Stark.fixedRootQueries
                                                  Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel (sysV.withFixedCommit default)
                                                  TV;
                                            Cryptix.CertiFRI.Oracle.OracleComp.prob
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
                                                  Ix.Cert.Aggr.RecursionPinnedTight.twoKeyTightErr
                                                    (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                                    (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                                                    (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV
                                                    NS R.verifier.queries Q W i +
                                                κ Q
-/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionPcdIxTight.ix_aggregation_consumer_sound_pcd_tight
/--
info: @Ix.Cert.Aggr.RecursionPcdIxTight.ix_aggregation_consumer_sound_pcd_formal_tight : ∀ {vkA vkV : ByteArray}
  {kA kV : Cryptix.CertiFRI.P3.Wire.Key} {TA : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks}
  {sysA sysV : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest} {groups : List (String × List String)}
  {id : String → Except String ℕ} {cert : IxVM_A.CompiledCert id} {ex : Aiur.Execution.Export IxVM_A.F},
  Cryptix.CertiFRI.P3.Wire.decodeKey vkA = some kA →
    (Ix.Cert.MultiStark.Pinned.aiurProfile kA).keyChecksPinnedImported Cryptix.CertiFRI.Stark.Preset.binary vkA TA false true =
        true →
      kA.toPinnedSystem = some sysA →
        Cryptix.CertiFRI.P3.Wire.decodeKey vkV = some kV →
          Ix.Cert.MultiStark.FormalKey.buildExported groups = Except.ok ⟨id, cert⟩ →
            IxVM_A.source.exportExecution [IxVM_A.entry] = Except.ok ex →
              Ix.Cert.MultiStark.FormalKey.formalKeyOfCert cert ex = Except.ok kV →
                kV.toPinnedSystem = some sysV →
                  Ix.Cert.IxVMBridge.rootChecksB cert
                        (Ix.Cert.MultiStark.FormalKey.callableIndexOf
                          (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex))
                        Ix.Cert.MultiStark.FormalKey.entryIndex =
                      true →
                    ∀ {TV : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
                      TV =
                          Ix.Cert.MultiStark.FixedTables.fixedTrace sysV
                            (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val
                                (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex)).fixedTables →
                        (Ix.Cert.MultiStark.Pinned.aiurProfile kV).keyChecksPinnedImported Cryptix.CertiFRI.Stark.Preset.binary
                              vkV TV false true =
                            true →
                          ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                            (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option ℕ),
                                Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
                                  (Ix.Cert.MultiStark.Pinned.aiurProfile kA).verifyBytesPinnedOf
                                      Cryptix.CertiFRI.P3.Encoding.keyedDigest (Cryptix.CertiFRI.P3.Wire.encodeKey kA) claimsBytes
                                      (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes =
                                    true) ∧
                              ∃ vA,
                                ∃ (hvA :
                                  Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf
                                      (Ix.Cert.MultiStark.Pinned.aiurProfile kA) kA (sysA.withFixedCommit default) TA)
                                    (Ix.Cert.Aggr.RecursionPinned.nodeQueries (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                      (sysA.withFixedCommit default) TA)
                                    vA),
                                  ∃ vV,
                                    ∃ (hvV :
                                      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                        (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf
                                          (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV (sysV.withFixedCommit default)
                                          TV)
                                        (Ix.Cert.Aggr.RecursionPinned.nodeQueries
                                          (Ix.Cert.MultiStark.Pinned.aiurProfile kV) (sysV.withFixedCommit default) TV)
                                        vV),
                                      ∀
                                        (children :
                                          Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns →
                                            Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode)
                                        (calls :
                                          Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns →
                                            Ix.Cert.Aggr.Recursion.ByteNode →
                                              Ix.Cert.Aggr.Recursion.ByteNode →
                                                Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns),
                                        have R :=
                                          Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem
                                            (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                            (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
                                            Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV children calls;
                                        ∀
                                          (Class :
                                            Ix.Cert.Aggr.Recursion.AdversaryClass Cryptix.CertiFRI.P3.ByteOracle.ByteAns
                                              (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) Ix.Cert.Aggr.Recursion.ByteNode)
                                          (κ : ℕ → ℝ),
                                          Ix.Cert.Aggr.Recursion.ChildSoundAfter
                                              (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default)
                                                TA (sysV.withFixedCommit default) TV)
                                              R Class
                                              (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV
                                                Ix.Cert.MultiStark.FormalKey.entryIndex)
                                              κ →
                                            ∀ (A : Type)
                                              (adv :
                                                Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest →
                                                  Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                              (Q : ℕ),
                                              (∀ (k : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest), (adv k).QueryBound Q) →
                                                ∀
                                                  (root :
                                                    (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A →
                                                      Ix.Cert.Aggr.Recursion.ByteNode),
                                                  Class A adv root →
                                                    ∀ (W : Bool → ℕ),
                                                      Ix.Cert.Aggr.Recursion.LoadBounded
                                                          (Ix.Cert.Aggr.RecursionPinnedTight.twoKeyLoad
                                                            (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                                            (Ix.Cert.MultiStark.Pinned.aiurProfile kV))
                                                          W A adv root →
                                                        have NS :=
                                                          Cryptix.CertiFRI.Exec.Stark.fixedRootQueries
                                                              Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                                              (sysA.withFixedCommit default) TA +
                                                            Cryptix.CertiFRI.Exec.Stark.fixedRootQueries
                                                              Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                                              (sysV.withFixedCommit default) TV;
                                                        Cryptix.CertiFRI.Oracle.OracleComp.prob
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
                                                              Ix.Cert.Aggr.RecursionPinnedTight.twoKeyTightErr
                                                                (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                                                (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                                                                (sysA.withFixedCommit default)
                                                                (sysV.withFixedCommit default) TA TV NS
                                                                R.verifier.queries Q W i +
                                                            κ Q
-/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionPcdIxTight.ix_aggregation_consumer_sound_pcd_formal_tight
/--
info: @Ix.Cert.Aggr.RecursionPcdIxTight.ix_aggregation_consumer_sound_pcd_of_tight : ∀ {vkA vkV : ByteArray}
  {kA kV : Cryptix.CertiFRI.P3.Wire.Key} {TA TV : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks}
  {sysA sysV : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest} {idx : ℕ},
  Cryptix.CertiFRI.P3.Wire.decodeKey vkA = some kA →
    (Ix.Cert.MultiStark.Pinned.aiurProfile kA).keyChecksPinnedImported Cryptix.CertiFRI.Stark.Preset.binary vkA TA false true =
        true →
      kA.toPinnedSystem = some sysA →
        Cryptix.CertiFRI.P3.Wire.decodeKey vkV = some kV →
          (Ix.Cert.MultiStark.Pinned.aiurProfile kV).keyChecksPinnedImported Cryptix.CertiFRI.Stark.Preset.binary vkV TV false
                true =
              true →
            kV.toPinnedSystem = some sysV →
              ∀ (L : Ix.Cert.IxVMBridge.IxVMLink kV sysV TV idx) (s₀ : Cryptix.CertiFRI.P3.Digest),
                (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option ℕ),
                    Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
                      (Ix.Cert.MultiStark.Pinned.aiurProfile kA).verifyBytesPinnedOf Cryptix.CertiFRI.P3.Encoding.keyedDigest
                          (Cryptix.CertiFRI.P3.Wire.encodeKey kA) claimsBytes
                          (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes =
                        true) ∧
                  ∃ vA,
                    ∃ (hvA :
                      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                        (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kA) kA
                          (sysA.withFixedCommit default) TA)
                        (Ix.Cert.Aggr.RecursionPinned.nodeQueries (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                          (sysA.withFixedCommit default) TA)
                        vA),
                      ∃ vV,
                        ∃ (hvV :
                          Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                            (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV
                              (sysV.withFixedCommit default) TV)
                            (Ix.Cert.Aggr.RecursionPinned.nodeQueries (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                              (sysV.withFixedCommit default) TV)
                            vV),
                          ∀
                            (children :
                              Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns →
                                Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode)
                            (calls :
                              Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns →
                                Ix.Cert.Aggr.Recursion.ByteNode →
                                  Ix.Cert.Aggr.Recursion.ByteNode → Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns),
                            have R :=
                              Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
                                Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV children calls;
                            ∀
                              (Class :
                                Ix.Cert.Aggr.Recursion.AdversaryClass Cryptix.CertiFRI.P3.ByteOracle.ByteAns
                                  (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) Ix.Cert.Aggr.Recursion.ByteNode)
                              (κ : ℕ → ℝ),
                              Ix.Cert.Aggr.Recursion.ChildSoundAfter
                                  (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default) TA
                                    (sysV.withFixedCommit default) TV)
                                  R Class (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV idx) κ →
                                ∀ (A : Type)
                                  (adv :
                                    Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest →
                                      Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                  (Q : ℕ),
                                  (∀ (k : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest), (adv k).QueryBound Q) →
                                    ∀
                                      (root :
                                        (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A →
                                          Ix.Cert.Aggr.Recursion.ByteNode),
                                      Class A adv root →
                                        have NS :=
                                          Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                              (sysA.withFixedCommit default) TA +
                                            Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                              (sysV.withFixedCommit default) TV;
                                        Cryptix.CertiFRI.Oracle.OracleComp.prob
                                            (fun r l =>
                                              r.2 = true ∧
                                                Ix.Cert.Aggr.RecursionConsumer.ConsumerFails kA kV idx R.children
                                                  (root r.1) 1 l)
                                            (Ix.Cert.Aggr.Recursion.experiment R.verifier
                                              (Ix.Cert.Aggr.Recursion.afterSetup
                                                (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default)
                                                  TA (sysV.withFixedCommit default) TV)
                                                adv)
                                              root)
                                            [] ≤
                                          ∑ i,
                                              Ix.Cert.Aggr.RecursionPinned.twoKeyErr
                                                (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                                (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                                                (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV
                                                (Ix.Cert.Aggr.RecursionPinned.vmKeyedErr
                                                  (Ix.Cert.MultiStark.Pinned.aiurProfile kV)
                                                  (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV)
                                                i (NS + (NS + (Q + R.verifier.queries) + R.verifier.queries)) +
                                            κ Q
-/
#guard_msgs (whitespace := lax) in #check @Ix.Cert.Aggr.RecursionPcdIxTight.ix_aggregation_consumer_sound_pcd_of_tight
/--
info: @Ix.Cert.Aggr.RecursionPcdIxTight.ix_aggregation_consumer_sound_pcd_formal_of_tight : ∀ {vkA vkV : ByteArray}
  {kA kV : Cryptix.CertiFRI.P3.Wire.Key} {TA : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks}
  {sysA sysV : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest} {groups : List (String × List String)}
  {id : String → Except String ℕ} {cert : IxVM_A.CompiledCert id} {ex : Aiur.Execution.Export IxVM_A.F},
  Cryptix.CertiFRI.P3.Wire.decodeKey vkA = some kA →
    (Ix.Cert.MultiStark.Pinned.aiurProfile kA).keyChecksPinnedImported Cryptix.CertiFRI.Stark.Preset.binary vkA TA false true =
        true →
      kA.toPinnedSystem = some sysA →
        Cryptix.CertiFRI.P3.Wire.decodeKey vkV = some kV →
          Ix.Cert.MultiStark.FormalKey.buildExported groups = Except.ok ⟨id, cert⟩ →
            IxVM_A.source.exportExecution [IxVM_A.entry] = Except.ok ex →
              Ix.Cert.MultiStark.FormalKey.formalKeyOfCert cert ex = Except.ok kV →
                kV.toPinnedSystem = some sysV →
                  Ix.Cert.IxVMBridge.rootChecksB cert
                        (Ix.Cert.MultiStark.FormalKey.callableIndexOf
                          (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex))
                        Ix.Cert.MultiStark.FormalKey.entryIndex =
                      true →
                    ∀ {TV : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks},
                      TV =
                          Ix.Cert.MultiStark.FixedTables.fixedTrace sysV
                            (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val
                                (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex)).fixedTables →
                        (Ix.Cert.MultiStark.Pinned.aiurProfile kV).keyChecksPinnedImported Cryptix.CertiFRI.Stark.Preset.binary
                              vkV TV false true =
                            true →
                          ∀ (s₀ : Cryptix.CertiFRI.P3.Digest),
                            (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option ℕ),
                                Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
                                  (Ix.Cert.MultiStark.Pinned.aiurProfile kA).verifyBytesPinnedOf
                                      Cryptix.CertiFRI.P3.Encoding.keyedDigest (Cryptix.CertiFRI.P3.Wire.encodeKey kA) claimsBytes
                                      (Ix.Cert.MultiStark.Pinned.proofMessagesBytes proofBytes) proofBytes =
                                    true) ∧
                              ∃ vA,
                                ∃ (hvA :
                                  Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                    (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf
                                      (Ix.Cert.MultiStark.Pinned.aiurProfile kA) kA (sysA.withFixedCommit default) TA)
                                    (Ix.Cert.Aggr.RecursionPinned.nodeQueries (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                      (sysA.withFixedCommit default) TA)
                                    vA),
                                  ∃ vV,
                                    ∃ (hvV :
                                      Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
                                        (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf
                                          (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kV (sysV.withFixedCommit default)
                                          TV)
                                        (Ix.Cert.Aggr.RecursionPinned.nodeQueries
                                          (Ix.Cert.MultiStark.Pinned.aiurProfile kV) (sysV.withFixedCommit default) TV)
                                        vV),
                                      ∀
                                        (children :
                                          Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns →
                                            Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode)
                                        (calls :
                                          Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns →
                                            Ix.Cert.Aggr.Recursion.ByteNode →
                                              Ix.Cert.Aggr.Recursion.ByteNode →
                                                Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns),
                                        have R :=
                                          Ix.Cert.Aggr.RecursionPinned.twoKeyRecSystem
                                            (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
                                            (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV
                                            Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV children calls;
                                        ∀
                                          (Class :
                                            Ix.Cert.Aggr.Recursion.AdversaryClass Cryptix.CertiFRI.P3.ByteOracle.ByteAns
                                              (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) Ix.Cert.Aggr.Recursion.ByteNode)
                                          (κ : ℕ → ℝ),
                                          Ix.Cert.Aggr.Recursion.ChildSoundAfter
                                              (Ix.Cert.Aggr.RecursionPinned.twoKeySetup (sysA.withFixedCommit default)
                                                TA (sysV.withFixedCommit default) TV)
                                              R Class
                                              (Ix.Cert.Aggr.RecursionPcdIx.VmChildStatement kA kV sysV TV
                                                Ix.Cert.MultiStark.FormalKey.entryIndex)
                                              κ →
                                            ∀ (A : Type)
                                              (adv :
                                                Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest →
                                                  Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns A)
                                              (Q : ℕ),
                                              (∀ (k : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest), (adv k).QueryBound Q) →
                                                ∀
                                                  (root :
                                                    (Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Digest) × A →
                                                      Ix.Cert.Aggr.Recursion.ByteNode),
                                                  Class A adv root →
                                                    have NS :=
                                                      Cryptix.CertiFRI.Exec.Stark.fixedRootQueries
                                                          Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                                          (sysA.withFixedCommit default) TA +
                                                        Cryptix.CertiFRI.Exec.Stark.fixedRootQueries
                                                          Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
                                                          (sysV.withFixedCommit default) TV;
                                                    Cryptix.CertiFRI.Oracle.OracleComp.prob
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
                                                              (NS + (Q + R.verifier.queries) + R.verifier.queries)) +
                                                        κ Q
-/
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

/-! ## The batch policy in the gate, and the two parts of the knowledge form (IX-2) -/

/-- info: 'Ix.Cert.Aggr.Recursion.familyGate_eq_true_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.familyGate_eq_true_iff
/-- info: 'Ix.Cert.Aggr.Recursion.batchPolicyOk_of_familyGate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.batchPolicyOk_of_familyGate
/-- info: 'Ix.Cert.Aggr.Recursion.familyGate_eq_false_of_policy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.familyGate_eq_false_of_policy
/-- info: 'Ix.Cert.Aggr.Recursion.batchPolicyOk_of_fixedNode_verdict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.batchPolicyOk_of_fixedNode_verdict
/-- info: 'Ix.Cert.Aggr.Recursion.fixedNode_verdict_eq_false_of_policy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.fixedNode_verdict_eq_false_of_policy
/-- info: 'Ix.Cert.Aggr.RecursionPinned.batchPolicyOk_of_twoKey_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionPinned.batchPolicyOk_of_twoKey_accepts
/-- info: 'Ix.Cert.Aggr.RecursionPinned.not_accepts_twoKey_of_policy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionPinned.not_accepts_twoKey_of_policy
/-- info: 'Ix.Cert.Aggr.RecursionIx.familyGate_of_verifyBatchBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionIx.familyGate_of_verifyBatchBytes
/-- info: 'Ix.Cert.Aggr.RecursionPcdIx.vmChildStatement_of_accepted_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionPcdIx.vmChildStatement_of_accepted_good
/-- info: 'Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter.extraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter.extraction
/-- info: 'Ix.Cert.Aggr.Recursion.acceptedSound_of_childKnowledge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.acceptedSound_of_childKnowledge
/-- info: 'Ix.Cert.Aggr.Recursion.childKnowledge_of_extraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.childKnowledge_of_extraction
/-- info: 'Ix.Cert.Aggr.Recursion.childKnowledge_iff_extraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.childKnowledge_iff_extraction
/-- info: 'Ix.Cert.Aggr.Recursion.childExtraction_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.childExtraction_one
/-- info: 'Ix.Cert.Aggr.Recursion.childKnowledge_one_of_acceptedSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.childKnowledge_one_of_acceptedSound
/-- info: 'Ix.Cert.Aggr.Recursion.childKnowledge_satisfiable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.childKnowledge_satisfiable_iff
/-- info: 'Ix.Cert.Aggr.RecursionPcdDepth.not_childExtraction_leafChild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionPcdDepth.not_childExtraction_leafChild
/-- info: 'Ix.Cert.Aggr.RecursionPcdDepth.ixChildKnowledge_of_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionPcdDepth.ixChildKnowledge_of_accepted
/-- info: 'Ix.Cert.Aggr.RecursionPcdDepth.ix_acceptedSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionPcdDepth.ix_acceptedSound
/-- info: 'Ix.Cert.Aggr.RecursionPcdDepth.ixChildKnowledge_of_extraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionPcdDepth.ixChildKnowledge_of_extraction
/-- info: 'Ix.Cert.Aggr.RecursionPcdDepth.ixChildKnowledge_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionPcdDepth.ixChildKnowledge_one
/-- info: 'Ix.Cert.Aggr.Recursion.not_acceptedSound_acceptAll_badLeaf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.not_acceptedSound_acceptAll_badLeaf

/-! ## The entry-claim check and gated systems (IX-2, inner-node half) -/

/-- info: 'Ix.Cert.Aggr.Recursion.accepts_gate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.accepts_gate
/-- info: 'Ix.Cert.Aggr.Recursion.experiment_gate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.experiment_gate
/-- info: 'Ix.Cert.Aggr.Recursion.prob_experiment_gate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.prob_experiment_gate
/-- info: 'Ix.Cert.Aggr.Recursion.prob_accepted_gate_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.prob_accepted_gate_le
/-- info: 'Ix.Cert.Aggr.Recursion.knowledgeSoundAfter_gate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.knowledgeSoundAfter_gate
/-- info: 'Ix.Cert.Aggr.Recursion.accepts_recSystem_gate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.accepts_recSystem_gate
/-- info: 'Ix.Cert.Aggr.Recursion.RootKnowledgeAfter.gate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.RootKnowledgeAfter.gate
/-- info: 'Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter.gate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter.gate
/-- info: 'Ix.Cert.Aggr.Recursion.acceptedSound_gate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.acceptedSound_gate_iff
/-- info: 'Ix.Cert.Aggr.Recursion.AcceptedSound.gate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.AcceptedSound.gate
/-- info: 'Ix.Cert.Aggr.Recursion.RootKnowledgeAfterLoad.gate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.Recursion.RootKnowledgeAfterLoad.gate
/-- info: 'Ix.Cert.Aggr.RecursionPcdDepth.entryClaimOk_of_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionPcdDepth.entryClaimOk_of_accepted
/-- info: 'Ix.Cert.Aggr.RecursionPcdDepth.entryClaimOk_eq_false_of_no_claim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionPcdDepth.entryClaimOk_eq_false_of_no_claim
/-- info: 'Ix.Cert.Aggr.RecursionPcdDepth.aggrEntryGate_eq_true_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionPcdDepth.aggrEntryGate_eq_true_iff
/-- info: 'Ix.Cert.Aggr.RecursionPcdDepth.accepts_twoKeyEntry_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionPcdDepth.accepts_twoKeyEntry_iff
/-- info: 'Ix.Cert.Aggr.RecursionPcdDepth.not_accepts_twoKeyEntry_of_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionPcdDepth.not_accepts_twoKeyEntry_of_entry
/-- info: 'Ix.Cert.Aggr.RecursionPcdDepth.isAggrNode_of_accepts_of_not_isVmNode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionPcdDepth.isAggrNode_of_accepts_of_not_isVmNode
/-- info: 'Ix.Cert.Aggr.RecursionPcdDepth.twoKeyEntry_childKnowledge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionPcdDepth.twoKeyEntry_childKnowledge
/-- info: 'Ix.Cert.Aggr.RecursionPcdDepth.ix_entry_acceptedSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionPcdDepth.ix_entry_acceptedSound
/-- info: 'Ix.Cert.Aggr.RecursionPcdDepth.ixEntryChildKnowledge_of_extraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionPcdDepth.ixEntryChildKnowledge_of_extraction
/-- info: 'Ix.Cert.Aggr.RecursionPcdDepth.ix_consumer_depth_le_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionPcdDepth.ix_consumer_depth_le_of
/-- info: 'Ix.Cert.Aggr.RecursionPcdDepth.ix_entry_aggregation_consumer_sound_pcd_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Ix.Cert.Aggr.RecursionPcdDepth.ix_entry_aggregation_consumer_sound_pcd_depth
