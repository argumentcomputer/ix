import Ix.Cert.Aggr.RecursionPcdDepth
import Ix.Cert.Aggr.RecursionPcdIxTight

set_option maxRecDepth 4000
set_option maxHeartbeats 800000

/-! # The native-root PCD headlines with the children a relation of the execution

`RecursionIx.AggregateExecution … childrenOf` asks that the children of an aggregation node be a
function `childrenOf` of the recorded calls of its `ix_aggr` execution, and the headlines take
`ChildArgsDecode` (the children are the bytes the child checks consume). The deployed aggregator
(19 shapes) has children that no single child check consumes: the IxVM batch a range root
(shape `12`) closes is verified piecewise, its key and preamble by the root and its shard proofs
by the range leaves (shape `10`) below it, and the external proof of shape `17` has a key pinned
by address to the output statement, not by a digest. This module restates the headlines with
the children related to the calls by a relation `execChildren`, and no `ChildArgsDecode`.

* `AggregateExecutionRel preparedA isAggr R argsOf execChildren`: the valid aggregation witness of
  a node is an accepting `ix_aggr` execution whose recorded calls `cs` relate to the node's
  children by `execChildren cs`. `execOf childrenOf` is the relation of a decoder
  (`aggregateExecutionRel_of_aggregateExecution`); for `decodedChildren dec`, `ChildArgsDecode`
  holds by definition (`childArgsDecode_decodedChildren`). The deployed instance is
  `Refine.EndToEnd.execChildrenDec`: the children by kind, among them the range-assembled IxVM batch of
  a range root (`WireBridge.AggrChildren.rangeAssembledNode`).
* `ix_aggregation_consumer_sound_pcd_by_kind`, `_formal_by_kind`, `_tight_by_kind`,
  `_formal_tight_by_kind`, `_of_tight_by_kind`: the soundness-form headlines.
* `AggrWitnessedRel`, `ixChildKnowledge_of_closed_by_kind`, `ix_consumer_depth_le_by_kind`,
  `ix_consumer_one_le_by_kind`, `ix_aggregation_consumer_sound_pcd_depth_by_kind`: the knowledge
  form. An inner node is an aggregation node with an accepting execution whose calls relate to
  its children by `execChildren`. Inner range nodes (range leaves and joins, shapes `10`, `11`)
  are aggregation nodes, so the knowledge form covers them like every recursive child; the
  range-assembled batch is an IxVM node, a leaf, which carries `VmChildStatement`.
-/

set_option autoImplicit false

namespace Ix.Cert.Aggr.RecursionPcdKinds

open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdIx
open Ix.Cert.Aggr.RecursionPinnedTight Ix.Cert.Aggr.RecursionPcdIxTight
open Ix.Cert.Aggr.RecursionPcdDepth
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.Pinned Ix.Cert.MultiStarkRefinement
open Ix.Cert.IxVMBridge (IxVMLink ClaimsFor Digest16 Consumer2)
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
  Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.GoldilocksExt3
open Cryptix.CertiFRI.Stark (Profile System)

/-- The relation of a decoder of the calls: the children are the decoder's list. -/
def execOf (childrenOf : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode) :
    List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop :=
  fun cs ns => ns = childrenOf cs

/-- **The decoded children satisfy `ChildArgsDecode` by definition.** With the children of an
execution defined as the decoded children, the Prop holds for every decoder and is no hypothesis
of any statement. -/
theorem childArgsDecode_decodedChildren
    (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
    (dec : List (Aiur.Generic.SourceSemantics.Call Fp) → ℕ → ByteNode) :
    ChildArgsDecode preparedA dec (decodedChildren dec) :=
  fun _ _ _ _ _ => rfl

/-- **The aggregator's executions determine the children.** For the prepared aggregation program
`preparedA` and the recursive system `R` of the tree, with `isAggr` the nodes under the
aggregation key:

* `leaf`: a node not under the aggregation key has no children;
* `execution`: the valid witness extracted from a log for an aggregation node is an accepting
  execution of `MultiStark::ix_aggr` on the public inputs `argsOf` of the node's claims, with calls
  `cs`, and the node's children are related to `cs` by `execChildren cs`.

`execChildren` is a parameter here; it is pinned by its instance. `execOf childrenOf` is the
relation of a decoder of the calls (for `decodedChildren dec`, `ChildArgsDecode` holds by
definition, `childArgsDecode_decodedChildren`); the instance for the deployed aggregator
(`Refine.EndToEnd.execChildrenDec`) relates the calls to the children by kind: the byte nodes of the
whole IxVM, recursive and external child checks, and the range-assembled IxVM batch of a range
root (shape `12`), whose shard proofs are verified in the range leaves below it. Nothing here
says that the circuit's child verification agrees with any other verifier. -/
structure AggregateExecutionRel
    (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
    (isAggr : ByteNode → Prop) (R : RecSystem ByteAns ByteNode)
    (argsOf : ByteArray → List (Aiur.SourceValue Fp))
    (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) : Prop where
  /-- A node not under the aggregation key has no children. -/
  leaf : ∀ l n, ¬ isAggr n → R.children l n = []
  /-- A valid aggregation witness on an accepted node is an accepting execution of
  `MultiStark::ix_aggr` whose recorded calls determine the node's children. -/
  execution : ∀ l n, isAggr n → Accepts R.verifier l n → R.Good l n →
    ∃ (value : Aiur.SourceValue Fp) (heap : Aiur.Heap Fp)
      (cs : List (Aiur.Generic.SourceSemantics.Call Fp)),
      preparedA.ObsFn ixAggrEntry (argsOf n.2.1) value heap cs ∧ execChildren cs (R.children l n)

/-- A decoder's `AggregateExecution` is the relation form at `execOf` of the decoder. -/
theorem aggregateExecutionRel_of_aggregateExecution
    {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram}
    {isAggr : ByteNode → Prop} {R : RecSystem ByteAns ByteNode}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {childrenOf : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode}
    (h : AggregateExecution preparedA isAggr R argsOf childrenOf) :
    AggregateExecutionRel preparedA isAggr R argsOf (execOf childrenOf) :=
  ⟨h.leaf, fun l n hA hAcc hG => by
    obtain ⟨v, hp, cs, ho, hc⟩ := h.execution l n hA hAcc hG
    exact ⟨v, hp, cs, ho, hc⟩⟩

/-- **Depth one with relational `ix_aggr` execution extraction (IX-24).** Genuinely uses
`AggregateExecutionRel.execution` (acceptance-bound): on an accepted aggregation root, either the
root fails knowledge soundness (`κ₀ Q`), or an accepting `MultiStark::ix_aggr` execution witnesses
`execChildren cs (R.children l (root r.1))` and every IxVM child satisfies the consumer statement
(outside error `κ Q`). -/
theorem prob_execRel_consumerFails_one_le {K : Type} {setup : OracleComp ByteAns K}
    {R : RecSystem ByteAns ByteNode} {Class : AdversaryClass ByteAns K ByteNode}
    {kA kV : Key} {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks} {idx : ℕ}
    {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop}
    (L : IxVMLink kV sysV TV idx)
    (hAgg : AggregateExecutionRel preparedA (IsAggrNode kA kV) R argsOf execChildren)
    {κ₀ κ : ℕ → ℝ} (h₀ : RootKnowledgeAfter setup R κ₀)
    (hC : ChildSoundAfter setup R Class (VmChildStatement kA kV sysV TV idx) κ) {A : Type}
    (adv : K → OracleComp ByteAns A) {Q : ℕ} (hQ : ∀ k, (adv k).QueryBound Q)
    (root : K × A → ByteNode) (hcl : Class A adv root) :
    prob (fun r l => r.2 = true ∧
        ((IsAggrNode kA kV (root r.1) ∧
          ¬ ∃ (value : Aiur.SourceValue Fp) (heap : Aiur.Heap Fp)
              (cs : List (Aiur.Generic.SourceSemantics.Call Fp)),
              preparedA.ObsFn ixAggrEntry (argsOf (root r.1).2.1) value heap cs ∧
              execChildren cs (R.children l (root r.1))) ∨
         ConsumerFails kA kV idx R.children (root r.1) 1 l))
      (experiment R.verifier (afterSetup setup adv) root) [] ≤ κ₀ Q + κ Q := by
  refine (prob_le_add_of_outcome
    (E₁ := fun r l => r.2 = true ∧ ¬ R.Good l (root r.1))
    (E₂ := fun r l => r.2 = true ∧ R.Good l (root r.1) ∧
      ∃ c ∈ R.children l (root r.1), ¬ VmChildStatement kA kV sysV TV idx c)
    fun r l hr ⟨hacc, hbad⟩ => ?_).trans
      (add_le_add (h₀ A adv Q hQ root) (hC A adv Q hQ root hcl))
  by_cases hG : R.Good l (root r.1)
  · rcases hbad with ⟨hAggr, hno⟩ | hF
    · have hAcc : Accepts R.verifier l (root r.1) := accepts_of_outcome (root_stays_after hr hacc)
      exact absurd (hAgg.execution l (root r.1) hAggr hAcc hG) hno
    · refine Or.inr ⟨hacc, hG, ?_⟩
      by_contra hall
      simp only [not_exists, not_and, not_not] at hall
      exact not_consumerFails_of_statements L hall hF
  · exact Or.inl ⟨hacc, hG⟩

/-- **Soundness of Ix aggregation for the IxVM consumer statement, one aggregation step, under the
recursive-composition assumption.**

`vkA`, `vkV` are the deployed aggregation and IxVM key bytes with fixed traces `TA`, `TV`, pinned
systems `sysA`, `sysV`; each decodes (`decodeKey`) and passes CertiFRI's imported-key checker at
its Aiur profile (implied by what `ix verify` runs, `keyChecksPinnedImported_of_ixVerify`). `L`
links the IxVM key to the IxVM program at the entry index `idx`.
There are computations `vA`, `vV` of the node checks such that, for the recursive system `R` of
the aggregation circuit whose children are those of the root's witness, an accepting execution of
`MultiStark::ix_aggr` (`AggregateExecutionRel`), related to its recorded calls by `execChildren`,
and under the recursive-composition assumption in its
soundness form for an adversary class `Class` with error `κ`
(`ChildSoundAfter … Class (VmChildStatement …) κ`, a heuristic): for every adversary of the class
that runs after the key generation, reads both roots and makes at most `Q` queries,

```
Pr[root accepted ∧ (some IxVM child of the root carries the claim of verify_claim(dd) and
     ¬ ConsumerHolds dd ∨ some binding child and typing child fail Consumer2)]
  ≤ ∑ i, twoKeyErr i (NS + ((NS + (Q + N)) + N)) + κ Q
```

The first term is CertiFRI's knowledge error of the root, a theorem in the random-oracle model;
`κ` is the assumed soundness error of the circuit's child check with keyed BLAKE3. -/
theorem ix_aggregation_consumer_sound_pcd_by_kind {vkA vkV : ByteArray} {kA kV : Key}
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
      ∀ (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℝ),
        ChildSoundAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (VmChildStatement kA kV sysV TV idx) κ →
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
  refine ⟨fun c p m h => (hcongA _ _ c _ p).symm.trans (verifyBatchBytes_pinnedOf hdecA hpinA h),
    ?_⟩
  obtain ⟨vA, hvA, vV, hvV, H⟩ := ix_knowledgeSoundAfter hwA hckA hksA hTA hmaA hblA hqnA hqpowA
    hcpowA hadmA hpinOkA hmainOkA hplainCA s₀ hwV hckV hksV hTV hmaV hblV hqnV hqpowV hcpowV hadmV
    hpinOkV hmainOkV hplainCV
  refine ⟨vA, hvA, vV, hvV, ?_⟩
  intro children calls R Class κ hC A adv Q hQ root hcl _
  have hS : (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default)
      TV).QueryBound (fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
        fixedRootQueries starkModel (sysV.withFixedCommit default) TV) :=
    queryBound_pairSetup (queryBound_keygenRootComp .v6Batch _ _)
      (queryBound_keygenRootComp .v6Batch _ _)
  exact prob_consumerFails_one_le L (rootKnowledgeAfter_of_knowledgeSoundAfter (R := R) hS H) hC
    adv hQ root hcl

/-- **`ix_aggregation_consumer_sound_pcd_by_kind` for the Lean-computed IxVM key**, with the IxVM link
from runnable checks (`ixvmLink_formalKey_of_checks`): the certified compilation
`buildExported groups`, the export of the IxVM entry, the key `formalKeyOfCert` computes (which
the deployed bytes `vkV` decode to), the root-message checks `rootChecksB`, and `TV` the fixed
trace of the compiled bytecode; the entry index is `FormalKey.entryIndex`. -/
theorem ix_aggregation_consumer_sound_pcd_formal_by_kind {vkA vkV : ByteArray} {kA kV : Key}
    {TA : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    {groups : List (String × List String)} {id : String → Except String Nat}
    {cert : IxVM_A.CompiledCert id} {ex : Aiur.Execution.Export IxVM_A.F}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hb : Ix.Cert.MultiStark.FormalKey.buildExported groups = .ok ⟨id, cert⟩)
    (hex : IxVM_A.source.exportExecution [IxVM_A.entry] = .ok ex)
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
      ∀ (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℝ),
        ChildSoundAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (VmChildStatement kA kV sysV TV Ix.Cert.MultiStark.FormalKey.entryIndex) κ →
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
  obtain ⟨sysV', hsV', -⟩ := deployed_family hdecV hchkV
  have eV : sysV' = sysV := Option.some.inj (hsV'.symm.trans hsV)
  subst sysV'
  obtain ⟨-, ⟨L⟩⟩ := Ix.Cert.IxVMBridge.ixvmLink_formalKey_of_checks hb hex hk hsV hroots
  subst hTV
  exact ix_aggregation_consumer_sound_pcd_by_kind hdecA hchkA hsA hdecV hchkV hsV L s₀

/-- **Soundness of Ix aggregation for the IxVM consumer statement, one aggregation step, under the
recursive-composition assumption, at the tight root error.**

The hypotheses and the computations `vA`, `vV` of `ix_aggregation_consumer_sound_pcd_by_kind`; for every
adversary of the class `Class` that runs after the key generation, reads both roots, makes at most
`Q` queries and has transcript loads at most `W true` at cap `S_A + 1` and `W false` at cap
`S_V + 1`:

```
Pr[root accepted ∧ (some IxVM child of the root carries the claim of verify_claim(dd) and
     ¬ ConsumerHolds dd ∨ some binding child and typing child fail Consumer2)]
  ≤ ∑ i, twoKeyTightErr i NS N_D Q W + κ Q
```

The first term is CertiFRI's simultaneous tight knowledge error of the root, a theorem in the
random-oracle model; `κ` is the assumed soundness error, for `VmChildStatement`, of the
aggregation circuit's own child check with keyed BLAKE3. The children are those of the root
witness's `ix_aggr` execution (`AggregateExecutionRel`), related to its recorded calls by
`execChildren`. -/
theorem ix_aggregation_consumer_sound_pcd_tight_by_kind {vkA vkV : ByteArray} {kA kV : Key}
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
      ∀ (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℝ),
        ChildSoundAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (VmChildStatement kA kV sysV TV idx) κ →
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
  refine ⟨fun c p m h => (hcongA _ _ c _ p).symm.trans (verifyBatchBytes_pinnedOf hdecA hpinA h),
    ?_⟩
  obtain ⟨vA, hvA, vV, hvV, H⟩ := twoKey_rootKnowledge_tight proofMessagesBytes hwA hckA hksA hTA
    hmaA hblA hqnA hqpowA hcpowA hadmA hpinOkA hmainOkA hplainCA s₀ hwV hckV hksV hTV hmaV hblV
    hqnV hqpowV hcpowV hadmV hpinOkV hmainOkV hplainCV
  refine ⟨vA, hvA, vV, hvV, ?_⟩
  intro children calls R Class κ hC A adv Q hQ root hcl W hW _
  refine (prob_le_add_of_outcome
    (E₁ := fun r l => r.2 = true ∧ ¬ R.Good l (root r.1))
    (E₂ := fun r l => r.2 = true ∧ R.Good l (root r.1) ∧
      ∃ c ∈ R.children l (root r.1), ¬ VmChildStatement kA kV sysV TV idx c)
    fun r l _ ⟨hacc, hE⟩ => ?_).trans
      (add_le_add (H children calls A adv Q W hQ root hW) (hC A adv Q hQ root hcl))
  by_cases hG : R.Good l (root r.1)
  · refine Or.inr ⟨hacc, hG, ?_⟩
    by_contra hall
    simp only [not_exists, not_and, not_not] at hall
    exact not_consumerFails_of_statements L hall hE
  · exact Or.inl ⟨hacc, hG⟩

/-- **`ix_aggregation_consumer_sound_pcd_tight_by_kind` for the Lean-computed IxVM key**, with the IxVM
link from runnable checks (`ixvmLink_formalKey_of_checks`), as in
`ix_aggregation_consumer_sound_pcd_formal_by_kind`. -/
theorem ix_aggregation_consumer_sound_pcd_formal_tight_by_kind {vkA vkV : ByteArray} {kA kV : Key}
    {TA : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    {groups : List (String × List String)} {id : String → Except String Nat}
    {cert : IxVM_A.CompiledCert id} {ex : Aiur.Execution.Export IxVM_A.F}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hb : Ix.Cert.MultiStark.FormalKey.buildExported groups = .ok ⟨id, cert⟩)
    (hex : IxVM_A.source.exportExecution [IxVM_A.entry] = .ok ex)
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
      ∀ (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℝ),
        ChildSoundAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (VmChildStatement kA kV sysV TV Ix.Cert.MultiStark.FormalKey.entryIndex) κ →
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
  obtain ⟨sysV', hsV', -⟩ := deployed_family hdecV hchkV
  have eV : sysV' = sysV := Option.some.inj (hsV'.symm.trans hsV)
  subst sysV'
  obtain ⟨-, ⟨L⟩⟩ := Ix.Cert.IxVMBridge.ixvmLink_formalKey_of_checks hb hex hk hsV hroots
  subst hTV
  exact ix_aggregation_consumer_sound_pcd_tight_by_kind hdecA hchkA hsA hdecV hchkV hsV L s₀

/-- **The loose headline from the tight one**: the statement of `ix_aggregation_consumer_sound_pcd_by_kind`
follows from `ix_aggregation_consumer_sound_pcd_tight_by_kind` with the same computations `vA`, `vV`.
Every adversary with at most `Q` queries has loads `Q (S_i + 1)` (`loadBounded_twoKeyLoad`), and
at those loads each key's tight error is at most its term of `twoKeyErr`
(`keyTightErr_le_keyedBound`). -/
theorem ix_aggregation_consumer_sound_pcd_of_tight_by_kind {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest} {idx : ℕ}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (L : IxVMLink kV sysV TV idx) (s₀ : Digest) :
    type_of% (ix_aggregation_consumer_sound_pcd_by_kind hdecA hchkA hsA hdecV hchkV hsV L s₀) := by
  obtain ⟨hbytes, vA, hvA, vV, hvV, H⟩ :=
    ix_aggregation_consumer_sound_pcd_tight_by_kind hdecA hchkA hsA hdecV hchkV hsV L s₀
  refine ⟨hbytes, vA, hvA, vV, hvV, ?_⟩
  intro children calls R Class κ hC A adv Q hQ root hcl NS
  have hNS : NS = fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV := rfl
  have hND : (twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes hvA hvV
      children calls).verifier.queries = R.verifier.queries := rfl
  refine (H children calls Class κ hC A adv Q hQ root hcl _
    (loadBounded_twoKeyLoad _ _ hQ root)).trans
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

/-- **The relation of an inner node of the tree.** The node is an aggregation node with an
accepting execution of `MultiStark::ix_aggr` on the public inputs of its claims whose child
calls relate to the nodes `cs` by `execChildren calls cs`, or a node of neither family, which carries no
children. -/
def AggrWitnessedRel (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
    (argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp))
    (execChildren : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
      List ByteNode → Prop)
    (kA kV : Key) (n : ByteNode) (cs : List ByteNode) : Prop :=
  (IsAggrNode kA kV n ∧ ∃ (value : Aiur.SourceValue Ix.Cert.MultiStark.Fp)
      (heap : Aiur.Heap Ix.Cert.MultiStark.Fp)
      (calls : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp)),
      preparedA.ObsFn ixAggrEntry (argsOf n.2.1) value heap calls ∧ execChildren calls cs) ∨
    (¬ IsAggrNode kA kV n ∧ cs = [])

/-- **The Ix instance at error `0` for a closed tree.** Under `AggregateExecutionRel`, if every
valid IxVM witness has `VmChildStatement` and every child of a valid witness is valid, the
knowledge form for the IxVM leaves, `VmChildStatement` and the aggregator's relation holds with
error `0`. -/
theorem ixChildKnowledge_of_closed_by_kind {PA : Profile} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns} {idx : ℕ}
    {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram}
    {argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
      List ByteNode → Prop}
    {K : Type} (setup : OracleComp ByteAns K) (Class : AdversaryClass ByteAns K ByteNode)
    (hAgg : AggregateExecutionRel preparedA (IsAggrNode kA kV)
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls)
      argsOf execChildren)
    (hstmt : ∀ l n,
      Accepts (twoKeyVerifier PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV) l n →
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls).Good
        l n → IsVmNode kA kV n → VmChildStatement kA kV sysV TV idx n)
    (hclosed : ∀ l n,
      Accepts (twoKeyVerifier PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV) l n →
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls).Good
        l n → ∀ c ∈ children l n,
      Accepts (twoKeyVerifier PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV) l c ∧
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls).Good
        l c) :
    ChildKnowledgeAfter setup
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls) Class
      (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idx)
      (AggrWitnessedRel preparedA argsOf execChildren kA kV) fun _ _ => 0 := by
  refine childKnowledge_of_forall _ _ _ _ _ _ hstmt (fun l n hAcc hG _ => ?_) hclosed
  by_cases hA : IsAggrNode kA kV n
  · obtain ⟨value, heap, cs, hobs, hch⟩ := hAgg.execution l n hA hAcc hG
    exact Or.inl ⟨hA, value, heap, cs, hobs, hch⟩
  · exact Or.inr ⟨hA, hAgg.leaf l n hA⟩

/-- **Non-vacuity for `twoKeyRecSystem` (relational) deriving `VmChildStatement` from acceptance
and batch policy (IX-2 + IX-24 + IX-79).** Uses `AggregateExecutionRel.execution` (acceptance-bound)
and `vmChildStatement_of_accepted` to inhabit `ChildKnowledgeAfter` at error `0` without
quantifying unconditionally over all `Good` nodes. -/
theorem ixChildKnowledge_of_accepted_policy_by_kind {PA : Profile} {vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns} {idx : ℕ}
    {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram}
    {argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
      List ByteNode → Prop}
    {K : Type} (setup : OracleComp ByteAns K) (Class : AdversaryClass ByteAns K ByteNode)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (hAgg : AggregateExecutionRel preparedA (IsAggrNode kA kV)
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls)
      argsOf execChildren)
    (hpol : ∀ l n,
      Accepts (twoKeyVerifier PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV) l n →
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls).Good
        l n → IsVmNode kA kV n → batchPolicyOk kV (proofMessagesBytes n.2.2) n.2.2 = true)
    (hclosed : ∀ l n,
      Accepts (twoKeyVerifier PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV) l n →
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls).Good
        l n → ∀ c ∈ children l n,
      Accepts (twoKeyVerifier PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV) l c ∧
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls).Good
        l c) :
    ChildKnowledgeAfter setup
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls) Class
      (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idx)
      (AggrWitnessedRel preparedA argsOf execChildren kA kV) fun _ _ => 0 :=
  ixChildKnowledge_of_closed_by_kind setup Class hAgg
    (fun l n hAcc hG hV =>
      vmChildStatement_of_accepted hdecV hchkV hsV hAcc (hpol l n hAcc hG hV)
        (fun hV' => leafHolds_of_good hV' hG))
    hclosed

/-- **The closed-tree relational instance with the batch policy proved (IX-2).**
`ixChildKnowledge_of_accepted_policy_by_kind` without its hypothesis `hpol`: the tree's verifier
checks Ix's batch policy in its gate (`batchPolicyOk_of_twoKey_accepts`). -/
theorem ixChildKnowledge_of_accepted_by_kind {PA : Profile} {vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns} {idx : ℕ}
    {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram}
    {argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
      List ByteNode → Prop}
    {K : Type} (setup : OracleComp ByteAns K) (Class : AdversaryClass ByteAns K ByteNode)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (hAgg : AggregateExecutionRel preparedA (IsAggrNode kA kV)
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls)
      argsOf execChildren)
    (hclosed : ∀ l n,
      Accepts (twoKeyVerifier PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV) l n →
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls).Good
        l n → ∀ c ∈ children l n,
      Accepts (twoKeyVerifier PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV) l c ∧
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls).Good
        l c) :
    ChildKnowledgeAfter setup
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls) Class
      (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idx)
      (AggrWitnessedRel preparedA argsOf execChildren kA kV) fun _ _ => 0 :=
  ixChildKnowledge_of_accepted_policy_by_kind setup Class hdecV hchkV hsV hAgg
    (fun _ _ hAcc _ hV => (batchPolicyOk_of_twoKey_accepts hAcc).2 hV) hclosed

/-- **Any depth, root error a parameter.** Let `R` be the tree's recursive system (any children
and hash tables), `κ₀` the root's knowledge error (`RootKnowledgeAfter`), and assume the
recursive-composition assumption in its knowledge form for the IxVM leaves, `VmChildStatement`
and the aggregator's relation, with errors `κ k` (`ChildKnowledgeAfter`, a heuristic). For every
adversary of the class with at most `Q` queries and every depth `d`, there is an extractor
(`Valid`, `children`) whose valid inner nodes are witnessed by `ix_aggr` executions carrying their
children, which agrees with `R` on the valid non-IxVM nodes of the log, and under which IxVM nodes
are leaves, such that

```
Pr[root accepted ∧ ConsumerFails kA kV idx children root d] ≤ κ₀ Q + ∑ k < d, κ k Q
```

The consumer event is over the extractor's `children`, not over `R.children`: below the root's
children, the tree is the one the adversary-dependent extractor returns (`ix_consumer_one_le_by_kind` is
the depth-one event over `R.children`). The extractor of level `k` runs on the adversary composed
with those of the levels above it, and its cost and error can grow with `k`; the theorem has no
depth restriction, and that cost is in `κ k`. -/
theorem ix_consumer_depth_le_by_kind {PA : Profile} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {idx : ℕ}
    {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram}
    {argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
      List ByteNode → Prop}
    {childrenR : Log ByteAns → ByteNode → List ByteNode}
    {callsR : Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    {K : Type} {setup : OracleComp ByteAns K} {Class : AdversaryClass ByteAns K ByteNode}
    {κ₀ : ℕ → ℝ} {κ : ℕ → ℕ → ℝ}
    (L : IxVMLink kV sysV TV idx)
    (h₀ : RootKnowledgeAfter setup
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV childrenR callsR) κ₀)
    (hK : ChildKnowledgeAfter setup
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV childrenR callsR)
      Class (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idx)
      (AggrWitnessedRel preparedA argsOf execChildren kA kV) κ)
    {A : Type} (adv : K → OracleComp ByteAns A) {Q : ℕ} (hQ : ∀ k, (adv k).QueryBound Q)
    (root : K × A → ByteNode) (hcl : Class A adv root) (d : ℕ) :
    ∃ (Valid : Log ByteAns → ByteNode → Prop) (children : Log ByteAns → ByteNode → List ByteNode),
      (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
        AggrWitnessedRel preparedA argsOf execChildren kA kV n (children l n)) ∧
      (∀ l n, Accepts (twoKeyVerifier PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV) l n →
        (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV childrenR
          callsR).Good l n → ¬ IsVmNode kA kV n → children l n = childrenR l n) ∧
      (∀ l n, IsVmNode kA kV n → children l n = []) ∧
      prob (fun r l => r.2 = true ∧ ConsumerFails kA kV idx children (root r.1) d l)
        (experiment (twoKeyVerifier PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV)
          (afterSetup setup adv) root) [] ≤
        κ₀ Q + ∑ k : Fin d, κ k Q := by
  set R := twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV childrenR callsR
    with hR
  obtain ⟨Valid, ch, hleaf, hwit, hgood, hlev⟩ := hK A adv Q hQ root hcl
  refine ⟨Valid, pruneLeaves (IsVmNode kA kV) ch,
    fun l n hv hL => by rw [pruneLeaves_of_not_leaf hL]; exact hwit l n hv hL,
    fun l n hA hG hL => by rw [pruneLeaves_of_not_leaf hL]; exact (hgood l n hA hG).2,
    fun l n hL => pruneLeaves_of_leaf hL, ?_⟩
  refine (prob_le_add_of_outcome (E₁ := fun r l => r.2 = true ∧ ¬ R.Good l (root r.1))
    (E₂ := fun r l => ∃ k : Fin d, r.2 = true ∧ R.Good l (root r.1) ∧
      (∀ p : List ℕ, p.length ≤ k.1 → ∀ m, nodeAt ch l (root r.1) p = some m → Valid l m) ∧
      ∃ p : List ℕ, p.length = k.1 + 1 ∧ ∃ m, nodeAt ch l (root r.1) p = some m ∧
        ¬ Valid l m) fun r l hr ⟨hacc, hF⟩ => ?_).trans
    (add_le_add (h₀ A adv Q hQ root) (prob_exists_key_le _ _ _ fun k => hlev k.1))
  by_cases hG : R.Good l (root r.1)
  · refine Or.inr ?_
    have hAcc : Accepts R.verifier l (root r.1) := accepts_of_outcome (root_stays_after hr hacc)
    by_contra hno
    have hall := valid_of_levels (children := ch) (Valid := Valid) (hgood l _ hAcc hG).1
      (d := d) fun k hk hk' => hno ⟨⟨k, hk⟩, hacc, hG, hk'⟩
    exact not_consumerFails_of_valid L hleaf
      (fun p hp m hm => hall p hp m (nodeAt_pruneLeaves hm)) hF
  · exact Or.inl ⟨hacc, hG⟩

/-- **Depth one under the knowledge form.** With the hypotheses of `ix_consumer_depth_le_by_kind` and
IxVM nodes of `R` carrying no children (`AggregateExecutionRel.leaf`), the event of
`ix_aggregation_consumer_sound_pcd_by_kind`, over `R.children`, has probability at most
`κ₀ Q + κ 0 Q`: on a valid root the extractor's children of the root are `R`'s. -/
theorem ix_consumer_one_le_by_kind {PA : Profile} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {idx : ℕ}
    {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram}
    {argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
      List ByteNode → Prop}
    {childrenR : Log ByteAns → ByteNode → List ByteNode}
    {callsR : Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    {K : Type} {setup : OracleComp ByteAns K} {Class : AdversaryClass ByteAns K ByteNode}
    {κ₀ : ℕ → ℝ} {κ : ℕ → ℕ → ℝ}
    (L : IxVMLink kV sysV TV idx)
    (hleafR : ∀ l n, ¬ IsAggrNode kA kV n → childrenR l n = [])
    (h₀ : RootKnowledgeAfter setup
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV childrenR callsR) κ₀)
    (hK : ChildKnowledgeAfter setup
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV childrenR callsR)
      Class (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idx)
      (AggrWitnessedRel preparedA argsOf execChildren kA kV) κ)
    {A : Type} (adv : K → OracleComp ByteAns A) {Q : ℕ} (hQ : ∀ k, (adv k).QueryBound Q)
    (root : K × A → ByteNode) (hcl : Class A adv root) :
    prob (fun r l => r.2 = true ∧ ConsumerFails kA kV idx childrenR (root r.1) 1 l)
      (experiment (twoKeyVerifier PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV)
        (afterSetup setup adv) root) [] ≤ κ₀ Q + κ 0 Q := by
  set R := twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV childrenR callsR
    with hR
  obtain ⟨Valid, ch, hleaf, -, hgood, hlev⟩ := hK A adv Q hQ root hcl
  refine (prob_le_add_of_outcome (E₁ := fun r l => r.2 = true ∧ ¬ R.Good l (root r.1))
    (E₂ := fun r l => r.2 = true ∧ R.Good l (root r.1) ∧
      (∀ p : List ℕ, p.length ≤ 0 → ∀ m, nodeAt ch l (root r.1) p = some m → Valid l m) ∧
      ∃ p : List ℕ, p.length = 0 + 1 ∧ ∃ m, nodeAt ch l (root r.1) p = some m ∧
        ¬ Valid l m) fun r l hr ⟨hacc, hF⟩ => ?_).trans
    (add_le_add (h₀ A adv Q hQ root) (hlev 0))
  by_cases hG : R.Good l (root r.1)
  · refine Or.inr ?_
    have hAcc : Accepts R.verifier l (root r.1) := accepts_of_outcome (root_stays_after hr hacc)
    by_contra hno
    have hall := valid_of_levels (children := ch) (Valid := Valid) (hgood l _ hAcc hG).1
      (d := 1) fun k hk hk' => by
        obtain rfl : k = 0 := by omega
        exact hno ⟨hacc, hG, hk'⟩
    have hroot : childrenR l (root r.1) = pruneLeaves (IsVmNode kA kV) ch l (root r.1) := by
      by_cases hL : IsVmNode kA kV (root r.1)
      · rw [pruneLeaves_of_leaf hL, hleafR l _ (not_isAggrNode_of_isVmNode hL)]
      · rw [pruneLeaves_of_not_leaf hL]
        exact (hgood l _ hAcc hG).2.symm
    exact not_consumerFails_of_valid L hleaf
      (fun p hp m hm => hall p hp m (nodeAt_pruneLeaves hm)) (consumerFails_one_congr hroot hF)
  · exact Or.inl ⟨hacc, hG⟩

/-- **Soundness of Ix aggregation for the IxVM consumer statement, trees of any depth, under the
recursive-composition assumption in its knowledge form.**

`vkA`, `vkV` are the deployed aggregation and IxVM key bytes with fixed traces `TA`, `TV`, pinned
systems `sysA`, `sysV`, the key checks of `ix_aggregation_consumer_sound_pcd_by_kind`, and the IxVM
link `L`.
There are computations `vA`, `vV` of the node checks such that, for the recursive system `R` of
the tree (any children and hash tables), with the children an `ix_aggr` execution determines
through `execChildren`, and under the recursive-composition
assumption in its knowledge form for an adversary class `Class` with errors `κ k`
(`ChildKnowledgeAfter … Class (IsVmNode kA kV) (VmChildStatement …) (AggrWitnessedRel …) κ`, a
heuristic): for every adversary of the class that runs after the key generation, reads both roots
and makes at most `Q` queries, and every depth `d`, there is an extractor (`Valid`, `children`)
whose valid inner nodes are witnessed by `ix_aggr` executions carrying their children, agreeing
with `R` on valid non-IxVM nodes and with the IxVM nodes as leaves, such that

```
Pr[root accepted ∧ ConsumerFails kA kV idx children root d]
  ≤ ∑ i, twoKeyErr i (NS + ((NS + (Q + N)) + N)) + ∑ k < d, κ k Q
```

The consumer event is over the extractor's `children`. The first term is CertiFRI's knowledge
error of the root (the non-tight keyed two-key bound, through
`rootKnowledgeAfter_of_knowledgeSoundAfter`); any other root error enters through `ix_consumer_depth_le_by_kind`. The extractor of level `k` runs on the
adversary composed with the extractors of the levels above it, so its cost and error can grow with
`k`; the theorem has no depth restriction, and that cost is in `κ k`. -/
theorem ix_aggregation_consumer_sound_pcd_depth_by_kind {vkA vkV : ByteArray} {kA kV : Key}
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
      ∀ (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
        (argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
          List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idx)
          (AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root → ∀ d : ℕ,
          let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries starkModel (sysV.withFixedCommit default) TV
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n →
              ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧ ConsumerFails kA kV idx ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              (∑ i, twoKeyErr (aiurProfile kA) (aiurProfile kV) (sysA.withFixedCommit default)
                  (sysV.withFixedCommit default) TA TV
                  (vmKeyedErr (aiurProfile kV) (sysA.withFixedCommit default)
                    (sysV.withFixedCommit default) TA TV) i
                (NS + ((NS + (Q + R.verifier.queries)) + R.verifier.queries))) +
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
  obtain ⟨vA, hvA, vV, hvV, H⟩ := ix_knowledgeSoundAfter hwA hckA hksA hTA hmaA hblA hqnA hqpowA
    hcpowA hadmA hpinOkA hmainOkA hplainCA s₀ hwV hckV hksV hTV hmaV hblV hqnV hqpowV hcpowV hadmV
    hpinOkV hmainOkV hplainCV
  refine ⟨vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R Class κ hK A adv Q hQ root hcl d _
  have hS : (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default)
      TV).QueryBound (fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
        fixedRootQueries starkModel (sysV.withFixedCommit default) TV) :=
    queryBound_pairSetup (queryBound_keygenRootComp .v6Batch _ _)
      (queryBound_keygenRootComp .v6Batch _ _)
  exact ix_consumer_depth_le_by_kind L (rootKnowledgeAfter_of_knowledgeSoundAfter (R := R) hS H) hK adv hQ
    root hcl d

end Ix.Cert.Aggr.RecursionPcdKinds
