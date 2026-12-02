import Ix.Cert.Aggr.RecursionPinned
import Ix.Cert.Aggr.Shapes

/-! # Soundness of Ix aggregation (`Ix.Cert.Aggr.RecursionIx`)

`ix_aggregation_sound` is `Ix.Cert.Aggr.RecursionPinned.ix_tree_not_good_le` for an aggregation
key `kA` (the program `MultiStark.aggregateProgram`, entry `MultiStark::ix_aggr`, digest
`pinnedAggregateDigest`) and an IxVM key `kV`, both with fixed traces. Its hypotheses on the keys
are runnable checks, those of
`Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_pinned_keyed_field` except `keyedPlainOk`;
the recursive system's children, hash tables and arity come from the aggregator's executions
(`AggregateSourceRefines`), and the IxVM key's knowledge bound is `VmKeyedBound`.

## The statement

For every adversary that runs after the generation of the two keys (`twoKeySetup`), reads both
roots and makes at most `Q` queries, and every depth `d`:

```
Pr[the root is accepted ∧ some IxVM node at depth ≤ d of the extracted tree has a false statement]
  ≤ nodeBound b d · (κ + δ)
```

with `κ = ∑ i, twoKeyErr i (NS + ((NS + (Q + N_D)) + N_D))` (CertiFRI's keyed knowledge bound of
the aggregation key, and `κV` of the IxVM key), `δ` the error of the recursion heuristic at
`NS + (Q + N_D)`, `NS` the query bound of the key generation and `N_D` that of the tree's verifier.
The verifier of the experiment is the pinned byte-level verifier of each key's Aiur profile with
the oracle for keyed BLAKE3; `verifyBatchBytes` on the key's bytes accepts only what that verifier
accepts with keyed BLAKE3 (`Pinned.verifyBatchBytes_pinnedOf`), the first conjuncts of the
theorem. The statement of an IxVM node is `BatchStatementHoldsField` for the IxVM key's fixed
traces at its decoded preamble (`LeafHolds`): every constraint holds, the fixed columns are the
fixed traces, and the lookup messages balance in the field against the claims.

## Hypotheses

| Hypothesis | Kind |
|---|---|
| `InCircuitHashesAreOracleQueriesAfter (twoKeySetup …) R δ` | The named assumption |
| `∀ k, (adv k).QueryBound Q` | Adversary class |
| `keyOk kA`, `keyOk kV` | Runnable: `Pinned.keyOk`, run by `verifyBatchBytes` on every key |
| `keyedBaseOk kA`, `keyedBaseOk kV` | Runnable: `Pinned.keyedBaseOk` |
| `noFixedOk kA = false`, `noFixedOk kV = false` | Runnable: `Pinned.noFixedOk` |
| `(templateKey k).toPinnedSystem = some sys` | Runnable: `Key.toPinnedSystem` of `Pinned.templateKey` |
| `fixedTraceOk sysA TA` | Runnable: `FixedKey.fixedTraceOk` |
| `logBlowup = 2`, `128 ≤ numQueries`, `queryPowBits = 20` on both keys | Runnable: field reads of `Key.params` |
| `AggregateSourceRefines …` | Open named Prop |
| `RecursionSourceSound preparedR` | Open named Prop |
| `VmKeyedBound (aiurProfile kV) kV sysA sysV TA TV κV` | Open named Prop |

`AggregateSourceRefines` and `RecursionSourceSound` give `CircuitVerifies`
(`circuitVerifies_of_aggregateSourceRefines`); CertiFRI's keyed theorem and `VmKeyedBound` give
the knowledge-soundness instance of the tree's verifier (`twoKey_tree_not_good_le`).
-/

namespace Ix.Cert.Aggr.RecursionIx

open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned
open Ix.Cert.MultiStark Ix.Cert.MultiStark.Pinned Ix.Cert.MultiStarkRefinement
open CertiFri.Oracle CertiFri.Oracle.OracleComp CertiFri.Exec.Stark
open CertiFri.P3 CertiFri.P3.ByteOracle CertiFri.P3.ByteLink CertiFri.P3.ByteLinkPinned
  CertiFri.P3.ByteLinkPinnedFixed CertiFri.P3.Wire CertiFri.P3.GoldilocksExt3
open CertiFri.Stark (Profile System)
open CertiFri.P3.VerifyBytesPinnedExtractMulti (ExtractedValidBytesField)

/-- The node is under the aggregation key: its key is `keyWith kA d` for some root `d`. -/
def IsAggrNode (kA kV : Key) (n : ByteNode) : Prop := familyIdx kA kV n = some true

/-- The node is under the IxVM key and not under the aggregation key. -/
def IsVmNode (kA kV : Key) (n : ByteNode) : Prop := familyIdx kA kV n = some false

/-- **The statement of an IxVM node**: the decoded preamble of its proof satisfies
`BatchStatementHoldsField` for the IxVM template system `sysV` and fixed traces `TV` at the
bounds of the key's Aiur profile. -/
def LeafHolds (kV : Key) (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks)
    (n : ByteNode) : Prop :=
  BatchStatementHoldsField GoldilocksExt3.starkModel sysV TV (aiurProfile kV).bounds
    (pinnedBatchOf n.2.2).batch.preamble

/-- **Source refinement of the aggregator.** For the prepared aggregation program `preparedA`
(`MultiStark.aggregateProgram`) and the recursive system `R` of the tree, with `isAggr` the
nodes under the aggregation key:

* `leaf`: a node not under the aggregation key has no children;
* `execution`: the valid witness extracted from a log for an aggregation node is an accepting
  execution of `MultiStark::ix_aggr` on the public inputs `argsOf` of the node's claims, with calls
  `cs`; the node's children are `childrenOf cs` (the key, claims and proof bytes of each child
  that `Aggregation::aggr_verify_child` verifies), at most `b` of them, and the hash table of each
  child is `callsOf cs c` (the keyed BLAKE3 evaluations of that child's verification);
* `verifies`: when the verifier modules shared with `MultiStark.recursionProgram` refine
  `verifyBatchBytes` (`RecursionSourceSound preparedR`), the tree's verifier on each child,
  answered from that child's hash table, accepts without an evaluation outside the table. -/
structure AggregateSourceRefines
    (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
    (preparedR : Aiur.Modules.Prepared MultiStark.recursionProgram)
    (isAggr : ByteNode → Prop) (R : RecSystem ByteAns ByteNode)
    (argsOf : ByteArray → List (Aiur.SourceValue Fp))
    (childrenOf : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode)
    (callsOf : List (Aiur.Generic.SourceSemantics.Call Fp) → ByteNode → Log ByteAns)
    (b : ℕ) : Prop where
  /-- A node not under the aggregation key has no children. -/
  leaf : ∀ l n, ¬ isAggr n → R.children l n = []
  /-- A valid aggregation witness is an accepting execution of `MultiStark::ix_aggr` that
  determines the node's children, their hash tables and the arity bound. -/
  execution : ∀ l n, isAggr n → R.Good l n →
    ∃ (value : Aiur.SourceValue Fp) (heap : Aiur.Heap Fp)
      (cs : List (Aiur.Generic.SourceSemantics.Call Fp)),
      preparedA.ObsFn ixAggrEntry (argsOf n.2.1) value heap cs ∧
        R.children l n = childrenOf cs ∧ (∀ c, R.calls l n c = callsOf cs c) ∧
        (childrenOf cs).length ≤ b
  /-- Under source soundness of the shared verifier modules, each child verification of the
  execution is an accepting run of the tree's verifier answered from the child's hash table. -/
  verifies : RecursionSourceSound preparedR → ∀ l n, isAggr n → R.Good l n →
    ∀ c ∈ R.children l n, Outcome (R.verifier.verifyM c) (R.calls l n c) true (R.calls l n c)

/-- **The circuit verifies its children**: `AggregateSourceRefines` and `RecursionSourceSound`
give `CircuitVerifies R b`. -/
theorem circuitVerifies_of_aggregateSourceRefines
    {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram}
    {preparedR : Aiur.Modules.Prepared MultiStark.recursionProgram}
    {isAggr : ByteNode → Prop} {R : RecSystem ByteAns ByteNode}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {childrenOf : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode}
    {callsOf : List (Aiur.Generic.SourceSemantics.Call Fp) → ByteNode → Log ByteAns} {b : ℕ}
    (hAgg : AggregateSourceRefines preparedA preparedR isAggr R argsOf childrenOf callsOf b)
    (hRec : RecursionSourceSound preparedR) : CircuitVerifies R b where
  arity l n hG := by
    by_cases hA : isAggr n
    · obtain ⟨_, _, _, -, hch, -, hb⟩ := hAgg.execution l n hA hG
      rw [hch]
      exact hb
    · simp [hAgg.leaf l n hA]
  verifies l n hG c hc := by
    by_cases hA : isAggr n
    · exact hAgg.verifies hRec l n hA hG c hc
    · simp [hAgg.leaf l n hA] at hc

/-- A valid extracted witness of an IxVM node gives its statement. -/
theorem leafHolds_of_good {PA : Profile} {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {l : Log ByteAns} {n : ByteNode} (hV : IsVmNode kA kV n)
    (hG : twoKeyGood PA (aiurProfile kV) kA kV sysA sysV TA TV l n) : LeafHolds kV sysV TV n :=
  by unfold LeafHolds BatchStatementHoldsField; exact ⟨_, (hG false hV).1⟩

/-- The checks of the field-balance statements on a key with fixed traces give the hypotheses of
CertiFRI's keyed knowledge theorem on its template. -/
theorem keyed_hyps {key : Key} {sys : System Goldilocks Digest} (hkey : keyOk key = true)
    (hbase : keyedBaseOk key = true) (hfix : noFixedOk key = false)
    (hs : (templateKey key).toPinnedSystem = some sys) :
    key.wireOk = true ∧ (keyWith key default).check = true ∧
      (keyWith key default).toPinnedSystem = some sys ∧
      (aiurProfile key).multiArity = false ∧ (aiurProfile key).fri.commitPowBits ≤ 64 ∧
      sys.admissible = true ∧
      CertiFri.Stark.Admissible.pinningOk Goldilocks.order 3 5 (aiurProfile key).bounds sys =
        true ∧
      CertiFri.Stark.Admissible.mainWidthOk sys = true := by
  obtain ⟨-, hfloor, -⟩ := keyOk_checks hkey
  have hw : key.wireOk = true := by
    simp only [keyOk, Bool.and_eq_true] at hkey; exact hkey.2
  have hfam : familySystem key = some sys := by simp [familySystem, hfix, hs]
  simp only [keyedBaseOk, hfix, Bool.false_or, hfam, Bool.and_eq_true] at hbase
  obtain ⟨hck, ⟨hadm, hpinOk⟩, hmainOk⟩ := hbase
  exact ⟨hw, hck, hs, aiurProfile_multiArity hfloor,
    by have := (keyFloorOk_spec hfloor).2; show key.params.commitPowBits ≤ 64; omega,
    hadm, hpinOk, hmainOk⟩

/-- `verifyBatchBytes` on the bytes of a member of a key's family accepts only what the pinned
byte-level verifier of the key's Aiur profile accepts with keyed BLAKE3. -/
theorem verifyBatchBytes_family {key : Key} {sys : System Goldilocks Digest}
    (hkey : keyOk key = true) (hbase : keyedBaseOk key = true) (hfix : noFixedOk key = false)
    (hs : (templateKey key).toPinnedSystem = some sys) (d : Digest)
    (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat)
    (h : verifyBatchBytes (encodeKey (keyWith key d)) claimsBytes proofBytes maxLogDeg? = true) :
    (aiurProfile key).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest
      (encodeKey (keyWith key d)) claimsBytes (proofMessagesBytes proofBytes) proofBytes =
        true := by
  obtain ⟨hpin, -, _, -, hbs, -, -, -, -⟩ := keyOk_checks hkey
  obtain ⟨hw, hck, -⟩ := keyed_hyps hkey hbase hfix hs
  have hdec := VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hw) hck d
  have h' := verifyBatchBytes_pinnedOf hdec (by simpa [keyWith] using hpin) h
  rwa [aiurProfile_keyWith hbs d] at h'

/-- **Soundness of Ix aggregation.**

`kA` is the aggregation key and `kV` the IxVM key, both with fixed traces; their hypotheses are
runnable checks (`keyOk`, `keyedBaseOk`, `noFixedOk`, the templates'
pinned systems `sysA`, `sysV`, `fixedTraceOk` of the aggregation key's fixed traces `TA`, and the
production parameters `logBlowup 2`, at least `128` queries, query proof of work `20`), and
`VmKeyedBound` is CertiFRI's keyed knowledge bound `κV` for the IxVM key generated after the
aggregation key. Then:

* the aggregation program is the one whose digest is pinned (`pinnedAggregateDigest`);
* on the bytes of every member of either key's family, `verifyBatchBytes` accepts only what the
  pinned byte-level verifier of the key's Aiur profile accepts with keyed BLAKE3;
* there are computations `vA`, `vV` of the two keys' node checks such that, for the recursive
  system `R` of the tree (`twoKeyRecSystem` at the Aiur profiles, the messages a proof carries,
  and any children and hash tables), under `AggregateSourceRefines` (the aggregator's executions
  determine the children, hash tables and arity `b`), `RecursionSourceSound` and the recursion
  heuristic `InCircuitHashesAreOracleQueriesAfter` with error `δ`: for every adversary that runs
  after the key generation, reads both roots and makes at most `Q` queries, every root output and
  every depth `d`, the probability that the root is accepted while some IxVM node at depth at most
  `d` of the extracted tree has a false statement (`¬ LeafHolds`) is at most
  `nodeBound b d · (∑ i, twoKeyErr i (NS + ((NS + (Q + N)) + N)) + δ (NS + (Q + N)))`, `NS` the
  query bound of the key generation and `N` that of the tree's verifier.

The hypotheses are listed in the module docstring, each as the named assumption, the adversary
class, a runnable check, or an open named Prop. -/
theorem ix_aggregation_sound {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks}
    (hkeyA : keyOk kA = true) (hbaseA : keyedBaseOk kA = true) (hfixA : noFixedOk kA = false)
    (hsA : (templateKey kA).toPinnedSystem = some sysA) (hTA : fixedTraceOk sysA TA = true)
    (hblA : kA.params.logBlowup = 2) (hqnA : 128 ≤ kA.params.numQueries)
    (hqpowA : kA.params.queryPowBits = 20)
    (hkeyV : keyOk kV = true) (hbaseV : keyedBaseOk kV = true) (hfixV : noFixedOk kV = false)
    (hsV : (templateKey kV).toPinnedSystem = some sysV) (s₀ : Digest) {κV : ℕ → ℝ}
    (hVM : VmKeyedBound (aiurProfile kV) kV sysA sysV TA TV κV) :
    MultiStark.aggregateDigest = pinnedAggregateDigest ∧
    (∀ (d : Digest) (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      verifyBatchBytes (encodeKey (keyWith kA d)) claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kA).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest
          (encodeKey (keyWith kA d)) claimsBytes (proofMessagesBytes proofBytes) proofBytes =
            true) ∧
    (∀ (d : Digest) (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      verifyBatchBytes (encodeKey (keyWith kV d)) claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kV).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest
          (encodeKey (keyWith kV d)) claimsBytes (proofMessagesBytes proofBytes) proofBytes =
            true) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier (fixedCheckOf (aiurProfile kA) kA sysA TA)
        (nodeQueries (aiurProfile kA) sysA TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier (fixedCheckOf (aiurProfile kV) kV sysV TV)
        (nodeQueries (aiurProfile kV) sysV TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
        (preparedR : Aiur.Modules.Prepared MultiStark.recursionProgram)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (childrenOf : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode)
        (callsOf : List (Aiur.Generic.SourceSemantics.Call Fp) → ByteNode → Log ByteAns)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) (b : ℕ),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          hvA hvV children calls
        AggregateSourceRefines preparedA preparedR (IsAggrNode kA kV) R argsOf childrenOf
          callsOf b →
        RecursionSourceSound preparedR →
        ∀ δ : ℕ → ℝ, InCircuitHashesAreOracleQueriesAfter (twoKeySetup sysA TA sysV TV) R δ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode) (d : ℕ),
          let NS := fixedRootQueries GoldilocksExt3.starkModel sysA TA +
            fixedRootQueries GoldilocksExt3.starkModel sysV TV
          prob (fun r l => r.2 = true ∧ ∃ p : List ℕ, p.length ≤ d ∧
              ∃ n, nodeAt R.children l (root r.1) p = some n ∧ IsVmNode kA kV n ∧
                ¬ LeafHolds kV sysV TV n)
            (experiment R.verifier (afterSetup (twoKeySetup sysA TA sysV TV) adv) root) [] ≤
            (nodeBound b d : ℝ) *
              ((∑ i, twoKeyErr (aiurProfile kA) (aiurProfile kV) sysA sysV TA TV κV i
                  (NS + ((NS + (Q + R.verifier.queries)) + R.verifier.queries))) +
                δ (NS + (Q + R.verifier.queries))) := by
  obtain ⟨hwA, hckA, hksA, hmaA, hcpowA, hadmA, hpinOkA, hmainOkA⟩ :=
    keyed_hyps hkeyA hbaseA hfixA hsA
  obtain ⟨hwV, hckV, hksV, -⟩ := keyed_hyps hkeyV hbaseV hfixV hsV
  refine ⟨aggregateDigest_eq, verifyBatchBytes_family hkeyA hbaseA hfixA hsA,
    verifyBatchBytes_family hkeyV hbaseV hfixV hsV, ?_⟩
  obtain ⟨vA, hvA, vV, hvV, H⟩ := ix_tree_not_good_le hwA hckA hksA hTA hmaA hblA hqnA hqpowA
    hcpowA hadmA hpinOkA hmainOkA s₀ hwV hckV hksV hVM
  refine ⟨vA, hvA, vV, hvV, ?_⟩
  intro preparedA preparedR argsOf childrenOf callsOf children calls b R hAgg hRec δ hH A adv Q hQ
    root d _
  exact (prob_mono (fun _ _ ⟨hacc, p, hp, n, hn, hV, hnh⟩ =>
    ⟨hacc, p, hp, n, hn, fun hG => hnh (leafHolds_of_good hV hG)⟩) _ _).trans
    (H children calls b (circuitVerifies_of_aggregateSourceRefines hAgg hRec) δ hH A adv Q hQ
      root d)

end Ix.Cert.Aggr.RecursionIx
