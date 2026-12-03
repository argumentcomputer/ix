import Ix.Cert.Aggr.RecursionPinned
import Ix.Cert.Aggr.Shapes
import CertiFriProofs.P3.KeyChecks

set_option autoImplicit false

/-! # Soundness of Ix aggregation (`Ix.Cert.Aggr.RecursionIx`)

`ix_aggregation_sound` is `Ix.Cert.Aggr.RecursionPinned.ix_tree_not_good_le` for an aggregation
key `kA` (the program `MultiStark.aggregateProgram`, entry `MultiStark::ix_aggr`, digest
`pinnedAggregateDigest`) and an IxVM key `kV`, both with fixed traces. Its hypotheses on the keys
are runnable checks: `Pinned.keyOk` and CertiFRI's key checker of generated keys
(`Profile.keyChecksPinned` at the binary preset), which gives every hypothesis of CertiFRI's keyed
and two-key knowledge theorems (`checked_hyps`). The recursive system's children, hash tables and
arity come from the aggregator's executions (`AggregateSourceRefines`).

## The statement

For every adversary that runs after the generation of the two keys (`twoKeySetup`), reads both
roots and makes at most `Q` queries, and every depth `d`:

```
Pr[the root is accepted ∧ some IxVM node at depth ≤ d of the extracted tree has a false statement]
  ≤ nodeBound b d · (κ + δ)
```

with `κ = ∑ i, twoKeyErr i (NS + ((NS + (Q + N_D)) + N_D))` (CertiFRI's keyed knowledge bound of
the aggregation key, and its two-key bound `vmKeyedErr` of the IxVM key), `δ` the error of the
recursion heuristic at `NS + (Q + N_D)`, `NS` the query bound of the key generation and `N_D` that
of the tree's verifier. The verifier of the experiment is the pinned byte-level verifier of each
key's Aiur profile with the oracle for keyed BLAKE3; `verifyBatchBytes` on the key's bytes accepts
only what that verifier accepts with keyed BLAKE3 (`Pinned.verifyBatchBytes_pinnedOf`), the first
conjuncts of the theorem. The statement of an IxVM node is `BatchStatementHoldsFieldPlainBase` for
the IxVM key's fixed traces at its decoded preamble (`LeafHolds`): there are tables over the base
field `Goldilocks` whose fixed columns are the fixed traces, every constraint vanishes on every row
in `ZMod p`, and the lookup messages balance in the field against the claims. It is the statement
`Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_imported_field_base_tight` concludes for one
proof, the form the IxVM bridge consumes.

## Hypotheses

| Hypothesis | Kind |
|---|---|
| `InCircuitHashesAreOracleQueriesAfter (twoKeySetup …) R δ` | The named assumption |
| `∀ k, (adv k).QueryBound Q` | Adversary class |
| `keyOk kA`, `keyOk kV` | Runnable: `Pinned.keyOk`, run by `verifyBatchBytes` on every key |
| `(aiurProfile k).keyChecksPinned .binary k T false true` for `(kA, TA)`, `(kV, TV)` | Runnable: CertiFRI's `Profile.keyChecksPinned` |
| `(templateKey k).toPinnedSystem = some sys` for `(kA, sysA)`, `(kV, sysV)` | Runnable: `Key.toPinnedSystem` of `Pinned.templateKey` |
| `AggregateSourceRefines …` | Open named Prop |
| `RecursionSourceSound preparedR` | Open named Prop |

`AggregateSourceRefines` and `RecursionSourceSound` give `CircuitVerifies`
(`circuitVerifies_of_aggregateSourceRefines`); CertiFRI's keyed theorem for the aggregation key
and its two-key theorem for the IxVM key give the knowledge-soundness instance of the tree's
verifier (`ix_tree_not_good_le`).

## The children of an aggregation execution

* `ChildArgsDecode preparedA dec childrenOf`: on every accepting `ix_aggr` execution, `childrenOf`
  is the list, in call order, of the byte strings its `Aggregation::aggr_verify_child` calls
  consume, read by the decoder `dec`. The decoder is not defined: the observed source semantics
  does not record `hint` values, through which the program reads its IO channels (see the
  docstring). Controls: `not_childArgsDecode_nil`, `not_childArgsDecode_of_ne`; the count
  `length_childrenOf_of_childArgsDecode` is a consequence.
* `AggregateExecution`: the valid aggregation witness of a node is an accepting `ix_aggr`
  execution whose children are the node's; it is the part of `AggregateSourceRefines` about
  the execution alone (`AggregateSourceRefines.toExecution`).
-/

namespace Ix.Cert.Aggr.RecursionIx

open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned
open Ix.Cert.MultiStark Ix.Cert.MultiStark.Pinned Ix.Cert.MultiStarkRefinement
open CertiFri.Oracle CertiFri.Oracle.OracleComp CertiFri.Exec.Stark
open CertiFri.P3 CertiFri.P3.ByteOracle CertiFri.P3.ByteLink CertiFri.P3.ByteLinkPinned
  CertiFri.P3.ByteLinkPinnedFixed CertiFri.P3.Wire CertiFri.P3.GoldilocksExt3
open CertiFri.Stark (Profile System)

/-- The node is under the aggregation key: its key is `keyWith kA d` for some root `d`. -/
def IsAggrNode (kA kV : Key) (n : ByteNode) : Prop := familyIdx kA kV n = some true

/-- The node is under the IxVM key and not under the aggregation key. -/
def IsVmNode (kA kV : Key) (n : ByteNode) : Prop := familyIdx kA kV n = some false

/-- **The statement of an IxVM node**: the decoded preamble of its proof satisfies
`BatchStatementHoldsFieldPlainBase` for the IxVM template system `sysV` and fixed traces `TV`,
with base-field tables read in `ZMod p` through `Goldilocks.toZMod`, at the bounds of the key's
Aiur profile. -/
def LeafHolds (kV : Key) (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks)
    (n : ByteNode) : Prop :=
  BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sysV TV Goldilocks.toZMod
    (aiurProfile kV).bounds (pinnedBatchOf n.2.2).batch.preamble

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

/-! ## The children of an aggregation execution -/

/-- The source name of the aggregator's child check, `Aggregation::aggr_verify_child(sys, key)`. -/
def childCheckName : String := "Aggregation::aggr_verify_child"

/-- The child checks among the calls of an execution, in call order. -/
def childChecks (cs : List (Aiur.Generic.SourceSemantics.Call Fp)) :
    List (Aiur.Generic.SourceSemantics.Call Fp) :=
  cs.filter (·.name == childCheckName)

/-- The nodes a decoder `dec` reads off the child checks of the calls `cs`: the `i`-th is
`dec cs i`, for `i` below the number of child checks. -/
def decodedChildren (dec : List (Aiur.Generic.SourceSemantics.Call Fp) → ℕ → ByteNode)
    (cs : List (Aiur.Generic.SourceSemantics.Call Fp)) : List ByteNode :=
  (List.range (childChecks cs).length).map (dec cs)

/-- **The children of an aggregation execution are the byte strings its child checks consume.**
For every accepting execution of `MultiStark::ix_aggr` (on any public inputs) with calls `cs`,
`childrenOf cs` is the list, in call order, of the nodes `dec cs i`: for the `i`-th call of
`Aggregation::aggr_verify_child` in `cs`, the key bytes the preceding `Aggregation::aggr_load_sys`
read from channel `1`, the claims bytes the child check read from channel `2`, and the proof bytes
`StarkVerifier::verify_batch_at` read from channel `0`, as `(key, claims, proof)`.

The decoder `dec` is the part that is not defined here. The observed source semantics
(`Aiur.Generic.SourceSemantics.ObsFn`) records each call's name, arguments and entry heap, but a
`hint` (the only way the program reads an IO channel) returns an unrecorded value. The key and
claims bytes do appear in the calls, as the `Bytes::Stream` arguments of
`SystemDeserialize::read_system` and `StarkVerifier::read_claims`, so reading them needs a decoder
of stream values in the entry heap; the proof bytes never do: `ProofDeserialize::read_batch` reads
them through hints and passes on only the parsed batch, so reading them back needs the inverse of
`read_batch` on CertiFRI's pinned wire format (or a source semantics that records each hint value
with its channel and index). With such a decoder fixed, this Prop pins `childrenOf`; for any fixed
`dec` it rejects a child map that drops a child check (`not_childArgsDecode_nil`) or returns any
other list, of the right length or not (`not_childArgsDecode_of_ne`). The number of children
equal to the number of child checks (`length_childrenOf_of_childArgsDecode`) is a consequence,
not the content. -/
def ChildArgsDecode (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
    (dec : List (Aiur.Generic.SourceSemantics.Call Fp) → ℕ → ByteNode)
    (childrenOf : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode) : Prop :=
  ∀ (args : List (Aiur.SourceValue Fp)) (value : Aiur.SourceValue Fp) (heap : Aiur.Heap Fp)
    (cs : List (Aiur.Generic.SourceSemantics.Call Fp)),
    preparedA.ObsFn ixAggrEntry args value heap cs → childrenOf cs = decodedChildren dec cs

/-- The number of children of an accepting execution is the number of its child checks. -/
theorem length_childrenOf_of_childArgsDecode
    {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram}
    {dec : List (Aiur.Generic.SourceSemantics.Call Fp) → ℕ → ByteNode}
    {childrenOf : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode}
    (h : ChildArgsDecode preparedA dec childrenOf) {args : List (Aiur.SourceValue Fp)}
    {value : Aiur.SourceValue Fp} {heap : Aiur.Heap Fp}
    {cs : List (Aiur.Generic.SourceSemantics.Call Fp)}
    (hobs : preparedA.ObsFn ixAggrEntry args value heap cs) :
    (childrenOf cs).length = (childChecks cs).length := by
  rw [h args value heap cs hobs, decodedChildren, List.length_map, List.length_range]

/-- **Control.** A child map that returns, on some accepting execution, any list other than the
decoded one (for instance an unrelated list of the same length) violates `ChildArgsDecode`. -/
theorem not_childArgsDecode_of_ne
    {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram}
    {dec : List (Aiur.Generic.SourceSemantics.Call Fp) → ℕ → ByteNode}
    {childrenOf : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode}
    {args : List (Aiur.SourceValue Fp)} {value : Aiur.SourceValue Fp} {heap : Aiur.Heap Fp}
    {cs : List (Aiur.Generic.SourceSemantics.Call Fp)}
    (hobs : preparedA.ObsFn ixAggrEntry args value heap cs)
    (hne : childrenOf cs ≠ decodedChildren dec cs) :
    ¬ ChildArgsDecode preparedA dec childrenOf :=
  fun h => hne (h args value heap cs hobs)

/-- **Control.** The child map with no children violates `ChildArgsDecode` as soon as some
accepting execution makes a child check. -/
theorem not_childArgsDecode_nil
    {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram}
    {dec : List (Aiur.Generic.SourceSemantics.Call Fp) → ℕ → ByteNode}
    {args : List (Aiur.SourceValue Fp)} {value : Aiur.SourceValue Fp} {heap : Aiur.Heap Fp}
    {cs : List (Aiur.Generic.SourceSemantics.Call Fp)}
    (hobs : preparedA.ObsFn ixAggrEntry args value heap cs)
    (hc : ∃ c ∈ cs, c.name = childCheckName) :
    ¬ ChildArgsDecode preparedA dec fun _ => [] := by
  refine not_childArgsDecode_of_ne hobs fun h => ?_
  obtain ⟨c, hc, hn⟩ := hc
  have hmem : c ∈ childChecks cs := List.mem_filter.2 ⟨hc, by simp [hn]⟩
  have hlen := congrArg List.length h
  simp only [List.length_nil, decodedChildren, List.length_map, List.length_range] at hlen
  exact List.ne_nil_of_mem hmem (List.eq_nil_of_length_eq_zero hlen.symm)

/-- **The aggregator's executions determine the children.** For the prepared aggregation program
`preparedA` and the recursive system `R` of the tree, with `isAggr` the nodes under the
aggregation key:

* `leaf`: a node not under the aggregation key has no children;
* `execution`: the valid witness extracted from a log for an aggregation node is an accepting
  execution of `MultiStark::ix_aggr` on the public inputs `argsOf` of the node's claims, with calls
  `cs`, and the node's children are `childrenOf cs`.

With `ChildArgsDecode preparedA dec childrenOf`, the children are the byte strings the child checks
of that execution consume. Unlike `AggregateSourceRefines`, nothing here says that the circuit's
child verification agrees with any other verifier. -/
structure AggregateExecution
    (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
    (isAggr : ByteNode → Prop) (R : RecSystem ByteAns ByteNode)
    (argsOf : ByteArray → List (Aiur.SourceValue Fp))
    (childrenOf : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode) : Prop where
  /-- A node not under the aggregation key has no children. -/
  leaf : ∀ l n, ¬ isAggr n → R.children l n = []
  /-- A valid aggregation witness is an accepting execution of `MultiStark::ix_aggr` that
  determines the node's children. -/
  execution : ∀ l n, isAggr n → R.Good l n →
    ∃ (value : Aiur.SourceValue Fp) (heap : Aiur.Heap Fp)
      (cs : List (Aiur.Generic.SourceSemantics.Call Fp)),
      preparedA.ObsFn ixAggrEntry (argsOf n.2.1) value heap cs ∧ R.children l n = childrenOf cs

/-- `AggregateSourceRefines` contains `AggregateExecution`. -/
theorem AggregateSourceRefines.toExecution
    {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram}
    {preparedR : Aiur.Modules.Prepared MultiStark.recursionProgram}
    {isAggr : ByteNode → Prop} {R : RecSystem ByteAns ByteNode}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {childrenOf : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode}
    {callsOf : List (Aiur.Generic.SourceSemantics.Call Fp) → ByteNode → Log ByteAns} {b : ℕ}
    (h : AggregateSourceRefines preparedA preparedR isAggr R argsOf childrenOf callsOf b) :
    AggregateExecution preparedA isAggr R argsOf childrenOf where
  leaf := h.leaf
  execution l n hA hG := by
    obtain ⟨value, heap, cs, hobs, hch, -, -⟩ := h.execution l n hA hG
    exact ⟨value, heap, cs, hobs, hch⟩

/-- A valid extracted witness of an IxVM node gives its statement. -/
theorem leafHolds_of_good {PA : Profile} {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {l : Log ByteAns} {n : ByteNode} (hV : IsVmNode kA kV n)
    (hG : twoKeyGood PA (aiurProfile kV) kA kV sysA sysV TA TV l n) : LeafHolds kV sysV TV n :=
  CertiFri.P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseValidBytes.holds (hG false hV)

/-- **CertiFRI's key checker of a generated key gives the hypotheses of its keyed knowledge
theorems.** `Profile.keyChecksPinned .binary key T false true` at the key's Aiur profile, with
`sys` the pinned system of the key's template, gives the hypotheses of
`verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base` (and of its
two-key form) on the template `key`, the system `sys` and the fixed traces `T`; the `plain` flag
gives `Admissible.constraintsPlainOk`. -/
theorem checked_hyps {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hchk : (aiurProfile key).keyChecksPinned .binary key T false true = true)
    (hs : (templateKey key).toPinnedSystem = some sys) :
    key.wireOk = true ∧ (keyWith key default).check = true ∧
      (keyWith key default).toPinnedSystem = some sys ∧ fixedTraceOk sys T = true ∧
      (aiurProfile key).multiArity = false ∧ (aiurProfile key).fri.logBlowup = 2 ∧
      128 ≤ (aiurProfile key).fri.numQueries ∧ (aiurProfile key).fri.queryPowBits = 20 ∧
      (aiurProfile key).fri.commitPowBits ≤ 64 ∧ sys.admissible = true ∧
      CertiFri.Stark.Admissible.pinningOk Goldilocks.order 3 5 (aiurProfile key).bounds sys =
        true ∧
      CertiFri.Stark.Admissible.mainWidthOk sys = true ∧
      CertiFri.Stark.Admissible.constraintsPlainOk sys = true := by
  obtain ⟨sys', hks', hw, hck, hT, hsys⟩ := CertiFri.P3.KeyChecked.keyChecksPinned_spec hchk
  have hks : (keyWith key default).toPinnedSystem = some sys := hs
  obtain rfl : sys' = sys := Option.some.inj (hks'.symm.trans hks)
  obtain ⟨-, hfri, hadm, hpin, hmain, -, hpl⟩ := CertiFri.P3.KeyChecked.pinnedSysOk_spec hsys
  obtain ⟨hma, hbl, hqn, hqpow, hcpow⟩ := CertiFri.Stark.Preset.friOk_binary hfri
  exact ⟨hw, hck, hks, hT, hma, hbl, hqn, hqpow, hcpow, hadm, hpin, hmain, hpl rfl⟩

/-- `verifyBatchBytes` on the bytes of a member of a key's family accepts only what the pinned
byte-level verifier of the key's Aiur profile accepts with keyed BLAKE3. -/
theorem verifyBatchBytes_family {key : Key} (hkey : keyOk key = true)
    (hw : key.wireOk = true) (hck : (keyWith key default).check = true) (d : Digest)
    (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat)
    (h : verifyBatchBytes (encodeKey (keyWith key d)) claimsBytes proofBytes maxLogDeg? = true) :
    (aiurProfile key).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest
      (encodeKey (keyWith key d)) claimsBytes (proofMessagesBytes proofBytes) proofBytes =
        true := by
  obtain ⟨hpin, -, _, -, hbs, -, -, -, -⟩ := keyOk_checks hkey
  have hdec := VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hw) hck d
  have h' := verifyBatchBytes_pinnedOf hdec (by simpa [keyWith] using hpin) h
  rwa [aiurProfile_keyWith hbs d] at h'

/-- **Soundness of Ix aggregation.**

`kA` is the aggregation key and `kV` the IxVM key, both with fixed traces `TA`, `TV`; their
hypotheses are runnable checks: `keyOk` (the verifier's key checks), CertiFRI's key checker
`Profile.keyChecksPinned .binary k T false true` at the key's Aiur profile (the template's wire
and key checks, the shape of the fixed traces, the binary preset's parameters `logBlowup 2`, at
least `128` queries, query proof of work `20`, commit proof of work at most `64`, and the
admissibility, pinning, main-width and plain-constraint checks of the template's system), and the
templates'
pinned systems `sysA`, `sysV`. Then:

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
  `d` of the extracted tree has a false base-field statement (`¬ LeafHolds`) is at most
  `nodeBound b d · (∑ i, twoKeyErr i (NS + ((NS + (Q + N)) + N)) + δ (NS + (Q + N)))`, `NS` the
  query bound of the key generation, `N` that of the tree's verifier, and the IxVM key's error
  `vmKeyedErr` from CertiFRI's two-key theorem.

The hypotheses are listed in the module docstring, each as the named assumption, the adversary
class, a runnable check, or an open named Prop. -/
theorem ix_aggregation_sound {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks}
    (hkeyA : keyOk kA = true)
    (hchkA : (aiurProfile kA).keyChecksPinned .binary kA TA false true = true)
    (hsA : (templateKey kA).toPinnedSystem = some sysA)
    (hkeyV : keyOk kV = true)
    (hchkV : (aiurProfile kV).keyChecksPinned .binary kV TV false true = true)
    (hsV : (templateKey kV).toPinnedSystem = some sysV) (s₀ : Digest) :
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
              ((∑ i, twoKeyErr (aiurProfile kA) (aiurProfile kV) sysA sysV TA TV
                    (vmKeyedErr (aiurProfile kV) sysA sysV TA TV) i
                  (NS + ((NS + (Q + R.verifier.queries)) + R.verifier.queries))) +
                δ (NS + (Q + R.verifier.queries))) := by
  obtain ⟨hwA, hckA, hksA, hTA, hmaA, hblA, hqnA, hqpowA, hcpowA, hadmA, hpinOkA, hmainOkA,
    hplainCA⟩ := checked_hyps hchkA hsA
  obtain ⟨hwV, hckV, hksV, hTV, hmaV, hblV, hqnV, hqpowV, hcpowV, hadmV, hpinOkV, hmainOkV,
    hplainCV⟩ := checked_hyps hchkV hsV
  refine ⟨aggregateDigest_eq, verifyBatchBytes_family hkeyA hwA hckA,
    verifyBatchBytes_family hkeyV hwV hckV, ?_⟩
  obtain ⟨vA, hvA, vV, hvV, H⟩ := ix_tree_not_good_le hwA hckA hksA hTA hmaA hblA hqnA hqpowA
    hcpowA hadmA hpinOkA hmainOkA hplainCA s₀ hwV hckV hksV hTV hmaV hblV hqnV hqpowV hcpowV hadmV
    hpinOkV hmainOkV hplainCV
  refine ⟨vA, hvA, vV, hvV, ?_⟩
  intro preparedA preparedR argsOf childrenOf callsOf children calls b R hAgg hRec δ hH A adv Q hQ
    root d _
  exact (prob_mono (fun _ _ ⟨hacc, p, hp, n, hn, hV, hnh⟩ =>
    ⟨hacc, p, hp, n, hn, fun hG => hnh (leafHolds_of_good hV hG)⟩) _ _).trans
    (H children calls b (circuitVerifies_of_aggregateSourceRefines hAgg hRec) δ hH A adv Q hQ
      root d)

end Ix.Cert.Aggr.RecursionIx
