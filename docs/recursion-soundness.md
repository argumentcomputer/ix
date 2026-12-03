# Recursion and aggregation soundness

What the aggregated proof establishes, which steps of that claim are proved, and the one
assumption recursion rests on. The Lean statements are in `Ix/Cert/Aggr/Recursion.lean`
(composition), `Ix/Cert/Aggr/RecursionBytes.lean` (CertiFRI's verifiers in that model),
`Ix/Cert/Aggr/RecursionKeys.lean` (several keys, keys generated with the oracle),
`Ix/Cert/Aggr/RecursionPinned.lean` (the two-key tree of the pinned verifier),
`Ix/Cert/Aggr/RecursionIx.lean` (the Ix-level theorem `ix_aggregation_sound`),
`Ix/Cert/Aggr/RecursionDeployed.lean` (the deployed key bytes),
`Ix/Cert/Aggr/RecursionSim.lean` (the simultaneous form),
`Ix/Cert/Aggr/RecursionConsumer.lean` (the IxVM consumer statement at every leaf) and
`Ix/Cert/Aggr/RecursionAudit.lean` (pinned statements and axioms).

**CertiFRI pin.** `lakefile.lean` requires `certifri` and `certifri-proofs` from the local URL
`file:///home/sam/repos/CertiFRI.verified128` at commit
`23b90ca9218afb46d674bea5ec8846307b77cf7c` (`23b90ca`). That URL is for development only: once the
commit is pushed, both requires must return to `https://github.com/argumentcomputer/CertiFRI` at the same
commit (and `lake update certifri certifri-proofs` rerun, for the root and `IxCCAiur` manifests).

## 1. The statement the pipeline accepts

The final artifact is a Multi-STARK proof for the aggregation key, whose circuit is the Aiur entry
`MultiStark::ix_aggr` with public inputs `(allowedDig, outClaimDig)`. The verifier accepts when
`Ix.Cert.MultiStark.verifyBatchBytes aggVk claimsBytes proofBytes = true`, the claims encoding
those inputs. What a relying party wants from acceptance: every leaf of the aggregation tree is a
true statement (an IxVM check of a Lean environment, a binding, a dynamic-link evaluation), and
the root statement assembled from them by the 19 aggregation shapes holds.

## 2. The chain of claims

| | Claim | Status |
|---|---|---|
| C1 | Acceptance of the root proof implies, in the random-oracle model, a valid witness (trace) for the aggregation key, read off the oracle log by a straight-line extractor | Soundness (a witness exists) is proved at the pinned CertiFRI commit (`Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_pinned_keyed_field`). Knowledge soundness with a straight-line extractor and base-field tables is proved at the pinned commit `23b90ca`: for the aggregation key, generated first, by `verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base`; for the IxVM key, generated second, by `verifyBytesPinned_knowledgeField_v6_569_twoKey_checked_unique_plain_field_base` (`Ix.Cert.Aggr.RecursionPinned.vmKeyedBound_v6_569`). |
| C2 | A valid witness is an observed execution of `ix_aggr` | Proved from the lowered-system hypotheses (`Ix.Cert.Aggr.aggregated_root_sound_of_certifri`). |
| C3 | That execution is a tree of the 19 shapes, with the child proofs each node verified (`AcceptedAggrTree`) | Not proved. `AcceptedAggrTree` is supplied by the caller in every `aggregated_root_*` theorem. |
| C4 | Each in-circuit verification is a run of the Lean verifier on the child's bytes, with the circuit's BLAKE3 evaluations as answers, up to a BLAKE3 collision among the run's own inputs | Proved from `RecursionExecutionRefines` (`recursion_obs_refines_verifyBatch`); deriving that witness from the circuit (`RecursionSourceSound`) is not proved. |
| C5 | A child accepted by the in-circuit verifier is a child whose statement holds | Needs knowledge soundness of the child (C1 at the child) and the recursion assumption below. Composed in `prob_tree_not_good_le`. |
| C6 | Leaf statements and shape relations give the root statement | Proved for the stage-isolated tree (`acceptedAggrTree_refines_derivation19`, `aggrDerivation19_*_sound`). |

Before C5, the `aggregated_root_*` theorems concluded, for each child, `∃ proofBytes,
verifyBatchBytes vk claims proofBytes = true` (or a collision). With a fixed hash function,
accepting proofs of false statements exist, so this conjunct says nothing about the child's
statement; soundness against a fixed hash is a statement about adversaries, not about the
existence of proofs.

## 3. Why a random-oracle theorem does not transfer through the circuit

CertiFRI's theorems bound an event of an experiment in which an adversary and the verifier query
a lazily sampled random function. The recursive circuit does not query that function: it
evaluates BLAKE3 on values in its witness. "The child verifier accepts" inside the circuit is a
statement about BLAKE3; the knowledge-soundness theorem that would give the child's witness is a
statement about the oracle. No theorem relates the two: for a uniformly random oracle, the
circuit's BLAKE3 values disagree with the oracle's answers. This is the known status of recursion
over hash-based arguments: it is analysed in an idealised model in which the circuit's hash
evaluations are oracle queries (cf. Chiesa–Ojha–Spooner, Fractal; Chen–Chiesa–Fenzi–Zhang,
proof-carrying data from arithmetized random oracles), and instantiating it is a heuristic step.

## 3a. What recursion can and cannot be proved

**Summary.** Single-proof soundness is proved in the random-oracle model: CertiFRI's keyed
knowledge bound for one proof verified against the oracle. Every in-circuit verification layer —
aggregation (`ix_aggr` verifying IxVM and aggregation proofs), the STARK shrinker and compression
stages, and the pairing wrap — rests on the recursive-composition heuristic.

**Why.** The root of a tree is a proof verified against the random oracle; CertiFRI's theorem
extracts its witness from the oracle log. That witness is an execution of a circuit that verifies
child proofs with keyed BLAKE3. A circuit cannot compute a random oracle, so the child proofs are
Fiat–Shamir proofs for the concrete hash, which an honest prover computes without any oracle
query. No argument in the random-oracle model reaches them:

* With validity of the deployed circuit's witness, the child tables are BLAKE3 values and are not
  the oracle's answers (the honest adversary of §4).
* Requiring the tables to be logged oracle answers makes the root's knowledge soundness false for
  the deployed key: the honest-BLAKE3 adversary's accepted root has a witness whose tables are not
  logged. Querying the table entries afterwards does not help: a fresh answer equals a claimed
  entry only with probability `2^-256`.
* Freeing the hash gates (an idealised circuit) lets an adversary put arbitrary gate values unless
  the verifier checks them against the oracle; that check is the arithmetized random-oracle model
  (Chen–Chiesa–Fenzi–Zhang), a different protocol and not the deployed circuit.

**The recursive-composition assumption** (`Ix/Cert/Aggr/RecursionPcd.lean`) states the heuristic
as probability statements over the experiment, for an adversary class:

* soundness form, `ChildSoundAfter setup R Class Holds κ`: Pr[root accepted ∧ its extracted
  witness valid ∧ some child that witness carries has a false statement] ≤ `κ Q`;
* knowledge form, `ChildKnowledgeAfter setup R Class Leaf Holds Witnessed κ`: per adversary of
  the class, an extractor (non-black-box) whose valid leaves hold and whose valid inner nodes are
  witnessed by executions carrying their children, with error `κ k Q` at level `k`.

For a fixed hash, "no adversary outputs an accepting proof of a false statement" is false: such a
proof exists by counting, and the adversary that has one built in outputs it with probability
one. The class (`AdversaryClass`) is what excludes those adversaries (uniform, efficient, closed
under composition with the root's extractor and lazy simulation of the oracle); `κ` is an
abstract error, not a formula. Controls: `childSound_of_forall` (the soundness form holds with
`κ = 0` when every child of every valid witness holds), `not_childSound_acceptAll` (it fails at
`κ = 0` for a verifier that accepts everything and a valid witness with a false child, against
all adversaries), and monotonicity in `κ` and in the class.

The deployed-system heuristic sits outside every theorem: keyed BLAKE3 instantiates the
random-oracle gates of the circuit, the Fiat–Shamir heuristic applied to a hash used inside a
proved circuit. No Lean Prop captures it; `ChildSoundAfter` and `ChildKnowledgeAfter` state its
consequence for the deployed verifier.

## 4. The named assumption

```lean
def InCircuitHashesAreOracleQueries (R : RecSystem Y Node) (δ : ℕ → ℝ) : Prop :=
  ∀ (A : Type) (adv : OracleComp Y A) (Q : ℕ), adv.QueryBound Q → ∀ out : A → Node,
    prob (fun r l => Accepts R.verifier l (out r.1) ∧ R.Good l (out r.1) ∧
        ∃ c ∈ R.children l (out r.1), ¬ CallsLogged (R.calls l (out r.1) c) l)
      (experiment R.verifier adv out) [] ≤ δ Q
```

For every adversary with at most `Q` oracle queries: the probability that the verifier accepts
its output, the witness extracted from the log is valid, and some hash evaluation the circuit
used to verify a child is not the answer the oracle gave in the experiment, is at most `δ Q`.
Plainly: the hash evaluations of the recursive circuit behave as the prover's queries to the
random oracle that models BLAKE3 outside the circuit.

It is a hypothesis (`def … : Prop`), never an axiom. It is not provable for a circuit computing a
fixed function, and it fails for a literal uniformly random oracle against concrete hash values
(`not_inCircuitHashesAreOracleQueries` shows a circuit table the oracle never answered forces
`δ 0 ≥ 1`). It holds with `δ = 0` in idealised systems whose circuits answer hash evaluations
from the oracle (`chain_inCircuit`).

**It is false for the deployed system, with `δ` close to `1`.** The deployed aggregation circuit
computes keyed BLAKE3, so a valid aggregation witness carries child hash tables of BLAKE3 values,
while the root is verified against the random oracle. An honest adversary proves a leaf with real
keyed BLAKE3 (no oracle queries), aggregates it honestly (a valid witness), and proves the root
against the oracle: the root is accepted, its witness is valid, and the child table disagrees with
the oracle except with probability about `2^-256`. So every `δ` satisfying the hypothesis has
`δ Q ≈ 1` once `Q` covers one honest root proof, and every bound below that adds
`nodeBound b d · δ` (or `δ`) is at least `1` for realistic adversaries. The theorems remain
correct implications; their conclusions carry no information about the deployed system. This is
the known obstruction: recursion over a hash-based argument is not provable in the plain random
oracle model, since a circuit cannot compute a random oracle.

## 5. The theorem

`Ix.Cert.Aggr.Recursion.prob_tree_not_good_le`: for a recursive system whose circuit verifies at
most `b` children of a valid witness, answered from its table of hash evaluations
(`CircuitVerifies R b`), whose verifier is knowledge-sound with error `κ` (`KnowledgeSound`, the
shape of CertiFRI's statements), under `InCircuitHashesAreOracleQueries R δ`: for every adversary
with at most `Q` queries outputting the root node and every depth `d`,

```
Pr[root accepted ∧ some node at depth ≤ d of the extracted tree has an invalid witness]
  ≤ (∑_{k ≤ d} b ^ k) · (κ (Q + N) + δ (Q + N))
```

with `N` the verifier's query bound. The tree is extracted straight-line from the one final log.
`prob_tree_not_holds_le` replaces "invalid witness" by "node statement false" for any statement
a valid witness implies. There is no extraction hypothesis (`hExtract`) and no shard limit: the
per-level bound is whatever `κ` CertiFRI proves for the key, which covers any number of shards.

The bound is one knowledge error and one heuristic error per node position, each at the budget of
the adversary plus one verification; on the event bounded, the children's verifications add no
oracle queries. For `b = 2`, a tree of depth `d` costs `d + 1` bits against the single-proof
bound.

## 6. The Ix-level theorem and its hypotheses

*Not a headline.* The theorems of §5, §6 and §6b hypothesise `InCircuitHashesAreOracleQueries(After)`,
which fails for the deployed circuit (§4); they are correct implications with no content for the
deployed system and are kept as lemmas. The headline is §6c.

`Ix.Cert.Aggr.RecursionIx.ix_aggregation_sound`, for an aggregation key `kA` (program
`MultiStark.aggregateProgram`, entry `MultiStark::ix_aggr`, digest `pinnedAggregateDigest` of
`Ix/Cert/Aggr/Shapes.lean`) and an IxVM key `kV`, both with fixed traces:

* `MultiStark.aggregateDigest = pinnedAggregateDigest`;
* on the bytes of every member `keyWith k d` of either key's family, `verifyBatchBytes` accepts
  only what `(aiurProfile k).verifyBytesPinnedOf keyedDigest` accepts, at the messages the proof
  carries (`verifyBatchBytes_pinnedOf`);
* there are computations `vA`, `vV` of the two node checks such that, for the recursive system
  `R = twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes hvA hvV
  children calls`, every adversary that runs after the generation of the two keys
  (`twoKeySetup`), reads both roots and makes at most `Q` queries, every root output and every
  depth `d`:

```
Pr[root accepted ∧ ∃ IxVM node n at depth ≤ d of the extracted tree, ¬ LeafHolds kV sysV TV n]
  ≤ nodeBound b d · (∑ i, twoKeyErr i (NS + ((NS + (Q + N)) + N)) + δ (NS + (Q + N)))
```

with `NS` the query bound of the key generation, `N` that of the tree's verifier,
`twoKeyErr true = keyedBound (aiurProfile kA) sysA TA (…)` (CertiFRI's keyed knowledge bound of
`verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base`) and
`twoKeyErr false = vmKeyedErr (aiurProfile kV) sysA sysV TA TV (…)`, where
`vmKeyedErr … Q = keyedBound (aiurProfile kV) sysV TV (NT_A + Q)` is the bound of CertiFRI's
two-key theorem `verifyBytesPinned_knowledgeField_v6_569_twoKey_checked_unique_plain_field_base`.
The base-field theorems have the bounds of their `Fp3` forms; they add the hypothesis
`Admissible.constraintsPlainOk sys` and conclude the valid predicate
`ExtractedFieldPlainBaseValidBytes`, whose `holds` is the base-field statement.

`LeafHolds kV sysV TV n` is
`BatchStatementHoldsFieldPlainBase starkModel sysV TV Goldilocks.toZMod (aiurProfile kV).bounds pre`
at the leaf's decoded preamble `pre`: there are stage-1 tuples and tables over the base field
`Goldilocks` for them whose fixed columns are the fixed traces, every constraint vanishes on every
row of every table in `ZMod p`, and the lookup messages balance in the field against the claims.
This is the statement `Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_imported_field_base_tight`
concludes for one proof (`Ix/Cert/IxVMBridge/Imported.lean`), the form the IxVM bridge consumes,
so a leaf statement of the tree composes with the bridge into the leaf facts of C6.
`RecursionAudit` pins the definition (`LeafHolds … = BatchStatementHoldsFieldPlainBase …` by
`rfl`).

| Hypothesis | Kind |
|---|---|
| `InCircuitHashesAreOracleQueriesAfter (twoKeySetup …) R δ` | Named assumption |
| `∀ k, (adv k).QueryBound Q` | Adversary class |
| `keyOk kA`, `keyOk kV` | Runnable check: `Pinned.keyOk`, which `verifyBatchBytes` runs on every key |
| `(aiurProfile kA).keyChecksPinned .binary kA TA false true`, same for `(kV, TV)` | Runnable check: CertiFRI's `Profile.keyChecksPinned` (wire and key checks of the template, `fixedTraceOk`, the binary preset's parameters, admissibility, pinning at `L = 5`, main width, and, from the `plain` flag, `Admissible.constraintsPlainOk`) |
| `(templateKey kA).toPinnedSystem = some sysA`, same for `kV` | Runnable check: `Key.toPinnedSystem` on `Pinned.templateKey` |
| `AggregateSourceRefines preparedA preparedR (IsAggrNode kA kV) R argsOf childrenOf callsOf b` | Open named Prop |
| `RecursionSourceSound preparedR` | Open named Prop (`Ix/Cert/MultiStarkRefinement/EndToEnd.lean`) |

`AggregateSourceRefines` states that a valid witness of an aggregation node is an accepting
execution of `MultiStark::ix_aggr` on the public inputs of its claims, that the node's children,
their hash tables and the arity bound `b` are functions of that execution's calls
(`childrenOf`, `callsOf`), that nodes under no aggregation key have no children, and that, given
`RecursionSourceSound`, each child verification answered from its hash table is an accepting run
of the tree's verifier. Together they give `CircuitVerifies R b`
(`circuitVerifies_of_aggregateSourceRefines`). The key checker gives every hypothesis of
CertiFRI's keyed theorems (`checked_hyps`). CertiFRI's keyed theorem for the aggregation key
(generated first) and its two-key theorem for the IxVM key (generated second, after the root of
the aggregation key's fixed traces; `vmKeyedBound_v6_569`) give the knowledge-soundness instance
of the dispatching verifier (`ix_tree_not_good_le`).

### The deployed form

`Ix.Cert.Aggr.RecursionDeployed.ix_aggregation_sound_deployed` states the same bound for the
deployed key bytes `vkA`, `vkV` with fixed traces `TA`, `TV`. Its key hypotheses are that each
byte string decodes (`decodeKey vk = some k`) and passes CertiFRI's imported-key checker
`(aiurProfile k).keyChecksPinnedImported .binary vk T false true` (the `plain` flag adds
`Admissible.constraintsPlainOk` of the key's system, which the base-field leaf statement needs).
From these `deployed_family` derives
every key hypothesis of `ix_aggregation_sound` except `keyOk`, which the corollary does not need:
the stage-1 pinning flag (the decoded key has a pinned system `sys`), `keyWith k d₀ = k` at the
root `d₀ = FixedKeygen.fixedRoot sys T` the key commits to
(`VerifyBytesPinnedImported.keyWith_eq_self`), the family checker
`Profile.keyChecksPinned .binary k T false true`, and the template's pinned system
`sys.withFixedCommit default` (`VerifyBytesPinnedImported.toPinnedSystem_keyWith`,
`VerifyBytesPinnedKeyed.keyWith_check`). Key generation against keyed BLAKE3 returns the deployed
keys (`twoKeySetup_keyed`, from `rootIs_keygenRoot` and `FixedKeygenEq.fixedRoot_eq`), and
`verifyBatchBytes vkA claims proof` accepts only what `(aiurProfile kA).verifyBytesPinnedOf
keyedDigest (encodeKey kA)` accepts, because the byte-level verifier reads key bytes only through
`decodeKey` (`verifyBytesPinnedOf_congr_key`). The key decoder is canonical
(`CertiFri.P3.Wire.encodeKey_of_decodeKey`, CertiFRI's `P3/KeyCanonical.lean`: `decodeKey b = some k → encodeKey k = b`):
integers are fixed-width, field elements are read only below the order, flags, tags and header
constants are checked, a node constant has one tag for each range, every count is the length of
what follows it, and `run` rejects trailing bytes. So `encodeKey kA = vkA` byte for byte, and
`vkA = encodeKey (keyWith kA d₀)` (`vk_eq_encodeKey_keyWith`): the deployed bytes are the root
node's key bytes and lie in the family `familyIdx` dispatches on. The in-circuit check of
`aggr_load_sys` (BLAKE3 of the child's key bytes against the pinned IxVM or self digest, with
no trailing bytes after `read_system`) pins the bytes as well, under collision resistance of
BLAKE3; the canonicity theorem makes the soundness statement independent of it.
The checker is implied by what `ix verify` runs: for a key with fixed traces
(`noFixedOk k = false`), `ixVerifyAccepts vk claims proof` and `programKeyCheck vk source` give
`keyChecksPinnedImported .binary vk T false true` for the fixed traces `T` of the program
(`keyChecksPinnedImported_of_ixVerify`; the Aiur security floor in `keyOk` gives the binary
preset's arity and commit proof of work, `keyOk` the wire, admissibility, pinning and main-width
checks, `decodeKey` the key check, and `keyedPlainOk` the plain-constraint check).

| Hypothesis | Kind |
|---|---|
| `InCircuitHashesAreOracleQueriesAfter (twoKeySetup (sysA.withFixedCommit default) TA …) R δ` | Named assumption |
| `∀ k, (adv k).QueryBound Q` | Adversary class |
| `decodeKey vkA = some kA`, `decodeKey vkV = some kV` | Runnable check: `CertiFri.P3.Wire.decodeKey`, which `verifyBatchBytes` and `ixVerifyAccepts` run on the key bytes |
| `(aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true`, same for `(vkV, kV, TV)` | Runnable check: CertiFRI's `Profile.keyChecksPinnedImported` (decoding, wire and key checks, `fixedTraceOk`, commitment equal to `FixedKeygen.fixedRoot sys T`, binary preset parameters, admissibility, pinning at `L = 5`, main width, `Admissible.constraintsPlainOk`), evaluated on the deployed keys; implied by `ixVerifyAccepts` with `FixedTables.programKeyCheck`, which `ix verify` runs (`keyChecksPinnedImported_of_ixVerify`) |
| `AggregateSourceRefines preparedA preparedR (IsAggrNode kA kV) R argsOf childrenOf callsOf b` | Open named Prop |
| `RecursionSourceSound preparedR` | Open named Prop |

## 6b. The IxVM consumer statement at every leaf

`Ix.Cert.Aggr.RecursionConsumer.ix_aggregation_consumer_sound` pushes `LeafHolds` through the
IxVM bridge (`Ix.Cert.IxVMBridge.consumer_of_fieldPlainBase`, `consumer2_of_fieldPlainBase`,
with `IxVM.Refinement.Endpoint.circuitComposed` for the two-run circuit statement). For the
deployed keys, under the hypotheses of `ix_aggregation_sound_deployed`, the IxVM program link
`L : IxVMLink kV sysV TV idx` and `ChildPolicyRefines`:

```
Pr[root accepted ∧ ConsumerFails kA kV idx R.children root d]
  ≤ nodeBound b d · (∑ i, twoKeyErr i (NS + ((NS + (Q + N)) + N)) + δ (NS + (Q + N)))
```

the bound of `ix_aggregation_sound_deployed`, where `ConsumerFails … d` is the disjunction of

* some IxVM node below the root at depth at most `d` whose claims bytes are the claim of
  `verify_claim(dd)` at entry index `idx` (`ClaimsFor idx dd`) and `¬ ConsumerHolds dd`;
* some two IxVM nodes below the root at depth at most `d` carrying the claims of
  `verify_claim(dB)` and `verify_claim(dA)` with `¬ Consumer2 dA dB`.

**What the consumer statement says.** `ConsumerHolds d`: for every source statement `P` the IxVM
circuit is proved sound for (`CircuitSound P`), some observed derivation of `verify_claim(d)` in
the IxVM source semantics has calls satisfying `P`. `Consumer2 dA dB` (the bridge's two-run
statement) is `IxVM.Consistency.ComposedSpec callsA callsB dA dB` for observed derivations of
`verify_claim(dA)` and `verify_claim(dB)`: if `dB` is the digest of a `binding spec a` claim and
`dA` that of an in-scope typing claim (`check`/`checkEnv` with no user axioms, no assumed leaves,
not a literal class) whose context names the table address `a`, then for every view of its
seeds, either the runs hashed a BLAKE3 collision (or computed one side of one from a block they
hashed), or the `binding` run hashed table bytes admitting as a role table `t` at `a` that binds
every role, `t` is valid on every group with a witness environment over records the `binding`
run loaded, and the typing run's environment extends that environment, covers the seeds and has a
model (`ConsistentReadOver`). It is model existence and consistency of the environment the typing
run read, relative to the table the `binding` run fixed, up to a hash collision; not "some term
typechecks" in an unspecified environment.

**Two runs and a tree.** `Consumer2` needs both a `binding` claim and a typing claim; one proof
of either alone gives only its half. In an aggregation tree the two are two leaves, anywhere in
the tree. Outside the tree theorem's bad event every node at depth at most `d` has a valid
witness, so every leaf has its statement and facts; the event covers every leaf and every pair
of leaves at once, so the bound has no factor for the number of leaves or of pairs. The leaves
must lie below the root (paths `p ≠ []`): the facts beyond `LeafHolds` come from the in-circuit
verification of the child by its parent.

**Where the facts come from.** `consumer_of_fieldPlainBase` needs, besides the base-field
statement, the message policy and the row bound (`batchPolicyOk`), the trace heights,
two-adicity, the lookup-row budget, and the claims. A node below the root is a child of a valid
aggregation node (`nodeAt_snoc`), so the tree's verifier, answered from the circuit's table,
accepts it (`CircuitVerifies`, `child_accepted`); its verdict on an IxVM node includes the pinned
byte-level verifier's acceptance against some oracle (`familyGate`, `vm_accepted`), which gives
the heights, two-adicity, the budget and the claims (`Ix.Cert.IxVMBridge.facts_of_accepted`).
`batchPolicyOk` is not part of that verifier; `ChildPolicyRefines` supplies it.

`ChildPolicyRefines preparedR kA kV R` asserts: if `RecursionSourceSound preparedR`, then for
every log `l`, every aggregation node `n` with a valid extracted witness and every IxVM child `c`
of `n`, `batchPolicyOk kV (proofMessagesBytes c.2.2) c.2.2 = true` (the message policy
`messagesOk`, the weighted-row bound `batchRowsOk` and the proof-of-work witness check
`powWitnessesOk` of the decoded child proof). Why the source refinement closes it: the deployed
in-circuit verification of a child runs the shared verifier modules, whose pure mirror is
`CompressWrapPure.verifyRootBytesWithFloor`; for a mirror acceptance on the child's key, claims
and proof bytes with a key passing `keyOk`, `WireBridge.verifyRootBytesWithFloor_pinned_policy`
(`IxCCAiur/Compression/WireBridge/ComposePolicy.lean`) already proves `batchPolicyOk`. What is
missing is the step "the circuit's child verification is an accepting run of the mirror", which
is the same source refinement as `AggregateSourceRefines.verifies`; it cannot be derived from
what is proved today. The mirror theorem gives `batchPolicyOk` at the child's decoded key
`keyWith kV d`; the Prop states it at `kV`, which differs only in `preprocessedCommit`.

| Hypothesis | Kind |
|---|---|
| `decodeKey vkA = some kA`, `decodeKey vkV = some kV` | Runnable check: `decodeKey`, run by `verifyBatchBytes` and `ixVerifyAccepts` |
| `keyChecksPinnedImported .binary vk T false true` for both keys | Runnable check: implied by `ixVerifyAccepts` with `FixedTables.programKeyCheck` (`keyChecksPinnedImported_of_ixVerify`) |
| `kA.toPinnedSystem = some sysA`, `kV.toPinnedSystem = some sysV` | Runnable check: `Key.toPinnedSystem`, evaluated by `keyOk` |
| `L : IxVMLink kV sysV TV idx` | Named link of the bridge; `ixvmLink_formalKey` builds it for the Lean-computed IxVM key from `RootFacts` (root-message facts of `verify_claim`), which are being proved on `sb/ixcc-bridge` |
| `AggregateSourceRefines …` | Open named Prop |
| `RecursionSourceSound preparedR` | Open named Prop |
| `ChildPolicyRefines preparedR kA kV R` | Open named Prop: under `RecursionSourceSound`, each in-circuit child verification is a run of `verifyBatchBytes`, which runs `batchPolicyOk`; closed by the same source refinement |
| `InCircuitHashesAreOracleQueriesAfter … R δ` | Named assumption |
| `∀ k, (adv k).QueryBound Q` | Adversary class |

`ix_aggregation_consumer_sound_sim` is the simultaneous form: for any computations of the node
checks, under `KnowledgeSoundSimAfter … κ` and `InCircuitHashesAreOracleQueriesSimAfter … δ`, the
same event at any depth `d` has probability at most `κ (Q + N) + δ (Q + N)`. Its knowledge
hypothesis is not yet discharged (§6a).

## 6c. One aggregation step under the recursive-composition assumption (the headline)

`Ix.Cert.Aggr.RecursionPcdIx.ix_aggregation_consumer_sound_pcd`: for the deployed keys, the checks
of §6b, the IxVM link `L`, `AggregateSourceRefines`, `RecursionSourceSound`, `ChildPolicyRefines`
and the soundness form `ChildSoundAfter (twoKeySetup …) R Class (VmChildHolds kA kV sysV TV) κ`,
for every adversary of the class that runs after the key generation and makes at most `Q`
queries:

```
Pr[root accepted ∧ ConsumerFails kA kV idx R.children root 1]
  ≤ ∑ i, twoKeyErr i (NS + ((NS + (Q + N)) + N)) + κ Q
```

`ConsumerFails … 1` is the event of §6b restricted to the children of the root: some IxVM child
with `ClaimsFor idx dd` and `¬ ConsumerHolds dd`, or some `binding` child and typing child with
`¬ Consumer2 dA dB`. The first term is CertiFRI's knowledge error of the root (proved in the
random-oracle model; `rootKnowledge_of_treeBound` reads it off the tree bound at depth `0` with no
children). `κ` is the assumed soundness error of the IxVM verifier instantiated with keyed BLAKE3.
There is no node factor and no recursion-heuristic `δ`. `ix_aggregation_consumer_sound_pcd_formal` is the same
statement for the Lean-computed IxVM key, with the link from runnable checks
(`ixvmLink_formalKey_of_checks`) and the entry index `FormalKey.entryIndex`. `VmChildHolds` is CertiFRI's base-field
statement of an IxVM child; the facts the bridge needs besides it (heights, two-adicity, budget,
claims, policy) come, as in §6b, from the in-circuit acceptance and `ChildPolicyRefines`.

Deeper trees use the knowledge form (`ChildKnowledgeAfter`, `prob_leaves_not_holds_le`): the bound
is the root's error plus one term `κ k Q` per level `k < d`, over the tree the adversary-dependent
extractor returns. The extractor of level `k` runs on the adversary composed with the extractors
above it; with standard (rewinding or non-black-box) extraction its cost and error can grow with
the level, which is the usual depth caveat of knowledge-based recursive composition. The theorem
has no depth restriction of its own; the cost of each level is in its `κ k`.

| Hypothesis | Kind |
|---|---|
| `decodeKey`, `keyChecksPinnedImported`, `toPinnedSystem` for both keys | Runnable checks (§6b) |
| `L : IxVMLink kV sysV TV idx` | Bridge link; from runnable checks in `_formal` (§6b) |
| `AggregateSourceRefines`, `RecursionSourceSound`, `ChildPolicyRefines` | Open named Props (§10) |
| `ChildSoundAfter … Class (VmChildHolds …) κ` | The recursive-composition assumption (heuristic, §3a) |
| `Class A adv root`, `∀ k, (adv k).QueryBound Q` | Adversary class |

Bits. The root term at the pin is CertiFRI's non-tight keyed bound (`c = S + 11`); the pin `23b90ca` has
tight base-field knowledge forms (`…_keyed_checked_unique_plain_field_base_tight` and the
simultaneous `…_sim_twoKey_…_tight`), stated for adversaries with a transcript-load bound; using them
for the root term needs that load bound in the adversary class and is not done yet. With the conditions of §6a on `S`, it is
about `10 Q / 2^128`, so `128 - 3.32 - log2 Q` bits: 64.68 at `Q = 2^60`, 54.68 at `Q = 2^70`,
44.68 at `Q = 2^80` (proved). Under the heuristic, if the BLAKE3 Fiat–Shamir soundness error of
one IxVM child proof matched CertiFRI's random-oracle figure for the IxVM key (about `5 Q / 2^128`),
`κ Q` adds that term and the total is about `15 Q / 2^128`: 64.09, 54.09 and 44.09 bits. That
second figure is a statement about the heuristic, not a theorem.

## 6a. Bits at realistic tree sizes

**Void.** The figures in this section omit `δ`, and `δ` is close to `1` for the deployed system
(§4), so they are not security levels of the deployed aggregation. They are kept only as the
value of the knowledge term `κ`. The `κ` term uses CertiFRI's non-tight keyed bound with
`c = S + 11`; at `S = 2^16` its per-unit-work level is about 111.5 bits, not the tight form's.

The per-key error, from `keyedBound P sys T Q'`, with `M₀ = (NT + Q') + (NT + N)`,
`c = S + 11` (`S` the shard bound of the key's profile) and `SQ = S · shardQueriesPinnedSponge`:

```
keyedBound = (5 M₀ + SQ) / 2^128 + 3 (c M₀ + SQ + NT)^2 / 2^257
           + (M₀ (M₀ - 1) + M₀) / 2^256 + c M₀ (c M₀ + 1) / 2^257
```

In the tree bound, `Q'` is the adversary's `Q` plus a sum `L` of query bounds of the key
generation and of node verifications (`NS`, `N`, `NT`, `nodeQueries`). `L` does not grow with
`Q`; for `L ≤ 2^50` and `Q ≥ 2^60`, replacing `M₀` by `Q` changes the figures below by less than
`log2(1 + 2^-10) < 0.002` bits. With `x = c Q`, the two quadratic terms are at most
`4 (x + SQ + NT)^2 / 2^257`, about `c^2 Q^2 / 2^255`, and the third is `Q^2 / 2^256`.

With `vmKeyedErr` for the IxVM key (the same expression, its `M₀` larger by `NT_A`), the sum over the two
keys is

```
κ ≈ (10 Q + SQ_A + SQ_V) / 2^128 + ((S_A + 11)^2 + (S_V + 11)^2) Q^2 / 2^255 + 2 Q^2 / 2^256
```

The linear term `10 Q / 2^128` dominates when `SQ_A + SQ_V ≪ 10 Q` and
`(S + 11)^2 ≪ 10 · 2^127 / Q` for both keys: at `Q = 2^80`, that is `S ≪ 2^25`; at `Q = 2^60`,
`S ≪ 2^35`. Under these conditions `log2 κ ≈ log2 10 + log2 Q - 128`, with
`log2 10 = 3.32`. For `b = 2`, `nodeBound 2 d = 2^(d+1) - 1`, whose `log2` is `d + 1` to two
decimals for `d ≥ 10` (`log2 2047 = 10.9993`). The bits are
`-log2(nodeBound 2 d · κ) ≈ 128 - 3.32 - log2 Q - (d + 1)`, not counting `δ`:

| `d` (`nodeBound`) | `Q = 2^60` | `Q = 2^70` | `Q = 2^80` |
|---|---|---|---|
| 10 (`2^11 - 1`) | 128 - 3.32 - 60 - 11 = 53.68 | 43.68 | 33.68 |
| 20 (`2^21 - 1`) | 43.68 | 33.68 | 23.68 |
| 30 (`2^31 - 1`) | 33.68 | 23.68 | 13.68 |

Outside the conditions above, the bits are
`-log2((2^(d+1) - 1) · (κ + δ))` with `κ` from the displayed sum: for example, at `Q = 2^80` and
`S_A = S_V = S`, the quadratic term equals the linear one when `2 (S + 11)^2 2^160 / 2^255 =
10 · 2^80 / 2^128`, i.e. `(S + 11)^2 = 5 · 2^47`, `S ≈ 2^24.7`. The recursion heuristic adds
`nodeBound b d · δ (NS + (Q + N))`; `δ` is not bounded by any theorem.

The consumer theorems of §6b (`ix_aggregation_consumer_sound`, `_formal`) have exactly this bound,
so this table is also the bits for "some IxVM leaf's consumer statement fails or some
`binding`/typing pair fails `Consumer2`".

### The node factor comes from the per-output statement, not from the protocol

`nodeBound b d` multiplies `κ` because `KnowledgeSound` bounds one output of one adversary, so
the tree theorem applies it once per node position. The random-oracle arguments behind CertiFRI's
statements go through one bad event of the log. Outside it, every proof whose verification the log
answers entirely, and which is accepted, has a valid extracted witness; the union is over oracle
queries, not over proofs.

`Ix.Cert.Aggr.RecursionSim` states that form and composes it:

* `KnowledgeSoundSim` / `KnowledgeSoundSimAfter`: the probability that the final log of any
  computation with at most `N` queries holds an accepted, fully logged verification with an
  invalid witness is at most `κ N`.
* `InCircuitHashesAreOracleQueriesSim(After)`: the recursion heuristic as one event of the log,
  with error `δ N`. In this model `δ` is also stated once over the log, so it has no node factor
  either.
* `prob_tree_not_good_le_sim(_after)`: Pr[root accepted ∧ some node at any depth has an invalid
  witness] ≤ `κ (Q + N) + δ (Q + N)`. There is no depth, no arity and no node factor. The children's
  verifications are charged through the log: a child counts only once every query of its
  verification has been made, so those queries are among the `Q`.
* `knowledgeSound_of_sim`: the simultaneous form implies the per-output form at `κ (Q + N)`.

CertiFRI proves the simultaneous form at the pinned commit `23b90ca`
(`CertiFri.P3.VerifyBytesPinnedExtractSim`, `SetupKeyedSim`); the headline of §6c does not use it, since
its root is a single proof. The simultaneous keyed statement is the
event `∃ att, att.1 = generated key ∧ Outcome (verifyM att) l true l ∧ ¬ ExtractedFieldPlainBaseValidBytes … l att.1 att.2`
over `keyedAdversary k₀ sys T adv`. That needs an all-transcripts GoodLog statement at the ideal
level, which is a new proof, not a re-instantiation of the single-attempt hybrids.

The following bits are conditional on two things that no theorem provides: the simultaneous
keyed theorem on the CertiFRI side, and the value of `δ`, which they leave out. Under the same
conditions on `S`, and with `κ` the same expression:
`-log2(κ) ≈ 128 - 3.32 - log2 Q`, whatever the tree. That gives 64.68 at `Q = 2^60`, 54.68 at
`Q = 2^70` and 44.68 at `Q = 2^80`, against the per-output table above minus `d + 1`. This
assumes the simultaneous bound keeps the per-output expression with `M₀ = NT + Q`, which is not
yet proved. `ix_aggregation_consumer_sound_sim` carries the same conditional bound for the
consumer event.

## 7. Source refinement of the deployed Aiur programs

C3 and C4 need: an accepting run of `MultiStark::ix_aggr` (and of the child verification inside
it) evaluates the pure mirror of each function it calls. The programs are the Aiur modules of
`MultiStark/MultiStark/Program.lean`. Status per module, counting `inline fn`:

| Module | Aiur functions | Pure mirror | Mirror theorems | Source refinement proved |
|---|---|---|---|---|
| ProofDeserialize | 51 | `StarkWire.readBatchProof` family | `readBatchProof_sound` | 0 |
| SystemDeserialize | 23 | `StarkWire.readSystem` | `readSystem_sound` | 0 |
| StarkVerifier: claims | 3 | `StarkWire.readClaims` | `readClaims_sound` | 0 |
| Transcript | 8 | `CompressWrapPure.chSample*`, `*FiatShamir` | `chSample*_eq_sample*` | 0 |
| StarkHash (keyed BLAKE3) | 15 | `StarkWire.blake3HashBytesWithCv`, Merkle hashes | `blake3HashBytes_eq_pure` | 0 |
| Mmcs | 8 | `CompressWrapPure.mmcsVerifyMulti` | `mmcsVerifyMulti_sound` | 0 |
| Pcs / FRI | 72 | `CompressWrapPure.pcsFriVerify` | `pcsFriVerify_sound` | 0 |
| StarkVerifier: AIR, LogUp, closure, budgets, batch | 105 | `CompressWrapPure.verifyBatch`, `verifyShard`, `oodLoop` | `verifyBatch_sound`, `verifyShard_sound` | 0 |
| StarkIO | 1 | — | — | 0 |
| Recursion entry | 1 | `Ix.Cert.MultiStark.verifyBatchBytes` | — | 0 (`RecursionSourceSound` is a hypothesis) |
| Aggregation (shapes, sets, child verification) | 102 | `AggregatePure` (helpers name for name) | `verifyAggregateStep_sound`, `verifyChildDigest_sound` | 0 |
| Aggregate entry | 1 | `AggregatePure.verifyAggregateStep` | — | 0 |

Source refinement: 0 of 392 functions proved.

Further gaps:

* The IxCCAiur mirrors are not connected to `Ix.Cert.MultiStark.verifyBatchBytes`, the verifier
  whose soundness is proved.
* `AggregatePure` is not a faithful mirror of the deployed aggregator:
  * it verifies children through a compress-wrap statement digest that the deployed
    `aggr_verify_child` does not compute;
  * it recurses over a whole tree, where the program verifies one step.
* `verifyAggregateRoot_to_acceptedAggrTree` takes `build`, `liftChild`, `liftRangeShard` and
  `liftDynLink` as free functions.
* No `CompressionCert` instance exists, and `VerifyAggregateStepEvalSound` is a free hypothesis
  about an IxCC-compiled world rather than about `Source.aggregate`.

Route chosen: direct source semantics of the deployed modules, through mirrors generated with
the generic `Aiur.Generic.Derive.deriveMirrors`/`deriveObs` machinery that IxVM uses, then
mirror-to-`StarkWire`/`CompressWrapPure` equalities, then a bridge to `verifyBatchBytes`. The
`CompressionCert` route belongs to the IxCC compilation of `AggregatePure`, not to the deployed
program, and does not reach `ix_aggr`.

## 8. Compiling the verifier and aggregator with IxCC

Under this design, the verifier and aggregator are Lean programs compiled to Aiur by IxCC. Only
precompiles stay hand-written in Aiur: byte reads from advice, BLAKE3 and keyed BLAKE3,
Goldilocks and ext3 arithmetic, the Merkle path check, and the FRI fold. Per-function refinement
of the hand-written high-level Aiur functions (§7) is then unnecessary.

### What IxCC delivers today

The headline is `CompressionCert.accepted_assertOk_source`
(IxCCAiur/IxCCAiur/CompressionIntrinsicsProof.lean), with the siblings `accepted_witness_*` and
`compressionCert_*_{goldilocks,bn254,bls12381}`. Its conclusion is that IxCC's source evaluator
(`Sem.Lang.run` on the `Src.Program` rebuilt from the Ixon closure) returns `1`. That is a
statement about the evaluator, not about the Lean function itself.

| Hypothesis | Status |
|---|---|
| `FieldCompatible64`, `characteristic` | proved per field |
| `Recheck.runFir … = .ok f`, `checkTypedWorld`, `f.Covered`, `checkShape` | runnable checks |
| `cert : CompressionCert` | assumed; no value is constructed anywhere, tests included |
| `CompressionCert` field `compEq` | a definitional equation with no check behind it |
| `CompressionCert` fields `artifactBytes` / `digestEq` | not tied to the compiled artifact |
| `CompressionCert` Bool-check fields (`lowered`, `natCoreOk`, `compressionWorldOk`, `depthPlanOk`) | runnable checks |
| `bridge : CompressionLowerBridge` | assumed; never constructed |
| trace facts (`valid`, `signed`, `rooted`, `checked`, …) | supplied by STARK extraction |

The x86 side (`Compiler.compile_sound`, IxCC/IxCCCorrect/Today.lean) is safety-only, with the
weaknesses Today.lean lists.

### Chain a compiled verifier or aggregator certificate needs

| Link | Status |
|---|---|
| accepted proof → extracted rows | proved (CertiFRI, random-oracle model) |
| rows → `checkMemo`, `rom.Valid` | proved |
| `checkMemo` → `EvalFn` at the entry | proved, given `cert` |
| witness wrapper → inner check on byte streams | proved, given `StarkIOWorld` / `KzgIOWorld` |
| world after intrinsic lowering → world before it | assumed (`CompressionLowerBridge.backward`) |
| driver passes (InlineFuse, PartialEval, FieldLower, GuessLower, FuelErase, BigNatLower) | not composed; the cert pins the `TypedLower` output, not the deployed artifact |
| Aiur `EvalFn` → `Sem.Lang.run` | proved only for flat `Nat` arguments below `2^56`; for byte-stream arguments the free hypotheses `VerifyRootEvalSound` / `VerifyAggregateStepEvalSound` stand in |
| `Src.Program` → the Lean function | not done for StarkWire / CompressWrapPure |
| pure mirror → `verifyBatchBytes` | proved in `IxCCAiur/Compression/WireBridge/`: decoders, claims, row budget, message policy, transcript and Fiat–Shamir challenges (`readSystem_transcript`, `pinnedFiatShamir_bridge`, `shardFiatShamir_bridge`), pins and accumulators, MMCS openings (`mmcsVerifyMulti_verifyOpenings`), FRI folds (`verifyQueryMulti_foldChainMulti`), shape checks (`pcsFriVerify_shape`); open: OOD constraint evaluation (`logupConstraintValues_fold`, `circuitOk_bridge`, the lift to `constraintsOk`) and the whole composition to the pinned byte-level verifier |

### How precompiles enter

1. A Lean function tagged `@[circuit_intrinsic]` is bound to a `CompressionOp`. The families are
   field, Goldilocks (add … extInv), BLAKE3 (compress, hash, words, packDigest), and witness I/O.
2. `lowerCompressionProgram` replaces the function's body with a call to a library Aiur function.
3. The precompile must provide two things:
   * `CompressionBindingSpec`: the library `EvalFn` refines `EvalFn` of the Lean body. This is the
     boundary "Lean function with a proved Aiur spec".
   * A library world contract (`GoldilocksContracts`, `Blake3Contracts`,
     `Blake3KeyedContracts.ofCheck*`, `StarkIOWorld`), bundled in `CompressionIntrinsicWorld`.
4. The Merkle path, FRI fold and single ext3 operations have no `CompressionOp` yet. Each needs a
   new case, a backward lemma and a world check.

### Which Lean function to compile

`Ix.Cert.MultiStark.verifyBatchBytes`, the function CertiFRI's theorems are about, is outside
IxCC's input language today:

* `ByteArray` / `Array` (`Fir.lower` refuses array primitives);
* typeclass-generic field and extension code, and structures with function fields;
* `UInt64` / `UInt32` (`natCoreProgram` requires no word primitives);
* `Except String`.

The pure mirror (`CompressWrapPure.verifyRootBytesWithFloor`) was written for IxCC:

* monomorphic `ByteList`/`Nat` ADTs, fuel-bounded recursion, no arrays or typeclasses;
* but it uses `UInt32`/`UInt64` in StarkWire, so `natCoreOk` fails and a `CompressionCert` for
  it is uninhabitable at HEAD;
* its decoders accept more than CertiFRI's (WireBridge/Differences.lean);
* `AggregatePure.verifyAggregateStep` takes a structured witness with no byte decoder, and does
  not match the deployed aggregation step.

Recommendation: compile the mirror, after removing its word primitives, and close the gap with a
proved equality to `verifyBatchBytes` on the inputs both accept (the WireBridge, all ten
components) plus runnable canonicality checks (`BatchCanonical`). Compiling `verifyBatchBytes`
itself would need array, word, typeclass and `Except` support in IxCC first.

### From "the mirror accepts" to `verifyBatchBytesPinned`

`WireBridge.verifyBatchBytesPinned_of_obligations` (`IxCCAiur/Compression/WireBridge/AcceptBatch.lean`):
if the mirror accepts (`verifyRootBytesWithFloor 1 …` on the key, claims and proof bytes), CertiFRI
decodes the key bytes to `k` with `Pinned.keyOk k`, and the hypotheses below hold, then
`Pinned.verifyBatchBytesPinned kb cb pb = true`. It composes the decoders, claims, batch policy,
expected messages, row budget, fixed-active rows, grinding witnesses and statement checks
(`verifyBatchBytesPinned_of_root`), the batch-level challenges and pins
(`verifyBatchPinned_of_root`), each shard's header, claims sum and `constraintsOk`
(`shardOkPinned_of_verifyShard`, `constraintsOk_of_verifyShard`, through `constraintsOk_bridge`,
`circuitOk_bridge`, `logupConstraintValues_fold`). What it still takes:

| Hypothesis | Kind |
|---|---|
| `preambleClaimsOk k a.batch.preamble` (at most one claim per shard) | Runnable check; the mirror does not make it |
| Key circuits: `1 ≤ lookupGroupSize` | Runnable (`KeyCircuit.validate`) |
| Key circuits: `GraphEarlier` (node arguments refer to earlier nodes) | Runnable check; should follow from `recomputeDegrees?`, not derived |
| Key circuits: `maxConstraintDegree ≤ 33` | Runnable; follows from `le_33_of_quotientDegree_le` when `logBlowup ≤ 5` |
| Preamble and per-shard challenger buffer lengths `≤ 1024 · 2^64` | Runnable bounds on the proof's size |
| Residual sum `(proofs.foldl (· + residual ·) messages.2 == 0) = true` | Proof obligation: the mirror's `logup_global_closure` should give it |
| Per shard: `PrepAligned` (fixed rows the loop reads are `preprocessedRows`) | Proof obligation |
| Per shard: `shapeOk`, `zetaOk`, `pinningPointOk`, `tensorCapOk` | Runnable checks of CertiFRI's shard check |
| Per shard: the PCS check `verifyClaimsFromTensor[MultiArity]` on `openingClaimsPinned` | Proof obligation: `pcsFriVerify` against `verifyWithTensorMulti` and the pruned MMCS, with the shape checks of the next subsection as runnable inputs |

`WireBridge.verifyBatchBytesPinned_of_checks` (`PcsBridge.lean`) replaces the PCS hypothesis: the
arity check reduces to the binary verifier (`multiArity_eq_false`, from `foldScheduleOk`); the
proof-side conjuncts of CertiFRI's `Fri.shapeOk` come from mirror acceptance and `mirrorShapeOk`
(`friShapeOk_of_mirror`); the index counts hold for any challenger run (`pcsChallenges_indices`).
What remains of the PCS check is the runnable `claimsShapeOk` (claim-layout conjuncts of
`Fri.shapeOk` and `widthsUniform`; each derivable from CertiFRI's `widthsUniform_openingClaimsPinned`
and `claimShape_openingClaimsPinned` given `sys.FixedOk` and the shard pins) and the proof obligation
`PcsRun`: the proof-of-work transcript bridge, the pruned-MMCS input and commit-phase checks
(`restorePaths` against the mirror's frontier walk), and per query the reduced openings equal to
`reducedOpeningsTensor` (the `RollRel` hypothesis of the FRI-fold lemmas).

### Checks the deployed verifier makes and the pure mirror does not

The pure mirror accepts proofs CertiFRI rejects in four places. In each, the deployed Aiur
verifier (files under `MultiStark/MultiStark/Modules/`) has the check, so the mirror must gain
it, as a mirror-side check restricted to binary folding or as a runnable condition the bridge to
`verifyBatchBytes` assumes:

| Gap | Mirror | Deployed Aiur verifier |
|---|---|---|
| Row widths | MMCS hashing ignores row boundaries: `[[x],[y]]` passes with widths `(2, 0)` | The per-query rows are walked in lockstep with the opened values, which must end together (`Pcs.lean:291`, `:307`, `:477`; rows passed from `:562`); opened-value widths are pinned to the key (`StarkVerifier.lean:441-446`, pins `:1150`) |
| Tree depth | MMCS depth is free | The tallest bucket's height equals `log_gmax = num_rounds + log_blowup` (`Pcs.lean:805`, `:985`); preprocessed depth is `heights_max` (`Pcs.lean:1009`) |
| Constant final polynomial | No rounds, `ro = 1`, final value `1` passes | The key pins `cap_height = 0`, `log_final_poly_len = 0`, `max_log_arity = 1` (`StarkVerifier.lean:1228-1230`); the final polynomial has one coefficient (`Pcs.lean:953-954`); folding ends at `log_blowup` (`Pcs.lean:767`); the reduced opening at height `log_blowup` is zero (`Pcs.lean:537-538`), CertiFRI's `constOk` |
| Fold schedule | Any arity sequence | Each step has log-arity `1` (`Pcs.lean:912`) and one sibling (`Pcs.lean:772`); the round count is forced (`Pcs.lean:950`) and fixes `log_gmax` to the maximal log-height (`:985`, `:805`), i.e. `scheduleOfShape` with `maxLogArity = 1`; roll-in at `log_folded = h` (`:755`), every bucket consumed (`:768`) |

`IxCCAiur/Compression/WireBridge/ShapeChecks.lean` states the four as runnable checks on the
mirror's decoded proof, restricted to binary folding: `inputWidthsOk` (one row per matrix, of its
key width, `widthsMatch_of_rowWidthsOk`), `treeDepthOk` (`Merkle.maxLogHeight = rounds +
logBlowup`), `finalPolyConstOk` (`logFinalPolyLen = 0`, one coefficient) and `foldScheduleOk`
(`maxLogArity = 1`, every step of log-arity `1` with one sibling, as many steps as rounds), with
conjunction `mirrorShapeOk`. `pcsFriVerify_shape` gives, from mirror acceptance and
`mirrorShapeOk`, the widths, the depth, the binary schedule (`schedule_eq_scheduleOfShape`:
CertiFRI's `scheduleOfShape` with `maxLogArity = 1`), the constant final polynomial, and per query
the zero reduced opening at height `logBlowup` that gives CertiFRI's `constOk`
(`certiFriConstOk_of_rollRel`). The mirror already checks part of each: `pcsFriVerify` compares
each query's rows with the opened values (`bucketUpdate1pt/2pt/3pt`) and the key pins the opened
widths, so the width counterexample passes `mmcsVerifyMulti` alone but not the whole verifier; the
tallest bucket's height is checked against `logGmax` (`CompressWrapPure.lean`, the
`b0.height != logGmax` test), which leaves the depth free only with no queries; and
`finalizeBuckets` rejects a nonzero reduced opening at `logBlowup`, so the constant-final-polynomial
counterexample needs `logFinalPolyLen > 0`. The remaining gaps are therefore the key parameters
`logFinalPolyLen` and `maxLogArity`, the per-step arities, and the zero-query case, which the checks
close. Each check passes on the deployed verifier's inputs, since it enforces them.

Two further differences are runnable conditions: CertiFRI allows at most one claim per shard
(`preambleClaimsOk`) where the mirror allows any number, and an out-of-range node lookup is
`.const 0` in the mirror but `none` in CertiFRI (excluded by `keyOk`).

### Vacuous or unsatisfiable patterns in the IxCC route

* `compressionCert_aggregateStep_accepted`: `decodeWitness` is free. With
  `decodeWitness := fun _ => goodW`, `href` holds and the conclusion says nothing about the trace.
* `CompressionBindingSpec`, `.witness` case, and `KernelPrimBindingSpec.scalarNat`: they require
  `EvalFn` for every result and every heap extension. With `EvalFn.deterministic` on hint-free
  bodies this is unsatisfiable.
* IxVM placeholder intrinsics: `IxVM.Wire.blake3Hash bs := bs` and one-byte I/O stubs make a
  `.blake3` binding unsatisfiable. `aliasedTypedCert_ixvm_verifyClaim_sound` concerns those stubs,
  and its `∃ env, KernelModelBundle` does not bind `env` to the digest.
* `artifactBytes` / `digestEq` in `CompressionCert`, `TypedCert` and `AliasedTypedCert` hold for
  any bytes.
* `VerifyRootEvalSound`, `VerifyAggregateStepEvalSound` and `RecursionSourceSound` are free
  "Sound" propositions with no instance.
* `CompressionCert` for StarkWire is uninhabitable today (`natCoreOk`), so every theorem over it
  is vacuous for that program.

## 9. Older statements

* `Ix.Cert.Aggr.MonolithicRom` bounds forgery over one shared oracle under the hypothesis
  `hExtract`, which asserts that a forgery yields an oracle-supported transcript that is not
  doomed. That hypothesis carries the whole extraction argument and is free; the
  `starkTensor` instance also needs `shards ≤ 2`. Its bounds are conditional on `hExtract`.
* `aggregated_root_sound*` (`Ix.Cert.Aggr.EndToEnd`) and `acceptedAggrTree_refines_derivation19`
  are deterministic statements about one accepted tree. They say nothing about whether the child
  proofs carry true statements; that composition is `prob_tree_not_good_le`.
* Collision disjuncts in the `Aggr` files (`MultiStarkCollision`,
  `View.HashedCollision`, `GenuineCollision`) range over byte strings the run hashed or the view
  holds, so they are not true by counting. They are statements about one execution, not events of
  an experiment, and no probability is attached to them. `View.HashedCollision` with a view that
  is not stored under its own hashes holds without any BLAKE3 collision
  (`shardedModelConclusion_selfHashed` strengthens it to `GenuineCollision` for self-hashed views).

## 10. Open named Props and what would close each

| Prop | Asserts | Closed by |
|---|---|---|
| `AggregateSourceRefines preparedA preparedR …` (`RecursionIx`) | A valid aggregation witness is an accepting execution of `MultiStark::ix_aggr` that fixes the node's children, their hash tables and the arity `b`; nodes not under the aggregation key have no children; under `RecursionSourceSound`, each child verification answered from its table is an accepting run of the tree's verifier | Source refinement of the aggregation program: compiling the aggregator with IxCC with precompile contracts (§8), plus the bridge from the pure mirror to `verifyBatchBytes` |
| `RecursionSourceSound preparedR` (`MultiStarkRefinement/EndToEnd.lean`) | The verifier modules of `MultiStark.recursionProgram` refine `verifyBatchBytes` | The IxCC compilation of the mirror, precompile contracts (Merkle leaf rows, `mmcs_compress`, `fri_fold2`, `ch_sample8`), and the WireBridge from the mirror to `verifyBatchBytes`, including the four checks of §8 the mirror lacks |
| `ChildPolicyRefines preparedR kA kV R` (`RecursionConsumer`) | Under `RecursionSourceSound`, every IxVM child of a valid aggregation node passes `batchPolicyOk` | The same refinement step as `AggregateSourceRefines.verifies` (the child verification is a run of the mirror), then `WireBridge.verifyRootBytesWithFloor_pinned_policy` |
| `IxVMLink kV sysV TV idx` (bridge) | The deployed IxVM key is the lowered IxVM program (key graph, fixed tables, plan facts, root message of `verify_claim`) | `ixvmLink_formalKey` for the Lean-computed IxVM key, given `RootFacts` (being proved on `sb/ixcc-bridge`), and byte equality of the deployed key with the Lean-computed one |
| `KnowledgeSoundSimAfter …` (simultaneous form of the lemmas of §5–6 only) | The all-logged-transcripts knowledge statement | CertiFRI's simultaneous keyed theorem (`verified128/simul` 14e0408). Not needed by the headline of §6c, whose root is a single proof |
| `ChildSoundAfter` / `ChildKnowledgeAfter` (§3a) | The recursive-composition assumption | Not closable in the random-oracle model; the heuristic every deployed recursive STARK relies on. An arithmetized-random-oracle proof would concern a different protocol |

`InCircuitHashesAreOracleQueries(After)` and its `Sim` form are false for the deployed circuit (§4)
and are not hypotheses of the headline.

## 11. Every in-circuit verification crossing

Classes: (a) the false-in-ROM pattern (circuit hash tables must be oracle answers); (b) an
equivalent in disguise (free extraction or "accepts ⇒ child witness" hypothesis with a fixed hash,
a free `…Refines`/`…EvalSound` Prop assuming the child statement, an unindexed collision
disjunct); (c) a deterministic statement that claims no child soundness; (d) sound. `R` is this
branch, `P` is `sb/ixcc-pairing`.

| Theorem(s) | Crossing | Licensing hypothesis | Class |
|---|---|---|---|
| `prob_tree_not_good_le` (`Recursion.lean`), `_after`, `_sim(_after)`, `ix_tree_not_good_le`, `ix_aggregation_sound`, `_deployed`, `ix_aggregation_consumer_sound`, `_sim`, `_formal` | `ix_aggr` verifies child STARKs with keyed BLAKE3 | `InCircuitHashesAreOracleQueries[After\|Sim]` | (a): δ ≈ 1 for an honest prover; replaced by §6c |
| `ix_aggregation_consumer_sound_pcd` (`RecursionPcdIx.lean`) | same | `ChildSoundAfter` with an adversary class | the stated heuristic (§3a) |
| `aggregated_root_sound*` (`Aggr/EndToEnd.lean`) | children verified by `recursionProgram` | `AcceptedAggrTree` supplied; leaves carry `LeafValid19`/`BindingValid`/`EvalValid` | (c) |
| `monolithic_*_rom_sound` (`Aggr/MonolithicRom.lean`) | all nodes against one oracle | inline `hExtract` | (b): fails for a concrete in-circuit hash |
| `ConditionalShard.CircuitShardedComposed`, `acceptedAggrTree_sharded_yields_kernel_model` (`IxCCAiur/Compression/AggregateSpec.lean`) | none (IxVM execution traces) | collision disjunct over the runs' own bytes | (d) as deterministic statements |
| `compression_pipeline_sound`, `_folded_pairing_sound` (`Compression/EndToEnd.lean`, `Bls12381/EndToEnd.lean`) | gnark verifies the FRI verifier circuit | unchained stage witnesses; `GnarkOuterAccepted` fields | (c) |
| StarkShrinker, StarkShrinkerZk | none | parameter and binding lemmas | — |
| `aiur_compression_l3_bn254_sound` (`AiurCompression/EndToEnd.lean`) | SCS→4 (KZG), 4→3, 3→2 (FRI, keyed BLAKE3), 2→1, 1→`ix_aggr` | fields of `Bn254AiurCompressionTcbGaps`; `WrapFriAccepted`/`RootFriAccepted` free | (b) |
| `l3_loweredStark_chain_sound_bn254` (`IxCCAiur/Compression/EndToEndChain.lean`) | same stages | fields of `L3LoweredStarkChainBN254` | (b) |
| `l3_ixcc_compiled_chain_sound_{bn254,bls12381}`, `_linked_evalAbi_sound_*` (`EndToEndChain.lean`) | same stages | escape with the unindexed `∃ a b, Blake3Collision a b` | vacuous: the disjunct holds by counting (`P` removes these, `ChainAudit.lean`) |
| `verifyChildBatch_sound`, `verifyAggregateStep_sound` (`AggregateSpec.lean`) | child check of the circuit | none (deterministic) | (c) |
| `verifyAggregateRoot_to_(pure)AcceptedAggrTree` (`AggregateSpec.lean`) | root to tree | `build`; `hLeaf : LeafValid19` | (b) |
| `l3_run_chain_sound_{bn254,bls12381}` (`P`: `RunChain.lean`, `RunChainBls.lean`) | 4→3, 3→2 (KZG in-circuit, BLAKE3 transcript); 2→1, 1→root (FRI, keyed BLAKE3) | `Stage43/32KnowledgeSound…`, `Stage21/RootKnowledgeSound` with ROM figures on verifiers that never query the oracle; `Blake3CollisionResistant` over a fixed hash | (a) as of the survey; `P` is restating them over an adversary class with abstract ε |

The deterministic (c) statements are correct as statements about one execution or one accepted
tree; none of them is soundness of the pipeline. The interface between this layer and the pairing
layer (`P`'s `RootKnowledgeSound`, over a finite sample space and its own oracle monad) is not yet
connected: an adapter from `ChildSoundAfter`/`ChildKnowledgeAfter` to it is open.
