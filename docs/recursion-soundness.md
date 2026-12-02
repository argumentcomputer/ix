# Recursion and aggregation soundness

What the aggregated proof establishes, which steps of that claim are proved, and the one
assumption recursion rests on. The Lean statements are in `Ix/Cert/Aggr/Recursion.lean`
(composition), `Ix/Cert/Aggr/RecursionBytes.lean` (CertiFRI's verifiers in that model),
`Ix/Cert/Aggr/RecursionKeys.lean` (several keys, keys generated with the oracle),
`Ix/Cert/Aggr/RecursionPinned.lean` (the two-key tree of the pinned verifier),
`Ix/Cert/Aggr/RecursionIx.lean` (the Ix-level theorem `ix_aggregation_sound`) and
`Ix/Cert/Aggr/RecursionAudit.lean` (pinned statements and axioms).

**CertiFRI pin.** `lakefile.lean` requires `certifri` and `certifri-proofs` from the local URL
`file:///home/sam/repos/CertiFRI.verified128` at commit
`e397580b9db6043076d044a723b8d91466ce8049` (`e397580`). That URL is for development only: once the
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
| C1 | Acceptance of the root proof implies, in the random-oracle model, a valid witness (trace) for the aggregation key, read off the oracle log by a straight-line extractor | Soundness (a witness exists) is proved at the pinned CertiFRI commit (`Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_pinned_keyed_field`). Knowledge soundness with a straight-line extractor and base-field tables is proved at the pinned commit `e397580`: for the aggregation key, generated first, by `verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base`; for the IxVM key, generated second, by `verifyBytesPinned_knowledgeField_v6_569_twoKey_checked_unique_plain_field_base` (`Ix.Cert.Aggr.RecursionPinned.vmKeyedBound_v6_569`). |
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
from the oracle (`chain_inCircuit`). An attack on the deployed system that the idealised bound
excludes refutes it.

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
(`Ix.Cert.Aggr.KeyCanonical.encodeKey_of_decodeKey`: `decodeKey b = some k → encodeKey k = b`):
integers are fixed-width, field elements are read only below the order, flags, tags and header
constants are checked, a node constant has one tag for each range, every count is the length of
what follows it, and `run` rejects trailing bytes. So `encodeKey kA = vkA` byte for byte, and
`vkA = encodeKey (keyWith kA d₀)` (`vk_eq_encodeKey_keyWith`): the deployed bytes are the root
node's key bytes and lie in the family `familyIdx` dispatches on. The in-circuit check of
`aggr_load_sys` (BLAKE3 of the child's key bytes against the pinned IxVM or self digest, with
no trailing bytes after `read_system`) pins the bytes as well, under collision resistance of
BLAKE3; the canonicity theorem makes the soundness statement independent of it.
The checker is implied by what `ix verify` runs: for a key with fixed traces
(`noFixedOk k = false`), `ixVerifyAccepts vk claims proof` and `programFixedCheck vk source` give
`keyChecksPinnedImported .binary vk T false true` for the fixed traces `T` of the program
(`keyChecksPinnedImported_of_ixVerify`; the Aiur security floor in `keyOk` gives the binary
preset's arity and commit proof of work, `keyOk` the wire, admissibility, pinning and main-width
checks, `decodeKey` the key check, and `keyedPlainOk` the plain-constraint check).

| Hypothesis | Kind |
|---|---|
| `InCircuitHashesAreOracleQueriesAfter (twoKeySetup (sysA.withFixedCommit default) TA …) R δ` | Named assumption |
| `∀ k, (adv k).QueryBound Q` | Adversary class |
| `decodeKey vkA = some kA`, `decodeKey vkV = some kV` | Runnable check: `CertiFri.P3.Wire.decodeKey`, which `verifyBatchBytes` and `ixVerifyAccepts` run on the key bytes |
| `(aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true`, same for `(vkV, kV, TV)` | Runnable check: CertiFRI's `Profile.keyChecksPinnedImported` (decoding, wire and key checks, `fixedTraceOk`, commitment equal to `FixedKeygen.fixedRoot sys T`, binary preset parameters, admissibility, pinning at `L = 5`, main width, `Admissible.constraintsPlainOk`), evaluated on the deployed keys; implied by `ixVerifyAccepts` with `FixedTables.programFixedCheck`, which `ix verify` runs (`keyChecksPinnedImported_of_ixVerify`) |
| `AggregateSourceRefines preparedA preparedR (IsAggrNode kA kV) R argsOf childrenOf callsOf b` | Open named Prop |
| `RecursionSourceSound preparedR` | Open named Prop |

## 6a. Bits at realistic tree sizes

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

CertiFRI proves only the per-output form at the pinned commit `e397580`. The simultaneous keyed statement it needs is the
event `∃ att, att.1 = generated key ∧ Outcome (verifyM att) l true l ∧ ¬ ExtractedFieldPlainBaseValidBytes … l att.1 att.2`
over `keyedAdversary k₀ sys T adv`. That needs an all-transcripts GoodLog statement at the ideal
level, which is a new proof, not a re-instantiation of the single-attempt hybrids.

The following bits are conditional on two things that no theorem provides: the simultaneous
keyed theorem on the CertiFRI side, and the value of `δ`, which they leave out. Under the same
conditions on `S`, and with `κ` the same expression:
`-log2(κ) ≈ 128 - 3.32 - log2 Q`, whatever the tree. That gives 64.68 at `Q = 2^60`, 54.68 at
`Q = 2^70` and 44.68 at `Q = 2^80`, against the per-output table above minus `d + 1`. This
assumes the simultaneous bound keeps the per-output expression with `M₀ = NT + Q`, which is not
yet proved.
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
| pure mirror → `verifyBatchBytes` | decoders and row budget proved (WireBridge); transcript, MMCS, FRI, AIR and LogUp in progress |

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
