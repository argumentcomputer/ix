# Recursion and aggregation soundness

What the aggregated proof establishes, which steps of that claim are proved, and the one
assumption recursion rests on. The Lean statements are in `Ix/Cert/Aggr/Recursion.lean`
(composition), `Ix/Cert/Aggr/RecursionBytes.lean` (CertiFRI's verifiers in that model) and
`Ix/Cert/Aggr/RecursionAudit.lean` (pinned statements and axioms).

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
| C1 | Acceptance of the root proof implies, in the random-oracle model, a valid witness (trace) for the aggregation key, read off the oracle log by a straight-line extractor | Soundness (a witness exists) is proved at the pinned CertiFRI commit (`Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_pinned_keyed_field`). Knowledge soundness with a straight-line extractor is proved only on the CertiFRI branches `verified128/xmulti`, `xone`, `extract` (`verifyBytesPinned_knowledgeField_*`), not at the pinned commit `d0d12be`. |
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

## 6. Hypotheses of the headline theorem, for the Ix instantiation

| Hypothesis | Status |
|---|---|
| `InCircuitHashesAreOracleQueries R δ` | The named assumption. |
| `KnowledgeSound R.verifier R.Good κ` | Proved by CertiFRI on branches `verified128/xmulti` (pinned keys without fixed traces, binary and EP1) and `verified128/extract`/`xone`; not at the commit Ix pins (`d0d12be`, soundness only). `RomVerifier.ofComputes`, `experiment_ofComputes` and `accepts_ofComputes` match the shape exactly. None of the three categories until the pin moves. |
| `CircuitVerifies R b`, `verifies` | Follows from C2–C4 for the aggregation circuit. C3 (`AcceptedAggrTree` from the execution) and `RecursionSourceSound` are not proved. None of the three categories. |
| `CircuitVerifies R b`, `arity` | Enforced by the aggregation circuit's shapes (at most two child proofs per node, `hi - lo` shard proofs per range leaf); not derived here from the circuit. None of the three categories. |
| `adv.QueryBound Q` | The adversary class; part of the statement. |

No `RecSystem` instance for Ix's keys is built: `Good`, `children` and `calls` for the
aggregation key need C3 and C4 as functions of the extracted trace.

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
