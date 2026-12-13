# Recursion and aggregation soundness

This document distinguishes the verifier checks, the proved implications and the
remaining assumptions of recursive aggregation. The Lean statements are in `Ix/Cert/Aggr/Recursion.lean`
(the model), `Ix/Cert/Aggr/RecursionBytes.lean` (CertiFRI's verifiers in that model),
`Ix/Cert/Aggr/RecursionKeys.lean` (several keys, keys generated with the oracle),
`Ix/Cert/Aggr/RecursionPinned.lean` (the two-key verifier of the pinned verifier),
`Ix/Cert/Aggr/RecursionIx.lean` (aggregation and IxVM nodes, the children of an execution),
`Ix/Cert/Aggr/RecursionDeployed.lean` (the deployed key bytes),
`Ix/Cert/Aggr/RecursionConsumer.lean` (the IxVM consumer statement at every leaf),
`Ix/Cert/Aggr/RecursionPcd.lean` (the recursive-composition assumption and its composition),
`Ix/Cert/Aggr/RecursionPcdIx.lean` (the depth-one headline, loose root term),
`Ix/Cert/Aggr/RecursionPinnedTight.lean` and `RecursionPcdIxTight.lean` (the tight root term and the
headline), `Ix/Cert/Aggr/RecursionPcdDepth.lean` (trees of any depth),
`Ix/Cert/Aggr/RecursionChain.lean` (the aggregation crossing in the finite-sample-space chain of the
compression pipeline), `Ix/Cert/Aggr/RecursionAudit.lean` (pinned statements and axioms) and
`IxCCAiur/IxCCAiur/Compression/PipelineConsumer.lean` with `PipelineAudit.lean` (the final statements of the
pairing-wrapped pipeline, §12).

**CertiFRI pin:** Production Release `0.5.0` pins `https://github.com/argumentcomputer/CertiFRI`
at `d2ea2677` (`d2ea2677e0fbeb3a2954b6945539c57264c8f726`; earlier sections below were originally tested against local checkpoint `23b90ca`).

**Release scope.** The [closure manifest](../Tests/Fixtures/compiled-ixvm-e2e-closure-manifest.txt)
records the audited theorem roots and dependency digest. A closure check verifies
the declarations with their hypotheses. It does not supply their hypotheses.
The [release key file](../tools/formal-aiur.keys) pins one `compiled-trace-v1` hop
for each of the three transparent and three hiding profiles. The CLI defaults to
that one-hop configuration. Multi-hop `lean-tiling2-v1` needs its own bundle and
pins, which are absent from the release.

- The [linked driver checks](ixcc-aiur-compiler.md#clocked-simulation-for-the-31-bindings)
  derive the compiled leaf simulation for the corresponding build. A root
  proof alone leaves the knowledge and tree hypotheses below open.
- The narrow source refinements cover `recursionProgram`, `compressWrapProgram`
  and `FixedHopKey.program` under their stated mirror conditions. In
  `CompiledIxVMOuterExtract`, the second-preimage alternatives
  `CompressWrapStatementSecondPreimage` and `MultiHopExtractSecondPreimage`
  refer to specified inputs, including the relevant key or claim. A numerical
  bound for the underlying STARK does not by itself bound those alternatives.
- The explicit-chain results in `CompiledIxVMOuterQrom` and `CompiledIxVMFullQrom`
  use a union bound over proofs provided by the adversary. The separate single
  outer proof statement below uses a stronger knowledge assumption.

**Whole-batch tree extraction (IX-5).** Given decoded local executions,
[`CompiledIxVMAggrChecks.extract_of_checks`](../IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/CompiledIxVMAggrChecks.lean)
constructs a tree accepted by `verifyAggregateRoot` and binds it to the decoded
claim. Its graph check reads children from the witnessed slots, checks the two
distinct key templates and exact key encodings, and requires IxVM leaves at the
depth limit. `outer_of_frontier` applies that last check to the single-outer-proof
result, including the IxVM leaf conclusions. These are checks on an extracted
graph. The public root digest alone does not identify the shape or depth.
The recursive argument still needs evidence for each visited node. Range batches
and external proofs remain outside this result.

[`extract_of_observations`](../IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/CompiledIxVMAggrLocal.lean)
derives the common input digest and child key selection from one allowed
program blob, two pinned keys, and decoded execution observations.
[`localExecution_iff`](../IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/CompiledIxVMAggrWitness.lean)
identifies what the witness must bind. The public claims must encode the
two digests of the **same** step that supplies the child slots.
`witnessedRel_good_obstruction` proves that the older witness relation and
`twoKeyGood` survive replacement of the claims by empty bytes, which
precludes a local execution. This observation concerns those two predicates
only. The full verifier also checks the claims.

[`execution_of_verified`](../IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/CompiledIxVMAggrExecution.lean)
uses the deployed verifier's acceptance, the `twoKeyGood` event, the batch
policy and a checked public preamble row. Under the pinned key checks and
compiled entry and digest links, the same decoded step supplies both public
digests and the child slots. For whole batches, child-key checks give the weak
pinned verifier result. `observations_of_deployed` selects these executions
mathematically. Its tree conclusion still requires finite graph checks.
Deriving the good event recursively for adaptive children, establishing
graph completeness, and meeting the strong verifier's quotient-domain guard
remain open.

**The current IxVM-C key fails this test.** At zero-based circuit index
134 of 275 the pinned weight is 1 and the mirror weight is 0. The ROM width
test passes. The zero weight is a refusal in the generic mirror's
`circuitCallPullsOk`. The theorem `ChildKeyDiagnostic.no_result_of_zero_weight`
in the diagnostic below proves that a decoded key containing such a circuit
admits no `ChildResult`, independently of the claim, proof and kind. The
comparison uses native evaluation on authenticated bytes. The theorem
takes decoding, membership and the zero value as premises.

All 154 circuits of the compiled aggregation key passed the comparison.
These measurements concern the generic mirror. The
[fixed-key controller](../MultiStark/MultiStark/Modules/FixedIxvmKey.lean)
computes pulls separately for IxVM leaves. The
[fixed table model](../Ix/Cert/Aggr/FixedIxvmKey.lean) agrees with the
pinned verifier on all 275 circuit weights, including weight 1 at index
134. The row charges including the extra ROM lanes also agree at every
index. This comparison uses the decoded key and the generated tables.

**What the fixed child proof covers.** In the
[fixed child model](../IxCCAiur/IxCCAiur/Compression/WireBridge/FixedChild.lean),
`pinnedWeak_of_accepts` derives weak pinned verification from the static
key check and the executable child checks on the same bytes. The proof
uses the fixed table for row charges and closure widths. The exact
quotient-domain test or the log-degree test at 23 upgrades this to the
shipped pinned verifier. The latter test also appears in security bounds.
The exact domain test alone does not supply a log-degree bound of 23.
For an imported key and checked claim fields,
[`gates_of_imported`](../IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/CompiledIxVMFixedGate.lean)
binds the digest to the public claim and the proof preamble and obtains
the weak family gate and batch policy.

The [source comparison](../IxCCAiur/IxCCAiur/Compression/Refine/StarkVerifier/FixedSource.lean)
checks shared helper bodies, instantiated callees, global constants and
the static maps they use. It transfers observed calls with their actual
arguments, heaps and call traces. For example, the row theorem uses
the weights returned by the fixed program on the same headers.

**Claim reads.** The [claim proofs](../IxCCAiur/IxCCAiur/Compression/Refine/Aggr/FixedClaims.lean)
transfer the single-claim check, length, field and digest reads from the
prepared fixed program. The byte-stream bound excludes a length that
wraps in the field. For kind 0, `FixedClaims.leaf` starts with the
bounded claim reader's result and the observed calls. It derives exactly
96 bytes, the ten-word shape, the channel and entry check used by
`gates_of_imported`, and the digest returned from offset two. This
does not yet recover the fixed verifier's batch execution.

**Recursive slots.** For kind 1, the fixed program calls the ordinary
system loader followed by the child verifier. The
[recursive extraction proof](../IxCCAiur/IxCCAiur/Compression/Refine/Aggr/FixedRecursive.lean)
starts with observations of those two calls, the shared source check,
the call bounds and a single 18-word return value. It binds the loaded
key to the aggregation digest, recovers exactly 160 claim bytes and
reconstructs a canonical encoding of the batch read from advice.
`extract_lenient` uses sampler fuel derived from the trace length.
At the strict sampler bound of 64, `result` uses the checked channel,
entry and allowed-program digest to recover the public claim. Under
the 40-bit key and proof buffer limits it gives `ChildResult`, including
weak pinned verification under the child key policy.
`FixedClaims.recursive` derives the single 18-word row, its checked
fields and the digest at offset ten from the corresponding calls in
the same execution. It requires canonical public parameters, both
source checks and the trace bounds.

**Fixed controller.** The [dispatch proofs](../IxCCAiur/IxCCAiur/Compression/Refine/Aggr/FixedDispatch.lean)
start from one observed `Aggregation::aggr_child_check_env_digest` call.
The source checks compare the two overridden functions and both fixed
batch functions with the prepared template. The path proofs keep the
actual program's tables and heap.
For kind 1, `FixedDispatch.recursive` derives the loader, verification
and claim calls and restricts the trace bounds to the calls made by
that child. For kind 0, `FixedDispatch.leaf` recovers the 96-byte
claim and its public digest. It also identifies the key digest assertion
and the successful `verify_batch_at_fixed` call on the same claims.

**Fixed leaf batch.** Given the source checks, canonical public digest
and index, and trace bounds,
[`FixedBatch.extract`](../IxCCAiur/IxCCAiur/Compression/Refine/Aggr/FixedBatchExtract.lean)
uses that same kind 0 dispatch to recover the parsed batch. The digest
assertion checks all eight words against the key. For keys shorter than
2^64 bytes, `tableDigest_eq` proves that the populated words used by the
diagnostic equal the verifier model's BLAKE3 digest. There are 1 to 65,536
headers, one proof per header, and the headers give exactly the single
public claim read by the controller. The theorem also recovers the calls
that check the rows, transcript, messages, shards and final accumulator.

The [byte reconstruction proof](../IxCCAiur/IxCCAiur/Compression/Refine/Aggr/FixedBatchBytes.lean)
derives the 32-bit list bounds and canonical proof length given the key
and system checks and the results of the batch calculations. Weak pinned
verification additionally requires the fixed table charges and closure
width checks and 40-bit buffer limits.
[`FixedBatch.calculations`](../IxCCAiur/IxCCAiur/Compression/Refine/Aggr/FixedBatchCalls.lean)
uses the observed message accumulation and final zero test to reduce the
calculations to the fixed row budget, transcript and shard calls.

**Populated tables.** [`FixedPolicy.extract`](../IxCCAiur/IxCCAiur/Compression/Refine/Aggr/FixedPolicy.lean)
derives the weighted row check and the closure widths and pair-count
bound from the observed dispatch, the checked key, its table and the
prepared program checks. [Map lookup](../IxCCAiur/IxCCAiur/Compression/Refine/Aggr/FixedMaps.lean)
compares each circuit, lookup, ID and node row at its field index and
rules out a function shadowing the map. The proofs follow the recursive
scans for segmented widths, call pulls and unsegmented ROM charges.
The count is read from the populated program.

**Integer budget.** [`FixedBudget.extract`](../IxCCAiur/IxCCAiur/Compression/Refine/Aggr/FixedBudget.lean)
uses the decoded system and the prepared program. It compares each
lookup count with column six of the circuit table and checks the circuit
count, maximum message length and zero word used at runtime. The
per-shard and batch loops accumulate the row and lookup totals with
checked 64-bit arithmetic. Only the header shapes transfer between the
two weight models. This proof of `rowBudgetOk` requires pinning and
`logBlowup = 2`, both tested by the program check.

**Fixed transcript.** [The limb scan](../IxCCAiur/IxCCAiur/Compression/Refine/Aggr/FixedLimbs.lean)
checks the transcript words against the decoded key in order.
[The commitment reader](../IxCCAiur/IxCCAiur/Compression/Refine/Aggr/FixedPrep.lean)
checks the flag and reconstructs the optional digest from four words.
[The per-shard scan](../IxCCAiur/IxCCAiur/Compression/Refine/Aggr/FixedPinRows.lean)
compares each active circuit's pinned width with the loaded circuit row.
[The batch loop](../IxCCAiur/IxCCAiur/Compression/Refine/Aggr/FixedPinLoop.lean)
requires the headers and pin lists to end together. With those inputs
and the sampler bound, [the transcript proof](../IxCCAiur/IxCCAiur/Compression/Refine/Aggr/FixedChallenge.lean)
recovers all three Fiat–Shamir challenges and the 56-byte shard input.

**Shard loop.** [The loop proof](../IxCCAiur/IxCCAiur/Compression/Refine/Aggr/FixedShardLoop.lean)
follows the observed shard calls at consecutive indices and accumulates
their results. The [input bounds](../IxCCAiur/IxCCAiur/Compression/Refine/Aggr/FixedShardInputs.lean)
use the observed transcript and pin checks on that same batch.
[Active selection](../IxCCAiur/IxCCAiur/Compression/Refine/Aggr/FixedActive.lean)
associates each selected ID with its decoded circuit.
[Pin splitting](../IxCCAiur/IxCCAiur/Compression/Refine/Aggr/FixedSplit.lean)
uses the corresponding main and preprocessed widths.

**Individual shards.** [The shard proof](../IxCCAiur/IxCCAiur/Compression/Refine/Aggr/FixedShard.lean)
checks the populated parameters, binds the header to the proof and
uses the shared transcript and polynomial commitment verifier. In the
[out-of-domain loop](../IxCCAiur/IxCCAiur/Compression/Refine/Aggr/FixedOodLoop.lean),
each circuit's offsets select its own nodes, roots and lookups.
[A global lookup can succeed outside that circuit](../IxCCAiur/IxCCAiur/Compression/Refine/Aggr/FixedNode.lean).
The proof checks the starting indices against the local count and
requires recursive operands to refer to earlier nodes. This lets the
[composition proof](../IxCCAiur/IxCCAiur/Compression/Refine/Aggr/FixedComp.lean)
use the same expressions as the decoded verifier.

**Fixed leaf result.** [`FixedVerifier.extract`](../IxCCAiur/IxCCAiur/Compression/Refine/Aggr/FixedLeafExecution.lean)
derives the fixed child check and weak pinned verification from an observed
kind-0 dispatch under the program, key and trace checks, including
`SampleBound 64` on the batch trace and a canonical proof below `2^40`
bytes. The returned digest occurs in the decoded claim and pinned preamble.
With the imported key check, `FixedVerifier.gates` supplies the weak family
gate. The strong gate still requires the quotient-domain check or a
sufficient degree bound on that proof.

**Observed parent.** [`FixedParent.extract`](../IxCCAiur/IxCCAiur/Compression/Refine/Aggr/FixedShapes.lean)
starts with a trace of the prepared `ix_aggr` program. It recovers the
80-byte allowed identity, both key digests, both canonical entry indices
and the actual controller selected by the shape byte. Its result depends
on the controller.

| Shape | What the trace establishes |
|---|---|
| 0–1 | The wrap child returns the parent output digest. |
| 2–9 | Two children return the digests of the parsed preimages. Their context bases agree with the output context base. |
| 10–12 | A range leaf runs the fixed interval verifier. A join checks two recursive children and a root checks one. The range proofs record the preamble, boundary, residual and policy calls made in each branch. |
| 13–16, 18 | The binding, catalog and evaluation paths recover both children and the hashed preimages in the selected slots. |
| 17 | The dynamic path records the external verifier call and the parsed bridge choice. A requested bridge supplies a child in slot one. |

For whole-batch children, [`FixedParent.child`](../IxCCAiur/IxCCAiur/Compression/Refine/Aggr/FixedParent.lean)
binds the public claim to the digest used by the parent. Weak pinned
verification still needs the recovered bytes to fit and, for recursion,
the recovered key to pass the width-18 check. The dynamic link's external
verifier remains a separate obligation.

**From a verified node.** [`FixedVerifiedNode.extract`](../IxCCAiur/IxCCAiur/Compression/Refine/Aggr/FixedVerifiedNode.lean)
starts from the two-key verifier's accepted aggregate node, its `Good`
condition, batch policy, public row and the compiled entry link. It
recovers the two public digests and the actual source call trace.
The compiler's memo table has at most `2^39` entries. For each function
used in the field-argument bound, either its trace has at most that many
calls or the certificate must show that the compiler retained it. The
latter check is empty for any trace of at most `2^39` calls. The sampling
replay check applies to this same trace.

**Fixed range trees.** [`FixedRangeExecution.extract`](../IxCCAiur/IxCCAiur/Compression/Refine/Aggr/FixedRangeExecution.lean)
also checks the shared readers and interval verifier. For shape 10 it
recovers the preamble and the two endpoints. The leaf can recover its
ordered shard proofs once it has the root's transcript inputs and a
bound on the upper endpoint. Shape 11 binds both recursive digests to
the adjacent ranges and checks the sum of their residuals. Shape 12
binds one recursive digest to the whole batch, checks the fixed table
charges, balances the messages and compares the sole ten-word claim
with the public output.

[`FixedRangeTree.result`](../IxCCAiur/IxCCAiur/Compression/Refine/Aggr/FixedRangeTree.lean)
takes that root and a finite tree of linked leaf and join observations.
It derives interval order from the leaves, then propagates the root's
65,536-header bound down the tree. Either two different byte strings
among these statements, keys and preambles hash to the same digest, or
the concatenated proofs give the whole-batch child result. The latter
still requires the encoded proof to fit below `2^40` bytes for weak
pinned acceptance. Recovering the linked executions from one accepted
outer proof and bounding the collision event remain open.

**Sampling.** [`FixedParent.of_replay`](../IxCCAiur/IxCCAiur/Compression/Refine/Aggr/FixedParentRisk.lean)
and `FixedRangeExecution.of_replay` use a replay check on the recorded
challenger streams. A failed semantic bound exposes at least 64 rejected words. For a byte oracle with query
bound `Q`, `FixedParent.covered_miss_le` and
`FixedRangeExecution.covered_miss_le` bound the joint event of a
covered local execution and missing controller evidence by `Q² / 2^257`.
[Coverage](../IxCCAiur/IxCCAiur/Compression/Refine/Aggr/FixedSamplesRisk.lean)
requires at most 448 buffered output bytes and matching logged BLAKE3
responses for represented field draws with empty output. Establishing
coverage for deployed executions remains open. The estimate applies to
local extraction and leaves the recursive knowledge problem open.

**19-shape fixed traversal, child bridge and adaptive bounds.**
[`FixedChildBridge`](../IxCCAiur/IxCCAiur/Compression/Refine/Aggr/FixedChildBridge.lean)
upgrades `verifyBatchBytesPinnedWeak` to `verifyBatchBytesPinned` under either
`batchQuotientDomainOk` or `batchLogDegLeB 23` for both aggregation and IxVM keys,
connects `FixedParent.Child` to `RecursiveChildGates` / `LeafChildGates` with an
explicit two-element BLAKE3 key-collision alternative, and proves the ROM obstruction
`not_accepts_of_oracle_root_mismatch` isolating why concrete in-circuit child
acceptance cannot deterministically supply `Accepts (twoKeyVerifier ...) l c` when
the oracle log fixes a different preprocessed commitment for `TA`.
[`FixedTraversal`](../IxCCAiur/IxCCAiur/Compression/Refine/Aggr/FixedTraversal.lean)
defines `StaticPolicy` (with executable `checkStaticPolicy`), the well-founded
depth-indexed 19-shape traversal (`RangeClosed`, `TreeClosed`), bottom-up range
composition (`extract_range`, `rangeRoot_collapse`), and `extract_tree` covering
shapes `0–18` (including Shapes `10–12` range trees and Shape `17` dynamic links).
[`FixedDynamicBridge`](../IxCCAiur/IxCCAiur/Compression/Refine/Aggr/FixedDynamicBridge.lean)
isolates Shape-17 external verifier calls and bridge upgrades (`externalLink_does_not_establish_statement`)
and pair-context agreement (`pairContextBase_does_not_determine_body`), while
[`FixedTraversalControls`](../IxCCAiur/IxCCAiur/Compression/Refine/Aggr/FixedTraversalControls.lean)
refutes bare range shapes, non-range nodes inside range subtrees, non-adjacent or
inverted ranges, swapped child slots, claim-width mismatches, missing children,
and depth exhaustion.
[`CompiledIxVMFixedAggrE2E`](../IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/CompiledIxVMFixedAggrE2E.lean)
and [`StreamDriverFixedE2E`](../IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/StreamDriverFixedE2E.lean)
connect `FixedVerifiedNode.extract` and `FixedTraversal.extract_tree` to compiled
IxVM `VSet.{u}` leaves (including `checkLinked`-driven routes with zero
`CertifiedBindings23Cert` / `hBound` assumptions) and bound adaptive multi-node
covered sampling failures (`Q² / 2^257`) and covered BLAKE3 collisions
(`Q(Q - 1) / 2^257`) without independence assumptions.
[`CompiledIxVMRecursiveBounds`](../IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/CompiledIxVMRecursiveBounds.lean)
adds quantitative 1-hop (`63.5b` concrete / `61.0b` full-cap) and 8-hop (`62.5b`
concrete / `60.0b` full-cap) single-outer QROM bounds via `Machine.minimum_cover`,
the exact `m = 1` vs `m ≥ 2` dichotomy, and explicit counterexamples
(`classical_blake3_mirror_not_sufficient_for_childKnowledge`,
`conflict_m_bucket_tight_barrier`) isolating the remaining byte-level QROM and
quantum child-knowledge boundaries.

To evaluate the [child-key check](../Scripts/CheckIxvmChildKeys.lean) on Linux,
build `formal-keys`, `Ix.Cert.Aggr.FixedIxvmKey`, the compiled closure manifest
and the two proof modules below. With the two compiled
artifacts in `$vm` and `$fixed`, run from the repository root

```bash
keys=$(mktemp -d)
lake -d IxCCAiur build IxCCAiur.Compression.Refine.Aggr.FixedRangeExecution \
  IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMFixedGate
lake env .lake/build/bin/formal-keys --export "$keys" --ixvm-c "$vm" --aggr-c "$fixed"
lib=.lake/packages/Blake3/.lake/build/lib
lake -d IxCCAiur env lean --load-dynlib="$lib/libBlake3_Blake3.so" \
  --load-dynlib="$lib/libBlake3_Blake3Rust.so" --run Scripts/CheckIxvmChildKeys.lean \
  --fixed "$keys/ixvm-c.rust.key.bin" "$keys/aggregation-c.rust.key.bin"
```

The diagnostic compares both key digests with the embedded pins before
evaluating the key checks at widths 10 and 18. With `--fixed` it checks
the fixed IxVM-C key, prepares the fixed program and checks the generic
aggregation key. It checks the entry and shape functions, controller and batch function bodies and
parameters, the populated digest constants, circuit and lookup tables,
IDs, nodes, transcript words, optional commitment, pin widths, system
reader, budget metadata and shared helpers. `checkProgram_eq`
proves that converting the key bytes with a tail-recursive fold preserves
the program check. Negative controls substitute the generic dispatch, remove
selected helpers, change a digest word, add the field modulus to another
word, change the circuit count and table rows, alter or drop a transcript
word, change the commitment and alter the query count, preprocessing
height, main width and node count.
This diagnostic does not run an accepted proof.
For generic keys the diagnostic checks circuit weights in parallel.
The Lean theorem `parallelCheck_eq` proves equivalence to `checkChildKey`
for every byte string and width.

Omit `--fixed` to test the generic path for both roles. With the current
pins this mode exits unsuccessfully with
`ixvm-c circuit 134: mirror weight 0, pinned weight 1`. It checks that index
first to reproduce the refusal without evaluating every other circuit.
If that comparison passes, both keys still have to pass the full predicate.

**Single outer proof in the typed shared QRO (IX-8).** In
`CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom`, the adversary supplies one outer
attempt. Each narrow recursion hop binds the digests of the preceding key and claim rows
to its public input. These targets can depend on the shared key-generation output,
including the fixed commitment. The leaf claim is for a fixed IxVM digest. The bad event is outer
acceptance for this linked target when the IxVM conclusion is false.

The proof assumes `ChildKnowledge` at each hop. It requires a joint quantum machine
that preserves the joint distribution of the oracle and the parent's output.
The error bounds the probability that the parent accepts, the lenient mirror holds,
and the extracted child fails its acceptance check. It includes hash binding and the change from in-circuit
BLAKE3 to the typed oracle.

`CompiledIxVMRecursiveQrom.public_decoder` in `CompiledIxVMRecursiveDecode.lean` uses the measured
parent output and public key-generation result, preserving the parent distribution
without further oracle queries. The proof uses classical choice and gives no runtime
bound. Its error is bounded by the sum of two event probabilities.

* `NoChild` means that no child accepts under the shared oracle even though the
  parent accepts and the mirror holds. Every extractor incurs at least this loss
  (`ChildKnowledge.noChild_le`).
* `Ambiguous` means a child exists, but no single child works across all relevant
  oracles that produce the same public observation. This term suffices for the
  measured-output decoder. Other extractors may use additional queries.

`UniformChain.step_of_public` composes these bounds. Neither probability has a
numerical bound for the deployed verifier, so the recursive claim remains conditional.

[CompiledIxVMRecursiveChoice.lean](../IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/CompiledIxVMRecursiveChoice.lean)
chooses a decoder from a finite set of alternatives for each public
observation. Let `m` be the smallest uniform number of alternatives that
cover all feasible cases. With missing-child probability at most `δ` and
ambiguity probability at most `ε`, the per-hop bound improves to
`δ + (1 − 1/m) ε`. With only the missing-child bound, it is
`1 − (1 − δ)/m`. This can approach one. The decoder makes no further
oracle queries, but the proof gives no efficient algorithm or numerical
security level for a deployed single outer proof.

For eight hops with the degree guard `BatchLogDegLE 23`,
`single_outer_ixvm_qrom_eight` in `CompiledIxVMRecursiveLevel.lean` bounds the error by
`(63/64) · n² / 2^125 + 8δ`. Here `n ≤ 2^64` bounds each of nine query totals,
including the machine's accumulated extraction queries, verifier queries and key
generation charges. Each extraction error is at most `δ`. At `n² ≤ 2^125`
(a 62.5-bit query ceiling), the bound is below one if `δ < 1/512`
(`eight_hop_sub_one`). This is conditional on the knowledge assumption and the model
guards. The byte transcript, encoding, domain separation and challenge sampling in
`ix verify` still lack a reduction under superposition queries.

Classical ROM recursive hops remain conditional on `ChildKnowledgeAfter` (§3a).
Discharging the lenient mirror into CertiFRI's `Pinned.verifyBatchBytesPinned` retains
`SampleBound 64` / `SampleBound 256`, `verifyBatchBytesPinnedWeak`, and `< 2^40`
stream buffer bounds (§8, [deployed-verifier-gaps.md](deployed-verifier-gaps.md)).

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
| C3 | That execution is a tree of the 19 shapes, with the child proofs each node verified (`AcceptedAggrTree`) | The `aggregated_root_*` results require a supplied tree. The whole-batch extraction result above constructs a checked tree from local executions and graph checks. General extraction including ranges and external proofs remains open. |
| C4 | Each in-circuit verification is a run of the Lean verifier on the child's bytes, with the circuit's BLAKE3 evaluations as answers, up to a BLAKE3 collision among the run's own inputs | Proved from `RecursionExecutionRefines` (`recursion_obs_refines_verifyBatch`). Deriving that witness from every accepting run of the deployed circuit is false: the circuit accepts children `verifyBatchBytes` rejects (§6c, `docs/deployed-verifier-gaps.md`). |
| C5 | A child accepted by the in-circuit verifier is a child whose statement holds | Rests on the recursive-composition assumption (§3a). Composed in `ix_aggregation_consumer_sound_pcd_tight` (depth one) and `ix_aggregation_consumer_sound_pcd_depth` (any depth), §6c. |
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
for an adversary class. The knowledge form also imposes deterministic constraints.

* soundness form, `ChildSoundAfter setup R Class Holds κ`: Pr[root accepted ∧ its extracted
  witness valid ∧ some child that witness carries has a false statement] ≤ `κ Q`;
* knowledge form, `ChildKnowledgeAfter setup R Class Leaf Holds Witnessed κ`: per adversary of
  the class, an extractor (non-black-box) whose valid leaves hold and whose valid inner nodes are
  witnessed by executions carrying their children, with error `κ k Q` at level `k`.
  For **every** log `l` and node `n` such that `Accepts R.verifier l n` and
  `R.Good l n`, the extractor must mark the node valid and agree with
  `R.children l n`. This clause has no error allowance. A node satisfying only
  `Good` creates no such obligation. `soundBoolSystem_childKnowledge` exhibits a
  system satisfying the clause. `not_childKnowledge_acceptAll_badLeaf` rules out
  a verifier that accepts a bad Good leaf, for every error budget.

For a fixed hash, "no adversary outputs an accepting proof of a false statement" is false: such a
proof exists by counting, and the adversary that has one built in outputs it with probability
one. The class (`AdversaryClass`) is what excludes those adversaries (uniform, efficient, closed
under composition with the root's extractor and lazy simulation of the oracle); `κ` is an
abstract error, not a formula. Controls: `childSound_of_forall` (the soundness form holds with
`κ = 0` when every child of every valid witness holds), `not_childSound_acceptAll` (it fails at
`κ = 0` for a verifier that accepts everything and a valid witness with a false child, against
all adversaries), and monotonicity in `κ` and in the class.

**Composition needs extractor classes.** Where a crossing's extracted witness feeds the next
crossing (the compression chain of §11a), the next crossing's adversary runs the previous
extractor. An earlier formulation asked the next class to contain the composition with *every*
function `E`. Constant functions included, that forces the class to contain an adversary with a
fixed output, and for a fixed hash an accepted false statement exists by counting. Together with
an error below `1` the hypotheses were then unsatisfiable
(`RecursionChain.not_leaf_closure_all_extractors`, `ChainModels.not_closure_all_extractors_43_bn254`):
the theorems built on them were vacuous. The assumptions now carry an extractor class
(`Ix.Cert.Crypto.KnowledgeSoundWith K 𝒜 ℰ ε`: every adversary of `𝒜` has an extractor `E` with
`ℰ A E` and error `ε`; intended reading of `ℰ A`: algorithms efficient given `A`). The closures
ask only `∀ A E, 𝒜 A → ℰ A E → 𝒜' (A followed by E)`. Each composed adversary is defined as `A`
followed by the previous crossings' extractors and a fixed post-processing. None of them picks a
witness by `Classical.choice`.

**What these assumptions mean for real adversaries.** Each class is abstract. For a fixed hash the
class of all small circuits contains an adversary with an accepted false proof built in, so no
assumption here holds for "all adversaries of size `t`". The intended class consists of the
adversaries someone can actually write down: uniform, efficient adversaries in the
human-ignorance sense (Rogaway). Lean cannot define it. The consistency controls exhibit classes
for which all hypotheses hold jointly. Those classes contain only adversaries whose runs are
honest, so they show the hypotheses are not contradictory, not that they cover a cheating
adversary. That the intended class satisfies them is exactly the heuristic.

The deployed-system heuristic sits outside every theorem: keyed BLAKE3 instantiates the
random-oracle gates of the circuit, the Fiat–Shamir heuristic applied to a hash used inside a
proved circuit. No Lean Prop captures it; `ChildSoundAfter` and `ChildKnowledgeAfter` state its
consequence for the deployed verifier.

## 4. A refuted shape: in-circuit hash evaluations as oracle queries

An earlier formulation composed recursion under the hypothesis `InCircuitHashesAreOracleQueries`
(the hash evaluations a valid witness's circuit used to verify its children are the oracle's
logged answers, up to an error `δ`); the theorems stated under it were removed as vacuous, since
the hypothesis fails for a circuit that evaluates keyed BLAKE3 (an honest prover's child tables
are not oracle answers, so `δ Q ≈ 1`). The negative result that remains is
`Ix.Cert.Aggr.Recursion.not_inCircuitHashesAreOracleQueries`: a circuit table holding a value the
oracle was not asked for forces `δ 0 ≥ 1`. The definition stays only as the shape that result
refutes.

## 5. The root's knowledge error

`Ix.Cert.Aggr.Recursion.prob_root_not_good_le_after`: if a verifier is knowledge-sound after the
key generation `setup` (at most `NS` queries) with error `κ` (`KnowledgeSoundAfter`, the shape
of CertiFRI's keyed statements), then for every adversary that runs after `setup`, reads its result
and makes at most `Q` queries, Pr[root accepted ∧ its extracted witness invalid] ≤
`κ (NS + (Q + N))`, `N` the verifier's query bound (`rootKnowledgeAfter_of_knowledgeSoundAfter`
states it as `RootKnowledgeAfter`). For the two-key verifier of the tree (the aggregation key
`kA`, generated first, and the IxVM key `kV`, generated second), CertiFRI's keyed theorem for
`kA` and its two-key theorem for `kV` give the knowledge-soundness instance
(`RecursionPinned.ix_knowledgeSoundAfter`, `TwoKeyKnowledgeBound`) with error
`Q ↦ ∑ i, twoKeyErr i (NS + (Q + N))`; this is the root term of the loose headlines of §6c.

## 6. The deployed keys

The deployed aggregation and IxVM keys are byte strings `vkA`, `vkV` with fixed traces `TA`, `TV`.
Their key hypotheses are that each byte string decodes (`decodeKey vk = some k`) and passes
CertiFRI's imported-key checker `(aiurProfile k).keyChecksPinnedImported .binary vk T false true`
(the `plain` flag adds `Admissible.constraintsPlainOk` of the key's system, which the base-field
leaf statement needs). From these `deployed_family` derives the stage-1 pinning flag (the decoded
key has a pinned system `sys`), `keyWith k d₀ = k` at the root `d₀ = FixedKeygen.fixedRoot sys T`
the key commits to (`VerifyBytesPinnedImported.keyWith_eq_self`), the family checker
`Profile.keyChecksPinned .binary k T false true`, and the template's pinned system
`sys.withFixedCommit default` (`VerifyBytesPinnedImported.toPinnedSystem_keyWith`,
`VerifyBytesPinnedKeyed.keyWith_check`); `checked_hyps` turns the family checker into every
hypothesis of CertiFRI's keyed theorems. Key generation against keyed BLAKE3 returns the deployed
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

The statement of an IxVM leaf is `LeafHolds kV sysV TV n`:
`BatchStatementHoldsFieldPlainBase starkModel sysV TV Goldilocks.toZMod (aiurProfile kV).bounds pre`
at the leaf's decoded preamble `pre`: there are stage-1 tuples and tables over the base field
`Goldilocks` for them whose fixed columns are the fixed traces, every constraint vanishes on every
row of every table in `ZMod p`, and the lookup messages balance in the field against the claims.
This is the statement `Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_imported_field_base_tight`
concludes for one proof (`Ix/Cert/IxVMBridge/Imported.lean`), the form the IxVM bridge consumes.
`RecursionAudit` pins the definition (`LeafHolds … = BatchStatementHoldsFieldPlainBase …` by
`rfl`).

The Ix-level tree theorems stated earlier for these keys under `InCircuitHashesAreOracleQueries`,
`AggregateSourceRefines` and `RecursionSourceSound` were removed as vacuous (§4, §10).

## 6b. The IxVM consumer statement at every leaf

The consumer statement is pushed through the IxVM bridge (`Ix.Cert.IxVMBridge.consumer_of_fieldPlainBase`,
`consumer2_of_fieldPlainBase`, with `IxVM.Refinement.Endpoint.circuitComposed` for the two-run
circuit statement). `ConsumerFails kA kV idx children n₀ d` (`Ix.Cert.Aggr.RecursionConsumer`) is
the disjunction of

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
the tree; the event covers every leaf and every pair of leaves at once, so the bounds of §6c have
no factor for the number of leaves or of pairs. The leaves must lie below the root (paths
`p ≠ []`).

**Where the facts come from.** `consumer_of_fieldPlainBase` needs, besides the base-field
statement, the message policy and the row bound (`batchPolicyOk`), the trace heights,
two-adicity, the lookup-row budget, and the claims; `LeafFacts` collects them. In the headlines of
§6c they are part of the child's statement `VmChildStatement`, so no verifier acceptance of the
child is assumed; `leafFacts_of_accepted` derives them from the pinned byte-level verifier's
acceptance, the batch policy and the base-field statement where a child passes those checks.

| Hypothesis | Kind |
|---|---|
| `decodeKey vkA = some kA`, `decodeKey vkV = some kV` | Runnable check: `decodeKey`, run by `verifyBatchBytes` and `ixVerifyAccepts` |
| `keyChecksPinnedImported .binary vk T false true` for both keys | Runnable check: implied by `ixVerifyAccepts` with `FixedTables.programKeyCheck` (`keyChecksPinnedImported_of_ixVerify`) |
| `kA.toPinnedSystem = some sysA`, `kV.toPinnedSystem = some sysV` | Runnable check: `Key.toPinnedSystem`, evaluated by `keyOk` |
| `L : IxVMLink kV sysV TV idx` | Named link of the bridge; `ixvmLink_formalKey` builds it for the Lean-computed IxVM key from `RootFacts` (root-message facts of `verify_claim`), which are being proved on `sb/ixcc-bridge` |

### From field balance to a source execution (variable-arity lookups)

The deployed keys group circuits: a lookup's function index is selected by columns, and one
leading tag (`CALL`, `ROM`, `MEMSEG`) is used at many arities. They fail CertiFRI's fixed-arity
channel check (`balanceKeyOk`, `statementOk`), so CertiFRI gives no integer multiset balance
for them. The bridge does not use one. Its chain, for IxVM (`consumer_of_fieldPlainBase`) and
for every `ProgramLink`, i.e. the aggregation and verifier programs (`consumerOf_fieldPlainBase`):

1. **STARK statement to field balance (proved in CertiFRI).** The last conjunct of
   `FieldWitnessPlain` in `BatchStatementHoldsFieldPlainBase` is `Balanced` of the lookup items,
   claims and batch messages, over all shards, in `Fp3`. `Balanced` is a statement about the
   formal fingerprint polynomials `fpPoly args = ∑ args_i X^i`: for every such polynomial the
   multiplicities of the items with that polynomial sum to zero in the field. Two messages have
   the same polynomial exactly when they agree after their trailing zeros are dropped, whatever
   their lengths. The probability that the lookup check passes at the drawn challenges `β, γ`
   while the items are not `Balanced` is charged inside CertiFRI's bound
   (`fractionLE_balPoly_beta`, `fractionLE_balPoly_gamma` with `L = lenBound`, the largest
   message length of the batch; per round at most `(3/4)/2^128` with the lookup rounds,
   `roundErrJB_le_128`). No collision term is charged in the bridge, and none is needed: the
   remaining steps are deterministic. The sender weight bound of the statement is not used.
2. **Field balance to a trimmed ledger over `Fp` (proved).** `trimmed_ledger_zero_of_balanced`
   (`Ix/Cert/MultiStark/GraphAirBridge.lean`, through `fpPoly_map_eq_iff_trimZeros`): the
   `Fp`-valued ledger of messages, with trailing zeros dropped, is zero.
   `loweredSystemSatisfiedSharded_of_fieldPlainBase` (`Ix/Cert/IxVMBridge/Adapt.lean`) applies it
   after `KeyGraphSem` identifies the key's lookup messages with those of the lowered Aiur system
   (`stage1Items_perm`), giving `LoweredSystemSatisfiedSharded` with the batch messages as
   boundary ledger. `msgLedger_eq_memsegPreambleLedger` and `msgLedger_boundaryOk`
   (`Messages.lean`) read that ledger as `MEMSEG` closure intervals from `messagesOk`.
3. **Trimmed ledger to message-level facts (proved).** `checkMemo_of_fnRows_balanced`
   (`Ix/Cert/IxVMBridge/ShardedCheckMemo.lean`), inside
   `lowerFullSystem_satisfied_implies_checkMemo_sharded`, shows that every message the root or an
   active row requires is the conclusion of some active row. The encoding is injective up to
   trailing zeros on the messages it compares: the tags `CALL`, `ROM`, `MEMSEG` are distinct
   nonzero field elements (`SmallCast` of Goldilocks below `2^63`); position 1 holds the callable
   number (`encode_getD_one`) or the ROM width (`encodeRom_getD_one`); callable numbers of the
   channels are distinct and below `2^63` (`Shaped.ids`, `Shaped.idBound`), so equal positions give
   equal channels; one channel has one message shape (`Shaped.calls`, `maps`, `rootChip`,
   `rootMaps`), so equal channels give equal lengths (`encode_length`), and equal lengths remove
   the trailing-zero ambiguity (`trimZeros_inj_of_length`, `encode_inj`). Column-selected tags of
   grouped circuits are covered by `FnRow.trim_ledger_apply`: on a row whose selector picks a
   member, the evaluated lookup is that member's encoded message, padded with zeros. Counting:
   pushes are `0` or `1` (`pushVals_bits`, from `checkChipEnables`) and there are fewer than
   `2^63 < p` of them (the lookup-row budget), so a required message has a nonzero push sum
   (`zero_one_sum`) and hence a receiving row with a nonzero multiplicity
   (`active_of_recvVal_ne_zero`). Only this coverage is derived. Exact cancellation of the trace
   multiplicities is neither derived nor needed: the memo checker recomputes its weights
   (`Balance.weigh`, `weigh_balanced`). ROM validity uses the same ledger with per-width counts
   below `p` (`extractWidthROMSharded_valid_segmented_zmod`).
4. **Message facts to memo derivation (proved).** The step above concludes
   `plan.checkMemo rom root rows = .ok ()` with a valid ROM.
5. **Memo derivation to source execution (proved, per program).** `CircuitSound` /
   `CircuitSoundOf` turns `checkMemo` into an observed derivation of the entry
   (`consumer_of_fieldPlainBase`, `consumerOf_fieldPlainBase`).

| Condition | Status |
|---|---|
| `Balanced` (field balance of fingerprint polynomials) and its challenge error | Proved in CertiFRI; part of `BatchStatementHoldsFieldPlainBase` and its bound |
| `Shaped.check` (one shape per channel, injective callable numbers below `2^63`) | Runnable check: `shapedCheckFast` in `rootChecksB` (IxVM) and `rootChecksOfB` (aggregation, verifier); `root-checks ixvm/aggregation/verifier` evaluates them to `true` |
| `checkChipEnables`, distinct circuit names, ROM widths, memory widths, `KeyGraphSem`, `FixedTableSem` | From the key computation `formalKeyOfCert` / `formalKeyOfCertOf` succeeding, with key-parity byte equality to the deployed key |
| `messagesOk`, `batchRowsOk`, trace heights, two-adicity, lookup-row budget | Verifier checks (`batchPolicyOk`, `LeafFacts`) |
| Root claim equal to the encoded root up to trailing zeros (`rootEncode`) | Proved from the root checks (`rootFacts_of_checks`) |

The runnable checks are evaluated by compiled Lean, which is in the trusted base. No step
assumes one arity per tag of the key. The outer lowering (`OuterConsumer.lean`) calls the same
two lemmas, with no batch messages and an unsegmented ROM, and takes its root facts from
`rootChecksOfB` of the verifier's certificate.

**The hiding outer hop.** Its STARK statement is CertiFRI's
`OneShardStatementHoldsFieldPlainFixedBaseZk` (`Exec/Stark/PlainBaseZk.lean:250`), the
conclusion of `verifyCompactZkBytes_soundness_v6zk_imported_plain_field_base_preset_sq_checked`
(`P3/ZkKeyChecksCompact.lean:113`), which Ix restates as `OuterZkSoundImported` and uses in
`outerVerify_zk_sound` (`Ix/Cert/MultiStark/OuterZkSound.lean:29`, `:68`). Covered by CertiFRI:
one header; a tuple `V` of base-field polynomials of degree at most `2^(k+1)` (the coefficients
beyond `2^k` are the hiding randomness); base-field tables `t i` equal to `V`'s stage-1
coordinates on the trace domain (`StageOneTablesZk`, `:197`), with the fixed traces as fixed
columns (`FixedTablesZk`, `:213`) and every zero vanishing in `ZMod p` on `tableRowZk`, which has
the same fields as `tableRow`; and `Balanced` of the claims, the batch messages and the lookup
messages of `V`'s stage-1 projection evaluated on the trace domain (`FieldWitnessZk`,
`Exec/Stark/StatementFieldZk.lean:330`), so the blinding coefficients do not enter the
messages. Whatever the hiding verifier publishes about the lookup sums is consumed inside
CertiFRI; the conclusion has the same `Balanced` as the non-hiding one, and
`FieldWitnessZk.balanced` (`:502`, through `batchItemsJ_oneShardTuple`,
`Exec/Stark/OneShardStatement.lean:212`) restates it on the batch-indexed family
`oneShardTuple`. Steps 2 to 5 therefore apply to its content unchanged:
`trimmed_ledger_zero_of_balanced` takes any `Balanced` list, and the memo lemma
(`lowerFullSystem_satisfied_implies_checkMemo_sharded`) takes `LoweredSystemSatisfiedSharded`.
`loweredSystemSatisfiedSharded_of_fieldPlainBase` itself does not apply: it takes
`BatchStatementHoldsFieldPlainBase`, whose degree conjunct (`≤ 2^k`) a hiding tuple does not
meet and whose tables are indexed by `(shard, header, (circuit, position))` rather than by
`Fin (activeIndices hdr.active).length`. Its hiding counterpart is proved in
`Ix/Cert/IxVMBridge/AdaptZk.lean` (proved):

```lean
theorem loweredSystemSatisfiedSharded_of_fieldPlainFixedBaseZk
    {sys : CertiFri.Stark.System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {B : BatchBounds} {pre : BatchPreamble Goldilocks Digest}
    {source : Aiur.Circuit.System Fp} {id : String → Except String Nat}
    (callableId : String → Nat) (plan : Grouping.Plan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (segmented : Bool) (extDegree : Nat) (romLayout : RomLayout)
    (root : Aiur.Circuit.Message Fp)
    (hsem : KeyGraphSem sys (lowerFullSystem callableId plan fixedMaps romWidths logBlowup
      segmented extDegree romLayout))
    (hfix : FixedTableSem sys T source callableId (lowerPlanFunctionsOrdered callableId plan).length
      (lowerFixedTables (F := Fp) fixedMaps logBlowup))
    (hheights : ∀ q ∈ shardPairs pre, (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
       2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    {claim : List Fp} (hclaims : batchClaimsFp pre = [claim])
    (htrim : trimZeros claim = trimZeros (encode callableId root))
    (henables : ∀ c ∈ allChips plan, checkChipEnables c = true)
    (hboundary : ∀ t, msgLedger pre t ≠ 0 → t.head? = some (memsegTag : Fp))
    (h : OneShardStatementHoldsFieldPlainFixedBaseZk GoldilocksExt3.starkModel sys T
      Goldilocks.toZMod B pre) :
    ∃ t, LoweredSystemSatisfiedSharded callableId plan fixedMaps romWidths logBlowup segmented
      extDegree romLayout root (msgLedger pre)
      (shardTraces sys pre t (lowerFullSystem callableId plan fixedMaps romWidths logBlowup
        segmented extDegree romLayout).length)
```

`loweredSystemSatisfiedSharded_of_tables` (same file) states the non-hiding adapter's argument
with only what it uses: stage-1 tuples `w`, base-field tables `t` per pair of `shardPairs`, their
agreement on the trace domain, fixed columns, vanishing zeros, and `Balanced`; no degree bound.
The hiding lemma instantiates it at the tables re-indexed by `oneShardTables`
(`t' q = t ⟨q.2.2.2, _⟩` on the active positions), the tuples
`w = fun h p => projTuple1 _ (oneShardTuple sys hdr V h p)` (`oneShardTuple_pair`), the pairs of
one header (`mem_shardPairs_of_one`), and balance from `FieldWitnessZk.balanced`; `tableRowZk` is
`tableRow` by definition. Two obligations remain with the wide-outer path (`OuterConsumer.lean`): `KeyGraphSem` and
`FixedTableSem` for the wide hiding key's system (its lowering sets the tables' lookup group size to 1
and retunes the quotient degree), and a wide `OuterZkConsumer`. On the `LeanTiling2V1`
narrow outer path, Release `0.5.0` closes the hiding outer hop constructively through
`OuterTiling2Link` / `OuterTiling2Sound` (`outerVerify_zk_tiling2{Single,Mixed}_obs_sound_*` and
`outerTiling2Mixed_evalFn_of_fieldPlainFixedBaseZk`), `OuterTiling2Key`
(`outerZkTiling2ShrinkerVkPreimage`, `outerTiling2ShrinkerVkPreimage_ne_zk`), and
`StarkShrinkNarrow{,CompressWrap,FixedHop}Refines`, composed end-to-end in `CompiledIxVMOuterE2E`,
`ConstructiveMultiHopAllShapesE2E`, `FrontendMultiHopE2E`, and `CompressWrapMultiHopE2E`.

## 6c. One aggregation step under the recursive-composition assumption (the headline)

`Ix.Cert.Aggr.RecursionPcdIx.ix_aggregation_consumer_sound_pcd`: for the deployed keys, the checks
of §6b, the IxVM link `L` and the
soundness form `ChildSoundAfter (twoKeySetup …) R Class (VmChildStatement kA kV sysV TV idx) κ`,
for every adversary of the class that runs after the key generation and makes at most `Q`
queries:

```
Pr[root accepted ∧ ConsumerFails kA kV idx R.children root 1]
  ≤ ∑ i, twoKeyErr i (NS + ((NS + (Q + N)) + N)) + κ Q
```

`ConsumerFails … 1` is the event of §6b restricted to the children of the root: some IxVM child
with `ClaimsFor idx dd` and `¬ ConsumerHolds dd`, or some `binding` child and typing child with
`¬ Consumer2 dA dB`. The first term is CertiFRI's knowledge error of the root (proved in the
random-oracle model; `rootKnowledgeAfter_of_knowledgeSoundAfter` from `ix_knowledgeSoundAfter`,
§5). `κ` is the assumed soundness error of the IxVM verifier instantiated with keyed BLAKE3.
There is no node factor. `ix_aggregation_consumer_sound_pcd_formal` is the same statement for the Lean-computed IxVM key, with the link from runnable checks
(`ixvmLink_formalKey_of_checks`) and the entry index `FormalKey.entryIndex`.

**The child predicate is a statement, not an acceptance.** `VmChildStatement kA kV sysV TV idx c`
says: for every claim `verify_claim(d)` the child's claims bytes carry, the preamble CertiFRI's
decoder reads from the child's proof bytes satisfies `LeafFacts` (the base-field statement, Ix's
message policy and row bound, trace heights, two-adicity, the lookup-row budget, and that claim as
the batch's only claim). The consumer statement follows from it alone
(`not_consumerFails_of_statements`), so the headline has no hypothesis that the circuit's child
verification is CertiFRI's verifier. Statements that routed the facts besides the base-field
statement through CertiFRI acceptance of each child were removed as vacuous: the deployed circuit
accepts children CertiFRI rejects (`docs/deployed-verifier-gaps.md`: the quotient-domain bound of
`shapeOk` is reachable by an honest proof with a very large trace). The heuristic
`ChildSoundAfter … κ` asserts, about the verifier the circuit runs, that children of a valid
aggregation witness have their statements. Where a child also passes the runnable checks, the runtime facts follow from the
circuit's acceptance deterministically, and the heuristic's content reduces to the base-field
statement: `WireBridge.NativeRootConsumer.vmChildStatement_of_runnable` (from
`MirrorRunnableFull`) and `vmChildStatement_of_strict` (from the strict entry
`verifyRootBytesStrict`).

Where strict acceptance holds, `vmChildStatement_of_accepted` derives the leaf
facts from key checks, acceptance, `batchPolicyOk` and the base-field claim
`VmChildHolds`. The policy check remains explicit. The deployed-key constructor
`ixChildKnowledge_of_accepted_policy` requires the batch policy on accepted
Good IxVM nodes, witnessing on accepted Good aggregation nodes and closure
under children. It does not prove these properties for arbitrary verifier outputs.

**Which children.** `ChildArgsDecode preparedA dec childrenOf` (open named Prop, `RecursionIx`)
states that on every accepting `ix_aggr` execution, `childrenOf cs` is, in call order, the list
`dec cs i` over the child-check calls (`Aggregation::aggr_verify_child`) of `cs`. Controls:
`not_childArgsDecode_of_ne` (any other list, including an unrelated one of the right length,
violates it on an accepting execution) and `not_childArgsDecode_nil` (`fun _ => []` violates it
whenever an execution makes a child-check call); the count lemma
`length_childrenOf_of_childArgsDecode` is derived only. What is missing: the decoder `dec` of a
call's bytes is quantified, not defined. The source semantics (`ObsFn`) records each call's name,
arguments and entry heap but not `hint` results, which are how the program reads its IO channels;
key and claims bytes appear as `Bytes::Stream` arguments of `read_system` / `read_claims` (a stream
decoder of the heap is needed), and proof bytes never appear (`read_batch` reads channel 0 through
hints and passes only the parsed batch on). Until a source semantics records hint values with
their channel, or the inverse of `read_batch` on the pinned wire format is defined, the children
are pinned relative to `dec` only.

**Children by kind (restated headlines).** The statements above take the children of an execution
to be the byte strings its child checks consume. The deployed aggregator (19 shapes) has children
no single child check consumes, and one child check whose key is pinned by no digest:

* `vm`: an IxVM batch verified whole by one child check (`aggr_load_sys(0)`, key hash `dV`);
* `range`: an IxVM batch verified piecewise by a range tree (shapes `10`–`12`): the range root
  reads the key and preamble and makes the batch-level checks, the range leaves below it verify
  the shard proofs, the joins add adjacent residuals (`RangeAccepted`). Its node is the assembled
  batch (`rangeAssembledNode`: key bytes, claims of the preamble's headers, canonical encoding of
  the preamble with the leaves' shard proofs);
* `aggr`: a recursive aggregation proof (`aggr_load_sys(1)`, key hash `dA`);
* `external`: the external proof of shape `17`, checked by the security envelope, the BLAKE3
  address of its key bytes equal to the `vkDigest` of the node's output statement, and the core
  (`ExternalAccepted`).

`WireBridge.AggrChildren` (in `IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/AggrChildren.lean`) defines the kinds
(`AggrChild`), what the circuit checks of each (`AggrChildAccepted`), the one notion of an accepted
IxVM batch, whole or range-assembled (`VmBatchAccepted`, `VmBatchNodeAccepted`), and `vmBatches`.
`Refine.EndToEnd.aggrChildrenDec` (`Refine/EndToEnd/Children.lean`) reads the children by kind off the
recorded calls (built on `Refine.Aggr.childDec`), and `Refine.EndToEnd.execChildrenDec` is the relation
of the calls to the nodes of the children. The restated headlines take that relation as a
parameter and no `ChildArgsDecode`:

* `Ix.Cert.Aggr.RecursionPcdKinds` (`Ix/Cert/Aggr/RecursionPcdKinds.lean`):
  `AggregateExecutionRel preparedA isAggr R argsOf execChildren` (the calls relate to the
  children by `execChildren`; a decoder's `AggregateExecution` is the instance at `execOf`,
  `aggregateExecutionRel_of_aggregateExecution`),
  `ix_aggregation_consumer_sound_pcd_by_kind`, `_formal_by_kind`, `_tight_by_kind`,
  `_formal_tight_by_kind`, `_of_tight_by_kind`, and the knowledge form `AggrWitnessedRel`,
  `ix_consumer_depth_le_by_kind`, `ix_consumer_one_le_by_kind`,
  `ix_aggregation_consumer_sound_pcd_depth_by_kind`. Inner range nodes (shapes `10`, `11`) are
  aggregation nodes and fall under the knowledge form like every recursive child; the
  range-assembled batch is an IxVM node (a leaf) and carries `VmChildStatement`. In the depth-one
  soundness form the assembled batch's acceptance includes shard proofs verified below the root's
  recursive child, so for range trees the depth form is the faithful one.
* `WireBridge.NativeRootConsumer.ix_aggregation_consumer_sound_pcd_tight_by_kind`
  (`Refine/EndToEnd/NativeRootConsumerV2.lean`): the native-root headline at the deployed keys, with
  the content of the heuristic on runnable children of both kinds
  (`vmChildStatement_of_runnable_batch`, under `RangeAssembly`).

**Per-shape coverage.** "Leaf heuristic" is `ChildSoundAfter`/`ChildKnowledgeAfter` with
`VmChildStatement` (native root) or `KnowledgeSoundAgainst (ksLeaf … (VmBatchNodeAccepted dV dA))`
(pipeline); "knowledge form" is the recursive-composition assumption for inner aggregation
nodes. A child check is `aggr_load_sys(kind)` (key hash `dV` for kind `0`, `dA` otherwise, then
`read_system`), `aggr_verify_child` (claims, `verify_batch_at`) and `aggr_only_claim`.

| Shape | Function | Children (kind) | What the circuit checks of them | Status |
|---|---|---|---|---|
| 0, 1 | `aggr_wrap(kind)` | one: `vm` (kind 0) or `aggr` (kind 1) | child check; one claim of 10 (IxVM, `verify_idx`) or 18 words (aggregation, `aggr_idx`, allowed digest); claim digest = output | `vm`: leaf heuristic; `aggr`: knowledge form |
| 2–5 | `aggr_pair` | two, `vm` or `aggr` by the shape's kinds | two child checks; fold, cross-discharge, axiom merge | as 0, 1 |
| 6–9 | `aggr_pair_structural` | two, `vm` or `aggr` | two child checks; structural Merkle paths, axiom merge | as 0, 1 |
| 10 | `aggr_range_leaf` | none; holds the shard proofs `[lo, hi)` of an IxVM batch | key hash `dV`; preamble hash = statement's batch digest; batch challenges; `verify_shard` per shard; residual sum | piece of a `range` batch (a leaf of `RangeAccepted`); as a node: knowledge form |
| 11 | `aggr_range_join` | two `aggr` (range statements) | two child checks (kind 1); same batch, adjacent, residuals add | knowledge form; the tiling is part of `RangeAccepted` |
| 12 | `aggr_range_root` | one `aggr` (range `[0, k)`) and one `range` batch | child check (kind 1); key hash `dV`; preamble hash `d`; shard count, batch bounds, row budget, closure pairs and widths, balance, one 10-word `verify_claim` claim = output | `range`: leaf heuristic over `VmBatchNodeAccepted`; `aggr`: knowledge form |
| 13, 14 | `aggr_discharge_binding` | two: `vm`/`aggr` by kind, then a `vm` binding batch | two child checks; context and binding equalities | as 0, 1 |
| 15 | `aggr_cross_binding` | two `aggr` | two child checks; literal class, structural join | knowledge form |
| 16 | `aggr_catalog_join` | two `aggr` | two child checks; catalog union | knowledge form |
| 17 | `aggr_dynamic_link` | one `external`, optionally a bridge certificate (`vm`/`aggr`) | external: security envelope, BLAKE3 address of key bytes = `vkDigest` of the output statement, core (`ExternalAccepted`); bridge: child check | `external`: the operator pins the input/output split and supplies the semantics. The CLI checks total width against literal CALL lookups for the allowlisted entry. There is no statement about the key's meaning; its digest is exposed in the output statement and the root statement's consumer is responsible for it. Bridge: as 0, 1 |
| 18 | `aggr_discharge_eval` | two, `vm`/`aggr` by the auxiliary kinds | two child checks; eval removal, axiom merge | as 0, 1 |

That the circuit's checks are what `AggrChildAccepted` states is the refinement fact
`Refine.EndToEnd.AggrExecH2` (a named hypothesis; `aggrExecH2_uniform` derives from it the conclusion of
`Refine.Aggr.ix_aggr_children_accepted`, so it adds to `Refine.Aggr.IxAggrGood` the kind-faithful
key digest and the envelope and address binding of shape `17`). The whole acceptance of a range
batch is `WireBridge.AggrChildren.RangeAssembly` (a named hypothesis used only for
`vmChildStatement_of_runnable_batch`; `Refine.Range.range_assembly` proves the corresponding
statement over its own node records up to a BLAKE3 collision and well-formedness). Controls:
`AggrChildren.range_event_new_not_old` (a range-assembled batch with a false statement is in the
event over `vmBatches`, not in the event over the byte-node children),
`RunChain.not_forall_childAcceptedInCircuit_external` (shape `17` refutes the uniform child
statement), `AggrChildren.ksLeafV_honest`, `not_ksLeafV_all_range` (refuted by one accepted
false range batch), `leafV_hypotheses_honest`. Locks: `Refine/EndToEnd/Audit.lean`.

### The tight root error (the headline)

`Ix.Cert.Aggr.RecursionPcdIxTight.ix_aggregation_consumer_sound_pcd_tight` (and `_formal_tight`)
adds to the hypotheses above a transcript-load bound per key, `LoadBounded (twoKeyLoad …) W`: on
every pair of roots the adversary's transcript hashes carry at most `W true` words at cap
`S_A + 1` and `W false` words at cap `S_V + 1` (`QueryCost (transcriptLoad .v6Batch (S + 1)) W`).
For every adversary of `Class` that is load-bounded at `W`:

```
Pr[root accepted ∧ ConsumerFails kA kV idx R.children root 1]
  ≤ ∑ i, twoKeyTightErr i NS N Q W + κ Q
```

Key `i` is charged CertiFRI's simultaneous tight bound
(`verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tight`) applied to
the root experiment itself (`RecursionPinnedTight.twoKey_rootKnowledge_tight`), with
`Qc = (NS + Q) + N` queries and load `Wc_i = NS (S_i + 1) + W i + N (S_i + 1)`.
CertiFRI's simultaneous-extraction theorem fixes one binary profile, key template, system and
fixed trace, and counts a verification only when its whole transcript is in the final log. The
tight root term uses it per key at the root only, and it is not a bound for a heterogeneous tree.

```
simBound = (5 Qc + SQ_i) / 2^128 + 3 (Wc_i + 9 Qc + SQ_i + NT_i)^2 / 2^257
         + hybridLossCost (Wc_i + 9 Qc) Qc
```

The root event (accepted, extracted witness invalid for key `i`) is one event of the final log
(`LogInvalidAccepted`), so no reduction reruns the key generation and each key is charged
`(NS + Q) + N` queries, not the `NS + ((NS + (Q + N)) + N)` of the loose form. Every adversary with
at most `Q` queries is load-bounded at `W i = Q (S_i + 1)` (`loadBounded_twoKeyLoad`, the
non-vacuity of the class), and at that load each key's term is at most its `twoKeyErr` term
(`keyTightErr_le_keyedBound`, through CertiFRI's `tightBound_le_c`): the loose headline
`ix_aggregation_consumer_sound_pcd` follows (`ix_aggregation_consumer_sound_pcd_of_tight`,
`_formal_of_tight`).

**Bits of the proved root term.** With `NS, N, NT_i, SQ_i ≤ 2^50`, `S_i ≤ 2^20` and
`W_i ≤ 2^88` (or the worst case `W_i = Q (S_i + 1)`), the linear term `10 Q / 2^128` dominates and
`-log2` of the root term is

| `Q` | `-log2(∑ i, twoKeyTightErr i …)` | `128 - log2 10 - log2 Q` |
|---|---|---|
| `2^60` | 64.67 | 64.68 |
| `2^70` | 54.67 | 54.68 |
| `2^80` | 44.67 | 44.68 |

In general the quadratic terms stay below `2^-10` of the linear one when
`x_i = Wc_i + 9 Qc + SQ_i + NT_i ≤ 2^((log2 Q + 118)/2)`, about `2^89`, `2^94` and `2^99` at
these `Q`: a condition on the adversary's transcript load, not on `S · Q` as for the loose bound.
At `S = 2^30`, `W ≤ 2^88`, the tight term keeps 64.68 / 54.68 / 44.68 bits, the loose term about
64.68 / 53.30 / 34.00. Under the heuristic, if `κ Q` matched CertiFRI's random-oracle figure for
the IxVM key (about `5 Q / 2^128`), the total is about `15 Q / 2^128`: 64.09, 54.09 and 44.09
bits; that second figure is a statement about the heuristic, not a theorem, and it also assumes
the circuit's child check is as strong as CertiFRI's verifier (§12, "Checks the circuit does not make").

### Deeper trees

`Ix.Cert.Aggr.RecursionPcdDepth.ix_aggregation_consumer_sound_pcd_depth`: under
the knowledge form
`ChildKnowledgeAfter (twoKeySetup …) R Class (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idx)
(AggrWitnessed preparedA argsOf childrenOf kA kV) κ`, for every adversary of the class and every
depth `d` there is an extractor (`Valid`, `children`) such that

```
Pr[root accepted ∧ ConsumerFails kA kV idx children root d]
  ≤ ∑ i, twoKeyErr i (NS + ((NS + (Q + N)) + N)) + ∑ k < d, κ k Q
```

The event is over the extractor's `children`, with IxVM nodes as leaves (`pruneLeaves`), which
agree with `R.children` on accepted Good non-IxVM nodes. An inner node's relation (`AggrWitnessed`) is an
accepting `ix_aggr` execution on its public inputs whose child verifications are its children.
A valid IxVM leaf has its statement (`VmChildStatement`), from which its consumer statement follows
with no verifier hypothesis (`not_consumerFails_of_valid`). `ix_consumer_depth_le` takes the
root's error `κ₀` as a parameter (`RootKnowledgeAfter`), so the tight root term applies to it
through `rootKnowledgeAfter_of_load`. `ix_consumer_one_le` gives the depth-one event over
`R.children` with `κ₀ + κ 0`; `childSound_of_childKnowledge` shows the knowledge form implies the
soundness form at error `κ 0`.

The extractor of level `k` runs on the adversary composed with the extractors above it; with
standard (rewinding or non-black-box) extraction its cost and error can grow with `k`, the usual
depth caveat of knowledge-based recursive composition. The theorem has no depth restriction of its
own; the cost of each level is in its `κ k`. Controls: `childKnowledge_of_forall`,
`falseChild_childKnowledge`, `ixChildKnowledge_of_closed` (zero error under its closure and execution hypotheses) and
`not_childKnowledge_leafChild` (refutable at every `κ 0 0 < 1`).

### Which theorem covers which tree

| Tree shape | Theorem | Assumptions beyond runnable checks |
|---|---|---|
| Root is an IxVM proof (no aggregation) | `Ix.Cert.IxVMBridge.ixvm_two_run_soundness` / `_end_to_end`: random-oracle theorem, policy from `verifyBatchBytes` | `IxVMLink`; no recursion assumption. The aggregation theorems say nothing about such a root (its pruned tree is empty) |
| Aggregation root, IxVM children at depth 1 | `ix_aggregation_consumer_sound_pcd_tight` (headline), `ix_aggregation_consumer_sound_pcd` (loose), or `ix_consumer_one_le` (knowledge form, `κ 0`) | `ChildSoundAfter` (or `ChildKnowledgeAfter`) with `VmChildStatement` |
| Aggregation root with aggregation inner nodes, IxVM leaves at depth ≤ `d` | `ix_aggregation_consumer_sound_pcd_depth` (loose root term), `ix_consumer_depth_le` (any root term, e.g. the tight one) | `ChildKnowledgeAfter` with per-level `κ k` |
| Aggregation root verified inside the compression pipeline (not natively) | `PipelineConsumer.ixvm_pipeline_consumer_sound_bn254` (`_bits`, `_bls12381`), instances of `RecursionChain.pipeline_consumer_sound` (§11a, §12) | every in-circuit crossing of the pipeline, the root included, is a named heuristic; the only proved terms are the BN254 `q`-DLOG terms |

Deployed trees can be deeper than one level; for them only the depth theorem applies.

| Hypothesis | Kind |
|---|---|
| `decodeKey`, `keyChecksPinnedImported`, `toPinnedSystem` for both keys | Runnable checks (§6b) |
| `L : IxVMLink kV sysV TV idx` | Bridge link; from runnable checks in `_formal` (§6b) |
| `ChildArgsDecode preparedA dec childrenOf`, `AggregateExecution` | Used by the execution-specific theorem (§10). The consumer-only theorem omits them. |
| `ChildSoundAfter … Class (VmChildStatement …) κ` (depth one); `ChildKnowledgeAfter … κ` (depth `d`) | The recursive-composition assumption (heuristic, §3a) |
| `Class A adv root`, `∀ k, (adv k).QueryBound Q` | Adversary class |
| `LoadBounded (twoKeyLoad …) W A adv root` (tight forms) | Adversary class; every `Q`-query adversary satisfies it at `W i = Q (S_i + 1)` |


## 6a. The loose root term

The loose headlines of §6c charge the root CertiFRI's non-tight keyed bound with `c = S + 11`; at
`S = 2^16` its per-unit-work level is about 111.5 bits, not the tight form's. The per-key error,
from `keyedBound P sys T Q'`, with `M₀ = (NT + Q') + (NT + N)`, `c = S + 11` (`S` the shard bound
of the key's profile) and `SQ = S · shardQueriesPinnedSponge`:

```
keyedBound = (5 M₀ + SQ) / 2^128 + 3 (c M₀ + SQ + NT)^2 / 2^257
           + (M₀ (M₀ - 1) + M₀) / 2^256 + c M₀ (c M₀ + 1) / 2^257
```

With `vmKeyedErr` for the IxVM key (the same expression, its `M₀` larger by `NT_A`), the sum over
the two keys is

```
κ ≈ (10 Q + SQ_A + SQ_V) / 2^128 + ((S_A + 11)^2 + (S_V + 11)^2) Q^2 / 2^255 + 2 Q^2 / 2^256
```

The linear term `10 Q / 2^128` dominates when `SQ_A + SQ_V ≪ 10 Q` and
`(S + 11)^2 ≪ 10 · 2^127 / Q` for both keys: at `Q = 2^80`, that is `S ≪ 2^25`; at `Q = 2^60`,
`S ≪ 2^35`. The bit figures of the tree bounds stated under `InCircuitHashesAreOracleQueries`
(per node position, and in a simultaneous form) were removed with those theorems (§4); the tight
root term of §6c replaces them.

## 7. Source refinement of the deployed Aiur programs

C3 and C4 need: an accepting run of `MultiStark::ix_aggr` (and of the child verification inside
it) evaluates the pure mirror of each function it calls. The programs are the Aiur modules of
`MultiStark/MultiStark/Program.lean`.

**Direction.** The hand-written Aiur verifier and aggregator stay the deployed programs, so the
link "deployed program ⇒ pure mirror" is proved directly from the source semantics, one
refinement lemma per deployed function (`IxCCAiur/IxCCAiur/Compression/Refine/`).

**Method.** Every lemma is a simulation in the aggregator's source world
`MultiStarkSource.Aggregate.W` (which contains every verifier function; derivations of the
recursive verifier's world move into it with `Transfer.EvalFn.transfer`):

```
RepX h x v → … → EvalFn W "M::f" [v, …] h r h' →
  Heap.Extends h h' ∧ (mirrorF x …).ok = 1 ∧ RepY h' (mirrorF x …).val r
```

* Representations (`Refine.Core`, `Refine.Rep.*`): scalars are functions into source values
  (`natV`, `u64V`, `extV`, `digestV`, with canonicity `Canon`, `U64Ok`, `ExtOk`); lists, streams
  and records are heap relations through `Aiur.Library.List.RepList`, each monotone in heap
  extension.
* Proofs invert the body with the derived path lemmas `Obs.«M::f».obs`
  (`Ix/Cert/MultiStarkSource/Obs/M*.lean`). Recursive functions are proved by induction on the
  length of the recorded call list. Precompiles go through their contracts
  (`MultiStarkSource/*`) and the mirror-side equalities to CertiFRI's objects.
* Proof bytes. Hints are unconstrained advice. The verifier reads the proof once, in
  `ProofDeserialize::read_batch`, and verifies the parsed batch. The mirror's verification is a
  function of the parsed batch. So the reader lemmas are shape lemmas (the result represents some
  well-formed mirror batch), and the proof bytes of a child are, by definition, the canonical
  encoding `encodeBatchProof pin B` of the batch `B` the execution verified, with
  `readBatchProof pin (encodeBatchProof pin B) = B`. Key and claims bytes are the real bytes:
  they are stream arguments of the recorded `read_system` / `read_claims` calls. The children of
  an `ix_aggr` execution are therefore a definition from its recorded calls.
* Sizes. The mirror is stricter than the deployed code on very large inputs (e.g. `readCount`
  rejects counts `≥ 2^32`; `UInt64::to_field` accepts up to `2^56`). The circuit is a memo table,
  so an accepted execution bounds the number of distinct non-inlined calls (`2^39` rows), not
  the heap or the number of calls. The lemmas take the uniform condition
  `FieldArgsBounded calls 2^39` (at most `2^39` distinct field values at each argument position
  of each function), which bounds every counter loop. Its derivation from the STARK statement
  needs a strengthened Aiur headline (each non-inlined recorded call is a claim of an accepted
  row).

`WireBridge.Deployed.recursion_read_u64_at_refines_readU64LE`
(`IxCCAiur/IxCCAiur/Compression/WireBridge/DeployedReadU64.lean`: the deployed `ProofDeserialize::read_u64_at`
simulates `StarkWire.readU64LE` under a cursor relation, from the contract `Leaf.read_u64_at_spec`
moved to the recursion world by a `sourceAgree` check) stays as the one worked example. Status per
module of the current deployed program, counting `inline fn`:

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
| Recursion entry | 1 | `RecursionEntryPure.verifyMultiStarkProofPure` | `verifyBatchBytesPinned_of_recursionEntry`, `recursionEntry_digests` | 0 |
| Aggregation (shapes, sets, child verification) | 102 | `AggregatePure` (helpers name for name) | `verifyAggregateStep_sound`, `verifyChildDigest_sound` | 0 |
| Aggregate entry | 1 | `AggregatePure.verifyAggregateStep` | — | 0 |

Source refinement: the table above records the initial baseline before the full refinement
campaign (`1` of `392` functions). On the shipped narrow outer verifier circuits, Release `0.5.0`
completes direct end-to-end source refinement of all three `MultiStark.StarkShrinkNarrow` programs
— `recursionProgram`, `compressWrapProgram` (`CompressWrap::verify_root`), and
`FixedHopKey.program predKey` (`FixedHop::verify_root` & `FixedHop::verify_pinned`) — to
`Refine.Lenient.verifyMultiStarkProofPureF` / `CompressWrapPure.verifyRootBytes` (both lenient and
strict fuel-64) in `IxCCAiur/IxCCAiur/Compression/Refine/Outer/StarkShrinkNarrow{,CompressWrap,FixedHop}Refines.lean`,
and composes them with the production handwritten aggregators (`MultiStark.aggregateProgram` and
`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure`) in the 398-root
`CompiledIxVMClosureManifest`.

Further gaps:

* The IxCCAiur mirrors reach CertiFRI's pinned verifier `Pinned.verifyBatchBytesPinned` (§8, "From
  the mirror accepts"), not the unpinned `Ix.Cert.MultiStark.verifyBatchBytes` that
  `RecursionExecutionRefines` and `recursion_obs_refines_verifyBatch` target.
* `AggregatePure` is not a faithful mirror of the deployed aggregator:
  * `verifyChildDigestWithFloor` checks the child at the compress-wrap statement digest of its key
    and claims bytes, which the deployed `aggr_verify_child` does not compute. The check is
    redundant: `verifyRootBytesWithFloor` at the statement digest equals the recursion entry at the
    packed digests (`WireBridge.verifyRootBytesWithFloor_stmt_eq_entry`), so its acceptance implies
    `RecursionEntryPure.aggrVerifyChildBytes`, the mirror of `aggr_load_sys` + `aggr_verify_child`
    (`WireBridge.aggrVerifyChildBytes_of_verifyChildDigest`);
  * it recurses over a whole tree, where the program verifies one step;
  * it takes a structured `AggrStepWitness` with no decoder from the IO channels `ix_aggr` reads,
    and does not check the one-byte shape hint length (§8, "Mirror entry points").
* `verifyAggregateRoot_to_acceptedAggrTree` takes `build`, `liftChild`, `liftRangeShard` and
  `liftDynLink` as free functions.
* No `CompressionCert` instance exists, and `VerifyAggregateStepEvalSound` is a free hypothesis
  about an IxCC-compiled world rather than about `Source.aggregate`.

The direct route (path lemmas through `Aiur.Generic.Derive.deriveObs`, then equalities to
`StarkWire`/`CompressWrapPure`) is the one taken; the per-function status is the table above.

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

The x86 side (`Compiler.compileHints_sound`, IxCC/IxCCCorrect/Today.lean) is safety-only, with the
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
| pure mirror → `Pinned.verifyBatchBytesPinned` | proved: `verifyBatchBytesPinned_of_mirrorRunnable` (`WireBridge/MirrorClosed.lean`) from mirror acceptance, `decodeKey`, `keyOk` and runnable checks (`MirrorRunnableFull`) only |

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
   new case, a backward lemma and a world check (§8 blocker 10).

### Precompile contracts against the mirror

The compiled program is the mirror with each intrinsic replaced by a hand-written gadget, so each
gadget needs a contract stating that it computes the Lean function the mirror calls. Contracts are
over `Aggregate.source.world` (`Ix/Cert/MultiStarkSource/`, locked in `MultiStarkSource/Audit.lean`):

| Mirror function | Gadget | Contract | Mirror ↔ CertiFRI |
|---|---|---|---|
| `chSample8` | `Transcript::ch_sample8` | `ch_sample8_spec` (`sampleByteN`/`sampleWord`) | `CompressWrapSpec.chSample8_eq_sampleWord` |
| `chSampleGl` (fuel 64) | `Transcript::ch_sample_field` | `ch_sample_field_spec`: `sampleBaseWith … fuel = if k < fuel then some (a, s') else none` for every fuel, `k` the rejected words | `chSampleGl_eq_sampleBaseStrict` (when the mirror accepts) |
| `chSampleExt` | `Transcript::ch_sample_ext` | `ch_sample_ext_spec` (`sampleExt3?` when each coordinate rejects fewer than `rejectionFuel` words) | `chSampleExt_eq_sampleExtStrict` |
| `leafHashAt` (`v6MerkleLeafHashChecked (selectRows …)`) | `Pcs::leaf_hash_at` → `StarkHash::b3_rows` | `leaf_hash_at_spec`, `b3_rows_rowBytes_spec` | `MmcsHash.v6MerkleLeafHashChecked_eq`, `MmcsOpening.leafHashAt_eq` |
| `selectRows` | `Pcs::select_rows` | `select_rows_spec` | the definitions agree by inspection; no lemma |
| `v6MerkleCompress` | `Mmcs::mmcs_compress` | `mmcs_compress_spec` (`merkleCompress.hashPair`) | `MmcsHash.v6MerkleCompress_eq` |
| `friFold2` | `Pcs::fri_fold2` | `fri_fold2_spec` (`Compiled.foldRow`) | `FriFold.friFold2_eq_foldRow` |
| keyed and plain BLAKE3, Goldilocks/ext3 arithmetic, advice reads | StarkHash, Goldilocks, ProofDeserialize gadgets | `Blake3*.lean`, `Goldilocks.lean`, `Leaf.lean` | `blake3HashBytes_eq_pure` |

Conditions the contracts leave:

* **Sampling fuel.** The gadget has no fuel; the mirror stops after 64 rejected words and CertiFRI
  after 256. Where the mirror accepts they agree; when 64 ≤ `k` the mirror rejects and the gadget
  returns a value, and when 256 ≤ `k` CertiFRI fails closed while the gadget continues (probability
  below `2^-8192` per sample under a random hash). This affects completeness of the mirror, not the
  equality "gadget result = mirror result when the mirror accepts".
* **Empty rows.** `b3_rows` needs nonempty rows: after a block-aligned prefix, a trailing empty row
  changes the value (`[[x1..x8], []]`). Its only caller `leaf_hash_at` hashes `select_rows`, which
  drops empty rows, so `leaf_hash_at_spec` has no such condition. The mirror's other leaf hashes of
  one row (`CompressWrapPure.lean:3140`, `:3199`, `:3208`) need nonempty rows if they are bound to
  the same gadget.
* **Length.** `leaf_hash_at_spec` assumes `8 · |rows| < 2^64` (fewer than `2^61` opened elements);
  the keyed BLAKE3 model needs it and the semantics cannot supply it (field-element read indices
  wrap). It is to be derived from the decoded proof shape and the key's widths.
* The contracts are soundness statements (derivation ⇒ value); no concrete accepting derivation is
  constructed for them.

### Which Lean function to compile

`Ix.Cert.MultiStark.verifyBatchBytes`, the function CertiFRI's theorems are about, is outside
IxCC's input language today:

* `ByteArray` / `Array` (`Fir.lower` refuses array primitives);
* typeclass-generic field and extension code, and structures with function fields;
* `UInt64` / `UInt32` (`natCoreProgram` requires no word primitives);
* `Except String`.

The pure mirror (`CompressWrapPure.verifyRootBytesWithFloor`, `RecursionEntryPure`) was written for
IxCC:

* monomorphic `ByteList`/`Nat` ADTs, fuel-bounded recursion, no arrays, typeclasses or `Except`;
* `UInt32` occurs only in StarkWire's `Digest32` and its BLAKE3 section (`blake3G` …
  `computeStatementDigest`, `u32OfBytes`, `u64OfTwoU32`, `u64LoU32`/`u64HiU32`), `UInt64` nowhere;
  its decoders, CompressWrapPure and AggregatePure are word-free. `natCoreOk` fails only through the
  hash functions (§8 blocker 12), and a compiled root such as `readU64LE` or
  `verifyRootBytesWithFloor` fails `natCoreProgram` first at `exportParamsOk` (a `ByteList`
  parameter, blocker 1), not at words;
* its decoders accept more than CertiFRI's (WireBridge/Differences.lean); the bridge closes the
  difference with runnable checks.

Recommendation: compile the mirror, with the hash functions as intrinsics at Nat-only signatures,
and close the gap with the proved bridge to `Pinned.verifyBatchBytesPinned` on the inputs both
accept plus runnable checks. Compiling `verifyBatchBytes` itself would need array, word, typeclass
and `Except` support in IxCC first.

### Mirror entry points

| Deployed entry | Mirror | Status | Missing |
|---|---|---|---|
| `MultiStark::verify_multi_stark_proof(system_digest, claims_digest)` (`MultiStark/MultiStark/Modules/Recursion.lean:15`) | `RecursionEntryPure.verifyMultiStarkProofPure` | Bridged: `verifyBatchBytesPinned_of_recursionEntry` (acceptance gives `Pinned.verifyBatchBytesPinned` under the hypotheses of the bridge); public digests `packDigest8 (Address.blake3Pure ·)` of key and claims bytes under `2^64` bytes (`recursionEntry_digests`, via `blake3HashBytes_eq_pure`), the public inputs of the deployed entry | StarkIO channels are explicit `ByteList` arguments; `read_batch(idx)` with `stop == idx + len` corresponds to `readBatchProof` with no trailing bytes |
| `CompressWrap::verify_root(reserved, statement_digest)` (`Modules/CompressWrap.lean:24`; `CompressGL` is an alias; the STARK shrinker's two hops run this program) | `CompressWrapPure.verifyRootBytesWithFloor` | Equal to the reserved and statement checks followed by the recursion entry (`verifyRootBytesWithFloor_stmt_eq_entry`) | The shrinker's second hop has outer FRI parameters (`maxLogArity = 3`, `logFinalPolyLen = 8`) outside the binary schedule the bridge's `foldScheduleOk` accepts; its inner proof (first hop) fits |
| `CompressGL::verify_root`, fixed key (`MultiStark/MultiStark/CompressGLFixed.lean:65`) | none | Missing | Key bytes built in and the key digest a constant: needs the mirror at the pinned key bytes and `key_digest() = BLAKE3(key)` |
| `MultiStark::ix_aggr(allowed_digest, out_claim_digest)` (`Modules/Aggregate.lean:15`) | `AggregatePure.verifyAggregateStepWithFloor` | Structured witness only | A decoder `stepWitnessOfIO` from the IO channels (3: allowed blob; 6: shape and aux bytes; 1 by kind: system bytes shared by same-kind children; 0/2 by slot: proof and claims; 2/2: output; digest-keyed preimages; address-keyed trees on 5 and choices on 6) with `verifyAggregateStepBytes a o io := verifyAggregateStepWithFloor 1 a o (stepWitnessOfIO io)`; the one-byte shape-hint length check; child checks through `aggrVerifyChildBytes` |
| `aggr_load_sys` + `aggr_verify_child` (`Aggregation.lean:683`, `:700`) | `RecursionEntryPure.aggrVerifyChildBytes` | Bridged: the recursion entry at the pinned key digest (`aggrVerifyChildBytes_eq_entry`), giving `verifyBatchBytesPinned` (`verifyBatchBytesPinned_of_aggrChild`) | — |
| The 19 shapes (`Aggregation.lean`) | name for name in `AggregatePure` | Mirrored | — |

`recursionEntry_iff_root` transfers non-vacuity from `verifyRootBytesWithFloor 1` acceptance
exactly; both accept the three real pinned batches of `WireBridge.MirrorFixture` (next subsection
but one).

### From "the mirror accepts" to `verifyBatchBytesPinned`

`WireBridge.verifyBatchBytesPinned_of_obligations` (`IxCCAiur/IxCCAiur/Compression/WireBridge/AcceptBatch.lean`):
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

### The mirror's acceptance with runnable checks only (closed)

**Headline.** `WireBridge.verifyBatchBytesPinned_of_mirrorRunnable`
(`IxCCAiur/IxCCAiur/Compression/WireBridge/MirrorClosed.lean`): if the mirror's root verifier accepts
(`verifyRootBytesWithFloor 1 … kb cb pb = 1`), `decodeKey kb = some k`, `Pinned.keyOk k`, and the
runnable checks `MirrorRunnableFull kb pb k` pass, then `Pinned.verifyBatchBytesPinned kb cb pb =
true`. `verifyBatchBytesPinned_of_recursionEntry_mirrorRunnable` and
`verifyBatchBytesPinned_of_aggrChild_mirrorRunnable` state the same for `verifyMultiStarkProofPure`
(with the key and claims digests) and `aggrVerifyChildBytes` (with the pinned key digest). The
hypotheses are mirror acceptance, CertiFRI's key decoder and key check, and Bool checks or size
bounds on decoded objects; there is no proof obligation left between the mirror and CertiFRI's
pinned byte-level verifier. Locked in `IxCCAiur/IxCCAiur/Compression/WireBridgeAudit.lean`; axioms
`[propext, Classical.choice, Quot.sound]`.

Derived from acceptance and `keyOk`: the key circuits' shapes (`GraphEarlier`, group size, degree:
`keyCircuits_of_keyOk`, from `decodeKey`'s `KeyCircuit.validate`, `recomputeDegrees?` and the floor
`logBlowup ≤ 4`), the residual sum (`residual_of_root`), `PrepAligned` (`prepAligned_of_root`),
`claimsShapeOk` (`claimsShapeOk_of_layout`, `pins_fixedActive_of_root`), each shard's challenger
relation (through `pinnedFiatShamir_of_bytes`) and from it agreement of CertiFRI's PCS transcript
with the mirror's — schedule, folding challenges, grinding checks, query indices, `PcsRun.powOk`
(`pcsChallenges_bridge`, `pcsChallenges_agree`) — and per shard the rest of `PcsRun`
(`pcsTail_of_shard`):

* the input commitments, `PcsInputAgree` (`pcsInputAgree_of_checks`): CertiFRI's `Pruned.walk` and
  the mirror's `frontierFold` take the same steps (`walk_sim`), so an opening the mirror accepts is
  one `prunedMmcs` accepts (`mmcsVerifyMulti_prunedMmcs`), with no collision clause;
* the queries, `PcsQueriesAgreeW` (`pcsQueriesAgreeW_of_rosAgree`, `checkQueryTensor_ok_of_mirror`):
  the mirror's finalized buckets carry CertiFRI's reduced openings (`MirrorRosAgree`,
  `mirrorRosAgree_of_pinned`: `queryBuckets_spec`, `finalizeBuckets_spec`, `toModel_queryRos`,
  `regroup_by_slot`, `tensorWeights_model`), with the main batch's claimed values
  (`stage1ClaimsRel_of_pinned`, from the mirror's `splitPins` and `appendPinRows`) and the fixed batch
  (`fixedClaimsRel_of_pinned`: ranked preprocessed indices from `readSystem`, every fixed circuit
  active, the fixed commitment present exactly when the shard has a fixed round);
* the commit phase, `PcsCommitsAgreeW` (`pcsCommitsAgreeW_of_rosAgree`): `verifyCommitMulti` unrolled
  on the binary schedule is, round by round, `commitRound_prunedMmcs`, and the mirror's round rows
  are the flattenings of CertiFRI's fold-chain rows.

`PcsQueriesAgree` as first stated (agreement on challenges only, abstract claims) is unprovable: the
tensor weights and points it reads are unconstrained; `WeightsAgree` (which
`pcsChallenges_weightsAgree` gives at CertiFRI's own challenges) and the pinned claims replace it.

`MirrorRunnableFull` collects the runnable checks:

| Check | Why deployed inputs pass |
|---|---|
| `preambleClaimsOk` | the prover emits at most one claim per shard |
| preamble and per-shard challenger buffers, `pcsBufferOk` (`≤ 1024 · 2^64` bytes) | real proofs are far below BLAKE3's counter range |
| `shapeOk` | widths and degrees are the key's |
| `zetaOk`, `pinningPointOk` | `ζ`, `z₀` outside the trace domain; an honest proof fails them only when the sampled challenge lands in that small set (a completeness event, not a soundness one) |
| `tensorCapOk` | deployed widths and opening counts are within the default cap |
| `proofLayoutOk` | the prover's opening layout |
| `shardMirrorShapeOk` | enforced by the deployed verifier (next subsection) |
| `pcsLayoutOk` | mirror and CertiFRI read the same opened-value bytes in the same order |
| `witnessBytesOk`, `openedBytesOk` | words read from a byte array are bytes |
| `inputLayoutOk` | claims and opening proof laid out as the mirror's batches; the fixed batch has a matrix (genuinely needed: the mirror accepts an empty fixed batch that CertiFRI's `restorePaths` rejects) |

Non-vacuity: each runnable PCS check has an instance (`pcsLayoutOk_ex`, `witnessBytesOk_ex`,
`pcsBufferOk_ex`, `inputLayoutOk_ex`, `openedBytesOk_ex`), as do an accepted pinned opening with a
fixed round (`pinnedOpenings_some_ex`) and a one-round accepted binary query
(`verifyQueryMulti_rows_ex`); the joint instance on real proofs follows.

**Non-vacuity on honest proofs.** `WireBridge.MirrorFixture`
(`IxCCAiur/IxCCAiur/Compression/WireBridge/MirrorFixture.lean`) checks by compiled evaluation (`#guard`; a
kernel-checked instance would need BLAKE3 and full verification over 33–38 KB proofs) that the
hypotheses of `verifyBatchBytesPinned_of_mirrorRunnable` and
`verifyBatchBytesPinned_of_recursionEntry_mirrorRunnable` hold jointly on the three pinned
multi-stark batches of `Tests/Fixtures/MultiStark` — `grouped_prep` (one shard, fixed table),
`memseg_two_shard` (two shards, a MEMSEG closure pair), `prep_first` (fixed table first): the
mirror's `verifyRootBytesWithFloor 1` (zero reserved words, statement digest of key and claims) and
`verifyMultiStarkProofPure` accept, the key decodes and passes `Pinned.keyOk`, and
`mirrorRunnableFullB` holds, which implies `MirrorRunnableFull` (`mirrorRunnableFull_of_b`; it is
false when the batch fails to decode or the shard counts differ, so it is never vacuously true);
CertiFRI's `Pinned.verifyBatchBytesPinned` accepts them too, and a one-bit change to a claimed value
at `z₀` makes both verifiers reject. The mirror has no completeness gap on these honest proofs.

**Which runnable checks the compiled program must make.** For the compiled mirror to accept only
inputs the theorem covers, it must enforce every check of `MirrorRunnableFull`:

| Class | Checks | Status |
|---|---|---|
| Enforced by the deployed circuit | `shardMirrorShapeOk` (widths `Pcs.lean:287ff`, depth `Pcs.lean:~990`, constant final polynomial `StarkVerifier.lean:1229`, `Pcs.lean:953-954`, binary schedule `StarkVerifier.lean:1230`, `Pcs.lean:904`, `:762`), `witnessBytesOk`, `openedBytesOk` (`read_u64_at` range checks, `ProofDeserialize.lean:113-119`), `zetaOk` (`StarkVerifier.lean:1298`, `:147-155`), `pinningPointOk` (`StarkVerifier.lean:1203-1218`, `:1305`) | the mirror must gain them as checks (ShapeChecks.lean states them) |
| Properties of every batch CertiFRI accepts, not checked by the circuit | `preambleClaimsOk` (`pinnedPreambleChecks`), `shapeOk` (`shardOkPinned`), `tensorCapOk` (the circuit checks only `log_gmax < 33`, `Pcs.lean:993`), `proofLayoutOk` (`Fri.shapeOk`) | the compiled program must add them; the deployed circuit accepts some inputs these reject (e.g. two claims per shard, `preambleCoveredOk_two_claims`) |
| Neither | `pcsLayoutOk`, `inputLayoutOk` (agreement of the two decoders' layouts; the fixed batch's nonemptiness is genuinely needed), the four challenger-buffer bounds (linear in the decoded byte lengths; 120–446 bytes on the fixtures) | obligations of the compiled mirror: identities and bounds on the decoded bytes, to be added as checks or proved from the decoders |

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

`IxCCAiur/IxCCAiur/Compression/WireBridge/ShapeChecks.lean` states the four as runnable checks on the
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

### Blockers of the IxCC route in the compiler tree

The route: the deployed verifier and aggregator are the IxCC compilation of the pure mirror
(`IxCCAiur/IxCCAiur/Compression/StarkWire.lean`, `CompressWrapPure.lean`, `AggregatePure.lean`), with
hand-written Aiur kept only as precompiles carrying contracts. Every item below is a change in the
IxCC compiler tree (branch `jcb/ixcc`, cited at its state at time of writing; paths relative to it
unless marked), not in this branch. `TypedBackward.lean` and `IxCCTranslate/Core.lean` differ
between the trees (here: `exportParamsOk` `:2742`, `natCoreProgram` `:2860`, `Facts` `:1718`);
`ParamsEntrySound.lean` exists only there.

| # | Blocker | Location | Why it blocks the mirror | Change that unblocks it |
|---|---|---|---|---|
| 1 | `natCoreProgram = coreProgram && exportParamsOk`: every exported parameter has shape `natLt 2^56` | `IxCCAiur/IxCCAiur/TypedBackward.lean:2755` (`exportParamsOk`), `:2873` (`natCoreProgram`), `:3002` | The mirror's root `verifyRootBytesWithFloor` takes three `ByteList`s (`CompressWrapPure.lean:2855`, this branch) | Key the certificate on `coreProgram` and add a structured entry (row 3) |
| 2 | Entry and source theorems hard-code flat `Nat` arguments; the source semantics is `RunInput := Nat × List Nat` | `TypedBackward.lean:16240`; `TypedClaim.lean:240`; `Instance.lean:77`; `Progress.lean:67` (`checkShape`), `:104`; `CompressionIntrinsicsProof.lean:5256-5263` (`natCoreOk`), `:5391` (`accepted_assertOk_source`); `IxCC/IxCC/Lam/Erase/Proof/Correct.lean:339` | No statement exists for an accepted trace whose root receives byte streams; `Sem.Lang.run` cannot take a `ByteList` | State the Compression headline through the structured front `Recheck.front_fir_structured` / `verify_of_fir_run_one` (`IxCC/IxCC/Recheck/Proof/StructuredFront.lean:1198`, `:1311`, `:1400`, `StructuredArgs`); generalise or replace `checkShape` by a totality proof |
| 3 | The structured-entry backward simulation exists only for IxVM's `VerifyParams` | `FirPassCompose.lean:397` (needs caller-supplied `TVRs`/`ValsOk`); entry-level FirChain theorems `:488`, `:528`, `:563`, `:634` take `natCoreProgram`; `ParamsEntrySound.lean:2779`; `CompressionIntrinsicsProof.lean:12942` and `CertifiedBuild.lean:640` require all-`.field` entry parameters | Nothing produces `TVRs` for a `ByteList` root fed from `StarkIO` streams; this is what the free `VerifyRootEvalSound` (`CompressWrapSpec.lean:8966`, this branch) and `VerifyAggregateStepEvalSound` (`AggregateSpec.lean:4805`) stand in for | A Compression analogue of `ParamsEntrySound`: entry descriptor `(r0..r7, s0..s7, ByteList × 3)`, generated witness wrapper (`WitnessIO.lean:1886`) reading three `StarkIO` streams, `ByteStreamRel → TVR` lemmas through `StreamWorldBridge`, field-parameter-free `lowerCompressionProgram_backward_fields` and `linkPasses_backward_entry` |
| 4 | `CompressionBindingSpec`, `.witness` case: `EvalFn` of the hint-free Lean body for every result and heap extension | `CompressionIntrinsicsProof.lean:3468`, case `:3492-3500`, `WitnessOpResultRel` `:3300`; used at `:3517`, `:3623`, `:3913`; `EvalFn.deterministic` at `Aiur/Aiur/EvalCorrectness.lean:404` | Unsatisfiable for any active binding | For the mirror: bind no `.witness` ops (its root already takes `ByteList`; the generated wrapper reads the streams, as `accepted_witness_assertOk_sound` `:5545` does); or restate over the oracle semantics `EvalOracleFn` (`:12570`, `OracleWorldSpec` `:12585`) |
| 5 | `KernelPrimBindingSpec.scalarNat`: `EvalFn` for every output heap extension | `KernelPrimLink.lean:2807-2815`, consumer `:3151` | A deterministic body cannot hold for both `h' = h` and a strict extension | Quantify the output heap existentially or fix `h' = h` |
| 6 | `.blake3` binding case relates library `EvalFn` to `EvalFn` of the Lean body | `CompressionIntrinsicsProof.lean:3486-3491` | The library leaves the heap unchanged (`Blake3KeyedSpec.lean:1624ff`) while the Lean body allocates; likely unsatisfiable as stated (not checked to the end) | Denotational spec against `Blake3.Pure` plus the representation relation |
| 7 | Translator `Facts M P` established only by the native executable `ixvm-translate-check` | `IxCC/IxCCTranslate/Core.lean:1893` (`Manifest`), `:1901` (`Facts`), `:1908` (`agrees`), `:1915` (`agrees_sound`, kernel-proved); `IxCCAiur/IxCCAiur/Translate/CheckSlice.lean:12-27`; `Translate/Front.lean:17-52`; `IxCCAiur/lakefile.toml:79-81`; `.github/workflows/ci.yml:1543` | Trusted: the compiled executable (Lean compiler, C backend and runtime natives for `ByteArray`/`String`/`HashMap`/JSON/file IO, native evaluation of `frontDriver` and `agrees`), the input `.ixe` bytes, equations JSON and root string with nothing binding them to the deployed artifact, and the exit code. For the mirror there is no manifest, no `sat.*` theorems and no `CD3RootAgreement` analogue at all (only the IxVM `Level` slice) | Generate the manifest and `sat.*` theorems for the mirror closure and a root agreement for `verifyRootBytesWithFloor`; carry `M.agrees f.src = true` in the certificate, proved by `decide +kernel` on a closed `P` (or per-row `RowTree.check`), with `P` decoded from the certificate's artifact bytes |
| 8 | `CompressionCert` never constructed; `compEq` holds by definition (free `lpComp`, unconstrained `compCfg`) and is unused; `artifactBytes`/`digestEq` hold for any bytes and are unused | `CompressionIntrinsicsProof.lean:5256-5289` (`compEq` `:5264`, artifact fields `:5285-5288`); `checkCompressionWorld` `CompressionIntrinsics.lean:4535` never checks that `prepared` is `linkedProgramWith F … lpComp` | Every Compression headline is conditional on an uninhabited value | A constructor `CompressionCert.ofBuild (l : Driver.TypedLinked) (h : checks = true)` (cf. `CertifiedBuild.evaluateCertifiedChecks`, `CertifiedBuild.lean:405`); `preparedEq : prepare (linkedProgramWith F cfg lpComp) [entry] = .ok prepared` with `compCfg` the driver's (`Driver.lean:2967-2980`); `artifactBytes := serialize compiled` and the outer verifier's key digest equal to `artifactDigest` |
| 9 | `CompressionLowerBridge` assumed, never constructed, wrong shape (`noEnums`) | `CompressionIntrinsicsProof.lean:5051`, `backward` `:5075`; `lowerCompressionProgram` fills `cfg.enums` and takes `rewriteByteListProgram` for `ByteList` (`CompressionIntrinsics.lean:2147-2160`) | The bridge does not describe the lowering the mirror goes through | `CompressionLowerBridgeGen` (`:5090`) or a generalised `lowerCompressionProgram_backward_fields`; derive its world fields from `preparedEq` |
| 10 | No `CompressionOp` for the precompiles the mirror calls | ops `CompressionIntrinsics.lean:257`; `Blake3Op` `:142` (`compressInit`, `hash`, `hashWords`, `packDigest` only); ext3 ops accepted only on `[Field;3]`/flat parameters (`:749-782`) | Missing: keyed/derive-key BLAKE3 (`v6TranscriptBatchHash` StarkWire `:1637`, `v6MerkleLeafHashChecked` `:1677`, `v6MerkleCompress` `:1699`), MMCS path (`mmcsVerifyMulti` CompressWrapPure `:582`), `friFold2` (`:741`), `chSample8` (`:135`), `extScale` (StarkWire `:570`); the mirror's `ExtGl` is a 3-`Nat` structure | Per op: constructor, `ofIntrinsicName?`/`intrinsicName`/`arity` (`:265-290`), `compressionOpEnabled` (`:703`), `compressionOpExpr` (`:715`), `compressionOpBody` (`:740`), a library function and a `checkCompressionWorld` check, a `CompressionBindingSpec` case and `CompressionIntrinsicWorld` field (`Proof:3468`, `:3504`), inversion lemmas, cases in `lowerCompressionOpsCore_backward` (`:4025`) and `lowerCompressionOps_backward` (`:4096`) |
| 11 | Driver passes not composed: the certificate pins the `TypedLower` output, not `Driver.lowerTyped`'s | cert `Proof:5262`; pipeline `Driver.lean:3860-3935` (FuelErase, DeadFieldErase, PolyFunSpecialize, SplitFastpath, GuessLower `:3895`, BigNatLower `:3902`, `applyTypedOptsCheckedWithTrace` `:3171`, `applyPostPrimOpts` `:2880-2936`); the cert path has `enableField := false` (`CompressionIntrinsics.lean:688`) | The proved `prepared` is not the deployed one; the mirror needs FieldLower (its base ops are `field.*` intrinsics, StarkWire `:343-378`). Backward lemmas exist but are unused: `lowerFieldOps_backward` (`FieldLowerProof.lean:1728`), `partialEval_entry_backward` (`PartialEvalProof.lean:6882`), FirChain, BigNat, InlineFuse (`InlineFuseDriverBridge.lean:2447`), `linkPasses_backward` (`CertifiedBuild.lean:593`) | Define the certificate over `Driver.TypedLinked` and compose in driver order FirChain → BigNat → `LinkPassesBundle` → FieldLower → InlineFuse → PartialEval → FieldLower, side conditions by `evaluateCertifiedChecks`; run with constant folding off or prove GuessLower |
| 12 | `natCoreOk` fails on StarkWire's word types | `TypedBackward.lean:2750`, `:2811`, `:2842`, `:2865`; `UInt32` in StarkWire (this branch) only in `Digest32` (`:111-120`) and the BLAKE3 section (`:1259-1734`: `blake3G` `:1363`, `blake3Compress` `:1419`, `u32OfBytes` `:1430`, `u64OfTwoU32` `:1450`, `u64LoU32`/`u64HiU32` `:1689`/`:1693`); no `UInt64`; CompressWrapPure and AggregatePure word-free | `Digest32` crosses into callers (`chSample8` via `v6TranscriptBatchHash`, `blake3HashBytes` at nine AggregatePure sites); intrinsic bodies stay in `P` (`protectedIntrinsicFuns`, `Driver.lean:3599`), so tagging alone does not remove the words | Mirror side (this branch): intrinsic boundary at Nat-only signatures (`ByteList → Digest32Words`/`DigestBytes`), as `computeStatementDigest` (`:1729`), `v6MerkleLeafHashChecked`, `v6MerkleCompress` already are. Compiler side: exempt intrinsic-bound functions from `natCoreProgram` with specs against `Blake3.Pure`, or prune intrinsic bodies before the check, or finish `wordCoreProgram` (`TypedWordBackward.lean:1-40`) |

Rows 2, 3, 8, 9 and 11 are one structural gap: the certificate describes a hand-assembled
`TypedLower → lowerCompressionOps` world with flat entry arguments, not the `prepared` program the
driver emits for a structured root.

### Structured inputs on the recursive verifier

`--recursive-entry` chooses the actual `VerifierEntries.verifyRecursive` source
signature, validates the inferred shapes on its original FIR program, and constructs
the two public digests and three private byte lists. Its adapter calls the selected
typed function and asserts that it returned one. `RecursiveEntry.wrapper_accepts`
inverts that assertion. `RecursiveEntry.entry_calls_selected` proves the full ingress
implication from the checked wrapper through the adapter to the selected typed function,
with the two supplied public digests and all three witness streams at the call.
`byteConverter_sound` covers both the inline-byte layout
and canonical arbitrary-precision byte values. `checkedWord_sound` establishes the
UInt32 range and value of each public field before any limb conversion. The
fixed-block Aiur BLAKE3 contract is linked to the source in
`WireBridge.Blake3Block.compress` and `merkleParent`.

These theorems concern specific ingress functions and the hash block. The observed
recursive program also lowers internal naturals to limbs. The existing whole-entry
`BigNatProof.lowerProgramWithBigNat_entry_backward_of_planEmpty` requires
`plan.isEmpty = true`; a separate whole-entry result is needed for that nonempty
plan. Running the prepared-world checks tests the linked function bodies. Connecting
the serialized artifact, all selected lowering passes and the source verifier remains
part of the end-to-end proof.

### Execution cost on the same recursive proof

Both packages accept the same `Tests/Fixtures/MultiStark` 357-byte key, 40-byte claims
and 32,715-byte proof at `MultiStark::verify_multi_stark_proof`. The comparison uses
the release `stark-verifier execute` path and the same serialized invocation.

From the repository root, the following commands produce the fixture invocation and
run either package. `PACKAGE` is the path to the corresponding `.ixa` file.

```sh
fixture=Tests/Fixtures/MultiStark
target/release/stark-verifier invocation "$fixture/system.bin" "$fixture/claims.bin" "$fixture/proof.bin" /tmp/recursive-fixture.ixi
target/release/stark-verifier execute "$PACKAGE" /tmp/recursive-fixture.ixi
```

| Execution measurement | Handwritten package `9819a39f…` | IxCC package `d701e372…` |
| --- | ---: | ---: |
| Logical instructions | 19,279,292 | 1,034,209,138 |
| Distinct function rows | 33,399 | 20,943,232 |
| Distinct fixed-map rows | 248,158 | 249,011 |
| Full BLAKE3 block compressions | 687 | 687 |
| Execution time on one shared-host run | 0.019 s | 7.751 s |

The compiled program uses 12,809,430 distinct `KernelPrim` rows and 7,790,442
`UInt64` rows. The largest functions are `UInt64::sub_with_borrow` (5,352,988),
`KernelPrim::klimbs_sub_borrow` (4,513,857) and `KernelPrim::klimbs_le`
(2,265,630). Lowering assigns arbitrary-precision naturals to 3,389 variables
across 157 functions. In particular, the retained `StarkWire.glMul` computes
an integer product followed by a reduction modulo the Goldilocks prime. A per-operation
comparison is needed to attribute a fraction of the shared helper costs to multiplication.
The observed row counts are execution counts. Estimating prover cost also requires
the padded trace heights, widths, lookup populations and the selected quotient/FRI policy.

With `--goldilocks-limb-fast`, an eligible single-limb input uses a checked full-width
conversion and native Goldilocks multiplication. All 23,825 multiplication requests
on this fixture used that path (15,866 distinct input pairs). In an adjacent default/opt-in
comparison, instructions fell from 1,034,209,138 to 271,668,016 and distinct query
entries from 21,192,243 to 6,100,983. Execution took 6.912 s and 1.912 s respectively.
Both programs accepted the real proof. The optimized package `1966a7ed…` rejected
a changed proof commitment, changed public digest and empty inputs. Separate inputs
exercise the retained arbitrary-precision path. This comparison attributes the reduction
to the changed multiplication path on this fixture; it measures neither proving time
nor the effect on a full Mathlib run. In the optimized package, the retained addition
and subtraction bodies together account for 67,368 of the 146,973 remaining
`klimbs_mod` requests (45.8%). Their runtime contribution requires separate measurement.

### Compiled IxVM benchmark and artifact identity

The Wave 6 benchmark uses `verifyClaim_w105b_e2e.ixa` (662 circuits, package digest
`e702ca35…`, verification-key digest `5ffcfec040…`) for IxVM and the native
`aggr-dyn.ixa` (60 circuits) for aggregation. On one 96 GiB Blackwell GPU the report
gives 4,099 seconds for cold full-Mathlib proving with aggregation and 3.46 seconds
for pure-Lean CPU verification. It reports that both full-Mathlib hiding shrinkers
exhausted memory on that host. [Wave 6 benchmark](https://gist.github.com/johnchandlerburnham/d420735d24000e7e779644923bf3f779)

At the benchmark's Ix revision `561ed4bd71`, the `ixvm` verification key in
`tools/formal-aiur.keys` begins `f55ddc04…`. Relating the measured W105b package
to a compiler theorem requires identifying its exact source export, build options,
and serialized package and key. The benchmark supplies neither a timing for the
Lean-compiled aggregator nor a concrete 128-bit recursive composition bound.

A separate local `Contains` comparison used both the pinned handwritten IxVM
(`6cf1a6f6…`) and the nine-argument compiled root (`d35a7e62…`) on the same 354-byte
invocation with circuit-verdict checks enabled. Both accepted it and rejected the absent
leaf when the public claim digest was recomputed. The packages executed 222,492 and
3,513,270 instructions, respectively. The compiled run spent 17.5% of its distinct
query entries on `KernelPrim` and `UInt64`; the hottest other functions include repeated
conversions of lists to boxed objects. These CPU counts for one claim and the report's
Mathlib FFT measurements answer different performance questions.

### Vacuous or unsatisfiable patterns in the IxCC route

* `compressionCert_aggregateStep_accepted`: `decodeWitness` is free. With
  `decodeWitness := fun _ => goodW`, `href` holds and the conclusion says nothing about the trace.
* `CompressionBindingSpec`, `.witness` case, and `KernelPrimBindingSpec.scalarNat`: they require
  `EvalFn` for every result and every heap extension. With `EvalFn.deterministic` on hint-free
  bodies this is unsatisfiable.
* IxVM placeholder intrinsics: `IxVM.Wire.blake3Hash bs := bs` and one-byte I/O stubs make a
  `.blake3` binding unsatisfiable. `aliasedTypedCert_ixvm_verifyClaim_sound` concerns those stubs,
  and its `∃ env, KernelModelBundle` does not bind `env` to the digest.
* The digest fields in `CompressionCert`, `TypedCert` and `AliasedTypedCert` can be populated
  for any bytes. For a reusable `TypedCert`, `TypedCert.checkProgramBytes_iff`
  additionally binds the bytes to the canonical encoding of its compiled module and
  its actual depth and grouping plan. The grouped/ungrouped fixture rejects a changed byte,
  appended bytes, a different group and a different callable map. A deployment claim must
  run that check on its certificate and artifact or provide an equivalent binding.
* `VerifyRootEvalSound` and `VerifyAggregateStepEvalSound` are free "Sound" propositions with no
  instance.
* `CompressionCert` for StarkWire is uninhabitable today (`natCoreOk`), so every theorem over it
  is vacuous for that program.

## 9. Older statements

* `Ix.Cert.Aggr.MonolithicRom` bounds forgery over one shared oracle under the hypothesis
  `hExtract`, which asserts that a forgery yields an oracle-supported transcript that is not
  doomed. That hypothesis carries the whole extraction argument and is free; the
  `starkTensor` instance also needs `shards ≤ 2`. Its bounds are conditional on `hExtract`.
* `Ix.Cert.Aggr.aggregated_root_sound*` (`Ix/Cert/Aggr/EndToEnd.lean`) and `acceptedAggrTree_refines_derivation19`
  are deterministic statements about one accepted tree. They say nothing about whether the child
  proofs carry true statements; that composition is §6c, under the recursive-composition
  assumption.
* Collision disjuncts in the `Aggr` files (`MultiStarkCollision`,
  `View.HashedCollision`, `GenuineCollision`) range over byte strings the run hashed or the view
  holds, so they are not true by counting. They are statements about one execution, not events of
  an experiment, and no probability is attached to them. `View.HashedCollision` with a view that
  is not stored under its own hashes holds without any BLAKE3 collision
  (`shardedModelConclusion_selfHashed` strengthens it to `GenuineCollision` for self-hashed views).

## 10. Open named Props and what would close each

**Execution-specific results.** The consumer-only bounds in §6c use the
recursive-composition assumption directly. They do not require a decoder and
execution as additional arguments. `prob_exec_consumerFails_one_le` uses
`ChildArgsDecode` and `AggregateExecution` to connect the execution's calls
to the child bytes. `prob_execRel_consumerFails_one_le` uses
`RecursionPcdKinds.AggregateExecutionRel` for the corresponding by-kind relation.
The deeper knowledge statement embeds witnessing in `ChildKnowledgeAfter`.
The
refinement facts the children by kind need are named hypotheses with exact statements until
their owners prove them: `Refine.EndToEnd.AggrExecH2` (every classified child check of an accepting
execution within the execution bound is accepted as its kind requires, for the digests of the
allowed blob) and `WireBridge.AggrChildren.RangeAssembly` (a batch accepted piecewise by a range
tree is accepted whole).

**Removed Props.** `RecursionSourceSound` (the verifier modules of `MultiStark.recursionProgram`
refine `verifyBatchBytes` on every accepting run) is false for the deployed program: the circuit
accepts inputs `verifyBatchBytes` rejects (`docs/deployed-verifier-gaps.md`, the quotient-domain
bound of `shapeOk`). It, `AggregateSourceRefines` (whose free `childrenOf` has the vacuity of
review H1), `ChildPolicyRefines` and `ChildMirrorRefines`, and the theorems stated under them, were
removed as vacuous. `AggrMirrorRefines` (each accepting `ix_aggr` run's IxVM children are accepted
by the mirror), a statement about the aggregation program alone, remains in
`WireBridge.ChildPolicy` and reduces to the child check `aggrVerifyChildBytes`. A mirror-refinement
Prop of this kind holds under one condition: **the deployed program is the IxCC compilation of the
strict mirror (`verifyRootBytesStrict`, or `RecursionEntryPure` with every runnable check added,
`CompressWrapPure`, `AggregatePure` with the IO decoder of §8) with contracted precompiles, and the
compiler is correct for it** (the certificate of §8 inhabited, the blockers of §8 removed). Given
that, `WireBridge.verifyBatchBytesPinned_of_mirrorRunnable` turns each mirror acceptance, with runnable
checks only, into CertiFRI's `Pinned.verifyBatchBytesPinned` (§8).

| Prop | Asserts | Reduced to |
|---|---|---|
| `IxVMLink kV sysV TV idx` (bridge) | The deployed IxVM key is the lowered IxVM program (key graph, fixed tables, plan facts, root message of `verify_claim`) | `ixvmLink_formalKey` for the Lean-computed IxVM key, given `RootFacts` (from runnable checks, `ixvmLink_formalKey_of_checks`), and byte equality of the deployed key with the Lean-computed one |
| `ChildSoundAfter` / `ChildKnowledgeAfter` (§3a); `KnowledgeSoundAgainst (ksLeaf …)` (§11a) | The recursive-composition assumption | Not closable in the random-oracle model; the heuristic every deployed recursive STARK relies on. An arithmetized-random-oracle proof would concern a different protocol |

`InCircuitHashesAreOracleQueries` is refuted (§4) and is a hypothesis of no theorem.

## 11. Every in-circuit verification crossing

Classes: (a) the false-in-ROM pattern (circuit hash tables must be oracle answers); (b) an
equivalent in disguise (free extraction or "accepts ⇒ child witness" hypothesis with a fixed hash,
a free `…Refines`/`…EvalSound` Prop assuming the child statement, an unindexed collision
disjunct); (c) a deterministic statement that claims no child soundness; (d) sound. `R` is this
branch, `P` is `sb/ixcc-pairing`.

| Theorem(s) | Crossing | Licensing hypothesis | Class |
|---|---|---|---|
| none: the tree theorems under this hypothesis were removed as vacuous; the negative result `not_inCircuitHashesAreOracleQueries` (`Recursion.lean`) remains | `ix_aggr` verifies child STARKs with keyed BLAKE3 | `InCircuitHashesAreOracleQueries` | (a): refuted (§4); replaced by §6c |
| `ix_aggregation_consumer_sound_pcd` (`RecursionPcdIx.lean`), `_pcd_tight` (`RecursionPcdIxTight.lean`), `_formal(_tight)` | same, depth one | `ChildSoundAfter` with an adversary class | the stated heuristic (§3a) |
| `ix_aggregation_consumer_sound_pcd_depth`, `ix_consumer_depth_le` (`RecursionPcdDepth.lean`) | same, any depth | `ChildKnowledgeAfter` with an adversary class, per-level `κ k` | the stated heuristic (§3a) |
| `leaf_consumer_sound`, `pipeline_consumer_sound` (`RecursionChain.lean`) | `ix_aggr` root → IxVM children, root verified in the pipeline | `KnowledgeSoundAgainst (ksLeaf …)` (verifier: the circuit's child check) and the root argument's `KnowledgeSoundWith`, with the leaf closure only over the root's extractor class | the stated heuristic (§11a) |
| `aggregated_root_sound*` (`Aggr/EndToEnd.lean`) | children verified by `recursionProgram` | `AcceptedAggrTree` supplied; leaves carry `LeafValid19`/`BindingValid`/`EvalValid` | (c) |
| `monolithic_*_rom_sound` (`Aggr/MonolithicRom.lean`) | all nodes against one oracle | inline `hExtract` | (b): fails for a concrete in-circuit hash |
| `ConditionalShard.CircuitShardedComposed`, `acceptedAggrTree_sharded_yields_kernel_model` (`IxCCAiur/IxCCAiur/Compression/AggregateSpec.lean`) | none (IxVM execution traces) | collision disjunct over the runs' own bytes | (d) as deterministic statements |
| `compression_pipeline_sound`, `_folded_pairing_sound` (`Compression/EndToEnd.lean`, `Bls12381/EndToEnd.lean`) | gnark verifies the FRI verifier circuit | unchained stage witnesses; `GnarkOuterAccepted` fields | (c) |
| StarkShrinker, StarkShrinkerZk | none | parameter and binding lemmas | — |
| `aiur_compression_l3_bn254_sound` (`AiurCompression/EndToEnd.lean`) | SCS→4 (KZG), 4→3, 3→2 (FRI, keyed BLAKE3), 2→1, 1→`ix_aggr` | fields of `Bn254AiurCompressionTcbGaps`; `WrapFriAccepted`/`RootFriAccepted` free | (b) |
| `l3_loweredStark_chain_sound_bn254` (`IxCCAiur/IxCCAiur/Compression/EndToEndChain.lean`) | same stages | fields of `L3LoweredStarkChainBN254` | (b) |
| `l3_ixcc_compiled_chain_sound_{bn254,bls12381}`, `_linked_evalAbi_sound_*` (`EndToEndChain.lean`) | same stages | escape with the unindexed `∃ a b, Blake3Collision a b` | vacuous: the disjunct holds by counting (`P` removes these, `ChainAudit.lean`) |
| `verifyChildBatch_sound`, `verifyAggregateStep_sound` (`AggregateSpec.lean`) | child check of the circuit | none (deterministic) | (c) |
| `verifyAggregateRoot_to_(pure)AcceptedAggrTree` (`AggregateSpec.lean`) | root to tree | `build`; `hLeaf : LeafValid19` | (b) |
| `l3_run_chain_sound_{bn254,bls12381}`, `l3_run_chain_to_root_sound_*`, `l3_run_chain_children_sound_*` (`P`: `RunChain.lean`, `RunChainBls.lean`, `RunChainChildren.lean`) | 4→3, 3→2 (KZG in-circuit, BLAKE3 transcript); 2→1, 1→root (FRI, keyed BLAKE3) | `Stage43/32KnowledgeSound…`, `Stage21KnowledgeSound`, `RootKnowledgeSound` / `RootChildrenKnowledgeSound`: `KnowledgeSoundWith` over an adversary class and an extractor class with abstract ε; composed adversaries are `A` followed by class extractors (no `Classical.choice`) | the stated heuristic, one per crossing (§11a) |

The deterministic (c) statements are correct as statements about one execution or one accepted
tree; none of them is soundness of the pipeline. The pairing layer and this one meet in §11a:
`ChildSoundAfter`/`ChildKnowledgeAfter` (lazy-oracle experiments) govern the natively verified root
of `ix verify`; inside the compression pipeline the same crossing is `ksLeaf` in `P`'s
finite-sample-space form.

## 11a. The aggregation crossing in the compression pipeline's chain

In the compression pipeline the aggregation root is not verified natively: stage 1 (or stage 2)
verifies it inside a circuit with keyed BLAKE3, and only the terminal verifier runs natively. There
the ROM-proved root term of §6c does not apply; every crossing, the aggregation root included, is a
named heuristic. The pipeline (`P`, `IxCCAiur/IxCCAiur/Compression/RunChain.lean`, `RunChainBls.lean`) states
each crossing as `Ix.Cert.Crypto.KnowledgeSoundWith (K : KsSpec Ω) 𝒜 ℰ ε` (`ExtractionWith.lean`): knowledge
soundness against an abstract adversary class with an extractor class `ℰ` (§3a) and a fixed error, over a finite sample space `Ω` (setup
trapdoor and oracle tables), with no query index. `Ix/Cert/Crypto/Extraction.lean` is taken
verbatim from `sb/ixcc-pairing` `cf3814ed3`; its signatures (`Setting`, `Adversary`, `prob`,
`KsSpec`, `KnowledgeSoundAgainst`) are fixed on both branches; `KnowledgeSoundWith` is added beside it.

`Ix/Cert/Aggr/RecursionChain.lean` adds the last crossing, generic in the root argument:

* `ksLeaf S kA kV sysV TV idx Acc : KsSpec Ω`: the statement is a list of children. The verifier
  accepts when every IxVM child passes `Acc`, the circuit's own child check; in the pipeline that
  is `ChildAcceptedInCircuit dV dA c := ∃ kind, aggrVerifyChildBytes kind dV dA kb cb pb = 1`,
  the pure mirror of `aggr_load_sys` + `aggr_verify_child`. The relation is "every child has its
  statement" (`VmChildStatement`: base-field statement, Ix's runtime facts, the claim). The leaf
  assumption `KnowledgeSoundAgainst (ksLeaf …) 𝒜l εl` asserts: an adversary of `𝒜l` outputs a child
  list the circuit accepts with a child whose statement is false with probability at most `εl`.
  It is a statement about the verifier the circuit runs, not about CertiFRI's verifier.
* `leaf_consumer_sound`, `pipeline_consumer_sound`: for a root argument `Kr` with
  `KnowledgeSoundWith Kr 𝒜r ℰr εr` whose relation implies `Acc` on every IxVM child (`hrel`), the
  leaf assumption, and the closure `∀ A E, 𝒜r A → ℰr A E → 𝒜l (leafAdv … A E)`: some extractor `E`
  with `ℰr A E` has
  `Pr[T ∧ (¬ C ∨ ¬ Kr.rel x (E …) ∨ consumerFailsList kA kV idx (children of E's witness))]
  ≤ ε + (εr + εl)`.
* Controls: `ksLeaf_knowledgeSound_honest`, `not_ksLeaf_knowledgeSound_all`,
  `leaf_hypotheses_honest` (root assumption, leaf assumption and closure jointly at error `0`
  for the classes with an honest root extractor whose children have their statements; no
  hypothesis on which lists the circuit accepts), `leaf_hypotheses_honest_with_false_accept`
  (that instance coexists with an accepted false child list, which refutes the leaf assumption
  against all adversaries), and the negative result `not_leaf_closure_all_extractors`. Locked in
  `Ix/Cert/Aggr/RecursionChainAudit.lean`.

**Why the event covers every circuit-accepted child.** Two formulations were possible. (a) The
leaf relation is CertiFRI's base-field statement only, and the runtime facts the consumer bridge
needs come from CertiFRI acceptance, through `verifyBatchBytesPinned_of_mirrorRunnable`. That needs
`MirrorRunnableFull`, whose conjuncts the circuit does not all enforce, so the event would have to
be restricted to runnable children, and a mirror-accepted child violating an unenforced conjunct
would silently fall outside the guarantee. (b) The leaf relation is the statement the consumer
needs, the base-field statement and the runtime facts and the claim, asserted directly of every
child the circuit accepts. (b) is taken: one heuristic about the verifier the circuit really runs
covers every accepted child, and nothing is narrowed by a proved bridge. The bridge survives as a
reduction of the heuristic's content: for a child that passes the runnable checks
(`MirrorRunnableFull`, or the strict entry `verifyRootBytesStrict`), the runtime facts follow from
the circuit's acceptance deterministically, so there the heuristic asserts the base-field
statement alone (`WireBridge.NativeRootConsumer.vmChildStatement_of_runnable`,
`vmChildStatement_of_strict`). For a child that violates an unenforced conjunct, the heuristic
asserts the runtime facts too; if such a child could be accepted with a false fact, the heuristic
would be refuted for the deployed circuit. The verdicts for each unenforced check are in §12,
"Checks the circuit does not make". Once the deployed program is the strict entry, every accepted
child is runnable and the heuristic is about the base-field statement only.

The pipeline's instance (`IxCCAiur/IxCCAiur/Compression/RunChainChildren.lean`, `PipelineConsumer.lean`):

* `ksRootC S P dV dA`: verifier `AcceptRoot`, `Wit := List ByteNode`, and the relation
  `∃ rootStmt (t : AcceptedAggrTree P.sem P.batchClaim rootStmt), P.claimsBindStmt x.1 rootStmt ∧
  cs.map (key, claims) = childKeyClaims t ∧ ∀ c ∈ cs, ChildAcceptedInCircuit dV dA c`. The children
  are canonical: `childKeyClaims t` lists the key and claims bytes of every `VerifiedChildProof` of
  the tree (`AcceptedAggrTree.childProofs`). `VerifiedChildProof` carries no proof bytes, so the
  proof bytes are the witness's, each accepted by the circuit's check.
* `P.claimsBindStmt` stays a field of `ChainParams*`, because no codec between claims bytes and
  `AggrNodeStmt` exists in the tree. It is pinned by the hypothesis
  `ClaimsBindingPinned P.claimsBindStmt`: the claims determine the statement and the statement
  determines the claims. Control: `not_claimsBindingPinned_true`, so `fun _ _ => True` fails it.
  `P.sem` and `P.batchClaim` (the aggregation semantics) are parameters of the root relation only.
  The IxVM consumer conclusion does not depend on them: it comes from the children and the leaf
  crossing.
* The leaf crossing is `ksLeaf … (ChildAcceptedInCircuit dV dA)`, its children are `fun _ cs => cs`,
  `hrel` is the relation's last conjunct, and both the chain's conclusion and `ksRootC` use
  `AcceptRoot`, so the root error is counted once.

**Children by kind.** `RunChain.ksRootByKind S P dV dA chDec` (`Refine/EndToEnd/RunChainChildrenV2.lean`)
restates the root argument with `Wit := List AggrChild` and the relation
`∃ rootStmt (t : AcceptedAggrTree …), P.claimsBindStmt x.1 rootStmt ∧ AggrExecChildren dV dA chDec x.1 cs`:
an accepting `MultiStark::ix_aggr` execution on the public inputs of the root claims
(`aggrArgsOf`: the allowed digest and the output claim digest of the one claim), whose recorded
calls give the children with their range leaves forgotten (`chDec`, defined as
`Refine.EndToEnd.aggrChildrenDec`), each accepted as its kind requires. The relation of `ksRootC`
(`childKeyClaims t` with `ChildAcceptedInCircuit`) is wrong in two directions: it has no node for
a range-assembled batch, and the uniform check is false for the external child of shape `17`
(`not_forall_childAcceptedInCircuit_external`). The leaf crossing is
`ksLeaf … (VmBatchNodeAccepted dV dA)` over `fun _ cs => vmBatches cs`. Theorems:
`RunChain.l3_run_chain_children_by_kind_sound_bn254`, `Bls.l3_run_chain_children_by_kind_sound_bls12381`,
`PipelineConsumer.ixvm_pipeline_consumer_sound_bn254_by_kind` (`_bits_by_kind`,
`_bls12381_by_kind`) and the controls `ChainModels.rootChildrenByKindKnowledgeSound_one`,
`_honest`, `not_rootChildrenByKindKnowledgeSound_of_false_accept` (BLS likewise),
`PipelineConsumer.*_by_kind`.

The composed statement is

```
Pr[terminal verifier accepts ∧ (some stage conclusion fails ∨ the root relation fails ∨
     some IxVM child the circuit accepted has a failing consumer statement)]
  ≤ (q-DLOG terms) + ε_T + ε_I43 + ε_I32 + ε_21 + (collision and fold terms) + ε_root + ε_leaf
```

for BN254 and for BLS12-381 alike, with one named heuristic per in-circuit crossing (the SHPLONK
IOP steps 4→3 and 3→2, then 2→1, 1→root, root→IxVM children),
and the terminal PLONK term itself an assumption (`PlonkBsb22KnowledgeSoundWith`, AGM, concrete
SHA-256). The status of the `q`-DLOG terms is in §12.

## 12. What a consumer verifies, what is proved, what is heuristic

A consumer of an Ix aggregation runs exactly one native verifier. Which one decides which terms of
the final bound are theorems. In both deployments the event bounded is "the native verifier
accepts ∧ some IxVM leaf under the aggregation root has a failing consumer statement"
(`¬ ConsumerHolds d` for the claim of `verify_claim(d)`, or `¬ Consumer2` for a `binding` and a
typing leaf, §6b).

| Deployment | What the consumer verifies natively | Final theorem | Terms that are theorems | Heuristic terms (one per in-circuit crossing) |
|---|---|---|---|---|
| Aggregation root STARK, not wrapped | the root Multi-STARK proof, `ix verify` (`verifyBatchBytes` under the pinned aggregation key) | `Ix.Cert.Aggr.RecursionPcdIxTight.ix_aggregation_consumer_sound_pcd_tight` (IxVM children at depth one), `WireBridge.NativeRootConsumer.ix_aggregation_consumer_sound_pcd_tight` (instantiated with the circuit's child check and the Lean-computed IxVM key), `Ix.Cert.Aggr.RecursionPcdDepth.ix_aggregation_consumer_sound_pcd_depth` / `ix_consumer_depth_le` (any depth) | the root term `∑ i, twoKeyTightErr i NS N Q W`: CertiFRI's random-oracle knowledge bound for the natively verified root, about `10 Q / 2^128` (64.67 / 54.67 / 44.67 bits at `Q = 2^60 / 2^70 / 2^80`, §6c). | `κ Q` (`ChildSoundAfter … VmChildStatement`: the IxVM children verified inside `ix_aggr`); at depth `d`, `∑ k < d, κ k Q` (`ChildKnowledgeAfter`, one per level) |
| Pairing-wrapped, BN254 | the terminal PLONK proof only (`ix verify` on the L3 proof, `l3_verifier.rs`, `IxL3PlonkVerifier.sol`) | `IxCCAiur.Compression.PipelineConsumer.ixvm_pipeline_consumer_sound_bn254` (`_bits`) | none outright; see "The `q`-DLOG terms" below (reduction correctness proved; `q`-DLOG hardness and the budget statement assumed) | `εQ(budget43 tA tET rc43 D) + εQ(budget32 tA tET tE43 rc32 D)` (the SHPLONK pairing steps: proved reduction to `q`-DLOG, assumed hardness and budget), `εT` (native terminal PLONK, concrete SHA-256, AGM), `εI43`, `εI32` (SHPLONK IOP steps), `ε21` (stage 2 → 1 STARK), `εR` (root STARK → accepted tree and its children), `εL` (children → IxVM statements), `εK`, `εB` (BLAKE3 collisions of the run), `εF` (fold challenge) |
| Pairing-wrapped, BLS12-381 | the terminal PLONK proof only | `IxCCAiur.Compression.PipelineConsumer.ixvm_pipeline_consumer_sound_bls12381` | none outright; the same reduction as BN254, over the BLS12-381 instance of the curve-generic SHPLONK algebra | `εQ(budget43 tA tET rc43 D) + εQ(budget32 tA tET tE43 rc32 D)` (as BN254), `εT`, `εI43`, `εI32` (SHPLONK IOP steps), `ε21`, `εR`, `εL`, `εK`, `εB`, `εF` |

In the pairing-wrapped pipeline the aggregation root STARK is verified inside the stage-1 (or
stage-2) circuit with keyed BLAKE3, not natively, so CertiFRI's random-oracle root term of the
first row does not apply there and appears in neither bound; the root crossing is the heuristic
`εR` (`RootChildrenKnowledgeSound`). No STARK proof of the wrapped pipeline is natively verified.

Over the children by kind (§6c) the same rows hold with the by-kind theorems:
`RecursionPcdKinds.ix_aggregation_consumer_sound_pcd_tight_by_kind`,
`WireBridge.NativeRootConsumer.ix_aggregation_consumer_sound_pcd_tight_by_kind`,
`RecursionPcdKinds.ix_aggregation_consumer_sound_pcd_depth_by_kind` (native root with by-kind witnessing), and
`PipelineConsumer.ixvm_pipeline_consumer_sound_bn254_by_kind`, `_bls12381_by_kind` (wrapped, `εR`
from `RootChildrenByKindKnowledgeSound`, `εL` over the IxVM batches the circuit accepts, whole or
range-assembled). External children (shape `17`) carry no IxVM statement in either bound.

### The `q`-DLOG terms

The terms `εQ(budget43 tA tET rc43 D) + εQ(budget32 tA tET tE43 rc32 D)` appear, with the same
statement shape, for BN254 (`ixvm_pipeline_consumer_sound_bn254`, `_bits`) and for BLS12-381
(`ixvm_pipeline_consumer_sound_bls12381`). The algebra is curve-generic
(`ShplonkAgm.ShplonkCurve r`: scalar field `ZMod r`, a group model of the `G1` points, a subgroup
containing every validated point on which the pairing is additive in its first argument, target
group of exponent `r`). Additivity is what the residuals `OptimalAteBilinearBN254` and
`OptimalAteBilinearBLS12381` provide; on BN254 the subgroup is all of `G1`, on BLS12-381 it is the
prime-order subgroup.

**The reduction is a definition.** `ShplonkStageKs.rootReduction Kz V A` runs the stage adversary
`A`, forms the SHPLONK polynomial of its output and returns the root `x` of that polynomial with
`[x]₁ = [τ]₁`. Its parts:
* the opening terms (weighing constant, MSM terms, batching point) are computed by
  `ShplonkTerms.verifyPackedTerms`, an ordinary computable function that repeats the
  verifier's transcript steps; `verifyPacked_terms_sound` proves that on an accepted run the
  deferred pair is exactly `[−κ]G + [z]W₂ + Σ [s_t]T_t − W₁`, `−W₂` with those terms;
* the polynomial `ShplonkCurve.shplonkPolyOf` is built from those terms and the adversary's
  algebraic representation (Mathlib polynomial arithmetic: marked noncomputable in Lean, but a
  determined value);
* `KzgAgm.kzgRootFinder` returns the `KZG` root of the polynomial for the setup
  (`IsKzgRoot`: a root `x` with `[x]₁ = [τ]₁`) and `0` if there is none. At most one exists
  (`isKzgRoot_unique`) and the two properties determine the function on every setup,
  honest or not (`kzgRootFinder_unique`). Its implementation is root finding over the scalar
  field followed by one comparison per root.

So the reduction's output is a function of the setup, the adversary's output and its
representation; no part of it is an arbitrary choice.

**What is proved (no running-time hypothesis).**
* `ShplonkCurve.shplonkPolyOf_root`: in the algebraic group model, an accepted `verifyPacked`
  run whose deferred pair passes the pairing check against honest anchors makes `τ` a root of
  the SHPLONK polynomial.
* `ShplonkStageKs.rootReduction_correct`: on a sample point where the stage verifier accepts,
  the representations are valid and the polynomial is nonzero, the reduction outputs `τ`.
* `ShplonkStageKs.shplonk_stage_fail_le`: for every extractor `E`,
  `Pr[accept ∧ E fails] ≤ Pr[reduction outputs τ] + Pr[accept ∧ polynomial = 0 ∧ E fails]`.

**What is assumed.**
* `QDlogHard Kz BudQ εQ` (standard hardness assumption, per curve): an adversary satisfying the
  budget predicate `BudQ t` outputs `τ` from the setup with probability at most `εQ t`.
* `hRed43`, `hRed32` (the budget statement): the reductions of the composed adversaries
  `adv43 A ET` and `adv32 A ET E43` satisfy `BudQ` at `budget43 tA tET rc43 D = tA + tET +
  rc43.total (D + 1)` and `budget32 tA tET tE43 rc32 D = tA + tET + tE43 + rc32.total (D + 1)`.
  `tA`, `tET`, `tE43` are the budgets of the adversary class and of the extractor classes
  `ℰT`, `ℰ43`; `ReductionCost.total d` is the reduction's own work (decoding the stage bytes,
  recomputing the terms, forming the polynomial, root finding for degree at most `d`). Lean has
  no model of running time, so this is stated as a hypothesis; it is the only statement about
  running time in these theorems.
* `ShplonkIopKnowledgeSound` (`εI43`, `εI32`): the event where the polynomial vanishes
  identically, which no reduction to `q`-DLOG covers; heuristic.

Controls: `not_qdlog_and_budget_of_binding_break` (a class adversary that breaks evaluation
binding on every sample point refutes `QDlogHard` below `1` together with the budget statement
for its reduction); the consistency instances of the pipeline controls take `BudQ` trivial and
`QDlogHard` at error `1`.

The `q`-DLOG terms are therefore a proved reduction plus two assumptions: `q`-DLOG hardness and
the budget statement. The figure `εQ(t) = t / 2^100` (BN254) is a cryptanalytic estimate of the
hardness, not a proved value.

### The final statements of the wrapped pipeline

`ixvm_pipeline_consumer_sound_bn254`: for every adversary `A` of the class `𝒜` (it outputs root
claims `c`, a terminal proof and its representations), there are extractors `ET`, `E43`, `E32`,
`E21` of the chain and `ER` of the root step, each in its class, such that

```
Pr[ plonkVerify vkBytes (terminalPublics (pol.terminalDigest rootKeyPin c)) proof
    ∧ ( ¬ (L3RunNonRootConclusionBN254 P anchors c ∧ AcceptRoot P (c, rootKey) rootProof)
      ∨ the root relation fails for ER's children
          (an accepted ix_aggr tree whose statement c binds, whose child key/claims bytes are
           those of ER's children, each accepted by the circuit's child check)
      ∨ consumerFailsList kA kV idx (ER's children) ) ]
  ≤ (εQ (budget43 tA tET rc43 D) + εQ (budget32 tA tET tE43 rc32 D)) + (εT + εI43 + εI32 + ε21 + εR + εL)
    + (εK + εB + εF)
```

Here `rootKey` and `rootProof` are the bytes the chain's extractors returned, not bytes chosen by
`Classical.choice`. For `_bits` the first group is `(budget43 tA tET rc43 D + budget32 tA tET tE43 rc32 D) / 2^100`.
`ixvm_pipeline_consumer_sound_bls12381` has the same event with `L3RunNonRootConclusionBLS12381`
and `terminalPublicsBls`, bounded by the same expression with the BLS12-381 setup, `q`-DLOG instance and IOP errors.

The event covers every IxVM child the circuit accepts. No runnable-check restriction narrows it
(§11a). Every failure event is an event of the experiment over `Ω`, and no disjunct is a closed
existential. The full statements are locked in `IxCCAiur/IxCCAiur/Compression/PipelineAudit.lean`
(`pp.deepTerms`, no `⋯`), and their definitional closure is in
`IxCCAiur/IxCCAiur/Compression/PipelineClosureManifest.lean` (`Tests/Fixtures/pipeline-closure-manifest.txt`).

### Hypotheses of the wrapped-pipeline theorems

Each named assumption gets one sentence on what it asserts about the real system.

| Hypothesis | Kind | What it asserts about the real system |
|---|---|---|
| `L : IxVMLink kV sysV TV idx` | Bridge link; from runnable checks for the Lean-computed IxVM key (`ixvmLink_formalKey_of_checks`, `_of_fastChecks`, §6b), evaluated as below | The deployed IxVM key is the lowered IxVM program. |
| `hPinned : ManifestPinned sha256 P.manifest` | Equalities on the stage manifest bytes; decidable, not evaluated on a release manifest (only a toy manifest inhabits it) | The stage manifest is the released one. |
| `hCfgPol` | Equality on the pinned final configuration; decidable, not evaluated on a release configuration | Stage 4's policy digest is the manifest policy's. |
| `hbind : ClaimsBindingPinned P.claimsBindStmt` | Hypothesis pinning a semantic parameter (no claims codec exists in the tree) | Root claims bytes and aggregation statements determine each other. |
| `dec4`, `bridges : CompilerBridgesBN254 key arg P anch dec4` (`TerminalToStage4DecBN254`), `CompilerBridgesBLS12381` | Open Prop | The PLONK export of the stage-4 program is correct, and `dec4` reads stage 4's key and input bytes off the export's wires. |
| `hHonest`, `Kz`, `hτ` | Setup model | The pinned anchors come from a setup with one honest contributor. |
| `hQ : QDlogHard Kz BudQ εQ` (each curve) | Standard hardness assumption | No algorithm satisfying the budget predicate at `t` finds `τ` from the setup with probability above `εQ t`. |
| `hRed43`, `hRed32` (each curve) | Budget statement, the only statement about running time (Lean has no model of running time) | The reduction `rootReduction` (a definition; its correctness is proved) on `adv43 A ET` (resp. `adv32 A ET E43`) satisfies the budget predicate at `tA + tET + rc43.total (D + 1)` (resp. `tA + tET + tE43 + rc32.total (D + 1)`): the adversary's and extractors' budgets plus the reduction's own work. |
| `hT : PlonkBsb22KnowledgeSoundWith key arg 𝒜T ℰT εT` (BLS: `PlonkBsb22KnowledgeSoundBls`) | Named heuristic | An adversary that gets the native terminal verifier (concrete SHA-256) to accept a digest has an efficient extractor of a satisfying wire assignment, except with probability `εT`. |
| `hI43`, `hI32 : ShplonkIopKnowledgeSound … 𝒜 ℰ ε` (each curve) | Named heuristic | When stage 4 (resp. 3), with its concrete BLAKE3 transcript, accepts a stage-3 (resp. 2) proof whose opening is an exact identity, an efficient extractor returns the inner stage's input bytes and a compiled witness, except with probability `ε`. |
| `h21 : Stage21KnowledgeSound … 𝒜21 ℰ21 ε21` | Named heuristic | When stage 2's in-circuit STARK verifier accepts a stage-1 proof, an efficient extractor returns accepted stage-1 bytes and a compiled stage-1 witness, except with probability `ε21`. |
| `hRC : RootChildrenKnowledgeSound … dV dA 𝒜R ℰR εR` | Named heuristic | When the outer stage's in-circuit STARK verifier accepts the root proof, an efficient extractor returns the children of an accepted aggregation tree bound to the claims, each accepted by the circuit's child check, except with probability `εR`. |
| `hL : KnowledgeSoundAgainst (ksLeaf … (ChildAcceptedInCircuit dV dA)) 𝒜L εL` | Named heuristic | A child list the circuit's child check accepts has every IxVM child's statement true (base-field statement, runtime facts, claim), except with probability `εL`. |
| `hK`, `hB3` | Named heuristic | Concrete BLAKE3 has no collision found by the class's adversaries, except with probability `εK` (`εB`); false for the class of all adversaries (`ChainAudit.not_blake3CollisionResistant_all`). |
| `hF` | Named heuristic | The run's BLAKE3-derived fold weight avoids the at-most-one bad value, except with probability `εF`. |
| `𝒜 A`; `closure : ChainClosureToRoot{BN254,BLS12381} …`; `closureR`; `hclose` | Adversary classes and their closure under composition with extractors of the classes | Each composed adversary (`A` followed by class extractors of the previous crossings and a fixed post-processing) lies in the class of the assumption it is fed to. No closure ranges over arbitrary functions. |
| `hAlgT`, `hAlg43`, `hAlg32` | Adversary class | The adversary is algebraic: its representations of the group elements it outputs are correct. |

### Checks the circuit does not make

The leaf heuristic is about the circuit's own child check. A child that the check accepts but that
violates a conjunct of `MirrorRunnableFull` falls under the heuristic directly, with the runtime
facts as part of its statement (§11a). The table records, per unenforced check, whether such a
child could carry a false statement. Verdicts are from `docs/deployed-verifier-gaps.md` and use
its labels: "proved", "argued, not proved", "enforced (citation)".

| Check (conjunct of `MirrorRunnableFull`) | Reachable by an accepted child? | Can such a child have a false statement? |
|---|---|---|
| One claim per shard (`preambleClaimsOk`) | Only for a standalone batch; every deployed consumer pins ≤ 1 claim | No: derivable from mirror acceptance and ≤ 1 claim (proved, `preambleClaimsOk_of_claimsAtMostOne`); affects the error term's size only |
| Claim length ≤ the key's maximal lookup length | Only if the key's longest lookup is shorter than the pinned claim | Not soundness-relevant given that key property (argued, not proved; the key property is not yet evaluated on real keys) |
| Shard and message parts of the claims bound | No (proved) | — |
| Quotient-domain bound `k + log₂ qd ≤ 32 − logBlowup` (in `shapeOk`) | Yes, by an honest proof with a very large trace (≥ `2^(33 − logBlowup − log₂ qd)` rows): the circuit accepts, CertiFRI rejects | Argued not: CertiFRI's soundness lemmas discard this conjunct and only completeness uses it (argued, not proved) |
| Rest of `shapeOk`, `zetaOk`, `pinningPointOk`, shape and byte checks | — | Enforced (citations in `docs/deployed-verifier-gaps.md`) |
| `tensorCapOk` | Only through the key | It is used by CertiFRI's batching bound; needs a once-per-key check (argued, not proved) |
| `proofLayoutOk`, `pcsLayoutOk`, most of `inputLayoutOk` | No known violating case; hold on the three fixtures | At worst CertiFRI rejects (completeness), since the circuit absorbs every value it reads before sampling (argued; the identities are not proved) |
| Non-empty fixed batch | No (proved for the mirror, `Canonical.lean`) | — |
| Transcript buffer bounds | Argued unreachable from trace heights (argued, not proved) | — |
| Rejection-sampling cap | Yes: the deployed samplers have no fuel bound, the strict mirror caps at 64 rejected words and CertiFRI's verifier at 256. The circuit's child check is the lenient mirror (`aggrVerifyChildBytesF fuel`, `ChildAcceptedInCircuitL`, at a fuel derived from the execution bound); the CertiFRI bridge applies when every sample rejects fewer than 256 words, a runnable child condition. This is the third acceptance difference between the deployed circuit and CertiFRI (after the quotient-domain bound and the buffer bounds) | Estimate under a random hash: a sample rejecting 256 words has probability about `Q · 2^-2048`; not a theorem |

No soundness break of the deployed circuit is known. CertiFRI acceptance of every circuit-accepted
child is false (quotient-domain, buffer-bound and rejection-sampling rows), so no hypothesis of the
headlines asserts it. The by-kind child predicates (`WireBridge.AggrChildren.WholeVmAccepted`,
`AggrAccepted`, `ExternalAccepted`, §6c) are stated over the strict `aggrVerifyChildBytes` and
`verifyBatchBytesCore`; they move to the lenient mirror when it lands. Once the
deployed program is the strict entry (`verifyRootBytesStrict`, every runnable check inside;
`verifyBatchBytesPinned_of_strict`), every accepted child is runnable and the leaf heuristic's
content is the base-field statement alone (`vmChildStatement_of_strict`).

### Evaluated checks for the IxVM key link

These are results of running compiled code, not kernel theorems: the compiled Lean functions are
trusted to agree with their definitions (the compiler and runtime are in the trusted base), and
no `decide`/`native_decide` proof records them.

* **Root checks.** The compiled `root-checks` executable (`Tests/Ix/RootChecks.lean`, `lean_exe
  root-checks`) on the real IxVM certificate evaluates every conjunct of `rootChecksB` to `true`
  (`shapedCheckFast` 145 s and `rootChecksB` 153 s, with 31 min 2 s wall time on one
  core including certificate construction). With
  `ixvmLink_formalKey_of_fastChecks` this is the hypothesis `rootChecksB … = true` from which
  `IxVMLink` follows for the Lean-computed IxVM key.
* **Key parity.** The compiled key-parity test (`Tests/Ix/KeyParity.lean`) finds the Lean-computed
  IxVM key bytes (`formalKeyOfCert`) byte-equal to the Rust key emitted by `ix prove id`. Both are
  1,511,555 bytes with BLAKE3 `d8d4aa1d…32e3`. That equality carries the link from the
  Lean-computed key to the key `ix verify` uses.

### Controls

The hypotheses are jointly satisfiable, but only by classes that contain no cheating adversary.
An earlier version of this section said "every hypothesis is satisfiable, and none makes the
bound trivial". That was false: with the leaf closure ranging over every root extractor, the
hypotheses were jointly unsatisfiable below error `1` (`not_leaf_closure_all_extractors`,
`PipelineConsumer.pipeline_old_leaf_closure_contradictory`), and the honest instance given then
needed `AcceptedVmHolds` ("the circuit accepts no false IxVM child"), which a fixed hash violates
by counting. The current controls:

* `bn254_pipeline_hypotheses_one`, `bls12381_pipeline_hypotheses_one`: every class `fun _ => True`,
  every extractor class `fun _ _ => True`, every error `1`; all assumptions and closures hold. The
  bound is then `≥ 1`, so this instance says nothing beyond consistency.
* `pipeline_new_assumptions_honest`, `bn254_pipeline_hypotheses_honest`,
  `bls12381_pipeline_hypotheses_honest`: every assumption holds with error `0` and every closure
  holds. The classes are the adversaries whose runs are honest, with honest extractors at every
  crossing: a top adversary is in the class when, along every chain of class extractors, each
  composed adversary has an extractor that is correct on every sample point, and the root
  extractor's children have their statements. No hypothesis on the world is needed (no
  `AcceptedVmHolds`); `RecursionChain.leaf_hypotheses_honest_with_false_accept` shows the instance
  coexists with an accepted false child list. These classes contain no cheating adversary. That
  the intended class of real adversaries satisfies the hypotheses is exactly the heuristic (§3a).
* Refutability: `not_pipeline_new_assumptions_all` (the leaf assumption fails against all
  adversaries below `1` as soon as the circuit accepts a child list with a false statement; the
  root assumption with children fails as soon as the root verifier always accepts claims with no
  valid tree), and the chain's `not_…_of_false_accept` in `ChainModels`.
* Negative results, pinned: `RecursionChain.not_leaf_closure_all_extractors` and
  `ChainModels.not_closure_all_extractors_43_bn254`. A closure over every function, together with
  the assumption at error below `1` and one accepted false statement, is contradictory.
* `pipeline_event_not_trivial`: if the terminal is always accepted while a stage conclusion
  fails, the event holds everywhere for every extractor, so no bound below `1` holds.

### Bits

Terms that are theorems under the stated hypotheses:

| Deployment | Term | Status | Bits |
|---|---|---|---|
| Not wrapped (native root) | `∑ i, twoKeyTightErr i NS N Q W` | Proved (CertiFRI's random-oracle bound for the natively verified root) | 64.67 / 54.67 / 44.67 at `Q = 2^60 / 2^70 / 2^80` (§6c) |
| Wrapped, BN254 | `(budget43 tA tET rc43 D + budget32 tA tET tE43 rc32 D) / 2^100` | Reduction and its correctness proved; `q`-DLOG hardness at 100 bits (a cryptanalytic estimate) and the budget statement `hRed43`, `hRed32` assumed | `100 − log2(budget43 + budget32)` *if* the budgets are as stated, e.g. about 39 at budgets `2^60`; not a proved figure |
| Wrapped, BLS12-381 | `εQ(budget43 …) + εQ(budget32 …)` | As BN254: reduction proved; `q`-DLOG hardness for the BLS12-381 setup and the budget statement assumed | none stated by a theorem; `q`-DLOG at the BLS12-381 setup is estimated in `docs/endpoint-security-review.md` |

The heuristic terms have no proved value. The figures below are what one would expect if each
concrete hash behaved as its idealisation *and* each in-circuit verifier were as strong as the
idealised one. They are estimates, not theorems:
* `εT ≈ t / 2^100` (BN254) or `t / 2^113` (BLS12-381);
* `εI ≈ (t+1) d / r`;
* `ε21`, `εR` ≈ CertiFRI's single-proof figure `(3/4) t / 2^128 + (3/2) t^2 / 2^256`;
* `εK`, `εB ≈ t^2 / 2^256`;
* `εF ≈ t / r`.

For `εL` (and `κ Q` of the native-root row), an earlier version quoted "about `5 Q / 2^128`,
CertiFRI's figure for the IxVM key". That figure is CertiFRI's random-oracle bound for a natively
verified proof. `εL` is the error of a different verifier: the circuit's child check with concrete
keyed BLAKE3, which accepts some proofs CertiFRI rejects (the quotient-domain row above). The
`5 Q / 2^128` figure is therefore an estimate only under two further heuristics: that keyed BLAKE3
behaves as the oracle, and that the unenforced checks do not matter for soundness (argued, not
proved, above). Under all of these estimates the wrapped BN254 total is dominated by `εT` and the
`q`-DLOG terms, about `100 − log2(3 t)` bits. That figure is a statement about the heuristics.
