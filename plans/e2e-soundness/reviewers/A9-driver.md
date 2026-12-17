# A9-driver: proving driver, sharding/partitioning, aggregation orchestration

Tree: `/home/sam/repos/ix.audit-694` @ `3772dda3b`. Static review only.

Main conclusion: the verifier does **not** reuse Rust sharding or controller logic.
`ix verify --aggregate --ixe E --ixes M` rebuilds the expected root claim in pure Lean.
No `@[extern]` appears in `Ix/Shard`, `Ix/Aggr`, `Ix/IxVM/ClaimHarness.lean`,
`Ix/IxVM/ClaimSeeds.lean`, `Ix/AssumptionTree.lean` or `Ix/Merkle.lean`. Lean then
audits that root against the `.ixe` and requires the proof's bundled claim to equal it
before any STARK check. So the bugs that matter for soundness in my area come from
statements that are weaker than the user expects, or from what is printed. I found
none that accepts a false statement.

## Findings

### A9-1: Constants that use sorryAx or native evaluation (`ofReduceBool`/`ofReduceNat`/`trustCompiler`) are silently dropped from `CheckEnv` roots; verify accepts with exit 0
- Severity: **Medium**. Tags: `DOC-MISMATCH`, statement weaker than what was asked.
- Confidence: confirmed.
- Locations:
  - `Ix/IxVM/ClaimSeeds.lean:91-172`. `inertRoots` covers the inert roles (sorryAx = role 58; `Lean.trustCompiler`/`ofReduceBool`/`ofReduceNat` = roles 103/106/107, `IxCK/Kernel/Audit/Roles.lean:119,164-168`) plus the native-eval aux axioms. `inertUsers` is their transitive closure over users. `claimableConsts` = in-logic constants minus `inertUsers`.
  - `Ix/Shard/Environment.lean:39-63` (`ownedConstsPer`) and `:216-225` (`coveredOwnersWithGraph`): inert users are "owned by no shard, claimed by none".
  - `Ix/Aggr/Verification.lean:25-63` (`auditAggregateConstantsWith`) audits against `claimableConsts`.
  - `Ix/IxVM/ClaimHarness.lean:849` (`envCanonicalTree`, which backs `ix tree env`) also excludes them.
  - `Ix/Cli/FormalAggregate.lean:1446-1448,1459-1461`: the only signal is a count-only stderr `note:`. `Ix/Shard/Environment.lean:239-244` adds a count-only stdout `[shards] N const(s) using an inert axiom … set aside`.
- What is wrong: a user proves and verifies an environment in which some theorems use `sorry` or `native_decide` (`decide +native`). `ix verify --aggregate <root> --ixe E --ixes M` succeeds with exit 0 and prints:
  - `kind: check-env (every constant of an environment type-checks …)`
  - `axioms: the standard three only (propext, Classical.choice, Quot.sound)`

  Every such theorem, and everything that transitively depends on one, is missing from the subject set. No flag turns this into a refusal: `rg inert` finds no hit in `ClaimPolicy.lean` or `VerifyCmd.lean`, and `--require-theorem` does not touch it. The docs' step-5 self-audit (`docs/claims.md:283-288`: compare the printed root with `ix tree env`) cannot catch it either, because `ix tree env` drops the same constants. `docs/claims.md:12,24` says the verifier is fail-closed and that "extra axioms beyond the standard three" are **Refused**. That is true for user `axiom`s, which land in `ctx.axioms`. It is not true for sorryAx or native-eval axioms: they lead to exclusion, not refusal. The only disclosure I found is a performance note in `README.md:180-183` ("4 inert roots and 2 records that depend on those roots").
- Scenario: a third party ships `E.ixe` + `M.ixes` + an aggregate root whose headline theorem is closed by `native_decide` (or `sorry`). The verifier accepts. The only signal is "k const(s) using an inert axiom … set aside" among the routine outside-logic notes, and the outside-logic note appears on every real environment (931 records for Init+Std).
- Refutation attempts:
  - A direct `Check` claim on such a constant cannot be proved: IxVM refuses inert seeds (`KernelClaim::assert_claimable`, as `Ix/IxVM/ClaimHarness.lean:608-617` states). So the gap is limited to environment-level roots.
  - Exclusion is deterministic from the `.ixe` on the verifier side, so a prover cannot widen it.
  - Searched docs/claims.md, docs/security.md, docs/cli.md and README for `sorryAx`/`inert`/`native_decide`/`excluded`: no disclosure in the claim docs.
- Fix direction: refuse a root whose `.ixe` has non-empty `inertUsers` unless an explicit flag (e.g. `--allow-excluded-inert`) is passed, and list the excluded addresses/names. Document the exclusion in the policy table of `docs/claims.md`.

### A9-2: Plain `ix verify --aggregate <root>` binds no environment and does not say so; sharded roots are non-canonical, so the documented root comparison cannot succeed
- Severity: **Low**. Tags: `DOC-MISMATCH`.
- Confidence: confirmed.
- Locations:
  - `Ix/Cli/FormalAggregate.lean:1433-1437,1478-1555`: with no `--ixe`/`--ixes`, `expected = none`. Output is `ok: aggregate … verifies claim …` and the policy statement, with no warning that coverage was not checked.
  - `Ix/Aggr/Parameters.lean:27`: `defaultStructuralAbove = 0`, so every join of a multi-shard plan is structural (`Ix/Aggr/Reference.lean:95-101`) and the root subject is the free-form `nodeHash(left,right)` tree (`Ix/Aggr/Host.lean:157-160`).
  - `Ix/Cli/ClaimPolicy.lean:711-713` prints `subject: the constants of the canonical tree with root {r}`, which is false for such roots.
  - `docs/claims.md:285-288` (step 5) tells users to compare that root with `ix tree env` / `ix claim check-env`, both canonical (`Ix/IxVM/ClaimHarness.lean:849`, `Ix/Cli/ClaimCmd.lean:119`).
  - `--ixe` without `--ixes` (`FormalAggregate.lean:1438-1449`) recomputes the canonical root, so it rejects every multi-shard root (fail-closed).
- Effect: for sharded proofs, the coverage guarantee exists only with `--ixe --ixes` and the prover's `--structural-above`. The CLI never tells a user that it skipped that check, and the documented manual alternative never matches. No false statement is accepted: the root's leaves are bound by the Merkle hash. But a user who runs only `ix verify --aggregate <root>` gets "ok … every constant of an environment type-checks" with nothing tying it to their `.ixe`. That includes a root of an honest subtree: `ix aggregate --subtree` whose subtree has no outstanding assumptions (`FormalAggregate.lean:790-798,1079-1084`).
- Refuted: a malicious structural root equal to the canonical root of the full environment would need the same leaves (Merkle binding), so a wrong-coverage root cannot pass a step-5 comparison. The issue is usability and documentation, not soundness.
- Fix direction: when `--ixe` is absent, print "environment not bound; coverage not checked — pass --ixe and --ixes". Say "structural tree" when the root is not canonical. Fix step 5 to require `--ixe --ixes`.

### A9-3: Hypothesis `NoBlockAssumedRef` of the sharded IxVM-A theorem is checked by no verifier stage
- Severity: **Low**. Speculative: it needs a crafted `.ixe` and an IxVM-kernel behaviour I did not confirm.
- Locations:
  - Hypothesis: `Ix/Cert/Aggr/IxVMAConditionalShardBridge.lean:161-175`.
  - Circuit: `IxVM_A/IxVM_A/Source/KernelClaim.lean:480-490` ("an assumed constant is not loaded"; `assert_not_block_ref` is skipped when the address is in `asm`).
  - Not checked in `Ix/Shard/Environment.lean` (`shardsCover`), `Ix/Shard/Manifest.lean` (DAG gate) or `ClaimPolicy` (which only prints it, line 615).
- What is wrong: a shard's frontier (`Ix/IxVM/ClaimHarness.lean:627-635`) consists of `walkEdges` targets. A record that names another shard's `Muts` block at a used reference index yields an assumption of that block. Honest Ixon compilation never emits that, but a crafted `.ixe` can. The verifier's partition gate does not reject it, and IxVM-A skips the block-reference assertion for assumed addresses. Whether the kernel then mistypes the reference is IxVM territory. I did not check IxVM-C (`IxCCAiur/IxCCAiur/IxVM/ClaimVerify.lean`).
- Fix direction: add a `NoBlockAssumedRef` check to `coveredOwnersWithGraph` (reject any used-index edge to a `Muts` block outside the owner's shard), or assert it in-circuit for assumed refs.

### A9-4 (Info): the aggregation theorems assume `WellFounded Dep`, but in-circuit F52 discharge already enforces an order
- No soundness impact; I record it so the lead does not chase "cyclic assumptions" leads.
- The circuit enforces one-directional discharge:
  - flat pairs: `MultiStark/MultiStark/Modules/Aggregation.lean:403-427` (only right-only candidates are discharged against `left_subjects`; left and shared candidates must be carried);
  - structural pairs: `:448-499` (`source == 2`, path folds to `left_root`, last sibling `== right_root`).
- Consequence: a root with `assumptions = none` implies that the in-order leaf sequence of the tree is a topological order of the "assumes" relation. An A⇄B assumption cycle always leaves one assumption outstanding, and policy and the audit then refuse the root.
- Content addressing additionally makes the constant dependency relation acyclic. The Lean model comment in `Ix/Aggr/Verification.lean:76-98` describes two-way discharge, which is weaker than the circuit, so the model over-approximates safely.

## Answers to the brief's questions (condensed)

**Q1: semantics of a sharded `CheckEnv` proof.**
- **Partition.** `.ixes` holds block lists plus an aggregation tree. Lean parses it with bounds checks (`Ix/Shard/Manifest.lean:154-237`; tree leaves must be a permutation of the shard ids, depth ≤ 4096).
- **Leaf k** proves `CheckEnv(ctx, canonical(claimableOwned_k), canonical(frontier_k))`:
  - `claimableOwned_k` is every constant whose check-schedule block (projections map to their `Muts` block) is listed in shard k, minus outside-logic and inert users;
  - `frontier_k` is the `walkEdges` of owned constants that are in `env.consts` and not owned by k;
  - `ctx.axioms` is the whole environment's user-axiom tree.

  (`Ix/IxVM/ClaimHarness.lean:608-680`, `Ix/Shard/Environment.lean:39-63`.)
- **Join** (flat): subjects = disjoint canonical union; **structural**: subjects = `nodeHash(L,R)` with `L≠R`. In both: assumptions = `A_L ∪ (A_R ∖ S_L)`; spec, binding and validator equal; axiom trees unioned.
- **Root**: a `CheckEnv` with `assumptions = none`, or after shapes 13/14 validator 4→3 when a binding proof is discharged.
- (i) **Coverage (every claimable constant CHECKED exactly once).** Not enforced in-circuit (structural joins skip disjointness). Enforced only by `ix verify --aggregate --ixe --ixes`: `shardsCover` (blocks disjoint, every claimable constant owned, unparsed = fail), then `expectedFromManifest`, then `auditAggregateConstantsWith` (root leaves == claimable set; no missing, foreign or duplicate leaves; no assumptions), then claim equality (`FormalAggregate.lean:1450-1462,1492`). Plain `ix verify --aggregate` gives none of this (A9-2). `--partition-only` checks the partition and prints reconstructed shard claim digests; no proof is involved (`FormalAiur.lean:2735-2739`).
- (ii) **Discharge (every ASSUMED dependency checked by another leaf).** Aggregate route: in-circuit F52, plus the policy refusal of a root with assumptions, plus the audit. Direct multi-proof route (`ix verify p1…pn --ixe --ixes`, no `--aggregate`): off-circuit. `assumptionsDischarged := !expected.isEmpty && shard.isNone` and requires every recomputed shard claim to be covered by a verified proof (`FormalAiur.lean:2859-2860,2883-2885`). This is sound: frontier constants are claimable, so coverage gives each one an owner.
- (iii) **Well-foundedness.** Circuit: F52 (A9-4). Verifier: `shardPartitionDagOk` inside `shardsCover` (Lean, `Manifest.lean:395-399`). The honest splitter matters for completeness only.
- (iv) **Axioms, sorryAx, unsupported constants.** User axioms go into `ctx.axioms` and are refused without `--allow-axioms`. Inert users and outside-logic constants are excluded and only counted (A9-1). Unparseable records fail coverage. Constants IxVM cannot check stay subjects, so proving them fails (completeness only).

**Q2: rebalance and backfill (`c7ba3830f`).**
- `rebalance_static` mutates one `shard_of` vector, so every block stays in exactly one shard. Legality goes through `best_legal_move`.
- `backfill_ready_join` only reorders work: a join must have both child slots filled, and the slot must be neither retired nor already dispatched.
- Neither is trusted: the verifier re-validates any manifest in Lean, and `ix prove`/`ix aggregate` print a root only after `accept` (`FormalAggregate.lean:759-780`). No soundness impact found.

**Q3: shard-scoped `VerifyParams` and fast-exit ch8 extraction (`3772dda3b`).**
- `VerifyParams` is prover-built advice: which constants and blobs are installed into the compiled IxVM run. `args` (the claim digest) is unchanged.
- `pure_verify_shard_static_scope` only shrinks the installed set. A non-empty output triggers a retry with the full scope or an error (`aggregate.rs` diff; `tools.rs:636-683`).
- The fast-exit (`skip_extract` / `KeepEager`) returns the already-successful eager record instead of re-executing. It skips no verifier step.
- Callers reject non-empty output (`tools.rs:927,980,1036`). The aggregator also requires a 10-word IxVM child claim, which leaves no room for outputs (`Aggregation.lean:685-690`).
- The controller verifies children natively before folding (`aggregate-controller/src/aggregate.rs:128,281`; `store.rs:283-306`), and the circuit verifies them again (`aggr_verify_child`, `Aggregation.lean:670-679`).

**Q4: claim construction.**
- The root claim is taken from the wrapper but is bound into the STARK public input (`Aggr.pubInput allowed (ser claim)`, `FormalAggregate.lean:681-694`).
- The `allowed` blob (IxVM/self VK digests and entry indices) and the aggregation entry index come from pinned keys, not from the envelope.
- Policy checks spec digest, binding (default or discharged), axioms, `bindingAssumed` and assumptions (`ClaimPolicy.lean:305-339`).
- With `--ixe --ixes`, every field is compared against the Lean recomputation.
- Shard count and `row_cap` are not claim fields. Store objects are re-hashed on every read path I traced (`Compression.lean:85-100`, `FormalAiur.lean:2185-2190`, `FormalAggregate.lean:725-730`).

**Q5: flags.**

| Flag | Changes the statement? | Visible to the verifier? |
|---|---|---|
| `--assume-binding` | Yes: validator 4 | Refused unless `--allow-assumed-binding` or a root discharge; aggregate requires `--binding-proof` |
| `--binding-proof` | No: shape 13/14 checks spec and binding equality in-circuit (`Aggregation.lean:816-846`) | n/a |
| `--structural-above` | Root shape only | Mismatched value: verify fails |
| `--subtree` / `--reprove-slot` | Yes: a slot claim, possibly with assumptions | `acceptSlot`; policy refuses outstanding assumptions |
| `--wrap-root`, `--lanes`, `--plan-only` | No | n/a |
| `--aggr-mode` | Key/`allowed` selection only | Mismatch diagnostics |

"Structural" joins are proved in-circuit. "Structural" only means the subject trees are not opened or merged.

**Q6: catalog, dynamic link, linked `CheckEnv`.**
- Catalog: members are recomputed from piece bytes, re-hashed against the manifest's file hashes. Each member's claim (from `.ixes` with coverage, or canonical) is admitted individually by `ClaimPolicy`. The root is recomputed (`CatalogPlan.lean`) and compared before verification (`CatalogAggregate.lean:33-110,314-339,376-379`). I saw no way to launder member policy through the root.
- Shape-17 bridge certificate: in-circuit, validator 3, no axioms, no assumptions, matching spec and binding (`Aggregation.lean:1411-1464`).
- Linked and eval-discharged claims go through the standard `refusal` on the underlying `(ctx, assumptions)` (`ClaimPolicy.lean:869-883,964-1010`).

**Q7: on-disk state and TOCTOU.**
- Shard-proof index entries and aggregate-cache entries are hints. They are re-hashed, claim-compared and natively verified before reuse (`ShardProofIndex.lean`; `store.rs:243-310`; `FormalAggregate.lean:879-895`).
- The final acceptance always recomputes the statement.
- `IX_TILING2_OUTER_DIR` and `IX_DEFAULT_BINDING_PROOF` inputs are digest-pinned.
- I found no swap that yields acceptance of a different statement.

**Q8: Rust integers.** No Rust-computed value reaches an accepted claim unchecked: the controller's statements must equal Lean's. `.ixes` writer casts (`shard.rs` `as u32`) feed a manifest that Lean re-validates.

## Boundary assumptions (for cross-check)
1. IxVM leaf semantics: every used reference of an owned constant is owned or in the claimed assumption tree; subjects are checked; inert and outside-logic seeds are refused; safe→unsafe/partial references are rejected. IxVM-A treats partial as unsafe (`IxVM_A/IxVM_A/Source/KernelCheck.lean:14-30`); I did not check IxVM-C.
2. `NoBlockAssumedRef` (A9-3) for IxVM-A, and its analogue for IxVM-C.
3. Aggregation circuit: child verification, preimage loads, `leafHash`/`nodeHash` domain separation, zero-address padding never a valid child root, flat canonical-tree checks (`Aggregation.lean:740-772`).
4. Compiled IxVM (`PureVerify`) must reject runs that are missing a needed installed constant. `VerifyParams` scoping (3772dda3b) is only advisory.
5. Pinned keys and identity blob (`FormalKeys`, `verifyContextCore`).
6. `19a63082d` (ROM narrowing, DynamicChunks) changes prover witness and trace generation only. I assumed no verifier path consumes execution records. Only the `rom.rs` diff was read.

## Verified sound
- Lean-only re-derivation of the expected root, the audit, and the claim equality check before STARK verification (see Q1). No Rust FFI on the derivation path.
- `shardsCover`: duplicate block, unowned constant, unparsed constant and DAG failures are all fail-closed (`Ix/Shard/Environment.lean:245-258`).
- Even with `--allow-assumptions`, an `--ixe --ixes` root with outstanding assumptions is rejected by the audit (`Verification.lean:27-28`).
- F52 one-directional discharge in both flat and structural pair circuits.
- Store and cache re-hashing on the verifier and controller read paths.
- 3772dda3b fallback and fast-exit paths never return a record with non-empty output as success.
- c7ba3830f preserves one-owner-per-block. Backfill does not double-dispatch (`retired`/`dispatched` guards).
- Catalog member recomputation and per-member admission.
- Multi-proof direct-route assumption discharge requires full coverage of the recomputed shard claims.

## Coverage
- **Read in depth:**
  - `Ix/Shard/{Check,Environment,Manifest}.lean`; `Ix/Aggr/{Host,Protocol,Reference}.lean`; `Ix/Aggr/Verification.lean` (lines 1-110).
  - `Ix/Cli/FormalAggregate.lean` (lines 1-120 and 440-1559); `Ix/Cli/VerifyCmd.lean`; `Ix/Cli/FormalAiur.lean` (lines 2560-2885); `Ix/Cli/ClaimPolicy.lean` (lines 227-440, 590-860, 860-1100).
  - `Ix/Cli/CatalogAggregate.lean`; `Ix/Aggr/CatalogPlan.lean`; `Ix/IxVM/ClaimHarness.lean` (lines 518-700, 830-850); `Ix/IxVM/ClaimSeeds.lean` (lines 60-175); `Ix/Cli/ShardProofIndex.lean`.
  - `MultiStark/.../Aggregation.lean` (lines 370-900, 1411-1500).
  - Diffs: `3772dda3b` (`tools.rs` and `aggregate.rs` in full; `lazy_assumed.rs`: `expand_params_filter_with_roles`, `pure_verify_static_scope`, `pure_verify_shard_static_scope`) and `c7ba3830f` in full.
- **Skimmed:**
  - `ProveBindingCmd`, `AggregateCmd`, `ShardCmd` (head only); `aggregate-controller/src/store.rs`; `19a63082d` (`rom.rs` only); `README.md`/docs sections.
  - `lazy_assumed.rs::extract_needed_assumed_if_prunable`: not read in depth. It is prover-only.
- **Not reached:**
  - Most of `lazy_assumed.rs` (9.4k lines) and `ix-prover/src/aggregate.rs` beyond the diff.
  - `aggregate-controller` `lanes.rs` beyond the diff, plus `statement.rs`, `plan.rs`, `catalog.rs`, `discharge.rs` (read only in grep).
  - `ixon/src/shard.rs` beyond the diff; `crates/ffi`; `Ix/Check.lean`, `Ix/Catalog.lean`, `Ix/Prover/`, `Ix/DynamicLink/{Codec,Soundness}.lean`, `Ix/IxVM/Refinement`.
  - Shape-18 circuit body; range shapes 10-12; `RefineCmd`; `ProveCmd`.
