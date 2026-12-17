# R8-logup-budget: LogUp integer soundness, end to end (round 2)

Trees: Ix `/home/sam/repos/ix.audit-694` @ 3772dda3b; CertiFRI `/home/sam/repos/CertiFRI.audit-05` @ 784c2b8.
This was a static review: nothing was built or run. I read every Lean theorem statement and hypothesis cited below. Proof bodies are kernel-checked and are covered by the CI axiom fences; I did not re-verify them.

## Verdict

**Default `ix verify` on a direct IxVM-C batch.** The claim "accepted ⇒ every looked-up fact was provided by a constrained row" is backed end to end by theorems plus executed checks. Three trust points remain:
- the Lean compiler evaluates the CI gates and the verifier faithfully;
- the disclosed fact that the `ProgramLink` hypotheses are discharged in CI (not by the kernel, not at verify time);
- the probabilistic error terms.

The chain does **not** depend on the Rust/Lean "BoolAnalysis" row-weight analyser or on its "2^63 send budget". The integer bound the theorem uses comes from two places:
- **Requires are 0/1.** `checkChipEnables` makes every require (send/memory) multiplicity 0 or 1 on every row, padding rows included. That is proved sound and evaluated on the shipped certificate by the `ixcc-aiur` CI job.
- **Total count is below 2^63.** CertiFRI's executed lookup-row budget bounds `Σ_shards Σ_circuits 2^ld · #lookups ≤ lookupRowsBudget < 2^63` (proved: `lookupRowsBudget_lt`).

Provide-side multiplicities are free field elements, and the argument does not need them bounded. A nonzero provide multiplicity forces `activation = 1` through the AIR constraint `(1−act)·mult = 0` plus boolean activation, so every providing row is a satisfied function step. Fixed-table rows are committed map claims.

This resolves A8-aiur-rust-1 as **doc-only for the proved path** (R8-2).

**Exception: aggregation-c's own batches.** The same link hypotheses (`checkChipEnables`, `Shaped`, `romLanes`, the key↔lowering link) are not evaluated for the pinned aggregation-c key by any CI step or verify-time check I could find (R8-1). The aggregate route is already disclosed as conditional, so this is Low.

## Findings

### R8-1: The program-link hypotheses behind integer LogUp soundness are evaluated for ixvm-c only; the aggregation-c key is derived from the Rust system with no `keyOfPlan`/`checkChipEnables` gate
- **Severity:** Low. DOC-MISMATCH (partial; the aggregate route is already disclosed as conditional).
- **Confidence:** plausible (the absence was found by search).
- **Locations:**
  - Hypothesis: `/home/sam/repos/ix.audit-694/IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/CompiledIxVMFixedAggrE2E.lean:186` (`linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA`).
  - `DigestLink` is a `ProgramLink` abbreviation: `/home/sam/repos/ix.audit-694/IxCCAiur/IxCCAiur/Compression/WireBridge/CompiledVerifierIngress.lean:45`.
  - `ProgramLink` fields `enables`, `shaped`, `romLanes`, `sem`: `/home/sam/repos/ix.audit-694/Ix/Cert/ProgramBridge/Link.lean:62-110`.
  - aggregation-c key derivation: `/home/sam/repos/ix.audit-694/Tests/FormalKeys.lean:137-146` (`fixedIxvmAggregationArtifact` → Rust `system.key`) and `:225-233`.
  - The ixvm-c-only gate: `/home/sam/repos/ix.audit-694/IxCCAiur/IxCCAiur/Main.lean:1185-1275` (`formalKeyOfCertPerChip` → `keyOfPlan` → `planKeyCheck`, which includes `checkChipEnables`), run at `/home/sam/repos/ix.audit-694/.github/workflows/ci.yml:1983-2023`.
- **What is wrong:**
  - For ixvm-c, the pinned key is re-derived in Lean by `keyOfPlan` (`Ix/Cert/MultiStark/KeyOfPlan.lean:91-103`). That function fails closed unless `planKeyCheck` holds: chip enables certified boolean, ROM lanes ≤ row weight, memory widths, ROM-width coverage. The derived key's digest must equal the pin (`vkDigestMatchesPin`).
  - Those are exactly the integer-count facts `memoFacts_of_fieldPlainBase` needs.
  - For aggregation-c, the pinned key comes from the Rust system (with Rust/Lean `FormalKeyLean` byte parity). No `formalKeyOfCertOf`/`keyOfPlan`/`checkChipEnables`/`Shaped.check` is run on its plan.
  - So for a batch proved under aggregation-c, "field balance ⇒ every CALL require has an active providing row" rests on unevaluated assumptions. Those assumptions are that aggregation-c's chips have certified-boolean require enables and that its root is `Shaped`. They come on top of the disclosed `ChildKnowledgeAfter`.
  - `docs/claims.md:78` lists only `ChildKnowledgeAfter` as the condition on the aggregation bounds. `docs/claims.md:91` speaks generically of "program, key and trace conditions".
- **Scenario:** none known. Exploiting this needs an aggregation-c chip whose send enable is not forced into {0,1} on some row. I did not find one, and Aiur's activation compiler adds `(1−act)·enable = 0` to every chip. The gap is the missing executed evidence, not a known bug.
- **Refutation attempts:**
  - `rg` for `checkChipEnables|planKeyCheck|keyOfPlan|formalKeyOfCert` over `Scripts/`, `Tests/`, `IxCCAiur/IxCCAiur/Main.lean` and `MultiStark/MultiStark/*.lean`: hits only for ixvm-c (`CheckIxvmFir.lean:117`, `Main.lean:1185`), the frontend RootUse template, and `Tests/Ix/RootChecks.lean` (handwritten programs).
  - `rg DigestLink` in `Scripts/`, `Tests/`, `Ix/Cli`: no evaluator.
  - `Scripts/CheckIxvmChildKeys.lean` checks aggregation-c with `checkChildKey` (`keyOk`, row-weight mirror, bounds), not with a program link.
  - A CI step that evaluates `compiledIxVMLink_of_checks` (or `keyOfPlan`) on the aggregation-c package would refute this finding.
- **Fix direction:** run `formalKeyOfCertOf` on the aggregation-c certificate in CI and compare its digest with the pin, as `verify-ixvm-pin` does for ixvm-c. Alternatively, list the aggregator link as an open hypothesis next to `ChildKnowledgeAfter`.

### R8-2: The BoolAnalysis "mathematically guaranteed / 2^63 send budget / algebraic soundness theorems" claims are unproved, and the proved chain does not use them (resolves A8-aiur-rust-1)
- **Severity:** Info. DOC-MISMATCH.
- **Confidence:** confirmed.
- **Locations:**
  - `/home/sam/repos/ix.audit-694/Ix/Cert/MultiStark/AdmissionSpec.lean:21-32` and `:52-60` (`MAX_NONNEG_SEND_BOUND`/`MAX_ROW_SEND_SUM` "guaranteeing 2^63 < p"). Its theorems (`:2248-3039`) are arithmetic helpers, the Goldilocks primality proof, `one_le_circuitRowWeight` and spec equalities. None says that a value bounded by `provenNonnegUpperBound?` lies in `[0, ub]` on satisfying rows.
  - `/home/sam/repos/ix.audit-694/crates/aiur/src/trace/stark/batch.rs:938-946`, `:3534-3611`.
- **What the proved default chain actually uses:**
  1. **Require multiplicities are 0/1 on every row.**
     - `FnRow.pushVals_bits` (`Aiur/Aiur/MultiStarkBridge.lean:2552`) from `boolean_of_checkChipEnables` (`Aiur/Aiur/Tiling/Enables.lean:8180`).
     - The case split there is on `act ∈ {0,1}` (the `Activation.boolean` constraint). If `act = 0`, the `Activation.silent` constraints force every enable to 0. If `act = 1`, `checkChipEnables_unactivated_sound` gives boolean.
     - The hypothesis `checkChipEnables c = true` for every plan chip is `ProgramLink.enables`, which `keyOfPlan`'s `planKeyCheck` supplies (R8-1 for scope).
  2. **The total lookup count is below 2^63.**
     - `memoFacts_of_fieldPlainBase` hypothesis `hlk` (`Ix/Cert/ProgramBridge/Consumer.lean:38-50`).
     - It is discharged on the default path from CertiFRI's executed `Admissible.rowBudgetOk` (`preambleRows (lookups.size) ≤ lookupRowsBudget`) in `facts_of_accepted_batch{,_withCap}` (`IxCCAiur/IxCCAiur/IxVM/CompiledChain.lean:1290-1387`), together with `lookupRowsBudget_lt` (`Ix/Cert/IxVMBridge/Budget.lean:728`).
     - `lookupRowsBudget ≤ roundBudget/(2·lenBound) ≤ roundBudget/6 ≈ 2^61.3`.
     - The theorem form is `verifyBatchBytesPinned_rowBudget` (`Ix/Cert/MultiStark/PinnedVerifier.lean:1227`).
  3. **Row weights** enter only through two places:
     - `rows ≤ 2^39`, used by depth acyclicity. Any weight ≥ 1 suffices (`one_le_keyCircuitRowWeight`).
     - ROM entries ≤ 2^39. This needs ROM-circuit weight ≥ lanes, which is `ProgramLink.romLanes`. It is checked at keygen by `planKeyCheck` against the same Lean `keyCircuitRowWeight` that `batchRowsOk` uses at verify time.

  An analyser weight that is too small can only make `keyOfPlan` fail (fail closed). It cannot make the proved theorem false.
- **Residual:**
  - Under `--rust-verifier` (no theorem printed) the Rust weights alone set the 2^39 bound.
  - Rust's lookup bound is `Σ h·max(lookups,1) + claims < p`, not CertiFRI's budget. That still exceeds the push count, so the integer argument would carry over, but no theorem states it.
  - The A8 scenario (a CALL "send" with a negative-looking multiplicity on a padding row) is excluded for Lean-derived keys by item 1, not by the admission analyser.
- **Fix direction:** rewrite the docstrings to say the analyser is a resource/row-weight heuristic, and name `checkChipEnables` plus `lookupRowsBudget_lt` as the integer-soundness basis.

### R8-3: Rust↔Lean row-weight parity is tested only on small fixtures; the in-circuit fixed weight function is a different algorithm whose agreement is CI-checked for the current ixvm-c key only
- **Severity:** Info.
- **Confidence:** confirmed.
- **Locations:**
  - Rust `circuit_row_weight_with`: `/home/sam/repos/ix.audit-694/crates/aiur/src/trace/stark/batch.rs:3534`.
  - Lean `AdmissionSpec.circuitRowWeight` via `keyCircuitRowWeight`: `/home/sam/repos/ix.audit-694/Ix/Cert/MultiStark/PinnedVerifier.lean:694,768`.
  - Fixtures only: `/home/sam/repos/ix.audit-694/Tests/Ix/PureVerifyCli.lean:852-994`.
  - In-circuit fixed: `/home/sam/repos/ix.audit-694/MultiStark/MultiStark/Modules/FixedIxvmKey.lean:547-583`. It is purely syntactic: `circuit_call_pulls_fixed` counts `−Var(main)` multiplicities on constant tags 1 or 2, with no BoolAnalysis and no overflow term.
  - CI equality check: `/home/sam/repos/ix.audit-694/Scripts/CheckIxvmChildKeys.lean:494-499` (`fixedRowWeightsWithRom tbl == map keyCircuitRowWeight`, every circuit), run at `ci.yml:1948-1958`.
- **Effect:**
  - On the default path every verifier is a conjunct, so the strictest weight wins.
  - For the fixed in-circuit verifier, equality with native holds for the pinned key because CI checks it. A future key rotation is protected only by that CI step.
  - No soundness impact found. The weights are not in the key: each verifier recomputes them from the constraint graph, except the fixed circuit, which bakes the table at compile time.
- **Fix direction:** add a Rust-vs-Lean weight comparison over the pinned keys to `CheckFormalKeys`.

No Critical, High or Medium finding.

## End-to-end statement and link table

**Statement needed (per pinned key K):** for every accepted batch `(claims, messages, proof)` with S ≤ 2^16 shards and heights `h_{s,c}`, and for every program-internal message `m` with a positive require count, there is an active function row whose conclusion is `m`, or a committed fixed-table row equal to `m`, or a ROM row `(w, addr, v)` with a functional ROM. Ix proves the stronger `plan.checkMemo (rawROM rom) root wrows = ok` with `rom.Valid` and `|rom|, |wrows| ≤ 2^39`.

**Integer side conditions:**
- (a) Every require multiplicity is in {0,1} on every row of every shard, padding included.
- (b) Every provide row with nonzero multiplicity is constrained to be a true fact. Its magnitude is irrelevant.
- (c) `1 + Σ_s Σ_c h_{s,c} · #lookups_c < 2^63 < p`.
- (d) Fingerprint injectivity on the trimmed support: distinct channel tags (CALL=1, ROM=2, MEMSEG=16, all `< bound`), and a fixed arity per channel id (`Shaped`).
- (e) The challenges β, γ are sampled after every shard's stage-1 commitment and pins, and are shared by all shards. Each shard appears exactly once in the sum.
- (f) Batch messages are restricted to MEMSEG closure pairs.
- (g) ROM functional: intervals disjoint, rows ≤ 2^39.

| # | Link | Status | Evidence |
|---|---|---|---|
| 1 | Field balance of the formal ledger (all shards, claims, messages) from acceptance | proved | CertiFRI keyed field theorem used via `Pinned.soundness_verifyBatchBytes_pinned_keyed_field_tight` (`Ix/Cert/MultiStark/PinnedSoundness.lean:434`); `BatchStatementHoldsFieldPlainBase` (`Proofs/CertiFriProofs/Exec/Stark/BaseFieldStatement.lean:189`). Runtime hypotheses per A12 table. |
| 2 | Shared challenges after all shards; every shard once | executed + modelled | Lean `verifyBatchPinned` (`CertiFri/Stark/Pinned.lean:220-239`): `headers.size == proofs.size`, z₀ after `batchFirstMessage`, `lookupChallenges` after all pins, `zipIdx.all` over all shards, `foldl residual + messages == 0`. Rust per C3; in-circuit per A10 (range leaf/join adjacency, root `lo=0, hi=k`). |
| 3 | Key's lookups and constraints = Lean lowering | proved for Lean-derived keys | `KeyGraphSem` from `keyGraphSem_of_refines` inside `programLink_formalKey_result` (`Ix/Cert/ProgramBridge/Link.lean:187-232`). |
| 4 | (a) require enables in {0,1} on all rows | proved + CI-executed (ixvm-c only) | `pushVals_bits` (`Aiur/Aiur/MultiStarkBridge.lean:2552`), `boolean_of_checkChipEnables` (`Aiur/Aiur/Tiling/Enables.lean:8180`). Hypothesis `planKeyCheck` (`KeyOfPlan.lean:73-83`) inside `keyOfPlan`, evaluated by `ixcc-aiur verify-ixvm-pin` (`IxCCAiur/IxCCAiur/Main.lean:1185`, `ci.yml:1983-2023`; job `ixcc-aiur`, runs on non-draft PRs touching `tools/formal-aiur.keys`, `Aiur/**`, `Ix/Cert/**`, … and is gated by `ci-gate`). **Missing for aggregation-c (R8-1).** |
| 5 | (b) provide rows | proved | `active_of_recvVal_ne_zero` (`MultiStarkBridge.lean:2634`): `mult ≠ 0` ⇒ `(1−act)·mult = 0` gives `act = 1` ⇒ chip constraints hold, conclusion = key (groups: unique selected member). Fixed tables: `FixedTablesValid` (`:876`) from `FixedTableSem` and `fixedTraceOk` (`checkFixed` on default path; pin-only on the pure path, per A12-3). ROM: `count·(1−active)=0`, prefix, consecutive addresses (A7, A8). |
| 6 | (c) lookup budget < 2^63 over all shards | executed + proved | CertiFRI `rowBudgetOk` inside `Profile.verifyBytesPinned` (`verifyBatchBytesPinned_rowBudget`, `PinnedVerifier.lean:1227`); `shardedBudget_shardTraces_le` and `lookupRowsBudget_lt` (`Budget.lean:700,728`); used in `CompiledChain.lean:1334,1386`. The `--qrom64` path uses `ixVmC2p23Bounds` instead (`GuardedField.lean:399-405`). In-circuit: `assert_row_budget[_fixed]` (`FixedIxvmKey.lean:683-697`: `lrows=Σ 2^ld·c[6]`, `2·(lrows+fixed)·eff_len ≤ ROUND_BUDGET`, `eff_len ≥ 3`). |
| 7 | Weighted rows ≤ 2^39; ROM entries ≤ 2^39 | executed + proved | `batchRowsOk` in `batchPolicyOk` (`PinnedVerifier.lean:829-877`); `shardedRows_shardTraces_le_of_batchRowsOk`, `romEntries_romShardsOf_le` (`Budget.lean:330,505`) with `romLanes` (keygen check). In-circuit `batch_rows`/`at_most_row_bound` (`StarkVerifier.lean:3224-3233`). |
| 8 | (d) trimming / arity | proved + CI-executed | `Shaped.check` (`Aiur/Aiur/Tiling/Bridge.lean:107-137`) is `RootFactsOf.shaped`, evaluated by `rootChecksFields8B` in `verify-ixvm-pin`. Tag separation comes from `SmallCast F 2^63` in `lowerFullSystem_satisfied_implies_checkMemo` (`MultiStarkBridge.lean:3061-3110`). The public claim is matched up to trim (`rootEncode`), and the root's fixed arity makes that injective. |
| 9 | (f) batch messages MEMSEG-only | executed (all three verifiers) | Lean `checkClosurePairs` (`Ix/Cert/MultiStark/Preamble.lean:186-229`: mult −1/+1, len 3, tag 16, `a<b`, sorted) inside `messagesOk` (`PinnedVerifier.lean:795`). In-circuit `assert_closure_pairs_n` (`StarkVerifier.lean:3281-3313`, same checks) and `assert_closure_widths_ok[_fixed]`. Rust per A8 (tag 16, len 3). Claims are recomputed from the user claim (A12). `boundaryOk` is proved from `messagesOk` (`msgLedger_boundaryOk`). |
| 10 | (g) ROM function across shards | proved + executed | `extractWidthROMSharded_valid_segmented_zmod` with `memsegPreambleLedger`/`DisjointIntervalsP` (`Consumer.lean:57-80`); `messagesOk` width/order/count; unsegmented-ROM keys limited to one shard (Lean, Rust, in-circuit `HAS_UNSEG_ROM`; `!keyHasUnsegmentedRom` is CI-checked for ixvm-c by `FixedChildPolicy.keyChecks`). |
| 11 | Field ⇒ integer memo for the default path | proved | `memoFacts_of_fieldPlainBase` (`Ix/Cert/ProgramBridge/Consumer.lean:38`) and `lowerFullSystem_satisfied_implies_checkMemo_sharded`; integer weights re-chosen (`Balance.weigh`). No `balanceKeyOk` and no equality of untrimmed counts is needed. |
| 12 | `checkDepthPlan` | proved by construction | Proof field `depthPlanChecked` of `CompiledCertOf` (`Ix/Cert/ProgramBridge/Cert.lean:52-55`); the certificate is built by the CI per-chip compile. |
| 13 | ProgramLink exists for the shipped ixvm-c key | assumed (CI-evaluated, not kernel) | Disclosed; `verify-ixvm-pin` evaluates every Boolean hypothesis and requires the Lean key digest to equal the pin. |

**Which CLI paths get the integer conclusion:**
- **Default `ix verify` (direct IxVM-C):** yes, via links 1–13 at the full cap (`CompiledChain`, `StreamDriverFixedE2E` per `docs/claims.md:78`). The CLI still prints `theorem: none` (A12-5).
- **`--qrom64`:** yes, with the 133-bit round term (`guardedMemo_soundness_133`).
- **Pure `--ixvm-vk`:** the same verifier checks (`verifyBytesPinnedProduction` runs `lookupRowsBudget`, `messagesOk`, `batchRowsOk`; see A12). `fixedTraceOk` comes from the pin only.
- **`--rust-verifier`:** no theorem.
- **Aggregate/compact:** the native verifier gives field balance on the aggregation-c or outer key. The integer step for aggregation-c lacks an evaluated link (R8-1), on top of `ChildKnowledgeAfter`.

`docs/security.md:41` ("integer memo counts using the executed lookup-row budget below 2^63"; "uniform raw-message theorems require `balanceKeyOk`") is accurate. `docs/security.md:67-87` (GuardedCounts/GuardedArity) concerns the separate uniform raw-message result. The program-level result does not need it, because `Shaped` fixes the arity per channel id.

**Task 7 concretely:** a require of `m ++ [0]` cannot be paid by a provide of `m` on the same channel id. `Shaped.calls`/`rootChip`/`maps` force every send's argument and result shape to equal the callee chip's signature, the root's shape to equal the entry's, and map claims to match. `Shaped.ids` makes channel ids injective. So all CALL messages for one function id have one word length, and the ROM and MEMSEG tuples carry their width in word 1. Trimming is injective on the program's message set.

## Boundary assumptions
- **Lean compiler / CI.** `verify-ixvm-pin` (`ci.yml:1983`) is the only evidence that `ProgramLink` holds for the pinned ixvm-c key (`planKeyCheck`, `Shaped`, `RootFacts`, the key digest equal to the Lean-derived key). It runs on PRs only when the path filter matches (`ci.yml:362-445`, including `tools/formal-aiur.keys`, `Aiur/**`, `Ix/Cert/**`).
- **CertiFRI (C1).** The keyed field theorem and `Admissible.rowBudgetOk` semantics. `verifyBatchPinned` is assumed to be what `Profile.verifyBytesPinned` runs (proved via `verifyBytesPinned_eq_true`).
- **In-circuit (A10).** Range leaf/join/root cover every shard once, and challenges come from the full preamble. The fixed verifier's baked weights equal native only through CI `checkFixed`.
- **Fixed traces.** `fixedTraceOk` comes from `checkFixed` on the default path. It is cacheable (A12-2) and absent on the pure path (A12-3).
- **Aggregation-c.** Its own `DigestLink` (R8-1) and `ChildKnowledgeAfter` (disclosed).

## Verified sound
- **Provide-side crux.** A function-return provide on a padding row with nonzero multiplicity is impossible. `(1−act)·mult = 0` is the last lowered constraint, `act` is boolean, and a nonzero multiplicity forces `act = 1` and all chip constraints (`active_of_recvVal_ne_zero`). Groups also get a unique selected member with matching receive tuple.
- **Require-side.** Enables are 0 on `act = 0` rows (`Activation.silent`) and boolean on `act = 1` rows (`checkChipEnables`, proved).
- **Wrap.** Total requires ≤ Σ h·#lookups ≤ lookupRowsBudget < 2^61.3. Provide magnitudes are irrelevant.
- **"Circuit 134 has zero row weight in the generic Lean mirror" (claims.md:47).**
  - The mirror is `WireBridge.mirrorKeyCircuitRowWeight`, the Lean model of the generic in-circuit `StarkVerifier::circuit_row_weights`.
  - The generic circuit asserts a nonzero `call_pull_weight` (`StarkVerifier.lean:3155`). A zero weight therefore means rejection, proved as `no_child_of_zero_weight` (`Scripts/CheckIxvmChildKeys.lean:84-98`). That is completeness only.
  - The fixed path (aggregation-c) uses baked weights that are CI-checked equal to native `keyCircuitRowWeight` on every circuit (`:494-499`) and also asserts a nonzero `w_fn` (`FixedIxvmKey.lean:557`).
  - No executed check uses a zero weight.
- **Fixed in-circuit path omits `assert_no_forbidden_memseg`.** This is acceptable because the key is static and CI `keyChecks` requires `keyOk`, which includes `!keyHasForbiddenMemseg`, plus `!keyHasUnsegmentedRom` (`FixedChildPolicy.lean:26-29`).
- **In-circuit lookup budget overflow.** `checked_add`/`checked_mul` in u64 are used, and `eff_len ≥ 3` (stats start at 3).
- **Messages cannot carry CALL/ROM facts** in Lean, Rust or the in-circuit verifier (tag 16, len 3, ±1).

## Coverage
- **Read in depth:**
  - `MultiStarkBridge.lean` 150-330, 2187-2260, 2480-3140 (statements and the FnRow lemmas);
  - `Enables.lean` 140-165, 8180-8215;
  - `Ix/Cert/ProgramBridge/{Consumer,Link,Cert(parts)}.lean`;
  - `Ix/Cert/MultiStark/KeyOfPlan.lean`;
  - `PinnedVerifier.lean` 250-530, 686-940, 1215-1265;
  - `Budget.lean` header and 690-760;
  - `GuardedField.lean` (full);
  - `CompiledChain.lean` 1290-1387;
  - `Preamble.lean` closure pairs;
  - CertiFRI `Stark/Pinned.lean` 86-255 and the `BaseFieldStatement` definitions;
  - in-circuit `FixedIxvmKey` module 440-720, `StarkVerifier` weights, rows and closure pairs;
  - `Scripts/CheckIxvmChildKeys.lean`;
  - `IxCCAiur/Main.lean` `verifyIxvmPinIO`;
  - the CI `ixcc-aiur` job and path filters;
  - `Tests/FormalKeys.lean` key derivation;
  - `docs/security.md` §1 and `docs/claims.md` IX-5 and the route table.
- **Skimmed:** the Rust `circuit_row_weight_with`; `AdmissionSpec` theorem list; `Shaped` definition.
- **Not reviewed:**
  - proof bodies;
  - `loweredSystemSatisfiedSharded_of_fieldPlainBase` internals;
  - `GuardedCounts`/`GuardedArity`/`GuardedPerChannel` (not needed for the program-level chain);
  - the generic in-circuit `assert_row_budget` body (`StarkVerifier.lean:842`);
  - the Rust `check_system_shape_with_weights` (A8 reports its contents);
  - vectorized-function-chip links (`VectorizedProgramLink`), which ixvm-c does not use (`keyOfPlan`, not `keyOfVectorizedPlan`);
  - aggregation-c's chip enables themselves.
