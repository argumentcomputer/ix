# A12-leanverifier: Ix-side pure-Lean inner STARK verifier wrapper, CLI glue, FFI verify side

Trees: Ix `/home/sam/repos/ix.audit-694` @ 3772dda3b, CertiFRI `/home/sam/repos/CertiFRI.audit-05` @ 784c2b8.
Method: static reading only. No builds, no executions. A Python re-derivation script was written
(`/tmp/claude-1000/s/931617689106/scratchpad/audit/a12_params.py`) but the machine has no `python3`,
so the parameter arithmetic below was done by hand.

## Findings

No Critical or High finding. In the default `ix verify` batch path, the function the soundness
theorem is about is the function that runs, and the runtime checks discharge the theorem's
hypotheses with two exceptions. The fixed-trace hypothesis `T` relies on a check that can be
cached (A12-2) or that does not run on the pure path (A12-3). The 133-bit guarded results apply
only under `--qrom64` (A12-1).

### A12-leanverifier-1: 133-bit guarded field/memo results hold only under `--qrom64`; one doc sentence omits this
- Severity: Low, DOC-MISMATCH (partially DISCLOSED elsewhere). Confidence: confirmed.
- Locations:
  - Theorems:
    - `/home/sam/repos/ix.audit-694/Ix/Cert/Security/GuardedField.lean:166` (`guardedFieldAccepts`)
    - `/home/sam/repos/ix.audit-694/Ix/Cert/Security/GuardedField.lean:172` (`guardedFieldAccepts_of_verify`)
    - `/home/sam/repos/ix.audit-694/Ix/Cert/Security/GuardedField.lean:214` (`guardedField_soundness_133`)
    - `/home/sam/repos/ix.audit-694/Ix/Cert/Security/GuardedField.lean:333` (`guardedMemo_soundness_133`)
  - Guards:
    - `/home/sam/repos/ix.audit-694/Ix/Cert/MultiStark/BatchLogDeg23Core.lean:121` (`keyIxVmC2p23ShapeOkB`)
    - `BatchLogDeg23Core.lean:143` (`batchIxVmC2p23RowBudgetOkB`)
    - `BatchLogDeg23Core.lean:168` (`verifyBatchBytesPinnedWithLogDeg23`)
  - The guards run only on the `--qrom64` branch: `/home/sam/repos/ix.audit-694/Ix/Cli/BatchVerifier.lean:140-148,167-182`.
  - Docs: `/home/sam/repos/ix.audit-694/docs/security.md:48`.
- Issue:
  - The acceptance predicate of the 133-bit results is `verifyBytesPinnedOf && batchIxVmC2p23RowBudgetOkB && batchLogDegLeB 23`. The results also need `keyIxVmC2p23ShapeOkB`, `noFixedOk = false` and `fixedTraceOk sys T`.
  - The default `ix verify` path runs `ixVerifyOnce`, whose bounds are 2^16 shards, logDeg ≤ 30 and the 2^39 weighted rows. That path does not establish the ≤ 4096-shard, tightened-row and logDeg ≤ 23 guards.
  - `docs/security.md:48` says GuardedField "proves the tighter byte-ROM round term using the executable `verifyBatchBytesPinnedWithLogDeg23` guards". It does not say that these guards run only under `--qrom64`.
  - `docs/claims.md:147,163` and `docs/security.md:21,60` state the gating correctly.
- Scenario: a reader of security.md:48 assumes a default `ix verify` acceptance carries the 133-bit per-round bound. It carries only the 3/4·2^-128 field-balance bound, which is still sound.
- Refutation attempts:
  - Searched BatchVerifier for other call sites of `verifyBatchBytesPinnedLogDeg23`; it is used only in `checkBatchQrom64`.
  - Confirmed the default bounds in `PinnedVerifier.lean:258` (`aiurSizeBounds`) and `:1227` (`verifyBatchBytesPinned_rowBudget`).
- Fix direction: add "(enforced only by `ix verify --qrom64`)" to security.md:48, or print it in the `theorem:` scope text.

### A12-leanverifier-2: an opt-in key-check cache can skip the check that discharges the fixed-trace hypothesis `T`; the record does not bind the verifier build
- Severity: Low (opt-in; DISCLOSED as an opt-in cache). Confidence: confirmed (mechanism), plausible (impact).
- Locations: `/home/sam/repos/ix.audit-694/Ix/Cli/BatchVerifier.lean`:
  - 242-339: enablement through `IX_KEY_CHECK_CACHE`, disable through `IX_NO_KEY_CHECK_CACHE`, directory `~/.ix/cache/key-checks` resolved from `HOME`, and the record contents.
  - 358-372: `checkFixed`.
  - 507-571: `checkOuter` and `outerRecord`.
- Issue:
  - `consumerKeyCheck`, i.e. CertiFRI `programKeyCheck` on the fixed traces from the Rust `system.fixedSource`, is the runtime evidence for `fixedTraceOk sys T` in `soundness_verifyBatchBytes_pinned_keyed_field_tight`. With the cache enabled, a hit is treated as a pass when the file content equals the rendered record.
  - The record contains "key-checks/4", the mode, the profile, blake3(key) and blake3(fixed source). It does not include the verifier binary or the CertiFRI revision. A record written by an older or patched build with the same version string is accepted.
  - Anyone who can write under `$HOME/.ix/cache`, or who controls `HOME`, can plant a record.
  - For the outer path with an empty `fixed`, the pinned-VK-only check and the full check share one record, so a pinned-VK pass can satisfy a later full-check lookup.
- Scenario: a user enables the cache, and later a key whose fixed traces fail `programKeyCheck` arrives with a planted or stale record. `checkFixed` passes, and `T` is no longer established at verify time.
  - `keyOk` / `fieldHypothesesOk` and all three STARK verifiers still run, because they are never cached.
  - The default IxVM-C key is pinned by digest, so in practice the cached key must match the pinned key, whose fixed traces CI checks.
- Refutation attempts:
  - Confirmed the cache is off unless `IX_KEY_CHECK_CACHE` is set to a non-empty value other than "0".
  - Confirmed `keyOk` is not routed through any cache: it is in `ixVerifyAccepts`, `ConsumerChecks.lean:48`.
  - Confirmed the key in the record is the exact key bytes passed to the verifiers.
- Fix direction:
  - Include a build identifier (git rev of Ix and CertiFRI, or a digest of the checker) in the record.
  - Distinguish the pinned-VK and full outer records when `fixed` is empty.
  - Keep the cache off by default (it already is).

### A12-leanverifier-3: the pure verify path (`--ixvm-vk` / `--aggr-vk`) does not evaluate the fixed-trace hypothesis
- Severity: Info, DISCLOSED. Confidence: confirmed.
- Locations:
  - `/home/sam/repos/ix.audit-694/Ix/Cli/FormalAiur.lean:2050` (`verifyWrapperPure`), `:2060` (`readVkInput`), `:2089-2125` (`loadPinnedVk`).
  - `/home/sam/repos/ix.audit-694/Ix/Cli/PureStarkVerifier.lean` (`verifyProtocolV6` = `validateV6` + `verifyBytesPinnedProduction`).
- Issue: the pure path checks the VK pin (BLAKE3 of the VK bytes against `tools/formal-aiur.keys`, plus the entry index) and runs `verifyBytesPinnedProduction`. It does not run `checkFixed`, so `fixedTraceOk sys T` comes only from the pin plus offline CI. The `productionNotice` text says so.
- Fix direction: none required. Optionally run `programKeyCheck` on the pure path when fixed traces are available.

### A12-leanverifier-4: batch MEMSEG messages come from the proof and are only policy-checked
- Severity: Info (boundary). Confidence: confirmed.
- Locations:
  - `/home/sam/repos/ix.audit-694/Ix/Cert/MultiStark/PinnedVerifier.lean:795` (`messagesOk`), `:911` (`proofMessagesBytes`), `:934` (`verifyBatchBytesPinned`).
  - `/home/sam/repos/ix.audit-694/Ix/Cert/MultiStark/Preamble.lean:186-229` (`checkClosurePairs`).
  - `/home/sam/repos/ix.audit-694/crates/aiur/src/trace/stark/batch.rs:3766-3899`.
- Issue:
  - Claims are recomputed from the user-visible claim (see Verified sound).
  - The batch messages (MEMSEG closure pairs) are read from the proof. The following properties are enforced: pull/push form, width in the key's ROM widths, a < b, sorted, non-overlapping, and count ≤ min(2·MAX_CLOSURE_PAIRS, shards·widths). They are then fed into the verifier's statement.
  - Their semantic tie to the claim relies on the circuit layer's memory-segmentation argument, which is outside this scope. Lean and Rust enforce the same policy.
- Fix direction: none at this layer. The circuit reviewer should confirm the segmentation argument covers adversarial closure pairs.

### A12-leanverifier-5: the CLI `theorem:` line cites no theorem on the default route; the cited related results carry offline hypotheses
- Severity: Info, DISCLOSED. Confidence: confirmed.
- Location: `/home/sam/repos/ix.audit-694/Ix/Cli/ClaimPolicy.lean:437-680` (`theoremLine`, `theoremApplies`).
- Issue:
  - The default compiled direct route prints "theorem: none", listing `...bits_124_pinned_of_checkLinked` as related.
  - Only the handwritten (ixvm-a) route with `--binding-proof` prints `theorem: IxVM.Refinement.Endpoint.circuitComposed`. That text itself says the implication from verifier acceptance to circuit runs is not proved.
  - The `T` and `ProgramLink` hypotheses of the guarded and keyed theorems are offline (CI) only.
- Fix direction: none.

### A12-leanverifier-6: `innerV6_keyOk_stdQro61_5` is about the ideal-sponge model verifier, and its budget includes the verifier's own queries
- Severity: Info, DISCLOSED. Confidence: confirmed.
- Location: `/home/sam/repos/ix.audit-694/Ix/Cert/Security/SecurityAudit.lean:296,321,373`.
- Issue:
  - Hypotheses: `keyOk`, `toPinnedSystem = some sys`, (Q+Nv)² ≤ 2^123 and Nv ≥ shards·shardQueriesPinnedSponge.
  - The event is acceptance by `batchPinnedPrunedSpongeAccepts`, a model verifier, not the byte verifier `verifyBatchBytesPinned`.
  - With 2^16 shards, Nv consumes a significant part of the 2^61.5 budget.
  - Docs (claims.md:82,311) describe it as ideal-sponge and per verifier call.
- Fix direction: none. Optionally state the Nv term explicitly in the docs.

### A12-leanverifier-7: "124 bits of hashing work" is measured in transcript-load units, where one adversary query may cost up to S+1 = 2^16+1 units
- Severity: Info. Confidence: confirmed.
- Locations:
  - `/home/sam/repos/CertiFRI.audit-05/Proofs/CertiFriProofs/P3/TightBoundBits.lean:265` (`tightBound_bits_124`).
  - `/home/sam/repos/ix.audit-694/Ix/Cert/MultiStark/PinnedSoundness.lean:434`.
- Issue:
  - The bound is (Q + 2NT + N + W)/2^124, where W is the `transcriptLoad .v6Batch (S+1)` cost (payload/32 bytes, capped at S+1 per query).
  - This is consistent with a "hashing work" accounting. Readers converting to hash calls should note that W ≤ Q(S+1).
  - S ≤ 2^16 is enforced by both verifiers (`aiurSizeBounds`, `validate_preamble_with_admission`), so the side condition S ≤ 2^16 is runtime-discharged.
- Fix direction: none.

## Boundary assumptions

These are relied on and not checked here:
- CertiFRI correctness (C1-C3):
  - `Profile.verifyBytesPinned`, `verifyBatchPinned`, Wire decoders, `programKeyCheck`.
  - The keyed soundness and `tightBound_bits_124` proofs.
  - `encodeKey_of_decodeKey` (`Proofs/CertiFriProofs/P3/KeyCanonical.lean:550`, axioms propext and Quot.sound).
  - Goldilocks proofs in `Proofs/CertiFriProofs/P3/GoldilocksWord.lean`.
- Rust multi-stark / aiur prover-side internals beyond `verify_batch` admission (C-reviewers). The Rust verifier is a conjunct only: a Rust bug can cause false rejects but cannot make Lean accept.
- Lean compiler, runtime and `Blake3.Pure` (pinned in `lake-manifest.json`) compile faithfully. No `implemented_by`, `extern` (except Keccak, which is not on the verify path), `native_decide`, `sorry` or `partial` appears in the scoped Ix dirs. The only CertiFRI `csimp` is `Verifier.lean:269`, and it is proved.
- `tools/formal-aiur.keys`, `tools/ixvm-c.pin.json` and the frontend allowlist are correct. They are compiled in via `include_str` (`/home/sam/repos/ix.audit-694/FormalAiurKeys.lean`), so their integrity equals binary integrity.
- Offline CI establishes `fixedTraceOk sys T` and `ProgramLink` for the pinned keys (Scripts/CheckPinnedProfile, CheckFormalKeys; not re-run).
- The circuit-layer memory-segmentation argument for proof-supplied MEMSEG messages (A12-4).
- The ideal-sponge model for the QROM statements.

## Verified sound

- Q1, hypothesis → runtime check for `soundness_verifyBatchBytes_pinned_keyed_field_tight` (`PinnedSoundness.lean:434`):

  | Hypothesis | Runtime discharge |
  |---|---|
  | `keyOk key` | `fieldHypothesesOk` in `ixVerifyAccepts` (`ConsumerChecks.lean:48`), and inside `verifyBatchBytesPinned` (`PinnedVerifier.lean:934`). Runs on every call, never cached. |
  | `keyedBaseOk`, `keyedPlainOk` | `fieldHypothesesOk` (`PinnedVerifier.lean:617,636`). |
  | `lb = 2`, `128 ≤ q`, `qpow = 20` | `productionParamsOk` in `fieldHypothesesOk`. |
  | `toPinnedSystem = some sys` | Implied by `keyOk` (`keyOk_checks`, `PinnedVerifier.lean:1180`). |
  | `noFixedOk = false` / `fixedTraceOk sys T` | `checkFixed` → `consumerKeyCheck` on the default path (cacheable, A12-2). Not run on the pure path (A12-3). The key is digest-pinned in both cases. |
  | S ≤ 2^16, rows within budget | `batchPolicyOk` / `batchRowsOkWithCap` (`PinnedVerifier.lean:829,873`), `verifyBatchBytesPinned_rowBudget` (`:1227`). |
  | Adversary bounds Q, W | Not runtime; quantified in the statement. |

  For `guardedField_soundness_133` / `guardedMemo_soundness_133`: the same table, plus `keyIxVmC2p23ShapeOkB`, the ≤ 4096-shard/row budget and logDeg ≤ 23, all checked only under `--qrom64` (A12-1). `guardedMemo` additionally takes `ProgramLink`, which is offline. For `innerV6_keyOk_stdQro61_5`: `keyOk` and `toPinnedSystem` are runtime; the rest are model and adversary bounds (A12-6).
- Q2: the function the theorem is about is the function that runs.
  - `BatchVerifierLean.install` installs `ixVerifyOnce`. `ixVerifyOnce` = `size ≤ 256MiB && ixVerifyAccepts` by `ixVerifyOnce_eq` (`/home/sam/repos/ix.audit-694/Ix/Cli/BatchVerifierOnce.lean:46,54`, axioms propext and Quot.sound).
  - `verifyBatchBytes` dispatches pinned keys to `Pinned.verifyBatchBytesPinned` (`Verifier.lean:498`, `verifyBatchBytes_of_pinned`).
  - `BatchVerifier.check` (`BatchVerifier.lean:156-190`) requires the Lean, Rust and production (`verifyBytesPinnedProduction`, `PinnedProductionVerifier.lean:617`) verifiers all to accept; any rejection or disagreement throws.
- Q3: same inputs to all verifiers.
  - `verifyWrapper` (`FormalAiur.lean:2033-2043`) gives Rust the full proof and the digest words of `blake3(Claim.ser wrapper.claim)`. It gives Lean and production `ixvmClaimsBytes index wrapper.claim` (`:2025`), built from the same digest, plus `proof.extract 8`, the same bytes after the IXVM magic. Rust `tools::verify` strips the same magic.
  - The key comes from the loaded `.ixa`. It is checked against the committed pin (artifact digest, key digest, entry) through `checkCompiledIxvmPin`.
  - The aggregate path builds one statement for all three verifiers (`FormalAggregate.lean:622-704`).
  - The Lean decoder rejects felts ≥ p, has strict bool and option tags, and requires the input fully consumed (CertiFRI `Wire.lean:100-272`). Rust decodes, re-encodes and compares bytes (`system.rs:497-513`). The key decoder is canonical (`encodeKey_of_decodeKey`).
- Q4: claims are recomputed, not read from the proof. Messages are proof-supplied, and the Lean and Rust closure-pair and preamble policies agree item by item: headers 1..65536, forbidden MEMSEG, unsegmented ROM only with one shard, `proofs.size == headers.size`, even message count, numPairs ≤ shards·widths, widths in `romWidths`, a < b sorted non-overlapping, ld + lb ≤ 32, weighted rows ≤ 2^39, and zero PoW witnesses when bits = 0 (`PinnedProductionVerifier.lean:334-380`, `batch.rs:3766-3899`).
- Q5: key pinning.
  - Pins are compiled in. Env digests (`IX_IXVM_COMPILED_DIGEST`, `IX_AIUR_ARTIFACT_DIGEST`, `IX_IXVM_COMPILED_PIN_DIGEST`) only add constraints. The committed `ixvm-c` identity is enforced unless `--dev-keys` is combined with an explicit custom artifact (`FormalAiur.lean:1202-1211`, `devKeysForIxvm`).
  - An unauthenticated sidecar `.pin.json` is refused without `--allow-uncertified-ixvm` / `--dev-keys` (`:1193-1201`).
  - The `--ixvm-vk` / `--aggr-vk` paths check `FormalKeys.check`, `checkEntry` and `StarkKey.validateV6`.
- Q6: environment variables.
  - `IX_MAX_PROOF_BYTES` (`Compression.lean:60`) only sets the read limit and fails closed; the verifiers keep their own 256MiB cap.
  - `IX_ROOT` must name a checkout. `IX_AIUR_CACHE` / `IX_IXVM_COMPILED_ARTIFACT` / `IX_AIUR_ARTIFACT` choose where the artifact is loaded from, and the loaded artifact is then digest-checked against the pin.
  - Rust `IX_AIUR_ALLOW_UNSIGNED_PIN`, `IX_AIUR_PIN` and `IX_AIUR_CIRCUIT_VERDICT` affect only Rust load and row-cap policy. The FFI row cap can only tighten (`with_tighter_row_cap`, `formal.rs:230`).
  - No env var weakens `ixVerifyAccepts`. The only cache that touches verification is A12-2.
- Q7: FFI. `formal.rs:52` (`io`) maps errors to IO errors. A panic in an `extern "C"` function aborts the process, so it fails closed. The `System.verify` return value (shard count) is ignored, and acceptance is the absence of an exception.
- Q8: parameters, re-derived by hand.
  - ρ = 1/4, θ = 569/1024: L ≤ (θ−ρ)/(θ²−ρ) ≈ 5.20, so L = 5. Query bits 128·0.8477 = 108.5, plus 20 PoW bits = 128.5, and 2^-128.5 ≤ 3/4·2^-128.
  - θ = 553/1024: L = 7, 113.8 + 20 = 133.8 bits, ≤ 3/4·2^-133.
  - The other rounds use `securityOk` (4·2^128·x ≤ 3p³). `roundBudget = 3p³/2^130`.
  - `pinnedBatchQueries(128, 2^16)` ≈ 2^35.85, within the `tightBound_bits_124` side conditions.
- Goldilocks (CertiFRI `CertiFriP3/Goldilocks.lean`): canonical representation. The `reduce128` overflow correction (`t2 < t1 → +EPS`) cannot overflow a second time, because t1 ≤ (2^32−1)². `ofCanonical?` rejects values ≥ p.

## Coverage

- Read in depth:
  - Ix: BatchVerifier, BatchVerifierLean, BatchVerifierOnce, ConsumerChecks, PinnedVerifier (key, policy and verify functions), Verifier dispatch, Preamble closure pairs, PinnedProductionVerifier lines 124-620, PinnedSoundness theorem statements, GuardedField, BatchLogDeg23Core, SecurityAudit inner theorems, FormalAiur (resolvers, pin admission, `verifyWrapper`, `verify` routing), FormalKeys, FormalAiurKeys, FormalAggregate verify, PureStarkVerifier(+Kernel), ClaimPolicy `theoremLine`, Store cache dirs, Compression `proofByteLimit`.
  - Rust: `crates/ffi/src/formal.rs` verify externs, `ix-prover` `system.rs` verify and `lib.rs` pin loading, aiur `validate_preamble_with_admission` and `verify_with_admission_and_htensor_cap`.
  - CertiFRI: Goldilocks, Wire decoder, TightBoundBits statement.
- Not covered or only skimmed (gaps):
  - `Ix/Cert/AcceptedKeys.lean`, `AcceptsUnder`, `IxVMBridge`, `Ix/Cert/Crypto/`.
  - `Ix/MultiStark/` (CLI side) and `StarkKey.validateV6` internals.
  - `validateWeightedBatchRowsFull` call sites.
  - `crates/stark-key`, `crates/stark-verifier`.
  - Scripts CheckPinnedProfile, CheckFormalKeys, FriSecurity, KeyDiff* (not read; the CI gates are assumed).
  - The `Blake3.Pure` implementation (only the pin was noted).
  - The proofs of the PinnedSoundness theorems; statements only.
  - `verifyBatchBytesPinnedWith`'s internals beyond its conjunct structure.
  - Parameter arithmetic was not machine-checked because Python is unavailable.
