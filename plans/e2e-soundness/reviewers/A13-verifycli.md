# A13-verifycli: `ix verify` and its accept/reject policy

Trees: Ix `/home/sam/repos/ix.audit-694` @ 3772dda3b; CertiFRI `/home/sam/repos/CertiFRI.audit-05` @ 784c2b8 (not needed for this scope).
Method: static reading only (no builds, no runs). Lean `Cli` parser semantics come from the local lean4-cli clone, which is close to the pinned rev; the pinned rev itself was not present.

## Findings

### A13-verifycli-1: a CheckEnv root silently omits constants that use `sorryAx`, the compiler-trust axioms or native-eval axioms, while `ix verify` and `ix tree env` describe it as covering "every constant"
- Severity: Low. Tags: DOC-MISMATCH, partly DISCLOSED (README:182 gives the Init+Std exclusion counts, and `ix verify --aggregate --ixe` prints a coverage note).
- Confidence: confirmed for the code path. The step-2 `ixck` decline is plausible: it comes from the docs, and the exit code was not run.
- Locations:
  - `/home/sam/repos/ix.audit-694/Ix/Cli/TreeCmd.lean:20,64-90,112`: `ix tree env` is described as building the tree over "every logical constant", but it calls `envCanonicalTree`, which uses `claimableConsts`.
  - `/home/sam/repos/ix.audit-694/Ix/IxVM/ClaimSeeds.lean:88-173` (`inertRoots`/`inertUsers`) and `/home/sam/repos/ix.audit-694/Ix/IxVM/ClaimHarness.lean:849-850` (`dropUnclaimable`): these drop the excluded constants.
  - `/home/sam/repos/ix.audit-694/Ix/Cli/ClaimPolicy.lean:708-709,1124-1125`: prints "every constant of an environment type-checks … the constants of the canonical tree with root R".
  - `/home/sam/repos/ix.audit-694/docs/claims.md:262-290`: workflow step 5.
- Scenario:
  1. A module contains `theorem main : P := sorry`, or a `native_decide` proof.
  2. The prover runs `ix prove` for CheckEnv over the module's `.ixe`.
  3. The user runs `ix verify proof` and gets exit 0 with "every constant of an environment type-checks". `ix tree env mymod.ixe` and `ix claim check-env` give the same root.
  4. The step-5 comparison therefore matches, but `main` is not in the tree.
  - Only the aggregate `--ixe` route prints "covers X of Y … excluded: … inert axioms/sorryAx" (`/home/sam/repos/ix.audit-694/Ix/Cli/FormalAggregate.lean`, `expectedClaimForVerify`).
  - The direct and shrunk CheckEnv routes, `ix tree env` and `ix claim check-env` print no such count.
  - Native-eval auxiliaries are recognised by name (`<decl>._native.*.ax*`). This only works because in the workflow the user compiled the `.ixe` themselves.
- Refutation attempts:
  - The literal statement is true: it covers the constants of tree R. Nothing is forged.
  - `IxCK/Kernel/Roles.lean:31` says any use of an inert role declines, so workflow step 2 (`ixck check`) should exit non-zero (8) on such a module. A user who skips step 2, or only compares roots, is misled.
  - claims.md:255 says "`axioms = none` proves strictly the standard three Lean axioms". That is true of the constants inside the root, but nothing tells the reader that constants using sorry were removed rather than refused.
- Fix direction:
  - Have `ix tree env`, `ix claim check-env` and every CheckEnv `ix verify` path print the excluded count, or exit non-zero, when any inert user is dropped.
  - Fix the "every logical constant" help text.
  - Add a sentence to step 5 that a matching root does not imply every declaration is covered; step 2's exit code is the guard.

### A13-verifycli-2: `ix verify` accepts elaboration (ElabClaim) proofs, contradicting claims.md; the paired `--elab-proof` route skips the `--allow-elab-claim` gate
- Severity: Low. Tags: DOC-MISMATCH.
- Confidence: confirmed (code reading).
- Locations:
  - `/home/sam/repos/ix.audit-694/Ix/Cli/VerifyCmd.lean:158-206` (`reportPairedElab` prints `ClaimPolicy.statement` with no `admit`).
  - `/home/sam/repos/ix.audit-694/Ix/Cli/VerifyCmd.lean:271-306` (standalone auto-detect, gated by `--allow-elab-claim`; paired via `--elab-proof`).
  - `/home/sam/repos/ix.audit-694/docs/claims.md:66` ("No shipped verifier accepts an elaboration STARK, and `ix verify` reserves that tag").
  - `/home/sam/repos/ix.audit-694/docs/cli.md` §4 does not mention `--allow-elab-claim` or `--elab-proof`.
- Scenario:
  - A user relying on claims.md believes `ix verify` exit 0 can never mean a frontend/elaboration statement.
  - In fact `ix verify X --elab-proof Y` verifies Y's frontend STARK and prints its statement. The `ClaimPolicy` elab refusal (`elabClaim`, refusing `fullCompiler`) is not consulted on that path.
  - The typing proof X still goes through its normal policy, so no typing claim is weakened. The risk is that the output asserts an elaboration link that the docs say is never accepted.
- Refutation attempts:
  - Checked whether the paired path calls `ClaimPolicy.admit` or `refusal` on the ElabClaim. It does not; only `statement` is called.
  - The frontend route is pinned by default: the committed `<program>-pin` and the frontend identity are enforced without `--dev-keys`.
- Fix direction:
  - Update claims.md:66 and cli.md §4.
  - Route the paired ElabClaim through `ClaimPolicy.refusal` (or document why the pairing makes the flag unnecessary), and refuse `fullCompiler` consistently.

### A13-verifycli-3: on the frontend artifact path a bare `--dev-keys` drops the committed identity pin, unlike the `ixvm-c` path
- Severity: Low (an opt-in flag, and the output marks the result UNCERTIFIED).
- Confidence: confirmed.
- Locations: `/home/sam/repos/ix.audit-694/Ix/Cli/FormalAiur.lean:3221,3243,3264,3371`: `allowDevKeys := p.hasFlag "dev-keys"`. Compare `devKeysForIxvm` (used at `:1160`), which also requires an explicit custom artifact.
- Scenario:
  - `ix verify … --elab-proof Y --dev-keys` loads whichever frontend artifact `IX_FRONTEND_*_ARTIFACT` or the default location supplies, and skips the identity check against `tools/formal-aiur.keys`.
  - The theorem line then reads `compiledFrontend certified=false`, i.e. UNCERTIFIED.
  - The asymmetry with `ixvm-c` means a user who passes `--dev-keys` for an unrelated reason (for example a dev IxVM key) also silently loses frontend pinning.
- Refutation attempts: confirmed that the UNCERTIFIED wording is printed and that bare `--dev-keys` cannot bypass the `ixvm-c` identity (`admitCompiledIxvmArtifact`:1205-1209, `checkCompiledIxvm`).
- Fix direction: use the `devKeysForIxvm`-style rule (dev keys honoured only with an explicit `--frontend-artifact`) on the frontend path.

### A13-verifycli-4: environment variables can substitute, and "authenticate", a non-committed pin JSON for the pinned `ixvm-c` artifact on the default route
- Severity: Low. It needs control of the verifier's environment, and the artifact, VK and entry stay pinned.
- Confidence: confirmed (code reading).
- Locations:
  - `/home/sam/repos/ix.audit-694/Ix/Cli/FormalAiur.lean:1031-1071`: `IX_IXVM_COMPILED_PIN` and `IX_IXVM_COMPILED_PIN_DIGEST` are equivalent to the flags.
  - `/home/sam/repos/ix.audit-694/Ix/Cli/FormalAiur.lean:1150-1219`: `admitCompiledIxvmArtifact`.
- Scenario:
  - With `IX_IXVM_COMPILED_PIN=evil.json` and `IX_IXVM_COMPILED_PIN_DIGEST=blake3(evil.json)` set, `isPinDigestAuthenticated` returns true.
  - Pin metadata such as `row_cap` (still capped) comes from the substituted file, while the route reports certified.
  - The artifact digest, VK digest and entry index are still checked against the committed pin (`checkCompiledIxvm`, `FormalKeys.lean:333-388`). The effect is limited to pin-only metadata.
- Refutation attempts:
  - Tried to swap the artifact itself. This is blocked without `--dev-keys` plus an explicit artifact.
  - A sidecar `<cache>/ixvm.ixa.pin.json` that differs from the embedded pin is unauthenticated and refused. That fails closed: it only denies service.
- Fix direction: on the default route (no explicit flags), ignore the env-var pin overrides or require the pin bytes to equal the embedded `tools/ixvm-c.pin.json`. Alternatively, print a "non-default pin" note.

### A13-verifycli-5: the ClaimPolicy module docstring says kernel table admission relaxes `--allow-custom-binding`; the code ignores it
- Severity: Info. Tags: DOC-MISMATCH. The code is the stricter of the two.
- Confidence: confirmed.
- Location: `/home/sam/repos/ix.audit-694/Ix/Cli/ClaimPolicy.lean:55-60` vs `:300-308` (`let _ := tableAdmitted`). claims.md:14 matches the code.
- Fix direction: delete the stale paragraph.

### A13-verifycli-6: a multi-proof run prints "ok:" lines before a later failure
- Severity: Info.
- Confidence: confirmed.
- Location: `/home/sam/repos/ix.audit-694/Ix/Cli/FormalAiur.lean:2792-2886`.
- Scenario:
  - Shard proofs verified early print `ok: … verifies claim …` (and partition statements) before a later shard fails or the coverage check fails.
  - The exit code is 1, so this fails closed. Only a reader who greps stdout for "ok:" and ignores the exit status is misled.
- Fix direction: buffer the per-proof lines until the end, or print a final "FAILED: no claim established" line.

### A13-verifycli-7: `ix verify` has no `--json`, despite the global convention in cli.md
- Severity: Info. Tags: DOC-MISMATCH.
- Confidence: confirmed.
- Locations: `/home/sam/repos/ix.audit-694/docs/cli.md:11`; the `ix verify` flag set in `/home/sam/repos/ix.audit-694/Ix/Cli/VerifyCmd.lean`.
- Effect: `--json` is a parse error (exit 2), so this fails closed. Scripts that expect structured output must parse prose.

### A13-verifycli-8: catalog manifest `label`/`toolchain` are printed unauthenticated next to the verified result
- Severity: Info.
- Confidence: confirmed.
- Location: `/home/sam/repos/ix.audit-694/Ix/Cli/CatalogAggregate.lean:120`.
- Effect: the member claims, piece hashes and root are recomputed and checked, but the free-text label and toolchain strings come from the manifest and are shown as-is.
- Fix direction: mark them "(unauthenticated)".

## Boundary assumptions
- The user's own binary is trusted. The pins (`tools/formal-aiur.keys`, `tools/ixvm-c.pin.json`, `tools/frontend.certified-bindings.json`) are embedded at build time.
- The environment is trusted. These variables change the verify path:
  - store and cache locations: `IX_ROOT`, `IX_STORE_DIR`, `IX_CACHE_DIR`, `IX_AIUR_CACHE`;
  - artifact and pin overrides: `IX_IXVM_COMPILED_*`, `IX_AIUR_ARTIFACT*`, `IX_FRONTEND_*_ARTIFACT`, `IX_AGGR_FIXED_IXVM_VK`, `IX_TILING2_OUTER_DIR`, `IX_DEFAULT_BINDING_PROOF`;
  - limits: `IX_MAX_PROOF_BYTES`;
  - caches: `IX_KEY_CHECK_CACHE` (off by default).
  - Where they affect trust they are checked against compiled-in digests (artifacts, tiling2 outer files, default binding proof). The exception is the pin-JSON override (finding 4).
- The `.ixe` passed to `--ixe` or `ix tree env` is the user's own compile. Display names and the native-eval auxiliary classification (by name) are unauthenticated metadata.
- `IxCK` (step 2) is the guard for constants that use `sorry` or native-eval; `ix verify` is not (finding 1).
- The STARK, key-check and recursion soundness of the verifiers this CLI calls is out of scope here (it is covered by other reviewers).

## Verified sound
- Every proof read on a verify path re-hashes the store object (`readProofAt`, `decodeAggregateWrapperAt`, `readBytesInput`). `Store.read` does not re-hash, but every caller does, and the CLI test "bare ix verify refuses a store object whose bytes do not hash to its address" covers this.
- The claim is bound into the public input on all three envelopes. `Ix.Claim.de` is exact (no trailing bytes).
- Policy `admit` runs before STARK verification on the direct, aggregate, shrunk, catalog and dynamic routes.
- The defaults refuse:
  - a spec digest from another build;
  - eval, reveal, contains, binding and elab claims (each needs its flag);
  - catalogs (except under `--ixc`) and compile claims;
  - custom bindings or literal classes without a discharging binding proof;
  - axioms;
  - an assumed binding;
  - assumptions unless a full partition is verified alongside.
- `--require-theorem` is enforced in `admit` and `admitDynamicBytes`; the catalog route refuses it.
- Fail-closed behaviour:
  - an empty proof list, a zero-length file or an oversize file errors;
  - unknown, duplicate and redundant flags are parse errors (exit 2);
  - uncaught exceptions exit 1;
  - any failing proof in a multi-proof run sets exit 1;
  - incomplete partition coverage exits 1.
- Flag conflicts are refused: qrom64 with rust; qrom64 with dev flags; rust with vk flags; compiled with legacy flags; ixvm-a with compiled; `--binding-proof` with `--aggregate`; `--partition-only` with proofs. `--partition-only` output says "No proof was verified".
- The default verifier mode is the conjunction of the Lean, Rust and pure-Lean verifiers (`BatchVerifier.select` in `runVerifyCore` and `MarginCmd`). Under `--rust-verifier`, `outerNoticeFor` withholds the theorem notices.
- `.ixa` load has a TOCTOU guard (`checkLoadedProgramIdentity`). The compiled route checks the artifact, VK and entry against the committed `ixvm-c` pin, and a bare `--dev-keys` cannot bypass it (`devKeysForIxvm`).
- The tiling2 outer key and metadata are checked against compiled-in digests. The legacy unpinned outer-claim fallback was removed (`BatchVerifier.lean:538-540`).
- `--ixe` recomputes the expected root from content. `prepareShards` checks that shards are disjoint and acyclic.
- Catalog: every member claim is recomputed and admitted individually, piece hash and size are checked against the manifest, and the root claim must equal the recomputed one.
- `margin verify --proof` uses a default-flag verify context and sets the verifier mode. `--root`/`--table` alone are labelled "unverified root", and the JSON carries `proofVerified`.
- `ix catalog verify` is a structural FFI check that prints no claim of proof. `legacy` paths are gated behind `legacyMode`.
- Negative tests are wired into CI:
  - `Tests/Ix/ClaimPolicy.lean` (`claim-policy`, primary tier);
  - `Tests/Ix/ClaimPolicyCli.lean` (`claim-policy-cli`, `ci:cli`) exercises refusal per kind, refusal under another spec set, store-hash mismatch, a misused `--binding-proof`, and catalogs refused without `--ixc` and on axioms;
  - `pure-verify-cli`, `key-check-cache` and `formal-entry-pin` are primary.
  - The registry runner returns non-zero on failure (`Tests/Registry.lean:430-448`).

## Coverage
- Read fully or nearly fully:
  - `Ix/Cli/VerifyCmd.lean`, `Ix/Cli/ClaimPolicy.lean` (1-1268);
  - in `Ix/Cli/FormalAiur.lean`: `verify`, `verifyWith`, `admitCompiledIxvmArtifact`, pin resolution, the frontend path;
  - in `Ix/Cli/FormalAggregate.lean`: `verify`, `verifyShrunkRawProofWith`, `verifyContextCore`;
  - `Ix/Cli/CatalogAggregate.lean`, `Ix/Cli/MarginCmd.lean`, `Ix/Cli/TreeCmd.lean`, `Ix/Cli/ClaimCmd.lean`, `Ix/Cli/Options.lean`;
  - `Ix/Cli/BatchVerifier.lean` (mode, outer check, cache);
  - `Ix/Cli/FormalKeys.lean` (`checkCompiledIxvm*`), `Ix/ClaimContext.lean`, `Ix/IxVM/ClaimSeeds.lean`, `Ix/SpecDigest.lean`;
  - claims.md §1-3, cli.md §4, the policy test files and the registry.
- Skimmed or not reviewed:
  - `Ix/Cli/TableAdmission.lean` (`withSupplied`/`standing`, `IX_TABLE_ADMISSION_CACHE`);
  - the dynamic-claim parsers beyond the refusal order;
  - `ixck verify-host` (only its docs);
  - `Ix/Net`/serve isolation;
  - docs/quickstart.md;
  - `AggregateCmd` and `CompressCmd`, which verify inputs under the `.internal` (Rust-only) default mode because they never call `select`. These are prover-side and print no consumer verdict, but this was not confirmed line by line.
  - The ixck exit code on modules that use sorry is inferred from `IxCK/Kernel/Roles.lean` and cli.md, not run.
- No CI workflow YAML was read. CI wiring is inferred from the `Tests/Main.lean` tiers.
