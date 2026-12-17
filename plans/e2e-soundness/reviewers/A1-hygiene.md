# A1-hygiene: proof-integrity escape hatches and CI gates

Tree: `/home/sam/repos/ix.audit-694` @ `3772dda3b`. Read-only, with no builds. Evidence comes from source, workflow and fixture reads.

## Findings

### A1-hygiene-1: Rust BLAKE3 runs on the "pure-Lean" verifier path and inside `ixck`, though the TCB tables say it does not
- **Severity:** Medium (DOC-MISMATCH)
- **Confidence:** confirmed
- **Location:**
  - /home/sam/repos/ix.audit-694/Ix/Cli/PureStarkVerifier.lean:81 (`Address.blake3 (Ix.Claim.ser claim)`)
  - /home/sam/repos/ix.audit-694/Ix/MultiStark/Wire.lean:29 (`Blake3.Rust.hash`)
  - /home/sam/repos/ix.audit-694/Ix/Address/Admission.lean:23 (`@[implemented_by Address.blake3] def Address.admissionHash := Address.blake3Pure`)
  - /home/sam/repos/ix.audit-694/docs/claims.md:323
  - /home/sam/repos/ix.audit-694/docs/security.md:144
- **What is wrong:**
  - claims.md §4.8 says `--ixvm-vk`/`--aggr-vk` "removes the Rust verifier ... leaving only Lean 4's compiler/runtime and OS/hardware in the verifier TCB".
  - The security.md TCB row "Rust STARK verifier + ix-ffi" says "No" for both `ixck` and `--ixvm-vk`.
  - In fact the claim digest and public-input packing on that path call the Rust BLAKE3 FFI from Blake3.lean (flake pin `3f8b805`).
  - `ixck`'s admission hash runs Rust BLAKE3 through an unproved `implemented_by`. The theorems are stated over `blake3Pure`.
- **Scenario:** suppose the Rust hasher or its FFI marshalling has a bug, for example on some length class or a wrong buffer. Then the runtime binds the proof to a digest that is not BLAKE3 of the claim bytes, or admits an IxCK constant under the wrong address. No theorem covers the gap.
- **What I checked to refute it:**
  - TrustSurface admits `Admission.lean` `implemented_by` by name (`assumedSubstitutions`). The only evidence is the differential tests `admission-hash-diff` (primary tier) and `admission-hash-diff-initstd` (nightly).
  - CertiFRI's own verifier BLAKE3 is pure (`Ix/Cert/MultiStark/Blake3Parity.lean`).
  - This is an undisclosed TCB member, not a known bug.
- **Fix direction:** either switch these call sites to `Blake3.Pure` (or prove the substitution), or list "Blake3.lean Rust hasher (FFI)" as a TCB row for `ixck` and `--ixvm-vk`.

### A1-hygiene-2: Several cited §2 theorems have axiom fences but no statement lock, so a weakened conclusion passes CI
- **Severity:** Low (DOC-MISMATCH against claims.md:71, "guarded by ... closure manifests")
- **Confidence:** confirmed
- **Location:**
  - /home/sam/repos/ix.audit-694/Ix/Cert/MultiStark/OuterCompiledPinnedSound.lean:306 (`verifyEp1CompactPinned_sound_bits_124_ep1`, and its Balanced twin)
  - /home/sam/repos/ix.audit-694/Ix/Cert/MultiStark/OuterZkSound.lean (`outerVerify_zk_sound_bits_123_7` and `_pinnedVk_`)
  - /home/sam/repos/ix.audit-694/IxCC/IxCCCorrect/Ep1Bridge/Shipped.lean:212 (`verify_sound`)
  - `Ix.HostAdmission.Checked.no_empty_type`, `tierTyped_readTier`, and `Ix.Kernel.Admission.checkBytesWith_no_empty_type` (fenced only at /home/sam/repos/ix.audit-694/Ix/HostAdmission/Audit.lean:131-133)
  - `Ix.Kernel.model_exists_cfg` (/home/sam/repos/ix.audit-694/IxCK/Kernel/MainTheorem.lean:57)
- **What is wrong:**
  - None of these is a root of any of the 10 manifests, and none has a `#guard_msgs in #check` lock.
  - `CheckClaimTheorems` checks only that cited names exist. The `docs/claim-binders.md` it regenerates records binders (hypotheses) only, not conclusions.
  - The closure-manifest engine hashes theorem types only for roots, and never proof bodies.
- **Scenario:** one PR changes the conclusion of `verifyEp1CompactPinned_sound_bits_124_ep1`, for example dropping the `OuterSoundImportedBits124` branch or loosening the bound, and edits the proof to match. Every gate stays green, and claim-binders.md is unchanged.
- **What I checked to refute it:**
  - Every CI `lake build` uses `--wfail`, and IxCCAiur uses `warningAsError`, so `sorry` cannot slip in.
  - Each listed theorem has an exact axiom fence, or sits under the `#guard_module_axioms_under IxCK` fence.
  - `outerVerify_sound` has no direct `#print axioms`, but it is used by the fenced `verifyEp1BalancedCompiled_sound_tight` (Audit.lean:1629). It is also a statement-manifest root and `#check`-locked (Audit.lean:1184).
  - `compileCorrect` and `circuitComposed` are locked through their Prop roots `Ix.Cert.CompileCorrect` and `IxVM.Consistency.CircuitComposed`.
  - Only conclusion integrity is unguarded, and the only defense is human review.
- **Fix direction:** have `CheckClaimTheorems` require every cited name to be a manifest root or carry a `#guard_msgs #check` lock, and to have an axiom fence. Alternatively, add the missing names to the statement manifest.

### A1-hygiene-3: Non-vacuity witnesses do not inhabit any capstone's hypothesis bundle
- **Severity:** Low (DOC-MISMATCH)
- **Confidence:** confirmed
- **Location:**
  - /home/sam/repos/ix.audit-694/Scripts/CheckNonVacuityWitnesses.lean:36-38
  - /home/sam/repos/ix.audit-694/IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/NonVacuityWitnesses.lean:415, typical of lines 287-1184
- **What is wrong:**
  - The checker header claims "Nonempty inhabitation witness theorems covering every headline capstone family".
  - Each witness proves `Nonempty` of a small conjunction, e.g. `Aiur.typecheck coreTables = ok ∧ keyOk nonvacuousInnerBinaryKey ∧ keyRowWeightsMirrorOk ...`, on demo keys.
  - The capstones appear only as `let _ := @Thm`, which instantiates nothing.
  - `CheckNonVacuityWitnesses` is a textual/structural script and does not check that the capstones' hypotheses are inhabited.
- **Scenario:** a capstone whose hypotheses are jointly unsatisfiable for every real key still passes `CheckNonVacuityWitnesses --check` and is reported as "covered".
- **What I checked to refute it:** I read the witness bodies at 405-560 and the checker's checks. Genuine instantiations exist only for named sub-obligations, for example `CompiledIxVMDlcWitness` FibCert. This goes beyond the disclosed `OuterTiling2*Link` / `CertifiedFrontendLinked*` / `ChildKnowledgeAfter` limits, because the witness file implies coverage it does not provide.
- **Fix direction:** reword the docstrings and checker to "sub-obligation witnesses", or state a witness that supplies the full bundle for at least one key.

### A1-hygiene-4: Route D EP1 ELF verification, profiled EP1 key pins and dependency replay are nightly only
- **Severity:** Low (DOC-MISMATCH)
- **Confidence:** confirmed
- **Location:**
  - /home/sam/repos/ix.audit-694/.github/workflows/nightly.yml:235-292
  - /home/sam/repos/ix.audit-694/docs/claims.md:81
- **What is wrong:**
  - claims.md says both pinned EP1 ELFs are "verified end-to-end by Route D (`Scripts/VerifyEp1Elf.sh`)".
  - `VerifyEp1Elf.sh`, `ep1-pinned-keys --profile` (compact and balanced) and `KernelReplay --include-deps --hash-oleans` run only in nightly.yml.
  - PR CI runs only `ep1-pinned-keys --keys` with the default profile (ci.yml:1702), and replays project modules only. Init, Std, Lean and Mathlib are skipped (`dependencyRoots` in Scripts/KernelReplay.lean).
- **Scenario:** a PR changes the IxCC grounding or the pinned verifier, so the shipped ELF no longer verifies. `ci-gate` is green and the break surfaces only in the next nightly, after merge.
- **What I checked to refute it:** `check-results` and `ci-gate` do not depend on nightly, and I found no PR-path invocation of these steps.
- **Fix direction:** run `VerifyEp1Elf.sh` on PRs that touch IxCC, OuterCompiledPinned* or formal-aiur.keys paths, or qualify the doc as "nightly".

### A1-hygiene-5: The `IxCCArgument` package is outside every CI filter and build, yet a trust ledger relies on it
- **Severity:** Info
- **Confidence:** confirmed
- **Location:**
  - /home/sam/repos/ix.audit-694/IxCC/docs/trusted-externs.json:127
  - /home/sam/repos/ix.audit-694/Scripts/CheckCiFilters.lean:152-156 (`projectRoots` omits it)
- **What is wrong:**
  - The ledger says admits are "discharged by ... IxVM's consistency theorem in the composition package (IxCCArgument)".
  - No workflow builds it, and no paths filter covers `IxCCArgument/**`.
  - Its fences never run in CI, so the theorems it contains are not CI-checked.
  - It is not cited in claims.md §2.
  - Related: `transitiveProjectPaths` (CheckCiFilters.lean:244-260) silently skips modules whose computed path does not exist. I found no current mis-mapping.
- **Fix direction:** build and fence IxCCArgument in CI, or drop the ledger reference. Make a missing module path a hard error.

### A1-hygiene-6: Compiled-IxVM manifest figures disagree between docs
- **Severity:** Info (DOC-MISMATCH)
- **Confidence:** confirmed
- **Location:**
  - /home/sam/repos/ix.audit-694/docs/security.md:124 (59,789 constants, `55bc3105`)
  - /home/sam/repos/ix.audit-694/docs/claims.md:108 (60,000, `1ff8ae8a`)
- **What is wrong:** one of the two is stale. The CI `sha256sum -c` checks against the Lean `pinnedDigest`, not against the docs.
- **Fix direction:** update security.md.

### A1-hygiene-7: CertiFRI rev in the PR description matches nothing in the tree
- **Severity:** Info (DOC-MISMATCH)
- **Confidence:** confirmed
- **Location:**
  - /home/sam/repos/ix.audit-694/lakefile.lean:61-65
  - /home/sam/repos/ix.audit-694/Cargo.toml:92
- **What is wrong:** `927cad7` appears nowhere in the tree. Every pin is `784c2b8995cd581e7088e8332d74845db6c76fbf`:
  - lakefile.lean:62,65
  - lake-manifest.json (certifri, certifri-proofs)
  - IxCCAiur/ and IxCCArgument/ lake-manifest.json
  - Cargo.toml:92 multi-stark
  - Cargo.lock:2306
  - docs: security.md:3,95, install.md:3 and stark-parameters.md
  - `Ix/Cert/MultiStark/Security128Audit.lean:32,561`
- **What I checked:**
  - `Scripts/CheckSharedLakePins.py` (quick-checks) enforces that the Lean and Cargo pins are equal.
  - The flake does not pin CertiFRI independently; lake2nix derives it from lake-manifest.json.
- **Fix direction:** correct the PR description.

### A1-hygiene-8: The CheckFormal fixture ceiling check defaults a missing field to 0
- **Severity:** Info
- **Confidence:** confirmed
- **Location:** /home/sam/repos/ix.audit-694/Scripts/CheckFormal.lean:634-636
- **What is wrong:** an absent `log_final_poly_len` silently becomes 0 instead of failing. The impact is limited to a parameter ceiling check.
- **Fix direction:** make the field required.

## Boundary assumptions
- The Lean 4.34 kernel and compiler. Replay is `env.toKernelEnv.replay` (KernelReplay); toolchain and Mathlib replay is nightly only.
- Blake3.lean Rust hasher at flake/lake pin `3f8b805` (A1-hygiene-1).
- The `#guard_msgs` exact-output semantics, and the precompiled ClosureManifest plugin (`precompileModules := true`, IxCK/lakefile.lean:85).
- Human review for any same-PR manifest and `pinnedDigest` update. The CODEOWNERS summary step is the only structural defense.
- Csimp lemmas: runtime replacements are allowlisted per file (TrustSurface) and counted exactly (`checkRuntimeWith`). Their soundness rests on the csimp theorems, which kernel replay rechecks.

## Verified sound
- **Real escapes:**
  - `native_decide` appears only in Tests (SyntheticRegressionsDefs.lean:280, TutorialDefs.lean:1249-1255).
  - No real `sorry`, `admit` or `bv_decide`. The IxCC SourceScan/TrustLedger hits are string literals.
  - Every `axiom` is in a Tests/Benchmarks fixture.
  - `debug.skipKernelTC` and `bootstrap.inductiveCheckResultingUniverse false` appear only in tests.
  - No `autoImplicit true` anywhere. `hygiene false` and `smartUnfolding false` uses are harmless.
- **Axiom fences:**
  - Counts: 6276 `#guard_msgs #print axioms`, 798 `#guard_kernel_axioms`, 26 module fences.
  - They are exact and fail-closed, and catch 4.34 `native_decide` because it creates an auxiliary axiom.
  - All 30 cited §2 names I checked have a direct fence, or transitive or module coverage.
- **Runtime surface (commit a5f4e3a09):**
  - The checks use exact counts under `#guard_msgs` and are fail-closed.
  - checkDecls: csimp 6→10, ruled 39→44, externs 68→74.
  - publicOperations: csimp 9→14, ruled 49→55.
  - The 3 new unruled replacements are BEq/DecidableEq instances. The new `Cached/Installed` allowlist entry is in an IxCK file.
  - The only unproved substitution is `Address.admissionHash`.
- **Gates can fail:**
  - No `continue-on-error` on gates. The only one is on a cache save.
  - The `|| true` uses are confined to revision-file reads and diff display.
  - `check-results` requires every planned job, and `ci-gate` is required.
  - The test registry returns non-zero on any failure.
  - All 10 manifests are recomputed at elaboration and `sha256sum -c`-checked in CI. The manifest digest detects a changed root statement or definitional closure, but not axioms in proofs.
- **Spot-checks (≥15):**
  - Theorems read: `model_exists`, `model_exists_cfg`, `checkBytesWith_no_empty_type`, `compileCorrect`/`CompileCorrect`, `circuitComposed`/`CircuitComposed`, `guardedField_soundness_133`, `guardedMemo_soundness_133`, `innerV6_keyOk_stdQro61_5`, `outerVerify_sound`, `outerVerify_strict_sound`, `outerVerify_zk_sound_bits_123_7`, `verifyEp1CompactPinned_sound_bits_124_ep1`, `Ep1Bridge.verify_sound`, `aggregated_root_sound` (#check-locked), and `ix_aggregation_consumer_sound_pcd_depth` (#check-locked).
  - None is trivial or about a different object.
  - `CompileCorrect`'s closed hypothesis `RoleEvidenceChecks` is discharged by `roleEvidenceChecks_of_check` from a runtime Bool check (cert-statement test).
  - The `SetTheory V` hypotheses are instantiated in Models/SetTheory/Carneiro.lean:145 (under inaccessibles).

## Coverage
- **Done:**
  - Escape-hatch token scans over all non-test Lean, using a perl stripper because python is unavailable.
  - implemented_by/extern/csimp inventory.
  - TrustSurface, KernelReplay, CheckClaimTheorems, ClosureManifest engine, CheckCiFilters, CheckFormal (manifest parts), CheckNonVacuityWitnesses header and witness file.
  - ci.yml, nightly.yml and ixcc.yml, plus the ensure-ixvm-c action.
  - Lakefiles, flake.nix pins, and the CertiFRI rev survey.
- **Not done:**
  - I did not execute anything, so whether the fences currently pass is unverified.
  - I did not read every `opaque`/`partial`/`unsafe` on IxCK paths individually; I relied on `moduleDecls` excluding unsafe declarations and on the TrustSurface allowlist.
  - I did not audit CertiFRI-side fences.
  - I did not inspect the ~45 IxCCAiur audit targets one by one.
  - I did not statement-check the remaining roughly 15 cited §2 names beyond confirming their fences.
