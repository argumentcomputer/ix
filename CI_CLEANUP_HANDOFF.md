# `sb/ci-cleanup` Handoff

Branch: `sb/ci-cleanup` (rebased on `origin/jcb/ixcc` @ `f3530f17a`).

## 1. Completed Commits

1. **`da8fbbd67` — PR/Nix CI streamline & runner fixes**
   - Streamlined [`.github/workflows/nix.yml`](.github/workflows/nix.yml) and [`flake.nix`](flake.nix) (single `ixLib` build, `cargoCheckCommand = "true"`).
   - Fixed sticky-disk races, bumped `runs-on/action` to `v2.7.1`, and removed `CODEOWNERS`.
2. **`5f9544601` — Runner right-sizing & Spot pools**
   - Capped benchmark on-demand vCPUs, right-sized CI runners (preserving `timeout-minutes: 90` on `host-test-cli` and `binding-proof-cli`), and widened Spot instance families (`m7i+m8i+m7a+m8a+r7i+r8i+r7a+r8a`).
3. **`bf1a1751f` — 0.5 Bencher refactor**
   - Refactored Bencher suite and [`.github/workflows/bench-main.yml`](.github/workflows/bench-main.yml) / [`.github/workflows/bench-pr.yml`](.github/workflows/bench-pr.yml) for 0.5.
4. **`6b8c1272a` — Minimal 1-shard CPU `ix-e2e` benchmark**
   - Replaced standalone `verify` backend with `e2e` (`testbed := "ix-e2e"`, fixture `nat-add-comm`, retaining `"verify"` as a CLI alias) across [`Ix/Cli/BenchCmd.lean`](Ix/Cli/BenchCmd.lean), [`Ix/Cli/BenchPlots.lean`](Ix/Cli/BenchPlots.lean), [`Ix/Cli/BenchReport.lean`](Ix/Cli/BenchReport.lean), [`Tests/Ix/BenchMeasures.lean`](Tests/Ix/BenchMeasures.lean), and the benchmark workflows.
   - Wired full CPU 1-shard e2e (`ixvm-c` + `aggregation-c` prove -> 1-hop `ix compress --mode stark --hops 1` with `MIMALLOC_PURGE_DELAY=0`, `MIMALLOC_PURGE_DECOMMITS=1`, `IX_SHRINK_SPILL_DIR=none` -> pure-Lean `ix verify --aggregate --root-only` and Rust `ix dev verify --aggregate --root-only --rust-verifier`) with 12 Bencher measures.
   - Removed broken `CODEOWNERS` links in [`docs/roadmap-0.5-to-1.0.md`](docs/roadmap-0.5-to-1.0.md).
5. **`a1330b888` — Holistic CI & test-level refactor**
   - **Zero Nix logic outside `nix.yml`:**
     - Deleted `.github/workflows/ixcc.yml`.
     - Slimmed [`IxCC/nix/checks.nix`](IxCC/nix/checks.nix) and [`flake.nix`](flake.nix) to expose only `lib`, `cli`, and `trusted-extern-ledger` (building only `check-trusted-externs` and `check-tools-tests` on top of `ixccLib`, with no proof/test targets in Nix).
     - Added `IxCC/**`, `ixcc-*` required-check parity, `.#ixcc`, `.#ixcc-cli`, `ixcc-trusted-extern-ledger`, and `nix run .#ixcc -- --help` to [`.github/workflows/nix.yml`](.github/workflows/nix.yml).
     - Updated [`IxCC/IxCCTests/Scripts/CheckToolsTests.lean`](IxCC/IxCCTests/Scripts/CheckToolsTests.lean), [`IxCC/docs/trusted-externs.json`](IxCC/docs/trusted-externs.json), [`docs/ci.md`](docs/ci.md), [`docs/roadmap-0.5-to-1.0.md`](docs/roadmap-0.5-to-1.0.md), [`IxCC/README.md`](IxCC/README.md), [`IxCC/docs/ci.md`](IxCC/docs/ci.md), and [`IxCC/docs/trusted-extern-ledger.md`](IxCC/docs/trusted-extern-ledger.md).
   - **Consolidated `ci.yml` jobs & simplified filters:**
     - Merged `ixcc` + `ixcc-kernel-replay` into one Lake job (`ixcc`) reusing S3-cached `ix` and `kernel-replay` from `host-build`, running RC + compiler + optimizer + grounding suites in parallel across 32 vCPUs.
     - Merged `host-audits-lint` into `host-test-primary` and `host-test-misc` into `host-test-closures` (running `ci:compiler-closures` and `ci:misc` + `Apps-ZKVoting-Prover` in parallel).
     - Moved `lake run check-formal-modules --wfail` from `formal-unit-tests` (16 vCPU, `sticky_save: false`) to `ixvm-refinement` (32 vCPU, `sticky_save: true`) and merged its two sequential `lake build` calls in [`lakefile.lean`](lakefile.lean).
     - Replaced ~220 lines of brittle per-file `Ix/*.lean` globs in `refinement` and `ixcc-aiur` path filters with coarse directory globs.
   - **Test- & script-level deduplication and parallelization:**
     - Switched all 5 `KernelReplay` CI calls to compiled `.lake/build/bin/kernel-replay` with LPT size-descending scheduling, `--batch 4`, and `nproc`-detected `--jobs` ([`Scripts/KernelReplay.lean`](Scripts/KernelReplay.lean), [`lakefile.lean`](lakefile.lean)); dropped strictly redundant `leanchecker` calls in `certified-kernel`, `formal-unit-tests`, and `ixvm-refinement`.
     - `ixcc-aiur` Step 16: added in-process `--negative-pin-json` to `verify-ixvm-pin` ([`IxCCAiur/IxCCAiur/Main.lean`](IxCCAiur/IxCCAiur/Main.lean)); replaced `buildExportedOfPerChip` with `buildFromCompiled` in [`Scripts/CheckIxvmFir.lean`](Scripts/CheckIxvmFir.lean); updated [`Scripts/VerifyIxvmTranslateClosure.sh`](Scripts/VerifyIxvmTranslateClosure.sh) (`--ixe` without `ix`, prebuilt `ixvm-translate`/`Front.olean` reuse, `nproc` defaults, no Mathlib walk in Stage 6); cached `formal-keys --export` by content hash; added stateless PR check comparing `b3sum pureVerify.ixe` against `tools/ixvm-c.pin.json`'s `closure_blake3` (always runs full parallel Step 16 on `.ixe` change, `merge_group`, or `push`); parallelized `verify-ixvm-pin`, `CheckIxvmFirDriver`, and `VerifyIxvmTranslateClosure`.
     - Key/root checks: added `--pin-file` to `root-checks {ixvm,aggregation,verifier}` and parallelized `shrinker-pins` ([`Tests/Ix/RootChecks.lean`](Tests/Ix/RootChecks.lean)); dropped duplicate `key-parity pins`/`cert-pins` in `formal-check` and parallelized all 5 checks; added `--export-keys <dir>` to [`Tests/FormalKeys.lean`](Tests/FormalKeys.lean) and collapsed 4 `formal-keys` invocations into 1 + in-process BLAKE3 + parallel `key-parity` in [`Scripts/CheckFormalKeys.lean`](Scripts/CheckFormalKeys.lean).
     - Formal integration: parallelized 33 `fri-security` checks, `IxVM-C`/`IxVM-A` proves, and `controller`+`checking` in [`Scripts/CheckFormal.lean`](Scripts/CheckFormal.lean); made redundant `prove-0`/`verify-0` opt-in (`--with-prove`) in [`Tests/FormalChecks/Checking.lean`](Tests/FormalChecks/Checking.lean); removed `--no-index` on `claims-only` in [`Tests/FormalChecks/Controller.lean`](Tests/FormalChecks/Controller.lean) so it reuses `structural`'s indexed leaf proofs.

## 2. Verification Status

### Passed locally
- `Scripts/CheckCiFilters.lean --self-test` & `Scripts/CheckCiFilters.lean` (10 manifests, 19,332 path checks)
- `Scripts/CheckDocs.lean --check-claim-policy` (17 docs, 0 broken links, 0 stale refs, 123 Lean refs resolved)
- `Scripts/CheckTcbDisjointness.lean`, `Scripts/SourceHygiene.lean` (9,524 files), `Scripts/CheckSharedLakePins.lean`
- `IxCC`: built `check-trusted-externs` and `check-tools-tests` (32 jobs); passed `check-trusted-externs --root .`, `--hygiene --root .`, and `check-tools-tests --root .`
- `nix-instantiate --parse flake.nix` & `IxCC/nix/checks.nix`, `bash -n Scripts/VerifyIxvmTranslateClosure.sh`, workflow SHA-pin & `Tests.Registry` tier checks
- Built `kernel-replay` and `b3sum` (`--wfail`); smoke-tested `kernel-replay --jobs auto Ix.BenchConstants`
- Built `Ix.Cli.BenchCmd`, `BenchPlots`, `BenchReport`, `Tests.Ix.BenchMeasures`; ran `Tests.Ix.BenchMeasures.suite` (58 passed, 0 failed)
- `-DwarningAsError=true`: `Scripts/KernelReplay.lean`, `Scripts/CheckFormal.lean` (+ `--dry-run`), `Scripts/CheckFormalKeys.lean` (+ `--self-test`), `Tests/FormalChecks/Checking.lean`, `Tests/FormalChecks/Controller.lean`, `IxCCAiur/IxCCAiur/Main.lean`, `Ix/Cli/Bench*.lean`

### Not run locally (validate on live CI)
- Compilation of [`Tests/FormalKeys.lean`](Tests/FormalKeys.lean), [`Tests/Ix/RootChecks.lean`](Tests/Ix/RootChecks.lean), and [`Scripts/CheckIxvmFir.lean`](Scripts/CheckIxvmFir.lean) (heavy formal/IxCCAiur `.olean` closures not prebuilt locally; audited statically against `IxVMKey.formalKeyOfCert` and `ProgramBridge.buildFromCompiled`)
- `Scripts/CheckFormal.lean --self-test` (`fri-security` binary not built locally)
- `lints` workflow linter (`actionlint`, `shellcheck`, `pinact`, `zizmor`)
- `nix build .#ix .#ixck .#ixcc .#ixcc-cli .#checks.x86_64-linux.ixcc-trusted-extern-ledger`
- Live `ix dev bench run --backend e2e`

## 3. Remaining TODOs

### Immediate (Push & Live CI Validation)
- [ ] Push `sb/ci-cleanup` (`git push --force-with-lease origin sb/ci-cleanup`) and open/update PR.
- [ ] Verify `lints` (`actionlint` / `shellcheck` / `zizmor` / `pinact`) passes on refactored `ci.yml` and `nix.yml`.
- [ ] Verify live compilation and execution of `Tests/FormalKeys.lean`, `Tests/Ix/RootChecks.lean`, and `Scripts/CheckIxvmFir.lean`.
- [ ] Verify unified Lake `ixcc` job on `ubuntu26-full-x64`:
  - Confirm `llvm-mc` is on `PATH` after `apt-get install llvm` (or resolve `/usr/bin/llvm-mc-*` if versioned on Ubuntu 26).
  - Confirm `tests-array --require-ix --ix "$IX_BIN"` works with S3-cached `ix` and Lean sysroot.
  - Confirm parallel RC + compiler + optimizer + grounding suites have no shared temp-path collisions.
- [ ] Verify `nix-test` builds `.#ix`, `.#ixck`, `.#ixcc`, `.#ixcc-cli`, `dev-shell`, `dev-shell-tools`, and `ixcc-trusted-extern-ledger`, and `nix run .#ixcc -- --help` exits 0.
- [ ] Verify `formal-check` (`Controller.lean` `claims-only`) cleanly hits `out/cache/formal-shard-proofs` and passes `claims-verify`.
- [ ] Trigger a `workflow_dispatch` (or `merge_group`) run so the unskipped `ixcc-aiur` Step 16 (`verify-ixvm-pin --negative-pin-json`, `CheckIxvmFirDriver`, `VerifyIxvmTranslateClosure`) executes end-to-end.

### Follow-Up Items
- [ ] Run `bench-pr.yml` / `ix dev bench run --backend e2e` on a CI runner to confirm wall time and peak RSS of the 1-shard CPU `ix-e2e` benchmark (`Nat.add_comm` + 1-hop STARK compress + verify).
- [ ] Check whether pre-existing `CheckNixExeClosure.lean` failures on `origin/jcb/ixcc` (35 `Mathlib.*` imports reachable from `Main`) pass under `--flake flake.nix` `postPatch` in `host-test-primary`, or need a separate fix.
- [ ] Delete this temporary `CI_CLEANUP_HANDOFF.md` file before merging `sb/ci-cleanup` to `main`.
- [ ] Optional: if `ixcc-aiur` Step 16 is still slow when `pureVerify.ixe` changes, shard `All.lean` in [`Scripts/VerifyIxvmTranslateClosure.sh`](Scripts/VerifyIxvmTranslateClosure.sh) into parallel topological waves (pre-declaring `IxccAll.rel.<Ind>` in a shared module).
- [ ] Optional: move full legacy `IxVM-A` proving/tier sweeps to `merge_group`/nightly while keeping `IxVM-C` + `ixvm-backend-diff` on PRs.
