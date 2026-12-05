# CI fixes: before, after and handoff

Status as of 2026-11-30. The branch `ci-fixes` is one commit on top of
`sb/ixcc` at `fea122372`, which is itself 396 commits ahead of `main` and has
no upstream branch. "Before" below means `sb/ixcc` at that commit; "after"
means this branch.

**Nothing on this branch has run in CI, and nothing was built locally.** The
checks that were made are listed under [What was checked](#what-was-checked).
The findings behind each change, with evidence and run IDs, are in
[CI review follow-up work](ci-review-followups.md). That document was written
against `main` at `5cb576130`, so its line numbers and the `IxC/` paths in it
predate the rename to `IxCK/`.

## Before and after

| Area | Before (`sb/ixcc`) | After (`ci-fixes`) |
| --- | --- | --- |
| Merge queue | `ci.yml` and `nix.yml` run on `pull_request`, `push` and `workflow_dispatch`. The only workflow on `merge_group` is `merge-tests-stub.yml`, which always passes. Nothing tests the merged commit. | Both workflows also run on `merge_group`, planning the ready-PR job set. The stub is deleted. |
| CUDA on pull requests | `cuda-compile` runs `IX_CUDA=1 lake build ix`, the whole Lean closure of `ix`, from a `.lake` cache that omits the nested packages' build directories and misses whenever the manifest changes. | It runs `IX_CUDA=1 lake build ffi-tests`, a few dozen modules with no Aiur or Mathlib, with no Mathlib fetch and no `.lake` cache. |
| CUDA nightly | `ix` under CUDA is built only by the pull-request job. The generated CUDA trace writers are compiled by no job. | `nightly-cuda` builds `ix` with `IX_CUDA=1`, then with `IX_FORMAL_COMPILED_TRACE=1`, caching all four packages' build directories. |
| Timeouts | Three formal jobs in `ci.yml` have `timeout-minutes: 120`. No other job in `ci.yml`, `nix.yml`, `nightly.yml` or `codeql.yml` has one, so a hang runs for six hours. | Every job has one. The three formal jobs keep 120; all others get 60. |
| Path filters: `host` | Lists `Aiur/Aiur/Ixon*` and `IxVM/IxVM/Fixture.lean` only, although `Main.lean` imports all of Aiur, IxVM and MultiStark. | Lists all three packages and `.github/fixtures/**`. |
| Path filters: `kernel` | Curated list of `Ix/` files. The bootstrap step runs `ix compile`, which depends on far more. | Lists everything `ix` is built from, and is also turned on by Rust changes. |
| Path filters: `formal` | About 60 individual `Ix/` entries; misses most of `Ix/Cli` and other modules `ix` imports. | `Main.lean`, `Ix.lean`, `Ix/**` and the test modules its executables import. |
| Path filters: `refinement` | Misses `Ix/IxVM/PwHints.lean`, `Ix/IxVM/RecordSections.lean`, `Ix/KernelCheck/Step.lean`. | `Ix/IxVM/**` and `Ix/KernelCheck/**`. |
| Path filters: Valgrind | Gated on Rust changes only. | Also gated on a new `ffi` group, the Lean import closure of `ffi-tests`. |
| Path filters: `cuda` | Nineteen crate directories, which is every workspace crate. | `crates/**`. |
| Path filters: `ixcc`, `ixcc-aiur`, `kernel-bridge` | As written on `sb/ixcc`. | Unchanged. |
| Nix filter | Misses most of `Aiur/`, `IxVM/`, `MultiStark/`, the pinned keys, `c/`, `.cargo/` and nested Lake files. | Matches them. |
| Benchmark filter | Misses `FormalAiurKeys.lean`, `FormalCodegen.lean`, the pinned keys, `.cargo/`, `.github/scripts/` and `.github/actions/`. | Matches them. |
| Failure alerts | A failed nightly run notifies nobody. | `zulip-alerts.yml` posts failed or cancelled Nightly Sweeps runs on `main` to the `acc-github-bot` stream, with `@**all**` on scheduled runs. |
| Cargo serialisation in `lakefile.lean` | The three `ix-ffi` feature selections all write `target/release/libix_ffi.a` and are serialised by a file lock, `.lake/build/cargo-ffi.flock` (`04efb65a2`). That commit replaced a directory lock that hung CI when left behind, and was tested on a real build. | No lock. Each selection has its own Cargo output directory, `target/ix-ffi/<tag>`, with intermediates shared in `target` through `build.build-dir`. Untested on a real build. |

## What changed during the rebase

The commit was first written on `main` and then rebased here. Three files
conflicted and several changes had to be adapted:

- `IxC/` is `IxCK/` on this base. The filter entries this branch adds were
  renamed to match.
- `tools/gnark` and the `gnark-test` job were removed on this base
  (`3b8b657ca`), so this branch's edits to that job and to the `gnark` filter
  group were dropped.
- This base already gives `formal-build-export`, `formal-unit-tests` and
  `formal-check` a 120-minute timeout. Those are kept, since `formal-unit-tests`
  took 70 minutes at p90 on a cold cache. The four jobs this base adds (`ixcc`,
  `ixcc-kernel-replay`, `ixcc-aiur`, `kernel-bridge`) get 60 where they had none.
- This base already fixed the Cargo lock hang with a file lock. This branch
  replaces that fix with the lock-free layout. `git checkout fea122372 --
  lakefile.lean` returns to the tested file lock.

## What was checked

- The import closures of the host, kernel and formal job targets were
  recomputed on this tree: no file outside its filter group. The `ffi` closure
  is covered. Only the `IxVMRefinement/` modules were rechecked for
  `refinement`, not the audit modules named in its build step.
- Every job in `ci.yml` has exactly one `timeout-minutes`.
- The edited `lakefile.lean` gives the same diagnostics under plain `lean` as
  this base's file, and the flake's `cmd := "cargo"` patch still matches once.
- The Cargo layout was tried with Cargo 1.98.1 on a scratch crate: two feature
  selections built concurrently into separate outputs, a plain `cargo build`
  reused the same intermediates, and the outputs were hard links.
- Not run: `actionlint`, `zizmor` and `pinact` on the merged workflows,
  `lake run check-ci-filters`, any `lake build`, any CI run.

## Before merging

- [ ] **Ruleset for `main`.** Remove `merge-gate / pass` from the required
  checks first: with the stub deleted nothing reports it. Then add the merge
  queue rule, enable "Require all queue entries to pass required checks", and
  set the status-check timeout to about 180 minutes. Enable the queue when
  this merges, not earlier.
- [ ] **Build the lakefile change, or drop it.** `lake build ix IxTests`
  exercises all three archives. Check that
  `.lake/build/lib/libix_ffi_{default,test,net}.a` appear and that a second
  run does not invoke Cargo.
- [ ] **Watch the first CI run:** the lint job on every edited workflow and on
  `zulip-alerts.yml`; `IX_CUDA=1 lake build ffi-tests` linking in the CUDA
  container; `lake run check-ci-filters`; the 60-minute timeouts on the jobs
  this base added.
- [ ] **Run the nightly workflow by hand** once this is on `main`
  (`gh workflow run nightly.yml`). `nightly-cuda` has never run, and its
  second build compiles trace writers no job has compiled before.
- [ ] **Zulip.** Confirm `ZULIP_API_KEY` is visible to this repository, that
  `aineko-bot@zulip.lurk-lab.com` can post to `acc-github-bot`, and that the
  bot may use wildcard mentions there. `gh workflow run zulip-alerts.yml`
  sends a message marked `[TEST]`; it only works from `main`.
- [ ] **Decide whether the "Security questions to confirm" section of the
  follow-up doc belongs in a public repository.**

## Still broken on this base, not fixed here

- [ ] `.github/scripts/warm-aiur-cache` checks `$IX_AIUR_CACHE`, which no
  Lean or Rust code reads. Benchmark main and `!benchmark` fail in the build
  job.
- [ ] `bench-main.yml`'s compile matrix lists InitStd, ISLB and Mathlib but
  not `Init`; that fails once the item above is fixed.
- [ ] `wait "$p1" "$p2" "$p3"` in the `.ixa` export (`ci.yml`) returns only
  the last status, so a failed export can be cached under a content-addressed
  key.

## Performance work, investigated but not done

Estimates are in the follow-up doc. In suggested order:

- [ ] **Cache warmth.** Hand each builder's output to its test jobs as an
  artifact or run-scoped cache entry; set `sticky_save: false` on test jobs;
  run the push-to-`main` builders with `spot=false`; make the push-only warm
  steps build what pull requests build; skip the snapshot save until the build
  step has run; key the revision guards on the tree hash.
- [ ] **Formal chain.** Copy the `.ixa` artifacts from `.lake/aiur` instead of
  re-exporting them; drop `formal-build-export` from `formal-unit-tests`'
  `needs`; give the compression fixtures their own job; run the unit-test
  commands concurrently; split `ixvm-tier-tests` into three processes; turn
  the Mathlib cache on in `ixvm-tier-tests` and `binding-proof-cli`.
- [ ] **Refinement.** Stop the Cargo files in `global` from triggering it;
  move the axiom guards of `ConsistencyCorollary` off the critical path.
- [ ] **Nix.** `dontRewriteSymlinks = true` on the Lake derivations; build the
  Mathlib-family dependencies as real cached derivations.

## Decisions still open

- [ ] **The 15-minute target.** Whether to reach it by the performance work
  alone or by moving jobs out of the default pull-request run.
- [ ] **`kernel` filter.** Widened because the bootstrap step runs
  `ix compile`. Moving that step out would let the audit part return to its
  closure-based filter.
- [ ] **The jobs this base added** (`ixcc`, `ixcc-aiur`, `kernel-bridge`) were
  not profiled, and their filters were not checked against import closures.
- [ ] **Push-to-`main` runs.** With the queue testing the merged commit they
  exist only to refresh caches.
- [ ] **AWS vCPU quotas.** Read `L-1216C47A` (on-demand) and `L-34B43A08`
  (Spot) in `us-east-1`. Each merge-queue entry adds a full run.
- [ ] **Dependabot churn.** `rebase-strategy: disabled` stops the rebase and
  CI run after every push to `main`.
- [ ] **`!benchmark`.** Immediate acknowledgement, parsing before the build,
  reporting cancelled cells, repeated measurements.

## Outside this repository

- `argumentcomputer/ci-workflows`: one unpushed commit on the local branch
  `lint-workflows-lockfile` in `/home/sam/repos/ci-workflows`, from the
  deferred lockfile migration. It can be deleted.
