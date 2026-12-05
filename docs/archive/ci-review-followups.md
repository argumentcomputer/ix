# CI review follow-up work

Status as of 2026-11-25, reviewed at `main` = `5cb576130` (#697). Every
`file:line` below refers to that commit. Run statistics cover 2026-10-26 to
2026-11-25 (1,296 workflow runs).

The review covered the core test CI, the benchmark workflows and the
`!benchmark` comment command, the Nix flake and Nix CI, and run performance
by event type. #690 (merged 2026-11-22) replaced the whole CI job layout, so
figures for the current layout rest on 36 PR runs, 3 pushes to `main` and 3
nightly runs.

Each item carries one of three evidence levels:

- **Confirmed**: re-checked against the source, the live ruleset or a job log
  after the review.
- **Reported**: taken from run data or config by a reviewer and not
  re-checked.
- **Inferred**: a hypothesis that fits the evidence but was not confirmed.
  Check it before acting on it.

## State of `main`

| Workflow | State at `5cb576130` |
| --- | --- |
| CI Jobs | green |
| Nix CI | green |
| CodeQL | green |
| Nightly Sweeps | green, 3 of 3 since it was created |
| Benchmark main | **red** on both pushes since #691 (runs 45444749986, 45528921915) |

Green covers less than it appears to. A push to `main` runs builds only, the
merge queue ran a stub, Nix CI runs no tests, and the nightly Nix check does
no work. The sections below give the detail.

## Changes made since the review

### Merge queue reruns the PR suite

Made in the `ci-fixes` worktree and not yet committed. The intended regime is
that there is no separate merge-only suite: the pull-request suite runs again
on the merge-queue entry, and a failure there removes the entry.

- `ci.yml` and `nix.yml` now trigger on `merge_group`. A queue entry plans
  the same jobs as a ready pull request, path-filtered on the merge group's
  `base_sha..head_sha`.
- `merge-tests-stub.yml` is deleted.
- `docs/ci.md` and the testing section of `README.md` describe the queue as
  the regime.

Checked against the pinned sources: `runs-on/spot-retry-gate` fails its `pass`
job on any failure that is not a Spot interruption, `dorny/paths-filter`
v4.0.3 handles `merge_group`, and `github.head_ref` is empty on `merge_group`
so queue entries are never cancelled by workflow concurrency. The edited
workflows were not linted locally.

The ruleset for `main` still has to change, and the first step blocks the
pull request that carries this change:

- [ ] Remove `merge-gate / pass` from the required checks. With the stub
  deleted nothing reports it.
- [ ] Add the merge queue rule. The ruleset has none today.
- [ ] Enable "Require all queue entries to pass required checks". With it
  off, a failing entry can merge when a later entry in its group passes.
- [ ] Set the status-check timeout to cover two Spot retries. About 180
  minutes is the suggestion: a green CI Jobs run took about 120 minutes at
  p90 including retries, on a small sample.
- [ ] Enable the queue when this change merges. Entries queued earlier wait
  out the timeout, because `main`'s workflows do not yet trigger on
  `merge_group`.

Consequences to accept or revisit:

- Each merged pull request now runs the suite twice, and the build-only
  warming run on push follows. That is roughly 27 minutes of CI Jobs and 37 of
  Nix CI per queue entry at the medians below.
- The path-filter gaps under [Coverage and gating](#coverage-and-gating) apply
  in the queue as well.
- CodeQL does not run on `merge_group`, so it must not become a required
  status check.

### Zulip alerts for failing workflows (proposed, not implemented)

Nightly failures notify nobody today, and the existing GitHub webhook to the
`acc-github-bot` stream can neither filter by workflow nor mention anyone.
The proposal is one workflow triggered by `workflow_run` on completion of
Nightly Sweeps, Benchmark main, CI Jobs and Nix CI, which posts to Zulip's
API when a run on `main` fails. The message lists each failing job with a
link, under a topic per workflow.

- [ ] Choose the target stream. A wildcard mention in a stream people have
  muted may not reach them, so a stream people read, or a user-group mention,
  is more reliable than `@**all**` in `acc-github-bot`.
- [ ] Decide whether `@**all**` applies to scheduled failures only or to
  every failure on `main`.
- [ ] Create the bot, add `ZULIP_BOT_EMAIL` and `ZULIP_API_KEY` as secrets
  and `ZULIP_URL` as a variable, and confirm the organisation lets the bot use
  wildcard mentions.
- [ ] Add the workflow. `workflow_run` only fires for a workflow file on the
  default branch, so it cannot be exercised from a pull request.

## Broken now

- [ ] **`warm-aiur-cache` checks a directory nothing writes.** Confirmed.
  `.github/scripts/warm-aiur-cache:17-20` fails unless `$IX_AIUR_CACHE` holds
  files, and no Lean or Rust code reads that variable. The program cache is
  `<repo root>/.lake/aiur` (`Ix/Cli/FormalAiur.lean:136`). The build job of
  `bench-main.yml` fails on every push since #691, and `bench-pr.yml` runs the
  same script, so `!benchmark` fails on any branch containing #691. No
  `bench-bins-<sha>` cache or Bencher data exists for `main` after
  `993c477cc`. Either make the cache location honour `IX_AIUR_CACHE`, or drop
  the variable and cache `.lake/aiur`. Base binaries under `base/` resolve
  their root to `base/.lake/aiur`, so one shared directory for both sides does
  not follow from the second option. `docs/benchmarking.md:206-209,422-434`
  documents the variable and needs the same correction.
- [ ] **`bench-main.yml` does not compile the `Init` environment.** Confirmed.
  The compile matrix at `bench-main.yml:214-219` lists InitStd, ISLB and
  Mathlib. The registry gained `Init` in #691 (`Ix/Cli/BenchCmd.lean:73`), and
  the cells planned for it restore `bench-ixe-<sha>-Init` with
  `fail-on-cache-miss`. This fails as soon as the item above is fixed.
  Generate the compile matrix from `ix bench ci matrix`.
- [ ] **A failed `.ixa` export can be cached permanently.** Confirmed.
  `wait "$p1" "$p2" "$p3"` at `ci.yml:1072` returns the status of the last
  process only, so a failed `ixvm` or `recursion` export passes the step and
  the partial directory is saved under the content-addressed `ixa_key`. Every
  later run then hits that cache until the key's inputs change. Wait on each
  process separately and check that all three files exist before saving.
- [ ] **Validate the rewritten benchmark workflows with a real run.** The
  grammar introduced by #691 (`ixvm`, `ixvm-ooc`, `compile`, `decompile`) has
  never been used in a `!benchmark` comment; all 13 invocations since
  2026-10-10 used the removed `aiur` backends.

## Coverage and gating

- [x] **Nothing tested the merged result.** Confirmed. The ruleset does not
  require up-to-date branches, had no merge queue rule, and push to `main`
  only warms caches (`ci.yml:382`), while the required `merge-gate / pass`
  check came from a stub that always passed. Addressed by the merge queue
  change above once the ruleset steps are done.
- [x] **No job timeouts in the test workflows.** Confirmed. `ci.yml`,
  `nix.yml`, `nightly.yml` and `codeql.yml` set no `timeout-minutes`. In run
  45510243830 (#698) two Lean builds stalled for over 5.5 hours until GitHub's
  360-minute default cancelled them, at a reported 6% of the month's compute.
  Set each job to two or three times its p90.
  Changed in the worktree: every job in `ci.yml`, `nix.yml`, `nightly.yml`
  and `codeql.yml` has `timeout-minutes: 60`. `formal-unit-tests` took 70
  minutes at p90 on cold caches, so it can now be cancelled there.
- [x] **Nix CI skips most Lean changes.** Confirmed. The `code` filter at
  `nix.yml:51-68` matches `Aiur/Aiur/Ixon*` and `IxVM/IxVM/Fixture.lean` but
  not the rest of `Aiur/`, `IxVM/` or `MultiStark/`, which the packaged `ix`
  compiles. Also unmatched: `Aiur/c/**`, `c/*.h`, `FormalAiurKeys.lean`,
  `tools/formal-aiur.keys`, nested `lakefile.lean`, `lake-manifest.json` and
  `lean-toolchain` files, and `.cargo/config.toml`.
  Changed in the worktree: `nix.yml` matches all of `Aiur/`, `IxVM/` and
  `MultiStark/`, the pinned keys, `c/`, `.cargo/` and every workspace's Lake
  files.
- [x] **Host tests skip changes the `ix` binary depends on.** Reported. The
  `host` filter (`ci.yml:110-131`) omits `Aiur/**`, `MultiStark/**` and
  `IxVM/**`, but `Main.lean` imports `Ix.Cli.AiurStages`, which imports
  MultiStark and Aiur. A MultiStark-only change runs `host-build` and the
  formal tests but none of the host test jobs.
  Changed in the worktree: `host` lists all three packages.
- [x] **The certified-kernel bootstrap check ignores Rust and CLI changes.**
  Reported. The `kernel` filter (`ci.yml:132-192`) omits `crates/**`, `c/**`,
  `Main.lean` and most of `Ix/Cli/**`, yet the bootstrap step
  (`ci.yml:938-947`) runs `ix compile` and `kernel-check-ixe`. Moving that
  step into a host test job gives it the right filter and removes one build of
  `ix`.
  Changed in the worktree by widening: `kernel` lists everything `ix` is
  built from and is also turned on by `rust`. Moving the step would let the
  filter narrow again.
- [x] **`.github/fixtures/**` matches no filter.** Reported.
  `Tests/Ix/Kernel/ParityEnv.lean` reads `tc-parity-consts.txt` from there.
  Changed in the worktree: added to `host`.
- [ ] **`Scripts/CheckCiFilters.lean` checks few import closures.** It
  checks the closure manifests and the `leanchecker` roots, but not the import
  closure of each job's build targets, which is why the gaps above passed it.
  A one-off closure computation now reports no uncovered file for the host,
  kernel, formal and refinement jobs; rows pinning the new coverage were
  added to its table.
- [ ] **The nightly Nix check does no work.** Confirmed. `checks.ix-tests` was
  deleted in #691, and the log of run 45558277397 prints
  `running 0 flake checks`. Nix CI as a whole now builds and smoke-tests but
  runs no tests. Either restore a sandboxed test check or rename the job and
  step, which still say `ix-tests` (`nix.yml:84,92-94,146-149`,
  `nightly.yml:78`), and repurpose the nightly slot.
- [ ] **Editing a pull request's title or body restarts the suite.**
  Confirmed. `edited` is in the trigger types of `ci.yml`, `nix.yml` and
  `codeql.yml` so that a base retarget re-evaluates the path filter, and
  workflow concurrency cancels the run in flight. It happened on #694, #697
  and #698, and on Dependabot pull requests, which edit their own body shortly
  after opening. `codeql.yml` has no concurrency group, so its runs pile up
  instead. Options: drop `edited`, or cancel only when the base changed.
- [ ] **`formal-unit-tests` can run a stale test binary.** Reported; the
  stale binary itself is inferred. When the snapshot revision does not match,
  `ci.yml:1113-1118` rebuilds a fixed list of targets that omits
  `formal-package-tests`, which the job then runs (`ci.yml:1133`). Always run
  the build job's target list; a no-op Lake build costs seconds.
- [ ] **`cargo-deny` runs only when Rust files change.** Reported
  (`ci.yml:526`). A new advisory against an unchanged dependency is never
  flagged. Add it to the nightly run.
- [x] **`bench-main.yml`'s path filter omits inputs that change the binary or
  the measurement.** Reported (`bench-main.yml:65-82`):
  `IxSharingVerify/**`, `FormalCodegen.lean`, `FormalAiurKeys.lean`,
  `tools/formal-aiur.keys`, `.cargo/config.toml`, `.github/scripts/**` and
  the composite actions the workflow uses.
  Changed in the worktree, except `IxSharingVerify/`, which is not in the
  import closure of `ix` or `bench-ixvm`.
- [ ] **The Valgrind cache is never refreshed.** Reported. Its save step
  (`ci.yml:992-997`) requires a push, and the plan never schedules the job on
  push.
- [ ] **Per-commit cache entries are used as in-run hand-off.** Reported.
  `formal-hosts-v1-…-${{ github.sha }}` (`ci.yml:1040,1055`) is written on
  every pull-request run and never reused. Use artifacts.
- [ ] **Concurrency groups key on the bare branch name.** Inferred. Two fork
  pull requests whose branches share a name would cancel each other. Key on
  the pull request number.
- [ ] **Scheduled update pull requests need a manual step before CI runs.**
  Reported. `update.yml` and `update-rust.yml` open them with `GITHUB_TOKEN`,
  so their runs end `action_required` (run 45115728561). `docs/ci.md`
  documents this. A GitHub App token would remove the step.
- [ ] **Version drift.** Reported. `nightly.yml` pins `runs-on/action` v2.4.0
  and the other workflows v2.7.0; the CUDA container is pinned by tag and not
  by digest; Foundry installs the floating `stable`; `tools/gnark` has no
  Dependabot entry; `nightly.yml` passes `--accept-flake-config`, which
  `nix.yml:139-141` says is never passed.

### Security questions to confirm

Both are inferred. Neither reviewer could inspect how RunsOn scopes its S3
cache, sccache bucket or sticky-disk lineages.

- [ ] **Fork pull requests run on RunsOn runners with S3 cache access.** If a
  fork's run can write the cache namespace that `main` reads, it can poison
  compiled objects. Approval gating for outside contributors does exist.
  Confirm that pull requests cannot write `main`'s cache prefix.
- [ ] **`!benchmark` on a fork pull request dispatches on the fork's branch
  name** (`bench-pr.yml:113-130`). For a fork branch named `main` that runs
  the fork's head commit under `main`'s build-cache lineage. Only organisation
  members and owners can trigger it. Refuse when the head repository is not
  this one, and check write permission instead of `author_association`.

## `!benchmark` experience

Thirteen invocations between 2026-10-10 and 2026-11-25: 8 produced a clean
result, 3 failed with a visible warning, and 2 timed out with no warning. The
first visible response took 2 to 55 minutes (median about 17) and the final
result 25 to 90 minutes (median about 52).

- [ ] **Acknowledge immediately.** Reported. The acknowledgement comment
  waits on the build job (`bench-pr.yml:279-281`), and parsing needs the built
  `ix`, so a typo is reported only after the build. React to the comment and
  post the run link from the relay job, and parse before spending the build.
- [ ] **Report timeouts.** Confirmed. The warning header at
  `bench-pr.yml:1018` is gated on `failure`, and a job that hits its 60-minute
  limit ends `cancelled`. The commenter sees "No result tables were produced"
  with no reason (runs 44850681619, 44925257206).
- [ ] **Make the verdict trustworthy.** Reported. Each side is measured once,
  the base often on a different machine or day, against a 3% threshold.
  Identical code on `main` moved 3 to 5% between runs, and one report flagged
  8 of 8 workloads. Measure both sides in the same job, interleaved, three to
  five times; report a median and spread; derive the threshold from observed
  noise; report deterministic metrics separately as exact.
- [ ] **Build the base once per run.** Reported. On a `bench-bins-<base>`
  miss every matrix cell rebuilds the base from source on a runner with no
  sticky disk (`bench-pr.yml:684-805`). A cold build took 54 minutes with the
  sticky disk, so this cannot fit in a 60-minute cell.
- [ ] **Match commands, not substrings.** Reported. The relay fires on any
  comment containing `!benchmark` (`bench-pr.yml:98`), including quoted
  replies and prose. The relay's match is case-insensitive and the parser's is
  not, so `!Benchmark ixvm` builds and then fails with a misleading message.
  Require the comment to start with the command and ignore quoted lines.
- [ ] **Deduplicate overlapping invocations.** Reported. Two comments on one
  head each pay a full build; runs 41560726305 and 41560749009 built the same
  commit concurrently for 54 minutes each.
- [ ] **Apply `RUSTFLAGS` passthrough to both sides or drop it.** Reported
  (`bench-pr.yml:533-536`). It reaches only a from-source base build, where it
  replaces `-Ctarget-cpu=native`.
- [ ] **Simplify the report.** Reported. Tables run to 25 columns and one row
  can show throughput faster and time slower. One headline metric per table,
  rows past the noise threshold by default, both SHAs in the header, and a
  note when the head has moved since the run started.
- [ ] **Give feedback where there is none.** Reported. A non-member's comment
  is skipped silently, a fork pull request gets "could not start" with no
  reason, and there is no help command.
- [ ] **Add regression detection on `main`.** Reported. Bencher uploads set
  no thresholds or alerts, and the testbeds for the current backends do not
  exist there yet.
- [ ] **Run `plan` on a small runner.** Reported. It runs a 16-second command
  on a 32-vCPU `r8i.8xlarge` (`bench-main.yml:158`).

## Nix build time

A Nix CI run spends 28 to 35 minutes in "Build Nix packages". Timings are from
the log of push run 45528922261.

- [ ] **`fixupPhase` takes about 12 minutes per run.** Timing confirmed, cause
  inferred. The `Ix` derivation spends about 4 minutes in fixup and `ix` about
  8.5, after their builds finish. The likely cause is the symlink-rewrite hook
  walking the symlink trees of every Lake dependency. Try
  `dontRewriteSymlinks = true` on the Lake derivations in `flake.nix`.
- [ ] **The `ix` derivation compiles Mathlib on every run.** Confirmed; the
  saving is inferred at about 10 minutes. The build is 18 minutes and 6,058
  Lake jobs with 1,403 Mathlib objects, up from 2,085 jobs before #691.
  `flake.nix:182-206` stubs the build of Mathlib and its companions on the
  grounds that nothing the flake builds imports them, and 138 files under
  `Aiur/` now do. Build them as real cached dependencies, keyed on the Mathlib
  revision.
- [ ] **Pull-request runs never populate Cachix.** Reported. Each merge
  rebuilds on `main` the derivations its pull request already built, and each
  same-commit restart rebuilds them again. Pushing from same-repository pull
  requests would cut both to about 2 minutes, at the cost of letting
  pull-request builds write the cache.
- [ ] **The `Ix` library depends on the Rust package.** Reported.
  `postConfigure` (`flake.nix:259-262`) is shared by both Lake derivations,
  but `Ix` links nothing. Splitting it lets Rust build in parallel and stops
  Rust-only changes rebuilding `Ix`.
- [ ] **`leanSrc` is wider than the build's closure.** Reported
  (`flake.nix:167-177`). It includes `IxVMRefinement/`, `Tests/`,
  `Benchmarks/` and others, so an edit anywhere invalidates both derivations.
- [ ] **Smaller items.** Reported. `cargoArtifacts` runs a 42-second check
  phase; sccache and the sticky caches do nothing in the Nix jobs; the Blake3
  revision is pinned in both `flake.nix` and the Lake manifest with no
  consistency check; `blake3-lean` brings duplicate `fenix`, `crane` and
  `flake-parts` inputs; `aarch64-linux` is declared and never built; the
  formatter is never run.

The reviewer's estimate is a typical pull request at 10 to 12 minutes once the
first two items are done. None of the Nix changes was built.

## CUDA compile job

Investigated after the review. The job is a compile-and-link check on a
runner with no GPU. Since #691 it takes about 16 minutes with a warm cache and
about 40 cold, and 9 of the 13 successful runs since #691 were cold. Before
#691 it took 5 to 9 minutes.

Almost none of that time is CUDA work. The last step, `IX_CUDA=1 lake build
ix` (`ci.yml:578`), builds the whole Lean closure of `ix`: 6,191 Lake jobs
since #691 made `Main.lean` import the formal compiler, up from 2,085.
`IX_CUDA` changes only the Cargo features and one flag to `formal-codegen`,
so the Lean outputs are the ones `host-build` already produces. The
CUDA-specific work, `nvcc` plus the Rust and Lean links, is about 3 to 4
minutes.

Where a warm run's 16.4 minutes go (run 45493709718): runner and container
start 1.1, toolchain and cache restore 1.7, `cargo check` 1.4, linking the
three CUDA host binaries 0.7, and `lake build ix` 11.4. A cold run's `lake
build ix` takes 34.5 minutes (run 45427946399): about 18 of Lean and C
compilation, 13 in the single `formal_generated` job, and 4 in a second
release build of `ix-ffi`. A push to `main` adds 5.3 minutes to save a 3.6 GB
cache.

- [ ] **Link a small executable instead of `ix`.** Changed in the `ci-fixes`
  worktree, not yet run in CI. The job now runs `IX_CUDA=1 lake build
  ffi-tests` with the Mathlib cache off and no `.lake` cache. `ffi-tests`
  links the Rust static library built with `cuda` through the same linker
  script and rpath handling (`lakefile.lean:447-449`); its import closure is
  37 modules of `Tests`, `Ix` and `IxC`, against about 1,300 for `ix`, and has
  no Aiur or Mathlib. The Valgrind job builds and runs it in under 3 minutes.
  Estimated result: 6 to 10 minutes, with no 3.5 GB restore and no 5-minute
  save on push. What is given up: CI no longer links the `ix` executable
  under CUDA, so the `net` and `native-executors` features of `ix-ffi` are not
  compiled together with `cuda`, and `formal-codegen --cuda` no longer runs.
  The first CI run has to confirm that `ffi-tests` links under `IX_CUDA=1`.
  The two items below apply only if the target goes back to `ix`.
- [ ] **Build `ix` for CUDA nightly.** Added to `nightly.yml` in the
  `ci-fixes` worktree as `nightly-cuda`, not yet run. It repeats the
  pull-request job's Rust steps, then builds `ix` with `IX_CUDA=1` and again
  with `IX_FORMAL_COMPILED_TRACE=1`, on 16 vCPUs with a 150-minute timeout. It
  caches the build directories of all four packages, keyed on the toolchain
  and not on the manifest, and saves after the first build. The second build
  has never run in CI, so the first nightly may fail there; that would be a
  real break in the trace writers and closes the coverage item below. Expect
  roughly an hour cold; the warm time is unmeasured.
- [ ] **If `ix` stays, cache every package's build directory.** Confirmed.
  The job caches `.lake` only (`ci.yml:563,583`). Aiur, IxVM and MultiStark
  build into their own `.lake` directories, which every other Lean job
  includes (`ci.yml:634`), so a warm run rebuilds all of Aiur's 792 jobs and
  the IxVM and MultiStark ones. That is the 11 minutes above, most of it a
  serial chain of single modules.
- [ ] **If `ix` stays, let a changed manifest fall back to `main`'s cache.**
  Confirmed. The cache key and its only restore prefix embed a hash of
  `lean-toolchain`, `lake-manifest.json` and `rust-toolchain.toml`, and only
  pushes to `main` save. A pull request that changes one of those files is
  cold on every push.
- [ ] **The generated CUDA trace writers are compiled nowhere in CI.**
  Confirmed. They compile only under `IX_FORMAL_COMPILED_TRACE=1`
  (`lakefile.lean:82-107`), which no workflow and not the flake sets. The job
  spends 13 minutes of a cold run generating sources that nothing compiles.
  If that path needs coverage, it wants its own narrow build.
- [ ] **The path filter does not match the work.** Reported. The `cuda`
  filter (`ci.yml:90-109`) matches Rust crates and the global files, while
  the job spends its time on Lean.
- [ ] **Smaller items.** Reported. The job has no sccache and no sticky disk,
  and the Rust cache drops workspace crates, so the `nvcc` build scripts of
  `aiur` and `ix-proof-compression` rerun in every job. `cargo check`, the
  host `cargo build` and Lake's two `ix-ffi` builds use four different feature
  sets and recompile shared crates.

A larger runner is the wrong lever. Roughly half of a cold run and most of a
warm one is serial, so 32 vCPUs would save an estimated 2 minutes warm and
about 10 cold at four times the price per minute.

The history explains two earlier shifts. From 10-30 to 11-07 the job took
about 25 minutes because #665 added 1.7 MB of generated CUDA sources to
`crates/aiur/cuda`, compiled twice per run and never cached; the cause is
inferred. The 10-minute figure from 11-08 came from one long-lived branch
(#678) with its own workflow, not from `main`; pull requests based on `main`
still took 22 minutes until #678 merged on 11-21.

## RunsOn capacity and EC2 vCPU quotas

Investigated after the review, prompted by AWS notices about vCPU limits. The
account's quota values, RunsOn's logs and the notices themselves were not
read, so whether a quota is being hit is not established.

Two EC2 quotas apply, both counted in vCPUs per account and region, so every
repository on the same RunsOn stack in `us-east-1` shares them:

| Quota | Code | Used by |
| --- | --- | --- |
| Running On-Demand Standard (A, C, D, H, I, M, R, T, Z) instances | `L-1216C47A` | benchmarks (`spot=false`), every Spot fallback, every Spot-interruption retry |
| All Standard (A, C, D, H, I, M, R, T, Z) Spot Instance Requests | `L-34B43A08` | all other CI |

What RunsOn does at a limit, from its documentation; its server is closed
source. Job logs show the stack at v3.6.0 since about 11-06 and v3.3.2 before.

| Condition | RunsOn's response | Seen on GitHub |
| --- | --- | --- |
| On-demand vCPU quota full | alerts at most hourly and retries each minute until quota frees | the job stays queued |
| Spot quota full | alerts, pauses Spot briefly and launches on-demand | a normal start, at the on-demand price |
| Spot capacity unavailable | launches that runner on-demand | a normal start |
| On-demand capacity unavailable | retries over about 40 minutes, then fails the job | a failure at runner setup |
| Spot interruption mid-job | reruns failed jobs up to twice, on on-demand capacity | a failed job with an annotation, then a rerun |

The first two rows were re-checked against RunsOn's rate-limits page. Before
v3.6.0 a full on-demand quota failed the job instead of queueing it. The
on-demand quota therefore matters even though almost all CI requests Spot.

Measured demand from this repository's jobs, which is a lower bound on
account usage:

- Peak 936 concurrent vCPUs, all requested as Spot, on 11-24: three
  Dependabot pull requests and a push to `main` together. 864 on 11-22. Daily
  peaks were 80 to 184 before #690.
- Peak on-demand 480 on 11-04, and 288 since #690.
- One pull-request run peaks at 264 vCPUs at p50 since #690, against 32
  before. A full pull request (CI Jobs, Nix CI, CodeQL) can reach about 430,
  and three pull requests with a push to `main` about 1,500 Spot and 300
  on-demand.
- With the merge queue change, each queue entry adds another full run.

Signs of a limit in the run data: none of queueing. The longest wait for a
runner was 3.7 minutes, on the peak day. Seven first-attempt jobs that
requested Spot ran on-demand, which is a Spot capacity miss or a full Spot
quota; the run data cannot tell which.

- [ ] **Identify the notices.** RunsOn sends its own alerts for both quota
  errors through the stack's SNS topic ("RunsOn Alerts"), and its default
  $10 daily cost budget posts to the same topic. A message naming
  `MaxSpotInstanceCountExceeded` means jobs are silently running on-demand;
  `VcpuLimitExceeded` means jobs are queueing.
- [ ] **Read the two quota values** and compare them with the peaks above:

  ```sh
  aws service-quotas get-service-quota --region us-east-1 --service-code ec2 --quota-code L-1216C47A
  aws service-quotas get-service-quota --region us-east-1 --service-code ec2 --quota-code L-34B43A08
  ```

- [ ] **Search RunsOn's log group** for `VcpuLimitExceeded`,
  `MaxSpotInstanceCountExceeded` and `InsufficientInstanceCapacity` around
  11-22 and 11-24.
- [ ] **Raise both quotas** if they are near the peaks. The suggestion is
  about 1,600 vCPUs for each: RunsOn's maintainer advises sizing on-demand
  like Spot, because fallback and retries land there. A quota is a ceiling
  and costs nothing by itself.
- [ ] **Alarm at 80% of each quota** in CloudWatch, and route RunsOn's SNS
  alerts to an inbox someone reads.
- [ ] **Upgrade the RunsOn stack to v3.6.2 or later.** v3.6.1 adds a job
  annotation when a launch waits on quota or capacity, which is invisible on
  GitHub today.
- [ ] **Shape demand if quotas cannot rise.** RunsOn has no concurrency cap
  in this mode. Options are grouping Dependabot updates so they do not open
  together, and moving 32-vCPU jobs that do not scale to 16.

## Cache warmth

Investigated after the review. Job times are bimodal on sticky-disk warmth, so
whether a pull-request run is fast depends on its caches more than on which
tests it runs. Between #690 and 2026-11-25, `host-build` was warm in 6
executions, partly warm in 2 and cold in 9; `formal-build-export` 6, 3 and 10;
`ixvm-refinement` 5, 1 and 11; `certified-kernel` 4, 4 and 12. A warm restore
is exact: Lake rebuilt 0 of 6,839 jobs.

Three causes account for about 50 of the 59 cold or partly warm executions.

- [ ] **Dependents restore the snapshot from before their builder ran.**
  Timing confirmed, mechanism inferred. A job that needs only `host-build` is
  created 2 to 3 seconds after the builder unmounts, and a new snapshot became
  selectable between 3 and 75 seconds after a clean unmount. The dependent
  therefore gets the older disk and its revision guard rebuilds. In run
  45445511846 `host-build` unmounted at 17:47:21, `host-test-cli` was created
  at 17:47:23 and then built 6,819 Lake jobs for 40 minutes. When the base is
  cold this is six to eight extra 40-minute rebuilds per run; when warm it
  costs about a minute per dependent. Hand the builder's products to its
  dependents as an artifact or a run-scoped cache entry.
- [ ] **`main`'s snapshot is stale after a merge that changes the build
  config.** Confirmed. The push run for #691 lost its first attempt to a Spot
  interruption and saved 83 minutes after the merge; every pull request
  started in between built for 35 to 40 minutes. Run the push-to-`main`
  builder jobs with `spot=false`.
- [ ] **A pull request closed mid-run loses its sticky disk.** Confirmed.
  RunsOn cannot resolve the scope of a closed pull request and continues with
  no cache; seven jobs of run 45445280228 rebuilt everything for a dead
  Dependabot branch.
- [ ] **A build cancelled by a newer push saves nothing.** Confirmed. The
  unmount fails while Lake or Cargo is running, and the lineage keeps its
  previous generation.
- [ ] **Every dependent writes the shared lineage.** Confirmed. Seven to nine
  jobs snapshot `ci-host` per run and the last clean writer wins. RunsOn's
  `sticky_save: false` (v3.5.0 or later) makes dependents read-only and leaves
  the builder as the single writer.
- [ ] **The revision guard compares against `github.sha`.** Confirmed. On a
  pull request that is the merge commit, which changes whenever `main` moves,
  so the guard fires in nearly every dependent. Key it on the tree hash.
- [ ] **`main` never builds some targets.** Reported. The push plan runs
  neither `ixvm-tier-tests` nor `host-audits-lint`, so `IxVMTests` and the
  lint-only targets are never in `main`'s snapshot, and `host-build` does not
  build them either.

The investigator's estimate with the first, second and fifth items done is 80
to 90% of pull-request runs fully warm, against about 40% now, and a warm host
chain of 12 to 14 minutes. The formal chain stays near 30 minutes warm until
`formal-unit-tests` is split.

## Formal job chain

Investigated after the review. Even fully warm with an `.ixa` cache hit, the
chain ends at 27 to 32 minutes, and `formal-unit-tests` finishes last (runs
45505969938 and 45518874459). The investigator's estimate with the items
below is a warm chain of 13 to 16 minutes with no check removed. After a
large Aiur or manifest change the floor is 30 to 40 minutes.

- [ ] **The `.ixa` export recomputes files the build already wrote.**
  Confirmed. In job 138798717879 `lake build ix` had written
  `.lake/aiur/ixvm-e9021411…` by 21:44:01; the export step then ran from
  21:45:27 to 21:59:37 and produced `ixvm.ixa` with the same BLAKE3 digest.
  The recursion and aggregate artifacts match in the same way. The export ran
  in 8 of 11 pull-request builds and on every push to `main`, at 12 to 15
  minutes. Copy the artifacts from `.lake/aiur`, and keep a digest
  cross-check of the standalone exporters on `main` or nightly.
- [ ] **The `.ixa` cache cannot be shared between pull requests.** Reported.
  The key is content-addressed and does repeat across runs, but RunsOn's
  cache applies GitHub's branch scoping: an entry saved by one pull request is
  invisible to others and to `main`. Hits came only from the same pull
  request's earlier run. Whether a pull request can read `main`'s entry was
  not observed.
- [ ] **`formal-unit-tests` waits for a job it takes nothing from.**
  Confirmed. It lists `formal-build-export` in `needs` (`ci.yml:1086`) but
  restores neither the `.ixa` artifacts nor the hosts, and its revision guard
  rebuilds for itself. Dropping the dependency takes the build job's duration
  off the critical path.
- [ ] **`formal-unit-tests` runs independent work in sequence.** Reported.
  Warm, its 29 minutes are 16 in the compression fixtures (two batches of
  eight with a barrier between them) and 10 in seven unit-test commands run
  one after another. The "root modules" step is under a minute warm and 17 to
  21 cold, where one module, `IxC.Kernel.Verify.Frontend.InModelGenNested`,
  takes about 9 minutes and sets the critical path. Give the fixtures their
  own job, run the unit-test commands concurrently, and cache the fixture
  result on its inputs.
- [ ] **`ixvm-tier-tests` runs 22 suites serially on 32 vCPUs.** Reported.
  Average CPU use is about 11%. Three concurrent processes would take it from
  about 11 minutes to an estimated 4 to 5.
- [ ] **`formal-check` spends 8 of its 15 minutes in sequential proving
  scenarios.** Reported. `formal-checks controller` runs ten
  `ix prove --aggregate` scenarios one after another with `--jobs 2`. That is
  real proving; running independent chains concurrently is a test-harness
  change with an unmeasured saving.
- [ ] **The ixvm program is compiled up to five times in a cold run.**
  Reported. About 12 minutes in a single process each time: in
  `formal_generated` on the formal lineage, in the export, in
  `formal_generated` on the host lineage, inside the `IxVMTests` build, and in
  `CheckFormalKeys`. Seeding `.lake/aiur` from a content-addressed cache
  before `lake build` removes most of them when the programs are unchanged.
- [ ] **`ixvm-tier-tests` and `binding-proof-cli` disable the Mathlib cache.**
  Confirmed (`ci.yml:1301,1347`). On a cold host lineage one job compiled
  2,806 Mathlib modules from source. `ix` has imported Mathlib-backed modules
  since #691.
- [ ] **`CheckFormalKeys` recompiles the programs when its snapshot lacks
  them.** Reported, 13 to 15 minutes in three runs. Restore the `.ixa` cache
  in that job and point it at the artifacts.

## Proof jobs

Investigated after the review. Both jobs are fast when the snapshot they
restore is current, and Lake is exactly incremental within a branch: two
commits with the same tree rebuilt 948 modules and then 0.

`ixvm-refinement` takes 4.6 to 5 minutes when nothing in its closure changed
(jobs 138841848518, 138885513564) and 45 to 48 minutes cold. Only 5 of the 18
successful pull-request runs were warm. A cold build is bound by one serial
chain of about 80 modules: at `5cb576130` the critical path is 30.7 minutes of
a 32.2-minute build, with an average of 5.6 Lake jobs active on 32 vCPUs. More
vCPUs do not help, and the job peaks near 130 GB of memory, so a smaller
instance may not fit. An edit low in the chain (`IxC/Ixon`, Aiur) costs 25 to
31 minutes whatever the cache state.

`certified-kernel` takes 9 to 11 minutes warm (job 138897860432) and 36 to 52
on the first run of a branch.

- [ ] **A stale Cargo lock saved into a sticky snapshot hangs every later
  run.** Symptoms confirmed, mechanism inferred. Since #690 the lakefile
  serialised its three `ix-ffi` builds with a lock directory,
  `.lake/build/cargo-ffi.lock`, taken with an unbounded retry loop and no
  stale detection, because every feature selection wrote the same
  `target/release/libix_ffi.a`. That directory lives on the sticky disk, and a
  run cancelled during Cargo still saves its snapshot. On `3332d5e13` (#698)
  the next runs printed `[4803/4806]` at 23:42 and nothing more until a Spot
  reclaim at 05:11, with a load average of 0.01, while the host build ran the
  same Cargo builds on another disk in six minutes. Nobody inspected the disk
  for the lock directory.
  Changed in the worktree: the lock is removed. Each feature selection now
  gives Cargo its own output directory, `target/ix-ffi/<tag>`, and all of them
  keep their intermediate artifacts in `target` (`build.build-dir`), so no two
  targets write the same file and Cargo's own lock on `target`, which the
  kernel releases when a process dies, orders concurrent builds. Checked on
  Cargo 1.98.1 with a scratch crate: the selections reuse each other's
  dependencies, a plain `cargo build` shares the same intermediates, and the
  outputs are hard links. The lakefile's definitions typecheck; the build
  itself has not been run. The Nix path is unchanged: a prebuilt archive is
  still read from `target/release`.
- [ ] **A run that fails before building pins an empty branch snapshot.**
  Reported. Failed jobs save their snapshot. #691's first attempts failed
  within a minute on a dependency fetch, and the branch then restored its own
  near-empty snapshot in place of `main`'s and built everything. RunsOn's
  `RUNS_ON_STICKYDISK_SKIP_SAVE_FILE` can skip the save until the build step
  has run.
- [ ] **`main`'s kernel snapshot lacks most of what a pull request builds.**
  Confirmed from the workflow. The push-only warm step (`ci.yml:905-913`)
  builds IxC, the set-theory model and a subset of the audit targets. It
  builds neither `ix` and `kernel-check-ixe`, which the bootstrap step needs,
  nor the rest of `check-kernel`'s target list. A branch's first run therefore
  pays 14 to 17 minutes for `ix`, nearly all of it the single-process program
  compile in `formal_generated`, and about 11.5 for the proof chain that
  `Tests.Ix.Kernel.ModelLaws` imports. Warming the same targets on push would
  bring a typical first run to about 10 minutes.
- [ ] **Refinement runs on Rust-only changes.** Reported. `Cargo.toml`,
  `Cargo.lock` and `rust-toolchain.toml` are in `global`, which turns the
  refinement job on, but that job never runs Cargo. Each Dependabot Cargo
  update costs a 45-minute refinement run.
- [ ] **Pull requests that start while `main` is refreshing build against a
  stale snapshot.** Reported. `main`'s refinement refresh takes 32 to 44
  minutes, and Dependabot rebases 2 to 4 minutes after every push to `main`,
  so it always lands in that window.
- [ ] **`ConsistencyCorollary` re-walks the environment for each of 29 axiom
  guards.** Reported; the share of its 4 to 9 minutes is unmeasured. Each
  guard starts from an empty cache (`IxC/Kernel/Audit/Axioms.lean:80-92`)
  although a shared-cache variant exists, and the module is on the critical
  path. Moving the guards into a module nothing imports would take them off
  it.
- [ ] **Elaboration-time mirrors added about 3 minutes to the critical
  path.** Reported. Since #697 `IxVM.Mirrors.Deserialize` and `KernelLevels`
  take 3.5 and 2.0 minutes against 1.4 and 0.8 for the generated files they
  replaced, measured on different runners.

The remaining slow modules are inherent proof elaboration:
`InModelGenNested` (8.5 to 10 minutes, one theorem), `RoleVal.CommittedData`
and `Levels.Smart`. Fifteen minutes is reachable for `certified-kernel` on
most pull requests. For `ixvm-refinement` it is reachable when the closure is
untouched and the snapshot is fresh, and out of reach for a low-level edit
without restructuring the module chain.

## Performance baseline

Current layout, wall time of successful runs that executed the heavy jobs.

| Event | Workflow | p50 | p90 | Notes |
| --- | --- | --- | --- | --- |
| pull_request | CI Jobs, full suite | 27 min | 36 min | n=5; critical path is the formal build, then formal unit tests |
| pull_request | Nix CI | 37 min | 47 min | one job |
| pull_request | head commit to all required checks green | 51 min | 122 min | n=7; Nix CI and Spot retries dominate |
| push | CI Jobs | 44 min | | n=3; builds only; refinement is the long pole |
| push | Nix CI | 34 min | | rebuilds what the pull request built |
| push | Benchmark main | 48 min | 59 min | when green; 4 of 9 failed |
| merge_group | stub | 0.1 min | | before the change above |
| schedule | Nightly Sweeps | 20 min | | almost all of it is the build |

- Runner acquisition is 0.2 to 0.3 minutes at p50 and 3.7 at worst. Queueing
  is not a factor.
- Sticky-disk warmth makes job times bimodal: `host-build` takes 5 minutes
  warm and 40 cold, the host test jobs 6 to 10 and 45 to 50.
- Spot interruptions hit 7% of heavy job executions. A retry starts only
  after the whole first attempt finishes.
- Runs superseded by a newer push consumed about 19% of all vCPU-minutes.
- The `.ixa` export ran in 15 of 19 formal builds, so that cache misses most
  of the time.
- By vCPU-minutes over the window: the old `lean-test` 23%, Nix Tests 22%,
  certified kernel 6.5%, CodeQL's Rust analysis 6% (a 5-minute job on 32
  vCPUs), formal build 5%.

Speed items from the config:

- [ ] Split "Check Aiur compression compiler fixtures" (about 14 minutes) out
  of `formal-unit-tests` into its own job. The critical path drops from about
  28 to about 21 minutes.
- [ ] Reconsider the push-to-`main` warming runs now that the queue runs the
  suite: one merge spent 33 minutes on refinement, 22 on CUDA and 18 on the
  formal build, on 32-vCPU runners.
- [ ] Size CodeQL's Rust analysis down from 32 vCPUs.
- [ ] Drop `fetch-depth: 0` from the `changes` job on events where the path
  filter does not need history.

Failure causes in the window, excluding Spot interruptions and aggregator
jobs:

- About 220 real failures: Lean tests 76, a `cargo-deny` advisory 44, denied
  clippy or rustc warnings 27, lint or module coverage 19, rustfmt 13.
- 79 failures from the private CertiFRI dependency returning "Repository not
  found" on one branch between 11-22 and 11-24. A same-commit re-run cleared
  it, so it was access and not code.
- 13 download errors, 5 likely out-of-memory kills, 1 full disk.
- Possible flakes: `compile-determinism` and `validate-lean-reader-cli` failed
  and later passed on the same commit; the nextest
  `fixed_root_ffi_v2_roundtrip_and_negative_controls` test was killed in both
  attempts of run 45407928282.

## Maintainability

- [ ] Seventeen jobs repeat the same 25-line setup. One composite action
  would remove about 400 lines of `ci.yml`.
- [ ] Seven revision-guard steps each carry their own target list, which is
  the source of the stale-binary item above. Define each list once.
- [ ] The `kernel`, `refinement` and `formal` filters repeat about 40 globs.
- [ ] The `.ixa` key computation is duplicated in `nightly.yml:44-47`. If the
  copies drift, nightly stops hitting the cache without failing.
- [ ] Adding a job takes three edits to `check-results`.
- [ ] "Host build (no Mathlib)" uses the Mathlib cache; the name is stale.
- [ ] `docs/ci-build-cache-design.md` and `docs/ci-benchmark-followups.md`
  reference `merge-tests.yml`, `!merge-tests` and the `ci-merge-tests` branch,
  none of which exists in the current layout.

## Deferred: workflow dependency lockfiles

GitHub's workflow lockfiles (`.github/workflows/actions.lock`, generated by
the `gh actions-lock` extension) became generally available on 2026-10-28. A
migration from SHA pins was prepared and then set aside, because the
surrounding tooling is still new. The workflows stay SHA-pinned and pinact
stays in place. What the trial established, for when this is picked up again:

- The tool rewrites each SHA pin to its release tag and records the same
  commit in the lockfile, so no action version changes. It also locks actions
  that composite actions use in turn, which float today.
- It does not cover reusable workflow calls, the `uses:` inside composite
  action manifests, or container images. Those stay SHA-pinned.
- zizmor supports lockfiles from 1.32.0, marked experimental. The
  `zizmor-action` release pinned in `ci-workflows`' `lint-workflows` (v0.6.2)
  can run nothing newer than zizmor 1.29.0, so it must move to v0.8.1 or later
  first, and the newer zizmor flags `bench-pr.yml`'s `issue_comment` trigger.
- No released pinact understands lockfiles. zizmor's `unpinned-uses` and
  `ref-version-mismatch` audits cover what pinact checks.
- `gh actions-lock` ships no action, so its version in CI is a string that
  Dependabot cannot bump. It is a Go module with semver tags, so a small
  `go.mod` that requires it would let Dependabot's `gomod` ecosystem track it.
- Lockfiles do not reduce Dependabot pull requests by themselves. Auto-rebase
  on every push to `main` is the larger source of churn, and
  `rebase-strategy: disabled` in `dependabot.yml` turns it off.

## Suggested order

1. Fix `warm-aiur-cache` and the `Init` compile matrix, then run a real
   `!benchmark` to validate the rewritten workflows.
2. Fix the `wait` in the `.ixa` export and add `timeout-minutes` to every
   heavy job.
3. Land the merge queue change together with its ruleset steps.
4. Widen the Nix and host path filters.
5. Add the Zulip alert workflow.
6. Try the two Nix speedups.
7. Rework `!benchmark`: immediate acknowledgement, parse before build, report
   cancellations, repeated measurements.
