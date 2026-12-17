# Porting con-leche's cheap-projection fix into IxCK

Handoff document. It states the problem, the fix, what is known and unknown, and
the order of work. Claims are marked **[run]** (observed by running something),
**[read]** (from reading source) or **[unknown]**.

## 1. Goal

Make `ix` compile and kernel-check valid Lean that it currently cannot, by
porting the upstream con-leche change that makes projection handling in
definitional equality follow Lean's kernel. The change goes into ix's certified
kernel (`IxCK/`), with its proofs restored: no `sorry`, no new axiom,
`lake -d IxCK build --wfail` green.

Acceptance:

1. The reproduction in §3 compiles to an `.ixe` and `ix check kernel` accepts
   `Data.heightLe_inv_ratio`.
2. The whole `AlpogeGrhCompact` member (Lean v4.35.0) compiles and checks.
3. Members that already compile produce byte-identical `.ixe` files (ConLeche,
   InitStd at least; ideally Mathlib).
4. The certified gate and the repository's policy checks pass (§8).

Non-goals:

- Changing the Lean project that triggers the failure. Its sources stay as
  published.
- Rebasing IxCK onto current con-leche. Upstream has since removed whole
  subsystems IxCK keeps (§5); this is a port of selected commits.
- Performance work beyond not regressing.

## 2. Where things are

| Path                               | What                                                                                                                     |
| :--------------------------------- | :----------------------------------------------------------------------------------------------------------------------- |
| `~/repos/forks/ix`                 | Working fork, branch `cheap-proj`, based on `ed26ff03` (`jcb/ixcc`, Lean v4.34.1). Nothing committed. All edits go here. |
| `~/repos/clones/lean/con-leche`    | Full-history read-only clone of `leanprover/con-leche`. Never edit.                                                      |
| `~/repos/truthlib-build/ix`        | Pristine ix checkout at `ed26ff03`; `ix-result/bin/ix` is the production binary built from it. Read-only.                |
| `~/repos/truthlib-build/ix-dev`    | Diagnostic copy with tracing patches in `Ix/Compile/KernelAnnotate.lean` (`git diff` there). Not part of the fix.        |
| `~/repos/truthlib-build/diag/grh/` | Reproduction input, logs, `run.sh`.                                                                                      |
| `~/repos/truthlib-build/REPORT.md` | Note 2 holds the diagnosis in full.                                                                                      |

Machine: 64 cores / 128 threads, 991 GiB RAM, shared with a build queue. Use
full parallelism. `perf` and attaching debuggers to running processes are not
permitted (`perf_event_paranoid=4`, `ptrace_scope=1`); `gdb` works only on
processes it starts.

## 3. The failure

`ix dev compile-export` on the Lean 4.35.0 project grh-compact
(`AndrewVSutherland/alpoge-anon-claude`, `projects/…/grh-compact`) runs 5.6
hours, peaks at 332 GB, and fails **[run]**:

```
[ungrounded] Data.heightLe_inv_ratio: binderData: a safe record with an undecided binder
```

Twelve dependents cascade, including the main theorem. Lean's kernel checks the
module in under a minute **[run]**.

Reproduction **[run]**: `diag/grh/one.ndjson` is a `lean4export` of only that
declaration's dependency closure (146,947 declarations, 2.0 GB).

```sh
cd ~/repos/truthlib-build
<ix> dev compile-export diag/grh/one.ndjson \
  --certificates exporters/v4.35.0/certs.ndjson --out diag/grh/<name>.ixe > diag/grh/<name>.log 2>&1
```

With the production binary this takes hours. With the diagnostic binary
(`ix-dev-result/bin/ix`) and `IX_ANNOT_FUEL=4000` it fails the same way in 17
minutes at about 25 GB RSS; only this one record is undecided, and every failure
is `internal error: fuel exhausted: whnfCore`. `IX_DIAG=1 IX_DIAG_FUEL=1500`
adds a bisector that prints the failing pair (`diag/grh/diag1.log`, lines tagged
`[diag]`).

How the failure surfaces **[read]**: the binder annotator
(`Ix/Compile/KernelAnnotate.lean`) runs IxCK's core in verified mode over every
declaration. When a datum's inference throws, the binder is left undecided and
`sectionFor` (`Ix/CompileM.lean`) rejects a safe record with an undecided
binder. The annotator is untrusted; `ix check kernel` later re-decides the same
checks with the same kernel, so nothing outside the kernel can fix this.

## 4. Root cause

The failing check is argument 5 of an `Eq.trans` produced by `field_simp`
(`Mathlib.Tactic.FieldSimp.NF.atom_eq_eval ℝ _ ‖classSum …‖`). The argument's
type and the expected domain differ by a norm-instance diamond on
`PadicComplex p` and some definitional unfoldings. Deciding it reaches
`Complex.re w ≡ Complex.re w'` with `w` a product **[run]**.

IxCK **[read]**:

- `whnfCoreBody`'s `.proj` clause reduces the structure with full `whnf`, delta
  included (`IxCK/Kernel/Core.lean` ~1163; executable twins
  `IxCK/Kernel/Cached/CoreC.lean` ~958 and ~1265).
- `defeqStep` (`Core.lean` ~1620) head-normalizes both sides with that
  `whnfCore` on entry and after every lazy-delta unfolding.
- The `.proj`/`.proj` congruence clause (`Core.lean` ~1838) is reached only when
  the structure's whnf is stuck, so `w ≡ w'` is never tried.

Observed **[run]**: the term grows from 19,323 to 308,607 nodes at that step,
the check splits into real and imaginary parts of every factor, and from descent
level 24 on it follows a chain through `Completion.map₂` whose terms stay near
590 thousand nodes. Whether the chain is infinite or very long is **[unknown]**;
raising fuel did not help within hours.

Lean's kernel (`src/kernel/type_checker.cpp`, v4.35.0) **[read, not traced]**:
`is_def_eq_core` normalizes with
`whnf_core(t, cheap_rec=false, cheap_proj=true)`, which leaves `w.1` stuck; two
same-index projections go to `lazy_delta_proj_reduction`, which compares the
structures by lazy delta first; `try_unfold_proj_app` prefers unfolding a
projection application over a delta step on the other side.

Not involved **[run/read]**: the export path, the worker count, and the v4.35
`Nat.div`/`Nat.mod`/`Nat.gcd`/`Nat.land` evidence refusal (no `Nat` arithmetic
on the diverging path).

## 5. The upstream fix and the fork's relation to it

IxCK is a fork of con-leche (`IxCK/Kernel/NOTICE`): revision `ae0c0c4e`
(2026-09-21), with seven files at `3ca9e2fe` (2026-09-30): `Cached/CoreC.lean`,
`Core.lean`, `Verify/BetaSpine.lean`, `Verify/Cached/DiscC4.lean`,
`Verify/InferLeaves.lean`, `Verify/InferLemmas.lean`,
`Verify/Rules/RedBridge.lean`. Paths `ConLeche/Kernel/X` and `ConLeche/X` became
`IxCK/Kernel/X`; namespace `ConLeche` became `Ix.Kernel`. NOTICE says 402 of 445
inherited modules differ from the base and over 220 modules are ix's own.
(NOTICE cites `docs/kernel.md`, which does not exist at `ed26ff03`.)

The fix is con-leche commit **`8afe1815cbc49ccc69dc3a16e1677cb4a5a45599`**
(2026-10-03), "Cheap projections as a `whnfCore` mode; definitional equality
after the official `is_def_eq_core`": 38 files, +4127/−2742, all proofs adapted,
no new rule or axiom. Read its message and the `CHEAPPROJ` section it adds to
`DESIGN.md` (`git -C ~/repos/clones/lean/con-leche show 8afe1815c -- DESIGN.md`)
before anything else. It was motivated by the same class of failure
(`(S u).re =?= (S ()).re`).

What it does **[read]**:

- `CoreFns.whnfCore : Bool → Nat → Expr → m Expr` (and `CoreFnsI`'s twin). In
  the cheap mode a projection's structure is reduced by `whnfCore` itself; in
  the full mode by `whnf`. `whnf` runs the full mode.
- The projection rule becomes `reduceProjCore` (string-literal expansion, the
  table-driven fire, the verified mode's `projCertAt`), shared by `whnfCoreBody`
  and the new `lazyDeltaProjReduction`.
- The cached knot memoizes the two modes in two maps (`CState.whnfCoreC`,
  `whnfCoreCheapC`).
- `defeqBody` follows `is_def_eq_core` piece by piece: `quickDefEq`,
  `defeqOffset`, `tryUnfoldProjApp`, `lazyDeltaStep` (result `DeltaStep`),
  `lazyDeltaReduction`, `lazyDeltaProjReduction`, `defeqProjPair`, full
  `whnfCore` ×2 and a restart if either side changed, then `defeqStuck`. The
  continuation-passing `defeqStep`/`defeqLoop`, the `pi` flag and
  `Expr.quickPair` are removed.
- Upstream measured +4.8 % instructions on an Init export.

An earlier upstream attempt (always-cheap `whnfCore` plus full `defeq` of the
two structures) was rejected in review because it fails `proj_lazy_struct`
(`(P (slow 100000)).1 =?= (Q (slow 100001)).1`): Lean projects first and
compares `0 =?= 0`. Do not reinvent that shortcut.

How far IxCK has drifted from the commit's parent (line-diff counts against
upstream at `8afe1815c^` after a crude rename; IxCK file length in parentheses)
**[run]**:

| File                                   | Differing lines |
| :------------------------------------- | --------------: |
| `Cached/CoreC.lean` (2894)             |            1475 |
| `Core.lean` (2114)                     |             875 |
| `Verify/InferLemmas.lean` (3228)       |             838 |
| `Verify/Deep.lean` (3125)              |             547 |
| `Verify/BetaSpine.lean` (2078)         |             382 |
| `Verify/Cached/DiscC4.lean` (2406)     |             282 |
| `Verify/PairM.lean` (1123)             |             198 |
| `Verify/Fueled.lean` (581)             |             118 |
| `Verify/Cached/KnotC.lean` (571)       |              97 |
| `Verify/Cached/DiscC5.lean` (893)      |              60 |
| `Verify/Rules/DefEqStepInv.lean` (507) |              53 |
| `Verify/Rules/DefEqBridge.lean` (113)  |              23 |

Part of that drift is upstream's own commits between the fork base and
`8afe1815c^` that IxCK may not have (`DELMOD`, `PUNIT`, `PROJREJ`, `PRELAND`,
master's `KEEPPROJ`); part is ix's work.

IxCK features the port must carry through both modes **[read]**:

- Checking modes: `mode.verifiedChecks`, `mode.betaGate`, `betaGateFires`.
- The per-redex β certificate in `whnfCoreBody` (`inferIO` of the argument,
  `defeq` against the domain, before reducing). Upstream at `8afe1815c` reduces
  β without it.
- `projCertAt`, `projLitToCtor`, `stuckIrrel`, `etaCert`, the `pw` annotation
  comparison in the binder clauses (a mismatch throws `notImplemented`),
  `boolTrueShortcut`.
- Executable twins in `Cached/CoreC.lean`: the interned `…I` family
  (`whnfCoreStepI`, `whnfCoreLoopI`, `defeqStepI`, `defeqLoopI`, `defEqListI`,
  `defeqSpineI`, `projCertAtI`, …) and the fast `…R`/`…Fast` family (`whnfAppR`,
  `betaPeelR`, `whnfCoreStepR`, `whnfCoreLoopFast`, `defeqStepR`,
  `defeqLoopFast`) tied to it by factor theorems (`whnfAppI_factor`,
  `betaPeelI_factor`, `whnfCoreStepI_factor`, `defeqStepI_factor`). Upstream has
  no `…R` family; its changes must be mirrored there by hand.

Rule for conflicts: a certificate that ran before a reduction must still run
before that reduction in both modes. When unsure, keep the check; a declined
check is sound, a skipped one may not be.

## 6. Blast radius outside IxCK

This is the least-explored part. Grep for `whnfCore`, `defeqStep`, `defeqLoop`
across the tree **[run]**: 54 files under `IxCK/` mention `whnfCore`, 16 mention
the defeq step or loop. Outside it:

| Consumer                                                            | Reference                                                                                                                      | Risk                                                                                                                                                                                 |
| :------------------------------------------------------------------ | :----------------------------------------------------------------------------------------------------------------------------- | :----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `Ix/Compile/KernelAnnotate.lean` and other host code                | `Ix.Kernel.Cached.coreKnotI`, `CoreFnsI` slots                                                                                 | Signature change (`whnfCore` gains a `Bool`); mechanical.                                                                                                                            |
| `Tests/Ix/Kernel/Depth.lean`, `DepthCase.lean`                      | names `whnfCoreLoopI`, `whnfLoopI`, `defeqLoopI`; native stack depth per step                                                  | Loop structure changes; tests need updating.                                                                                                                                         |
| `IxCCAiur/IxCCAiur/IxVM/Schedule.lean`                              | lists kernel functions by name, including `Ix.Kernel.whnfCore`, `whnfCoreBody`, `whnfCoreFinal`, `whnfCoreSilent`, `defeqLoop` | The certified Lean→Aiur compiler compiles the kernel itself into circuits. Removed or renamed functions break the schedule; new functions must be scheduled. **[unknown]** how much. |
| `IxCCAiur/IxCCAiur/Driver.lean`                                     | inlining heuristics name `defeqStep`, `defeqLoop`, `coreKnot`                                                                  | Comments and thresholds; likely tuning only.                                                                                                                                         |
| `IxVM_A/IxVM_A/Source/KernelWhnf.lean`, `ObsNames.lean`             | hand-authored Aiur kernel with refinement proofs against the kernel                                                            | A changed specification changes what the refinement proves against. **[unknown]**; potentially the largest item.                                                                     |
| `IxCC/`                                                             | pins a set of IxCK files (`IxCC/AGENTS.md`, `check-build-graph`)                                                               | Pin or hash checks fail on edited files. Do not regenerate pins without understanding what they attest.                                                                              |
| Formal keys (`FormalAiurKeys.lean`, `Scripts/CheckFormalKeys.lean`) | verification keys derived from compiled circuits                                                                               | A kernel change plausibly changes circuit keys. **[unknown]**.                                                                                                                       |

Consequence: the work splits into tiers, and the tier boundary is a decision for
the owner, not the implementer.

- **Tier 1, host**: `IxCK` (definitions and proofs) plus `Ix` host consumers, so
  that `ix compile`, `ix dev compile-export` and `ix check kernel` work. This is
  what the acceptance criteria in §1 need.
- **Tier 2, proving stack**: IxCCAiur schedule, IxVM-A refinement, IxCC pins,
  keys. Needed before proofs about checking with this kernel can be generated or
  verified. Scope it after tier 1 by building the affected packages and reading
  what fails.

Establish early which packages the Nix `ix` output actually builds: if it
compiles the schedule or key checks, tier 2 failures block the tier 1 binary.

## 7. Procedure

### 7.1 Definitions first, validated empirically

Port the definitions, stub proofs that no longer go through, build a binary, and
run §3 before investing in proofs. If the reproduction still diverges, the port
is not sufficient and the proof work would be wasted; diagnose with the tracing
in `ix-dev` instead.

Three-way merge per file, never a blind accept:

```sh
up=~/repos/clones/lean/con-leche
git -C $up show 8afe1815c^:ConLeche/Kernel/Core.lean > base.lean
git -C $up show 8afe1815c:ConLeche/Kernel/Core.lean  > theirs.lean
# rename both to IxCK's names (derive the exact mapping from a module NOTICE lists as
# unchanged), then:
git merge-file -p IxCK/Kernel/Core.lean base.lean theirs.lean > merged.lean
```

Order: `Core.lean`, `CoreDefs.lean`, `CoreIO.lean`, `Cached/StateC.lean`,
`Cached/CoreC.lean` (then mirror into the `…R` twins by hand),
`TypeChecker.lean`, then the host consumers in `Ix/`. Stay faithful to
upstream's structure wherever IxCK has no reason to differ, so upstream's
adapted proofs apply. Stub each proof that breaks with a greppable tag
(`-- PORT-STUB` on the line before `sorry`) so the remaining work can be
counted.

Port upstream's fixtures `tests/e2e/src/proj_cheap_struct.lean` and
`proj_lazy_struct.lean` into IxCK's fixture mechanism (`IxCK/Fixtures`,
`Tests/`).

### 7.2 Proofs

Upstream's commit message and `CHEAPPROJ` name what changed in each proof file;
use them as the map:

| File                                                                                                                                                                                                                               | Upstream's adaptation                                                                                         |
| :--------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | :------------------------------------------------------------------------------------------------------------ |
| `Verify/Rules/DefEqStepInv.lean`                                                                                                                                                                                                   | `quickDefEq_inv` (`QuickExit`), `defeqStuck_inv` (`DefeqStuckExit`), `defeqBody_inv`                          |
| `Verify/Rules/DefEqBridge.lean`                                                                                                                                                                                                    | one bridge per piece; `StepSound`/`LazySound` by induction on the loops' budgets                              |
| `Verify/InferLemmas.lean`                                                                                                                                                                                                          | `whnfCore` claims gain `∀ {c}`; `reduceProjCore_inv`/`_pres`; `lazyDeltaStep_pres`, `lazyDeltaReduction_pres` |
| `Verify/Deep.lean`                                                                                                                                                                                                                 | each piece shift-invariant; depth invariance                                                                  |
| `Verify/BetaSpine.lean`                                                                                                                                                                                                            | `whnfCoreStepM`/`LoopM` take `cheap`; `KSound` names the mode                                                 |
| `Verify/Cached/DiscC4.lean`                                                                                                                                                                                                        | `reduceProjCoreC_sim`                                                                                         |
| `Verify/Cached/DiscC5.lean`                                                                                                                                                                                                        | simulation of each defeq piece                                                                                |
| `Verify/Cached/KnotC.lean`                                                                                                                                                                                                         | cheap memo wrapper, `CSOK.insertWhnfCoreCheapC`                                                               |
| `Verify/Cached/KnotCongr.lean`, `Verify/PairM.lean`, `Verify/Fueled.lean`, `Verify/Mono.lean`, `Verify/Knot.lean`                                                                                                                  | the new helpers carried through                                                                               |
| `Rules/Derived.lean`, `Rules/Rel.lean`, `Semantics/DefEqStep.lean`, `Verify/Rules/Defs.lean`, `Verify/Rules/RedBridge.lean`, `Verify/InferLeaves.lean`, `Verify/Inductives/NfMemberFree.lean`, `Model/Inductives/GenRecStage.lean` | small edits                                                                                                   |

The files close to upstream (`DiscC5`, `DefEqStepInv`, `DefEqBridge`, `Fueled`,
`PairM`, `KnotC`) should take upstream's proofs nearly as written. The hard part
is where IxCK's extra certificates enter the statements: the β certificate
inside `whnfCore` in both modes, and the `…R` factor theorems, which have no
upstream counterpart. The proof files are largely independent once the
definitions are fixed, so they can be split between workers.

Upstream's claim that no model or rule change is needed (every new step is a
chain of existing `Red`/`DefEq` rules) should carry over, since IxCK's
projection congruence is already a rule; confirm rather than assume.

### 7.3 Building

- Iterate with elan, not Nix:
  `cd ~/repos/forks/ix && PATH="$HOME/.elan/bin:$PATH" lake -d IxCK build`. IxCK
  depends on nothing but the toolchain. `Core.lean` is near the root of the
  import graph, so a change to it rebuilds almost everything; measure the cold
  build once and plan around it. Single file: `lake -d IxCK env lean <file>`.
- The `ix` binary comes from Nix:
  `nix build --accept-flake-config "git+file:///home/sam/repos/forks/ix#ix" -o <link> -L`.
  Nix sees only git-tracked files (`git add` new ones; do not commit unless
  asked). A change under `Ix/` alone took about 36 minutes; a change under
  `IxCK/` rebuilds more.
- `AGENTS.md` at the fork root says to run `lake` from the repository root for
  the packages the root lakefile owns, while `README.md` gives
  `lake -d IxCK build --wfail` as the IxCK gate. Follow the README for IxCK.

## 8. Verification

Tier 1 is done when all of these hold:

1. `lake -d IxCK build --wfail` passes; `grep -rn "PORT-STUB\|sorry" IxCK` finds
   nothing new.
2. Axioms unchanged: certified theorems depend only on `propext`,
   `Classical.choice`, `Quot.sound` (`Tests/Ix/Kernel/Axioms.lean`;
   `Scripts/KernelReplay.lean --worker <Module>` on changed theorem modules).
3. `lake test`, `lake run check-modules`, `lake run check-kernel --with-model`,
   and the policy scripts in `AGENTS.md` §4 (`SourceHygiene`, `CheckDocs`,
   `CheckTcbDisjointness`, `CheckSharedLakePins.py`) pass, or each failure is
   explained as tier 2.
4. The two upstream fixtures are accepted quickly.
5. §3's reproduction compiles; `ix check kernel --allow-custom-literal-support`
   on the result accepts `Data.heightLe_inv_ratio`. Exit codes: 0 all passed; 9
   passed with a tier warning; 8 some subjects declined (name them); 3 refused.
6. Byte-identity: `out/ConLeche/ConLeche.ndjson` with
   `exporters/v4.37.0/certs.ndjson` compiles to the same bytes as
   `out/ConLeche/ConLeche.ixe`. Repeat for InitStd (native path) and one
   Mathlib-sized member. A difference is not necessarily wrong (binder data
   could legitimately change where a check now succeeds) but must be explained.
7. Wall time and RSS on a Mathlib-sized compile and check do not regress beyond
   upstream's measured few percent. Baselines:
   `~/repos/TruthLib/docs/build-times.md`.
8. The full `AlpogeGrhCompact` member: export at
   `~/repos/truthlib-build/out/AlpogeGrhCompact/AlpogeGrhCompact.ndjson` (10.2
   GB).

Known and unrelated: every Mathlib-sized `.ixe` already exits 8 from
`ix check kernel` with about 220 subjects not passing (Lean-core
`unsafe inductive` declarations and what depends on them). That count should not
change.

## 9. Other upstream changes since the fork

112 upstream commits touch `ConLeche/Kernel/Core.lean` after the fork base
(`git -C ~/repos/clones/lean/con-leche log --oneline ae0c0c4e..origin/master -- ConLeche/Kernel/Core.lean`).
Most belong to refactors IxCK cannot take piecemeal. Triage:

| Upstream                                                                                                                        | What                                        | Suggestion                                                  |
| :------------------------------------------------------------------------------------------------------------------------------ | :------------------------------------------ | :---------------------------------------------------------- |
| `8afe1815c` cheap projections                                                                                                   | this document                               | port                                                        |
| `61f4c5ffc` #333 proof irrelevance before any head normalization in the defeq body                                              | follow-up to the restructured `defeqBody`   | consider with the port; cheap once the new structure exists |
| `0b2d9a244` #334 a K-like recursor never reduces its major premise                                                              | completeness and cost                       | candidate                                                   |
| `db556111a` #353 part 1 `defeqSpine` compares arguments last to first                                                           | matches Lean; cost                          | candidate                                                   |
| `a4d935784` #353 part 3 `eagerReduce` flag; `8ab74bed7` #452                                                                    | Lean's `m_eager_reduce`                     | candidate when a failure needs it                           |
| `b0a170c96` #330, `c34ae27d3`, `c26f79316` #354 fuel budgets raised to effectively unbounded under a stack policy               | IxCK's `checkFuel` is 100000                | candidate; interacts with native stack depth tests          |
| `4cf1c135d` #556 official whnf arms (stuck spine, no-insert memo, literal answer, Nat dispatch)                                 | strategy alignment                          | candidate                                                   |
| `3871e1422` #632 η-expansion of partially applied recursors; `f04a8a52e` #669 structure η for a recursor's major                | completeness (lean4#15374)                  | candidate                                                   |
| `5a45beb0d` #633 applied projections compared lazily, reverted by `5a851da56` #637                                              | net zero                                    | skip                                                        |
| Task #342 series (annotations and `BinderMeta` removed), `DELMOD`, Task #480 series, fuel-free tier, `CoreFns` monomorphization | architectural; IxCK keeps what these remove | do not port                                                 |
| #656–#662 byte-array and string literal work                                                                                    | new literal kinds                           | separate project                                            |

Port one upstream change per commit, each with a failing input that motivates
it. Do not batch unrelated changes into the cheap-projection port.

## 10. State at handoff

- Diagnosis: complete (§3, §4).
- Fork created; milestone 7.1 (definitions, stubs, binary, empirical validation)
  was started by a sub-agent in `~/repos/forks/ix`. Read `git status` and
  `git diff --stat` there, count `PORT-STUB`, and look for `ix-fork-result` and
  `diag/grh/fork1*.log` under `~/repos/truthlib-build` to see how far it got.
  Its results are not recorded here.
- Not started: proof restoration (7.2), tier 2 scoping (§6).

## 11. Rules of engagement

- Edit only `~/repos/forks/ix`. `~/repos/clones/` is read-only. Under
  `~/repos/truthlib-build` write only `ix-fork-result`, `diag/`.
- No pushes. Commit only when asked; no co-author or attribution trailers. No
  `.claude/` directory inside a repository.
- No `sorry` (beyond tagged temporary stubs), custom axioms, `native_decide` or
  `bv_decide` in the final state.
- Comments and docstrings describe the code, not the port or its history;
  `Scripts/SourceHygiene.lean` enforces part of this.
- Never run `du` or recursive walks over `/nix/store`. Never cap build
  parallelism.
- Do not idle during builds: read the next file's upstream diff meanwhile.

## 12. Open questions

1. Does the port alone make the GRH declaration check, or does IxCK's β
   certificate or delta machinery blow up further down? Answered by 7.1.
2. Which tier 2 components break, and does the `ix` Nix output build any of
   them?
3. Do the pinned IxCK files in IxCC attest content hashes that must be
   regenerated, and by what procedure?
4. Does the change alter binder data, and so `.ixe` bytes, for members that
   already compile?
5. Should the fix be offered upstream to `argumentcomputer/ix`, and on which
   branch?
