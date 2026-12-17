# R29: review of the uncommitted host-kernel port of con-leche `8afe1815c`

Subject: the working-tree diff of `/home/sam/repos/forks/ix` (branch `cheap-proj`, base
`ed26ff03`, 42 files). Upstream: `/home/sam/repos/clones/lean/con-leche` at `8afe1815c` (parent
`8afe1815c^`). Lean: `src/kernel/type_checker.cpp` at tag `v4.34.1`, read with
`git -C ~/repos/clones/lean/lean4 show v4.34.1:src/kernel/type_checker.cpp` (the path
`plans/e2e-soundness/lean-v4.34.1-kernel/` named in the brief does not exist; a copy also sits at
`~/repos/truthlib-build/diag/review/type_checker-v4.34.1.cpp`). Scratch files:
`/tmp/claude-30033/s/547012732037/scratchpad/portreview/`.

Tags: [read] = by reading; [measured] = command output seen, command given; [estimate] = inference.

## 0. Verdict

**Do not merge as is. The executed change is sound and faithful; the merge is blocked by gates
and process, not by soundness.**

The executed definitions match upstream `8afe1815c` clause for clause, once the `Mode` index is
renamed away. They keep every certificate the base had. The capstones depend only on the three
standard axioms [measured]. No theorem statement changed in a way upstream did not also make,
apart from three IxCK-only families that have no upstream counterpart (the `…R` factor theorems,
`Rename/Core4`/`Core6`, `Verify/Silent`), and those changed only mechanically [read].

Fixes needed before merge:

1. Regenerate, by their documented commands after review, the two red IxCK pins and every other
   pin the change invalidates (§4).
2. Keep upstream's `proj_lazy_struct` text verbatim as an expected decline, beside the variant
   now in the tree, or port #330 first (§1.4, §5).
3. Run the gates that have not been run: `kernel-depth`, `entry-cases`/`lake test`, KernelReplay,
   `-DwarningAsError`, SourceHygiene, CheckDocs (§6).
4. Add one adversarial fixture for the new projection path (§5).
5. Record the host/IxVM-C strategy split in `docs/claims.md` (finding F3).

## 1. Executed definitions

### 1.1 Method

- Each upstream file at `8afe1815c`, `8afe1815c^`, `ae0c0c4e` and `3ca9e2fe` was renamed
  (`ConLeche` → `Ix.Kernel`). Both sides were normalised (`(T md)` → `T`, `Key md` → `Name`,
  `FEnv md` → `FEnv`, `@[specialize …]` dropped, `--` comment lines dropped).
- Definitions were split by name and compared one by one (`split.py`, `showdiff.py` in the
  scratch directory) [measured].

### 1.2 Results

| Definition (spec / cached twin) | vs upstream `8afe1815c` | Notes |
| :--- | :--- | :--- |
| `whnfCoreBody` / `whnfCoreBodyI`, `whnfCoreStepI`, `whnfCoreLoopI` | identical | One exception: `.letE _ _ _ _` has 4 fields in IxCK (binder metadata) [measured]. |
| `reduceProjCore` / `reduceProjCoreI` | identical | `projLitToCtor` first, table-driven fire, `projCertAt … mode.verifiedChecks mode.betaGate` [measured]. |
| `projCertAt(I)`, `projCert(I)` | identical | Only change: a `mutual` keyword moved [measured]. |
| `whnfStep(I)`, `whnfLoop(I)`, `whnfBody(I)` | identical | `whnfCore false` [measured]. |
| `quickDefEq(I)`, `defeqOffset(I)`, `Expr.isNatZero/isLit/natPred?/headIsProj`, `tryUnfoldProjApp(I)`, `DeltaStep`, `deltaQuick(I)`, `lazyDeltaStep(I)`, `LazyRes`, `lazyDeltaReduction(I)`, `lazyDeltaProjReduction(I)`, `defeqProjPair(I)`, `defeqStuck(I)`, `defeqBody(I)` | identical | Region `boolTrueShortcut … isPropType` of `Core.lean`: the normalised diff is empty except docstrings [measured]. |
| `coreKnot`, `coreKnotI`, `CoreFns(I)`, `CState` (`whnfCoreCheapC`), `CState.flushed` | identical | Both memo maps are flushed together (`StateC.lean:475`) [read]. |
| `Checker/Silent.lean` `coreKnotSilent`, `whnfCoreSilent (cheap := false)` | IxCK-only | Mechanical [read]. |
| `TypeChecker.whnfCore (cheap := false)` | identical | [read] |
| `coreKnotIThunk`, `fastWhnfCore` (`CoreC.lean:2513-2534`) | IxCK-only | Each dispatches on `c` to the matching memo map and body mode, as `coreKnotI` does. Tied to it by `coreKnotIThunk_eq` and by the `@[csimp]` `coreKnotI_eq_fast` (`:2653`) [read]. |
| `whnfCoreStepR`, `whnfCoreLoopFast` (`CoreC.lean:1248-1305`) | IxCK-only | Text of `whnfCoreStepI` with tail calls returned. `whnfCoreStepI_factor` and the `@[csimp]` `whnfCoreLoopI_eq_whnfCoreLoopFast` are proved [read]. |
| `whnfAppR`, `betaPeelR`, `whnfStepR` | unchanged from base | [measured] |
| `defeqStepI`, `defeqLoopI`, `defeqStepR`, `defeqLoopFast`, `DefeqStep`, `defeqLoopI_eq_defeqLoopFast` (`@[csimp]`) | deleted | Upstream deleted its two as well [measured]. |

**The base already matched upstream's parent.** The fork's pre-port defeq region
(`ed26ff03:Core.lean`, `boolTrueShortcut … isPropType`) equals upstream `8afe1815c^` modulo `Mode`
and comments [measured]. Taking upstream's new region verbatim therefore dropped nothing that was
IxCK's own.

### 1.3 Certificates, clause by clause

The brief calls these "IxCK-only". All of them are in upstream at `8afe1815c` too [read]. Each one
is kept.

- **`betaGateFires` and the β certificate** (`inferIO` plus `defeq` against the domain).
  - `whnfCoreBody` app clause `Core.lean:1192-1202`, in both modes.
  - Cached: `whnfAppR`/`betaPeelR` (`mode.betaSkip`, `CoreC.lean:1113-1160`), unchanged.
  - The flag reaches the β reduct (`r.whnfCore cheap`).
- **`projCertAt`** runs in `reduceProjCore` (`Core.lean:1150`). That one function serves both
  callers: the `.proj` clause of `whnfCoreBody` and `lazyDeltaProjReduction` (`:1845-1847`).
  - The cached step calls `reduceProjCoreI` (`CoreC.lean:989`, `:1261`).
  - The cheap mode skips no certificate. It changes only whether the scrutinee goes through
    `whnf` or `whnfCore`.
- **`projLitToCtor`**: the first line of `reduceProjCore` (`:1135`). It runs the full `whnf`, as
  Lean's `reduce_proj_core` runs `whnf(string_lit_to_constructor c)` (`TC:421-422`).
- **`pw` comparison**: `quickDefEq` `:1645`, `:1653`, verified modes. A mismatch throws
  `notImplemented`. It now also runs after every lazy-delta step (`deltaQuick`). That adds sites;
  it weakens nothing.
- **`boolTrueShortcut`**: at every `defeqBody` entry (`:1951`).
  - Before the port it ran only when `pi = true`. The restarts were loop iterations then.
  - Now every restart is an `r.defeq` call that re-runs it, as Lean's restarts are
    `is_def_eq_core` calls.
- **`propIrrel`**: once per `defeqBody` entry, after `quickDefEq` (`:1958`).
  - The base gated it on `!quickPair`. `quickDefEq` now decides exactly those pairs first, so the
    gate is implied.
- **`stuckIrrel`**: closes every failing arm of `defeqStuck` (`:1873-1930`).
  - A failed proj/proj pair now reaches it through the catch-all arm.
  - The base's `Nat` literal/`Nat.zero`/`Nat.succ` arms are gone. `defeqOffset` decides those
    pairs (`Nat.succ x =?= Nat.succ y` returns `defeq x y` as a final verdict, as Lean's
    `is_def_eq_offset` does).
  - Pairs that reach the stuck comparison (for example `lit 5` against `Nat.zero`) now get
    `stuckIrrel` where the base answered `false`.
  - No verdict changes either way: `Nat` is neither a proposition, nor unit-like, nor
    η-structural.
- **`etaCert`**: the one-sided λ arms (`:1922-1927`).

**No check was dropped or weakened** [read].

### 1.4 Against Lean v4.34.1 (`type_checker.cpp`)

| Lean | Port | Same verdict? |
| :--- | :--- | :--- |
| `is_def_eq_core` 1171-1246 | `defeqBody` 1948-1971 | Yes (see the order notes below). |
| `reduce_proj(e, cheap_rec, cheap_proj)` 444-454; `whnf_core` Proj 504-509 (stuck returns `e`) | `whnfCoreBody` `.proj` 1207-1219 | Yes. `cheap_rec` is not mirrored. |
| `reduce_proj_core` 420-441 | `reduceProjCore` 1133-1155 | Stricter: table-driven, field-count and level guards, and `projCertAt` at the verified mode. |
| `try_unfold_proj_app` 983-990 (`whnf_core(e)`, full) | `tryUnfoldProjApp` (`whnfCore false`) 1700-1704 | Yes. |
| `lazy_delta_reduction_step` 999-1056 | `lazyDeltaStep` 1738-1783 | Yes. See below. |
| `lazy_delta_reduction` 1088-1114 | `lazyDeltaReduction` 1807-1830 | Yes, except `reduce_native` and `m_eager_reduce`, which are absent: fewer accepts. |
| `lazy_delta_proj_reduction` 1123-1140 | `lazyDeltaProjReduction` 1837-1850 | Yes, case for case. |
| `is_def_eq_offset` 1076-1085 | `defeqOffset` 1681-1688 | Yes. The literal/literal exclusion is unreachable because `quickDefEq` decides those pairs first. |

Notes on `lazyDeltaStep`:

- The hint order was checked against `compare` (`declaration.cpp:24-44`) for opaque, abbrev and
  regular hints [read].
- The same-head shortcut requires two applications (`sameConstHeads`, `CoreDefs.lean:186`), as
  Lean's `is_app && is_eqp && is_regular` does.
- There is no `failed_before` cache; that costs time only.

Order notes on `defeqBody`:

- Lean runs `quick_is_def_eq` on the raw pair before the `Bool.true` test. The port runs only
  `a == b` there, then `quickDefEq` after the cheap `whnfCore`. `whnfCore` leaves sorts, literals
  and binders unchanged, so the verdict is the same.
- The port runs the proj/proj check before the const/const and fvar/fvar tests. These shapes are
  disjoint.
- The port skips the full `whnfCore` restart when no spine head is a projection. That costs time
  only.

**Correction to R25 §1.1.** Lean v4.34.1 runs `is_def_eq_proof_irrel` **after**
`whnf_core(t, false, true)` (`TC:1194-1203`), not before it. `8afe1815c`, and so this port, follows
Lean's order exactly. Upstream `61f4c5ffc` (#333) is a deliberate **departure** from Lean: its own
docstring says "the official kernel runs proof irrelevance after the cheap `whnfCore`; here it
runs before it" [read].

**Does the port accept anything Lean would not, other than by resource limits?** I found nothing
new [read]. The known IxCK conversion widenings pre-date the port and are listed in
`docs/claims.md:188-205`. They are unchanged in strength:

- `propIrrel` does not compare the two propositions, and its `false` is not final. Lean's
  `is_def_eq_proof_irrel` returns `is_def_eq(t_type, s_type)` as a final verdict.
- the `isProofFast` arm;
- the unit-like case without a level comparison;
- `stuckIrrel` also runs proof irrelevance on the stuck pair.

In the other direction the port is stricter: `projCertAt`, the `pw` mismatch declines, no
unfolding of theorems or opaques (`unfoldableHead`: `defnInfo` only), no `reduce_native`.

**The one verdict difference against the stock binary is a decline, by fuel.**

- Upstream `proj_lazy_struct` verbatim: the fork prints `decline internal: fuel exhausted: defeq
  loop` (3493 ms); the stock binary accepts in 0 ms. [read:
  `~/repos/truthlib-build/diag/review/fx/rv-fork-check.log`, `rv-stock-check.log`; produced by
  the earlier investigation]
- The α-equivalent `P`/`Q` threshold lies between `t30000` (accept, 5.2 s) and `t50000` (decline).
- Lean takes the same `is_def_eq_args` detour (`TC:1032-1042`) and has no budget.

## 2. Statements and axioms

### 2.1 Statement changes

Theorem statements were extracted from base and working tree and compared after normalisation;
the same was done for each upstream file at `8afe1815c^` vs `8afe1815c` (`stmts.py`) [measured].

For **all 31 changed IxCK files that have an upstream counterpart**, the sets of removed, added and
changed theorem statements are identical to upstream's, with three exceptions:

- `Cached/CoreC.lean`
  - removed: `defeqStepI_factor`, `defeqLoopI_eq_defeqLoopFast` (the `@[csimp]`);
  - changed: `whnfCoreStepI_factor` (gains `cheap`).
  - All IxCK-only.
- `Verify/Cached/KnotCongr.lean`: `betaPeelI_congr` removed (IxCK-only corollary). Nothing
  references it any more [measured: `git grep`].
- `Verify/Cached/DiscC4.lean`: `whnfCoreBodyPC_sim` gains `{c : Bool}` (IxCK-only `.verified`
  specialisation).

Every new or changed statement that upstream also has is word-identical to upstream's after the
`Name`/`Key md` rename. For `whnfCore_letE_inv` the only extra difference is IxCK's fourth `letE`
field [measured].

Statement changes per file, all mirrored by upstream unless marked:

| File | Removed | Added | Changed |
| :--- | ---: | ---: | ---: |
| `Verify/BetaSpine.lean` | 0 | 1 | 13 (`cheap` threaded) |
| `Verify/Cached/DiscC4.lean` | 0 | 1 (`reduceProjCoreC_sim`) | 6 |
| `Verify/Cached/DiscC5.lean` | 3 | 12 | 0 |
| `Verify/Cached/GuardsC.lean` | 1 (`defeqBothC`) | 0 | 0 |
| `Verify/Cached/KnotC.lean` | 0 | 3 | 1 |
| `Verify/Cached/KnotCongr.lean` | 3 (1 IxCK-only) | 6 | 0 |
| `Verify/Deep.lean` | 3 | 18 | 3 |
| `Verify/Fueled.lean` | 2 | 10 | 1 |
| `Verify/InferLeaves.lean` | 0 | 0 | 2 |
| `Verify/InferLemmas.lean` | 0 | 6 | 5 |
| `Verify/Knot.lean` | 0 | 10 | 5 |
| `Verify/Mono.lean` | 0 | 0 | 2 |
| `Verify/PairM.lean` | 4 | 20 | 2 |
| `Verify/Rules/DefEqBridge.lean` | 2 | 13 | 0 |
| `Verify/Rules/DefEqStepInv.lean` | 1 (`defeqStep_inv`) | 4 | 0 |
| `Verify/Rules/RedBridge.lean` | 0 | 1 | 0 |
| `Verify/Rename/Core4.lean` (IxCK-only) | 0 | 1 (`reduceProjCore_sim`) | 1 (`whnfCoreBody_sim` gains `c`) |
| `Verify/Rename/Core6.lean` (IxCK-only) | 2 (`defeqStep_sim`, `defeqLoop_sim`) | 14 (one `_sim` per new piece plus `mapKeys` helpers) | 0 |
| `Verify/Silent.lean` (IxCK-only) | 0 | 0 | 1 (`toSilent_whnfCore` gains `(c : Bool := false)`, a generalisation) |
| `Cached/CoreC.lean` (IxCK-only) | 2 | 0 | 1 |

Every removed statement is about a deleted definition (`defeqStep*`, `defeqLoop*`, `quickPair_*`,
`propIrrelIf_shift`). None is a weakened replacement [read].

### 2.2 Capstones and axioms

- **Statements unchanged.** The capstones live in `MainTheorem.lean`, `Ixon/Values.lean`,
  `Ixon/Installed.lean`, `Cached/Installed.lean`, `Verify/Cached/MainC.lean`,
  `Admission/Theorems.lean` and `Admission/TierTheorems.lean`. None of these files is in the diff,
  so the statements are textually unchanged [read]. The `Rules` relation changed in docstrings
  only (`Rules/Rel.lean`, `Derived.lean`, `Semantics/DefEqStep.lean`) [read].
- **Axioms.** I ran `lake -d IxCK env lean …/portreview/ax/Axioms.lean`. Every theorem below
  depends on `[propext, Classical.choice, Quot.sound]` only [measured]:
  - `Ix.Kernel.model_exists`, `Ix.Kernel.checkDecls_consistent`;
  - `Ix.Kernel.Cached.checkDecls_sound`, `.checkDecls_strongModel`,
    `.checkDecls_model_defn_values`;
  - `Ix.Kernel.Admission.checkBytes_has_model`, `.checkBytes_no_proof_of_False`,
    `.checkBytesTieredUsing_ok`;
  - `Ix.Kernel.Rules.defeq_bridge_succ`, `.lazyDeltaProjReduction_bridge`;
  - the csimp theorems `whnfCoreLoopI_eq_whnfCoreLoopFast`, `whnfLoopI_eq_whnfLoopFast`,
    `coreKnotI_eq_fast`, and `whnfCoreStepI_factor`.
- **The oleans are current.** `lake -d IxCK build --no-build IxCK.Kernel` names only
  `Audit.Roots` and `Admission.ClosureManifest` as out of date [measured]. The build directory is
  `.lake/kernel` (`IxCK/lakefile.lean:60`), not `IxCK/.lake`.
- **Forbidden constructs.** The added lines contain no `axiom`, `sorry`, `native_decide`,
  `bv_decide`, `implemented_by`, `extern`, `unsafe`, `partial`, `admit` or `noncomputable`, and
  no new `@[csimp]`. One `set_option maxHeartbeats 3200000 in` was added (allowed). The only
  removal is `@[csimp] defeqLoopI_eq_defeqLoopFast` [measured: `git diff HEAD -U0 | grep -nwE …`].
- **Nothing relies on the deleted csimp.** `defeqLoopI`/`defeqLoopFast` appear only in
  `IxCC/docs/trusted-externs.json:4234-4239` (the csimp inventory) and in the four closure-manifest
  fixtures [measured: `git grep`]. Its replacement, the native-stack property of the new loops,
  now rests on the compiler's self-tail-call elimination:
  - In the emitted `.lake/kernel/ir/IxCK/Kernel/Cached/CoreC.c`, `lazyDeltaReductionI`,
    `lazyDeltaProjReductionI` and their `defeqBodyPC`/`TC` specialisations each contain
    `goto _start` and no self-call [measured: brace-matching scan of the C file].
  - No test exercising that property (`kernel-depth` `delta`) has been run (§6).
- **Audit/Roots counts.** On the oleans, compiled functions grow (5705→5748, 10171→10227,
  10612→10677, 9639→9691). Ruled csimp drops by one in each closure (44→43, 55→54). Inherited
  externs, `implemented_by`, `unsafe` and inherited csimp are unchanged. No new trust [measured:
  `lake -d IxCK env lean IxCK/Kernel/Audit/Roots.lean`].

## 3. Follow-ups to port with it

### 3.1 `b0a170c96` (#330, loop budgets to 2^62)

Plus `65e74db49`, which adds `@[noinline]` to the three constants: without it every use re-parses
the bignum, about 3.3 % instructions.

What it touches in IxCK:

- `Core.lean`: `whnfCoreLoopFuel` `:1243` (today 1,000,000, not 100,000), `whnfLoopFuel` `:1252`,
  `defeqLoopFuel` `:1795`.
- `Verify/Knot.lean:32`: the `whnfLoopFuel_succ` witness, 99999 → 4611686018427387903.
- Nothing else in IxCK names their values [measured: `git grep`].
- Test: `Tests/Ix/Kernel/Depth.lean` case `("delta", 150000, "declined")` expects a decline by
  fuel and would become an accept. The doc text there and `Admission/Bytes.lean:69` cite 100,000.
- Pins: the four manifests that list these constants (`check-bytes`, `compile-correct`, `ixvm-c`,
  `compiled-ixvm-e2e`) and the IxCC ledger hash of `Core.lean`.
- `checkFuel` (`Core.lean:2207`, 100,000) is a separate pair of commits, `c34ae27d3` and
  `c26f79316`, with stack-policy interactions.

Effect on verdicts: resources only. Exhaustion is `.internal`, never a verdict [read]. It turns
fuel declines into accepts or long runs: the upstream `proj_lazy_struct` text needs about
3×10^5 steps [estimate from the handoff].

Interaction with the circuit cores: IxCK's `fastCheckFuel` is already `2^62 − 1`
(`Checker/CoreHelpers.lean:24`). That is a fourth constant, used by `CoreFast`/`CoreFinal`, not by
the host.

### 3.2 `61f4c5ffc` (#333, proof irrelevance before head normalisation)

It adds `quickDefEq` and then `propIrrel` on the unreduced pair, and removes the `propIrrel` after
the cheap `whnfCore`.

What it touches in IxCK:

- `Core.lean`: `defeqBody` `:1948-1971` and the `quickDefEq` docstring.
- `Cached/CoreC.lean`: `defeqBodyI` (around `:2009`).
- The proofs upstream repaired: `Verify/Rules/DefEqStepInv.lean`, `Verify/Rules/DefEqBridge.lean`,
  `Verify/Cached/DiscC5.lean`, `Verify/Deep.lean`.
- IxCK-only: `Verify/Rename/Core6.lean:378` `defeqBody_sim`. Possibly also the `defeqBody`
  lemmas in `Verify/Fueled.lean:623` and `Verify/PairM.lean:1199`; upstream did not need to touch
  its equivalents [read].

Effect on verdicts:

- It is a departure from Lean's order (§1.4). Upstream argues it keeps verdicts on terminating
  input and fixes non-terminating proofs (`omega_kloop`).
- **Not proven verdict-neutral** in IxCK [estimate]:
  - `propIrrel` reads head annotations (`notProofFast`, `isProofFast`) and infers types on the
    raw pair, not the reduct;
  - the fast "not a proof" arm agrees with the slow path only by census;
  - a raw side's inference can throw where the reduct's would not.
- The stuck-pair `stuckIrrel` limits the effect.
- Port it as its own change with its own fixture (`omega_kloop`). Do not count it as a
  Lean-alignment fix.

## 4. Pins

### 4.1 The two red IxCK pins

**`IxCK/Kernel/Admission/ClosureManifest.lean`**

- What it pins: the SHA-256 of the definitional closure of `checkBytes_has_model`,
  `checkBytes_consts`, `checkBytesTiered_has_model` and `checkBytesUnder_strict_of_nil`, stored
  as `Tests/Fixtures/check-bytes-closure-manifest.txt` plus `pinnedDigest`.
- Current state: digest `1808418e…c466` against pinned `d2f805ff…412c`; 7147 constants against
  7111; 102 lines new, 66 gone [measured: `env -u IXC_CLOSURE_MANIFEST_WRITE lake -d IxCK env lean
  IxCK/Kernel/Admission/ClosureManifest.lean`].
- What moved:
  - `DeltaStep.*`, `LazyRes.*`, the new `…I` pieces and `CState.whnfCoreCheapC` came in;
  - `defeqStepI*`, `defeqLoopI*` and `quickPair.*` went out;
  - every `CState` field and `CoreFnsI.mk` changed hash, because the structures changed;
  - consumers rehashed: `checkDecls`, `checkDeclsUnder`, `Tier.*C`.
  - This is the expected footprint.
- Regenerate with `IXC_CLOSURE_MANIFEST_WRITE=Tests/Fixtures/check-bytes-closure-manifest.txt`
  while building the module, then copy the digest it reports into `pinnedDigest` (the module
  docstring).

**`IxCK/Kernel/Audit/Roots.lean`, four `#guard_msgs`** (`:757`, `:868`, `:944`, `:995`)

- What they pin: the runtime-closure census of `checkDecls`, the certified entry, the tiered entry
  and the user-axiom entries.
- The new counts are in §2.2 [measured].
- No regeneration command exists: by the file's own convention the four docstrings are edited to
  the generated text, with a comment line naming the change (compiled functions up; ruled csimp
  minus one for `defeqLoopI_eq_defeqLoopFast`; nothing else). The docstrings are expected
  outputs, not pins, so this is not a hand-edited pin in the AGENTS sense [read].

### 4.2 Other pins on the changed definitions (none checked by a command)

- `Tests/Fixtures/compile-correct-closure-manifest.txt`
  - Contents: `defeqStep`, `defeqLoop`, the fuel constants.
  - Owner and regeneration: `Ix/Cert/ClosureManifest.lean`, `IX_CERT_CLOSURE_MANIFEST_WRITE`.
  - Status: will fail [read].
- `Tests/Fixtures/ixvm-c-closure-manifest.txt`
  - Contents: `defeqStepI`/`defeqLoopI`.
  - Owner and regeneration: `IxCCAiur/IxCCAiur/ClosureManifest.lean`,
    `IXVM_C_CLOSURE_MANIFEST_WRITE`.
  - Status: will fail [read].
- `Tests/Fixtures/compiled-ixvm-e2e-closure-manifest.txt`
  - Contents: the same names.
  - Owner: `IxCCAiur/…/CompiledIxVMClosureManifest.lean`.
  - Status: will fail [read].
- `statement-closure-manifest.txt`
  - Contents: 109 `Rules.Rel` constructors, which changed in docstrings only.
  - Status: probably unaffected [estimate].
- `circuit-composed`, `pipeline`
  - Contents: 22 lines from changed modules, none of them changed definitions.
  - Status: probably unaffected [estimate].
- `aiur-compression`, `release-05`, `security-128`
  - Contents: no lines from the changed modules.
  - Status: unaffected [measured: `grep -c`].
- `IxCC/docs/trusted-externs.json`
  - 6 `«ix-ck»` closure hashes now mismatch: `Core.lean`, `Cached/CoreC.lean`,
    `Cached/StateC.lean`, `CoreDefs.lean`, `Rules/Rel.lean`, `TypeChecker.lean` [measured:
    SHA-256 against the ledger].
  - The csimp entry `defeqLoopI_eq_defeqLoopFast` (`:4234-4239`) must go.
  - The proof-only closure (457 files, 25 of them changed) changes `closure_blake3` (`:141`).
  - Regeneration: `IxCC/docs/trusted-extern-ledger.md:221-243`. Use `check-trusted-externs
    --record` with `tools/RecordLedgerPins.lean` for the mechanical fields; the 6 closure hashes
    (`--closure '«ix-ck»'`) and the csimp removal are hand-reviewed edits.
- `IxCCAiur/IxCCAiur/IxVM/Schedule.lean:2063`
  - Contents: the deleted `Ix.Kernel.defeqLoop`.
  - Status: build error in that module [read].
- `tools/ixvm-c.pin.json` `closure_blake3`
  - Covers the compiled `CoreFinal` route, which the port does not touch.
  - Status: probably unchanged [estimate].

## 5. Tests

`8afe1815c` added no fixture. `proj_cheap_struct` and `proj_lazy_struct` already existed upstream;
the commit flipped their recorded expectation (`tests/e2e-expected.txt`). It also rewrote six
`#guard`s in `tests/ConLecheTests.lean`, moving the `pw` decline tests from `defeqStep` to
`quickDefEq` [read].

| Upstream test | In IxCK | Run on the fork? |
| :--- | :--- | :--- |
| `proj_cheap_struct` | Verbatim (renamed): `EntryCaseDefs.lean` `ProjCheap`, `EntryCases.lean` "projection-cheap-struct". | Through the CLI: fork `accept 0 ms`, stock `decline … whnf loop` [read: `diag/review/entry/lcheck-{fork,stock}.log`, earlier agent]. Not through the `EntryCases` harness. |
| `proj_lazy_struct` | **Variant only**: `Q` spelled with `Nat.zero` so that content addressing does not merge `P` and `Q`. The upstream text is absent. | Variant: fork `accept 0 ms` [read: same log]. Upstream text: fork `decline … defeq loop` [read: `diag/grh/fx/fx2-fork-check.log`, `diag/review/fx/rv-fork-check.log`]. |
| `ConLecheTests` `pw` `#guard`s (`quickDefEq` `.verified` declines, `.trusted` accepts, equivalent `ifAllZero` accepts) | **Absent.** IxCK never had the earlier `defeqStep` versions either [measured: `git grep stubFns pwForall`]. | No |
| `proj_stuck_struct` (KEEPPROJ, pre-dates the commit) | Absent | No |

Gaps:

- The `kernel-depth` `delta` cases (90,000 accepted, 150,000 declined on a 2 MiB stack) are the
  only test of the native-stack claim that the deleted csimp used to carry. Not run: the root
  `.lake/build` does not exist, so `kernel-depth-case` is not built [measured: `ls`].
- No adversarial fixture covers the new projection path. AGENTS §2 asks for one per new executed
  check. Suggested: `(P a).2 = (Q b).2` with `a ≠ b` must reject, and the same with fields
  swapped.

## 6. Findings, by severity

- **F1 (blocking, gates).** Six pins are red or will be: the two IxCK pins (§4.1),
  `compile-correct`, `ixvm-c` and `compiled-ixvm-e2e`, and the IxCC ledger. In addition,
  `Schedule.lean:2063` breaks the IxCCAiur build.
  - Each has a documented regeneration path. The measured diffs (§2.2, §4.1) show no trust
    change, so regeneration is justified once reviewed.
  - Not yet run.
- **F2 (medium, test honesty).** `Tests/Ix/Kernel/EntryCaseDefs.lean` replaces upstream's
  `proj_lazy_struct` with a variant that passes. The known regression is therefore not in the
  suite.
  - Keep the variant as an accept.
  - Add the verbatim text as `Expected.fail .declined "checker"`, to flip when #330 lands.
- **F3 (medium, docs).** `docs/claims.md` must list every divergence, and it does not mention
  that the host defeq strategy now differs from IxVM-C's (`CoreFast`/`CoreFinal` keep the old
  one).
  - This is a completeness split in both directions, not a soundness issue: the host now accepts
    cheap-projection inputs that IxVM-C declines, and declines upstream's `proj_lazy_struct`.
  - The Lean-relative widenings at `claims.md:188-205` are unchanged.
- **F4 (medium, unrun gates).** Not run on this tree:
  - `lake test` (`kernel-depth`, `entry-cases`);
  - `KernelReplay` on the changed modules;
  - `-DwarningAsError=true`;
  - `SourceHygiene`, `CheckDocs`, `CheckNonVacuityWitnesses`;
  - `lake build --wfail IxVM_A_Refinement`.
  - The last one is a risk: `familyFactsCheck 200 … = true` by `decide +kernel` evaluates the
    spec `isDefEqCore`, whose restarts now cost knot fuel that loop iterations used not to
    [estimate].
- **F5 (low, tests).** The `pw` decline in `quickDefEq` has no unit test, and the new projection
  path has no adversarial fixture (§5).
- **F6 (low, comments).**
  - `Cached/ExprNodes.lean:139` still cites `DiscC5`'s `defeqStep`.
  - `Rules/Rel.lean` "A theorem never unfolds" contradicts the `defeqBody` docstring ("theorem
    values delta-unfolding"). Pre-existing, upstream wording.
  - `docs/kernel.md`, cited by `NOTICE`, `Depth.lean` and `IxCK/lakefile.lean`, does not exist.
    Pre-existing.
- **F7 (info).**
  - R25 §1.1 is wrong about Lean's order (§1.4 above), so #333 is a departure from Lean, not a
    re-alignment.
  - The brief's "IxCK-only certificates" are all upstream's as well.
  - `whnfCoreLoopFuel` is 10^6.

## 7. Not checked

- `Checker/CoreFast.lean`, `Checker/CoreFinal.lean` (out of scope).
- `Ix/` host consumers: the root package is not built here, so whether they compile was not
  confirmed.
- Proof bodies line by line: only statements were compared. The axiom prints and the build state
  stand in for the rest.
- `KnotC` `CSOK` coverage of the new memo map: implied by `checkDecls_sound`, not traced.
- Performance.
- The GRH reproduction and the byte-identity claims of the handoff (§10). Those are other agents'
  runs and were not re-run.
- Whether the Nix binary `ix-fork-result` (built 18:44) matches the current tree: `Core6.lean` is
  dated 18:00 and `EntryCaseDefs.lean` 18:47 [read: mtimes].
