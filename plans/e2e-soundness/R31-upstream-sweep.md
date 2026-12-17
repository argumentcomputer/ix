# R31: sweep of upstream con-leche since the fork, for IxCK 0.5

Read-only. Upstream `/home/sam/repos/clones/lean/con-leche` at `e3f386afa` (2026-12-16); fork
point `ae0c0c4e` (2026-09-21), plus the seven files at `3ca9e2fe7`. IxCK is
`/home/sam/repos/forks/ix-e2e-soundness/IxCK/Kernel` at `f92ec802`. Lean reference: the
`v4.34.1` tag of `/home/sam/repos/clones/lean/lean4` (`git show v4.34.1:src/kernel/...`).

Method. The coordinator did the census and the spot checks below. Five read-only reviewers
covered:
- soundness, in three date slices with their DESIGN.md line ranges;
- performance;
- process and gates.

Every claim the coordinator spot-checked is marked (checked). Nothing was built. No fixture was
run through `ixck` or IxVM-C, so every IxCK verdict below is by reading. Helper files are in
`/tmp/claude-30033/s/547012732037/scratchpad/r31/`: `log.txt`, `full.txt`,
`verdict_changes.txt`, `exec_areas.txt`, `pg_scan.py`, `pg_forged.txt`.

Tags: [read] commit or file:line; [measured] command; [estimate].

---

## 0. Recommended: take for 0.5

None of these is a fix for an accepted `False`. No such defect was found (section 1.1). Items
1-6 close **over-acceptances relative to Lean v4.34.1** that IxCK carries today. Each is sound in
IxCK's model but breaks the owner's rule, and none is named in `docs/claims.md`. The choice for
each is to close it or name it. Closing is cheap for 1-4.

| # | Take | Why | Size | Circuit | Prereq / conflict |
|---|---|---|---|---|---|
| 1 | **Lean's `check_uniform_ind_occs`**, a syntactic walk over each constructor's *declared* type that rejects a block occurrence not applied to the block's own parameters and levels (upstream L9FIX `8dc0dec36`, UNIFCHK `7719207bf`; ζ case `b863c500f`) | IxCK has no such check (grep of `IxCK/Kernel`: none; checked). `normPosDom` replaces a domain that mentions `T` only inside a redex by its whnf (`Inductives/SumInstall.lean:156-172`; `Checker/NativeFast.lean:1368`), so `(fun _ => Nat) T.{0} → T.{u}` (upstream `restrict_a27`) and non-uniform parameters under a redex or `let` are accepted. v4.34.1 rejects at every `add_inductive` (`inductive.cpp:134-169`, called at `:1248`) [read, checked] | about 40 host lines plus 60 first-order, about 100 proof lines, reject-only [estimate] | one linear pass per constructor at install. Measure it against the no-slowdown rule | Must read the type **before** ζ (the annotate pass inlines `let`, CF:2457-2487). The (a) source `445b9cf4a` has `nestUniform` on the ζ-reduced type, so `uh_let_erase_*` still pass there (0 at `7efab414`; fixed only by `b863c500f` in the (c) series) [measured: e2e-expected at both revisions]. (a) must take this too |
| 2 | **Structure η gated on the raw `is_rec`** (UNITCAPS `fb4726f39`, applied to the native route) | `checkNative` re-runs at the classified `is_rec` when the whnf-based walk says "not recursive" (`NativeInstall.lean:641-648`), and `nativeCapsAt` then grants η (`:88-99`). `nativeRawRec` also skips the parameter binders (`:121-127`). The docstring's "official's `is_rec` is read off the WHNF'd domains" (`:111-114`) is wrong: v4.34.1's `is_rec` is a raw `find` over every Π domain of every constructor, parameters included (`inductive.cpp:306-328`), and η needs `!is_rec` (`:28-32`) [read, checked]. So `structure T where x : Const Nat T` gets η in IxCK and not in Lean | about 15 executed lines on host and in `NativeFast.lean:633,1596-1603`; 200-600 proof lines [estimate] | removes a pass: not slower | none; (a) brings its own gate |
| 3 | **Parameters of a def-headed former read syntactically** (`ind_defhead_param_bad`; upstream keeps accepting it on purpose) | `checkSumTele` whnf's all `nP + nIdx` binders (`SumInstall.lean:86-94`, `NativeFast.lean:1245-1255`). Lean's `get_params` needs syntactic Πs for the parameters (`inductive.cpp:1138-1155`, `:1249`) [read] | tiny: `stripPis nP` before the index whnf [estimate] | neutral | none |
| 4 | **KEEPPROJ in the circuit cores** (`3ca9e2fe7`) | The host has it: `Core.lean:1197-1200` returns `.proj sn i pe`. `CoreFinal.lean:1253-1290` and `CoreFast.lean:1008-1065` return `.proj sn i e₀` with `e₀ = whnf pe` [read, checked]. The host and circuit normal forms therefore differ, and a defeq of two stuck projections can blow up (upstream `proj_stuck_struct`, >60 s / 8 GB before the fix). In the circuit this ends as a fuel decline | about 12 executed lines; 100-300 proof lines [estimate] | expected cheaper on stuck projections; **measure** | prerequisite of porting (b) into the circuit |
| 5 | **Name the remaining supersets in `docs/claims.md`**, each with a pinned fixture | IX-46 (`claims.md:188-205`) names only `proofIrrel`, `proofFast`, `unitLike` and `eta/iPos` [read, checked]. Unnamed: (i) the `And`-only η rescue; (ii) the stream's recursor type compared by `isDefEq`; (iii) the Géran level fallback; (iv) the large eliminator on a `Sort u` one-constructor family (R26 F); (v) no `Nat` size bound; (vi) the self-referential rule on the modeled route (R26 D) — see section 1.2. If (b) lands, (vii) proof irrelevance before `whnf_core` | hours | none | (vii) is a dependency of (b) |
| 6 | **(b)'s budget constants with `@[noinline]`** (`65e74db49`, the second #330 commit) | `b0a170c96` alone costs **+3.3 %** (502.82 vs 486.05 G); `65e74db49` removes it [read: perf reviewer, DESIGN #330 record]. IxCK's `fastLevelFuel = 4611686018427387903` (`Checker/LevelFast.lean:34`) has the same shape | tiny | host only [estimate] | part of (b) |
| 7 | **Statement lock**: a spec-only module holding the capstones with the shipped functions as holes, a layering fence on its closure, and its hash in the ledger (`ConLeche/Challenge.lean`, `comparator.json`, `tests/challenge.sh`, #627 `0d2ca8012`, #628) | Ix freezes the *pretty-printed* statements (`IxCK/Kernel/Audit/Roots.lean:1005-1210`) and pins hypotheses only (`Scripts/CheckClaimTheorems.lean:117-123`). The definitions a statement names (`Model`, `Denotes`) can change body without the text changing [read] | 300-600 lines; days [estimate] | none | none; do it at the start of the proof phase |
| 8 | **Malformed is not empty**, as a written rule plus IxVM-C S1 (#650 `03d986189`, #651 `1dd13d8cb`) | Host `checkBytes_reading` already concludes `RecordsRead` per record (`Admission/Bytes/Theorems.lean:172-178`) [read]. The IxVM-C fallbacks (PLAN row 9) and the AGENTS.md rule are missing | days [estimate] | rejects only | none |
| 9 | **Non-vacuity of the conclusion** (`tests/ConLecheTests/IsModelTests.lean:77,113`; `ConLeche/Accepts.lean` `jsonWithTheoremFalse`) | Ix has `no_model_of_false_def` over the checker env (`Tests/Ix/Kernel/ModelLaws.lean:33,78,104`). It has no byte-level "an Ixon stream proving `False` is rejected" corollary and no `no_model` over the decoded input [read] | about 200 lines [estimate] | none | best with R26 port 2 (statement over the input) |
| 10 | **Conformance battery, report-only** over upstream's fixtures, each pinned to Lean v4.34.1's own verdict | Of the 683 plain `.ndjson`, 509 load in `Ix.LeanExport` as written and about 119 more after a test-side renumbering or meta patch; 55 are out of scope (section 3.2) [measured by emulation] | 1-2 weeks [estimate] | none | the fixtures behind items 1-5 come from here |
| 11 | **`no-local-paths` gate** (`tests/no-local-paths.sh`) | tracked `IxCCAiur/tests/ConLecheCases.lean` and `FixtureImport.lean` contain `/home/sam/...` [measured: `git ls-files \| xargs grep`] | 10 lines | none | none |
| 12 | **House rules into AGENTS.md**: charter items 7 and 9 (`DESIGN.md:79455`, `:79543`). A restriction or widening cites Lean's source line and lands with a fixture carrying Lean's verdict; "verdict-neutral on the corpus" is not evidence | AGENTS.md §2 has the fixture rule but not the Lean citation rule [read] | an hour | none | none |

Not for 0.5 but decided-adjacent:
- the stored-against-generated recursor comparison (#386 `09eedfe83`, #431 `8b78b0be1`, #645
  `45f6fadd0`) is **required with (a)** (section 1.3);
- the KEEPPROJ circuit change (item 4) is required before (b) reaches the circuit.

---

## 1. Soundness

### 1.1 Accepted `False`, model-theorem gaps, the trusted statement

- **No upstream change since the fork fixes an accepted `False` in code IxCK carries.**
  All 5,040 commit bodies were grepped, and each slice's hits were read.
  - The one `0 = 1` found, `2ee12c467` (2026-09-22, monomorphic large eliminator), is in the
    uniform route only. IxCK's native route generates its recursor instead
    (`StructParts.lean:140`, `NativeInstall.lean:490-499`) [read].
  - The fix is an ancestor of `7efab414`, so (a) gets it [measured:
    `git merge-base --is-ancestor`].
- **The annotated design that IxCK 0.5 ships carries none of the counterexamples upstream found.**
  Every witness in the #338-#350 series targets an experimental design:
  - NC: the no-certificate β branch `agent/338-nocert`, `04ef6e80c` `uniform_beta_unsound`;
  - VR: the value-read model, #344-#346;
  - CC: the per-valuation conditional claims of the #342 lanes, L7, L9, L11;
  - S0: the stage-0 prototype, #349.

  None targets the fork's annotated checker. IxCK gates β on every non-`.never` λ (CF:1866-1881),
  licenses ι slots by the stored `.never` (CF:1685-1711), and keeps the ∀/λ `pw` comparison
  (CF:1602, CF:2040) [read: DESIGN 103291-104518].
  - **Correction to R27 §2A:** #349's "Eq casts fired with no certificate … 11 redexes on
    init-full" was a bug in the S0 prototype's `ctorTeleLicensed`, not in "the old certificate
    logic" [read: DESIGN 104068-104085].
  - #341 `pi_congr_without_datum` and #343 show that the ∀-congruence `pw` comparison and the λ
    honesty checks carry the proof. They must not be weakened, and the `FinalEnv.lean:395-467`
    fast path is only as sound as they are [read; estimate].
  - Caveat: upstream never re-audited the fork's design after it moved on. This result rests on
    IxCK's own proof of it.
- **The set-theory hypothesis is unchanged.** `ConLeche/SetTheory/Core.lean` is identical at the
  fork and at HEAD, and IxCK's copy differs only in path strings in comments [measured:
  `git diff --quiet ae0c0c4e e3f386afa -- ConLeche/SetTheory/Core.lean`; `diff` against IxCK].
  - The 52 later commits to `SetTheory/` restructure it for the restricted-universe model of (c)
    (`univ := tyU`, tagged `Quot`). The slices found no pre-fork SetTheory or SetModel lemma that
    was false [read: subjects; grep for false, refuted, unprovable].
  - `bridge/` (the Carneiro non-vacuity bridge) changed only by toolchain bumps (5 commits)
    [measured: `git log -- bridge/`].
- **Statement-level fixes already in R26**, not repeated here: #617 statement over the input
  (IxCK: present gap, `MainTheorem.lean:57-75`); #644 (absent); #650/#651 (IxVM-C analogue open);
  #639 (absent).
  - New in this sweep: #501 "two gaps in the capture check" (DESIGN 113701) and #618 "reading (b)
    is false on NlM" concern `.olean` modular checking, so they do not apply to Ixon [read].

### 1.2 Table: defects present at the fork, still in IxCK

Kinds: **OA**, over-acceptance relative to v4.34.1 (sound in IxCK's model); **C**, completeness;
**R**, resource; **F**, host/circuit fidelity.

| # | Upstream | Defect at the fork, in IxCK | Kind | IxCK file:line | v4.34.1 | Port | Rec. |
|---|---|---|---|---|---|---|---|
| S1 | L9FIX `8dc0dec36`, UNIFCHK `7719207bf`, `b863c500f` | no uniform-occurrence check | OA | `SumInstall.lean:156-172`; `NativeFast.lean:1368`; modeled route has none either (`restrict_a28/a29`, `nested_nonuniform_param` were accepted by fork-era master, `e2e-expected.txt:1770-1777, 2761-2783`) | rejects, `inductive.cpp:134-169,1248` [checked] | S | **0.5** (item 1) |
| S2 | UNITCAPS `fb4726f39` | η granted at the classified `is_rec` | OA | `NativeInstall.lean:88-129, 641-648`; `NativeFast.lean:633, 1596-1603` | rejects, `inductive.cpp:28-32, 306-328` [checked] | S | **0.5** (item 2) |
| S3 | (upstream keeps it) | def-headed former: parameters behind a definition | OA | `SumInstall.lean:86-94`; `NativeFast.lean:1245-1255` | rejects, `inductive.cpp:1138-1155` | XS | **0.5** (item 3) |
| S4 | KEEPPROJ `3ca9e2fe7` | circuit returns the reduced scrutinee | R, F | `CoreFinal.lean:1253-1290`; `CoreFast.lean:1008-1065` vs `Core.lean:1197-1200` [checked] | keeps it | S | **0.5** (item 4) |
| S5 | #622 `8e9d8649f`, #644 `mutual_rec_motive_redex`, R26 G | stream's recursor type compared by `isDefEq`, then the generated type installed | OA; sound because the generated type is the one installed | `NativeInstall.lean:497-500`; `NativeInstallF.lean:107` | rejects (replay compares structurally; `e2e-expected.txt:3429-3437`) | S-M: needs the generator to strip `outParam`/`semiOutParam`/`optParam`/`autoParam` (12 % of blocks differ otherwise, DESIGN 107555-107565) | name for 0.5; fix after. Becomes a fidelity gap once the statement is over the input (port 2) |
| S6 | #669 `f04a8a52e` (removed the `And` rescue) | `And`-only η rescue on a stuck proof major | OA (docstring: "accept-superset") | `Core.lean:845-892`; `Cached/CoreC.lean:638`; `CoreFast.lean:721`; `CoreFinal.lean:949` [checked `Core.lean:850`] | rejects: `to_cnstr_when_structure` returns at once on a proposition (`inductive.h:70-71`) [checked] | XS to remove, but it costs completeness on theorem majors, which are opaque in IxCK | name for 0.5 (or remove). **Do not** take #669 itself (lean4#16595, past v4.34.1) |
| S7 | #677/#678 | Géran fallback makes some level comparisons complete within a budget | OA (complete comparison is lean4#15198, v4.38) | `Level.lean:438-445`; `LevelGeran.lean` | rejects e.g. `u+1 ≤ max (imax (u+1) u) 1` (DESIGN 129555-129557) [estimate that IxCK accepts it] | — | name for 0.5 (now only in `NOTICE`) |
| S8 | #519 `2db5b8afd` | no `Nat` size bound; only the 2^24 `pow` exponent cap | OA, resource: a literal over 128 MiB is accepted | `CoreDefs.lean:810-846` [checked]; `X86/Checker.lean:635,647` | refuses (`type_checker.cpp:33-36, 296-301`) [checked] | S | name for 0.5; take the refusal after (rotation) |
| S9 | R26 F (upstream keeps it on purpose, DESIGN 79476-79482) | large eliminator on a `Sort u` one-constructor family | OA | `NativeInstall.lean:587-590` | per-field rule, `inductive.cpp:522-580` (PLAN W9) | — | name for 0.5 (E1 item 9) |
| S10 | R26 D, #645 | self-referential rule on the modeled route | OA, loops | `Modeled.lean:68-152` | rejects | (a) | name for 0.5 (E1 item 10) unless (a) lands first |
| S11 | UNITCAPS F-A analogue | modeled route grants η and unit-like when `_model.eta`/`_model.unitlike` records are present, with no `!is_rec` gate; in IxVM-C those come from prover advice | OA, loop risk | `Modeled.lean:601, 653, 727-736` | rejects | one line `!isRec`, or (a) [estimate] | with (a); if (a) slips, take the one-line gate for 0.5 |
| S12 | (found by reading, no upstream commit) | the circuit's K path does not head-normalise when the K rescue fails; the spec does | C, F: IxVM-C can be stricter than `ixck` | `CoreFinal.lean:710-724` vs `Core.lean:961-970` [checked] | Lean also whnf's | S | one fixture for 0.5; fix after |
| S13 | PROJREJ `12a21336b` | table-less `.proj` declines; Lean rejects | exit class only | `Core.lean:2060-2064`; `CoreC.lean:2484-2486` | rejects | S | after; comes with (b) on upstream's base |
| S14 | SMALLFIX `08dcb0e89` | level fuel exhaustion gives an internal error (exit 3) | exit class | `Core.lean:324-327` | no fuel | XS | after |
| S15 | FUELFIX `aa7921009` (c03d) | fixed positivity fuel of 1024 binders | C | `SumInstall.lean:186`; `NativeFast.lean:1368` | accepts | XS | after |
| S16 | #353 `a4d935784` | no `eagerReduce` mode | C (v4.34.1 has it: `type_checker.cpp:168-180`) [checked; IxCK grep: 0] | — | — | M; +1.14 % upstream | after |
| S17 | #598, #547 | `Nat` literal hash is the low 64 bits | R (host memo collisions; `==` confirms every hit). Pathological case 1183 G vs 3.0 G | `Expr.lean:444, 741` | — | S, in pure Lean (no vendored C) | after |
| S18 | #636 `9de5e511d` | quot record off its pin declines | exit class | `Checker.lean:459-465` | rejects | XS | optional |
| S19 | #365 | input names printed verbatim on stderr (terminal or CI injection) | frontend | `Name.lean:101-108` | — | S | after, if `ixck` prints input names |

Upstream changes that follow **lean4 master past v4.34.1**, or **accept more than every Lean**.
Do not take any of them:
- #658 (proof major never whnf'd; v4.37, lean4#15371). IxCK equals v4.34.1 (`Core.lean:967`).
  `acc_major_reduce` going 0→1 is upstream getting **stricter** than v4.34.1, not a fix.
- #334 (K major never reduced).
- #515 wider unit-likeness: a superset of every Lean, since lean4#15372 was reverted.
- #632 recursor η (lean4#15374).
- #630 feature flags and lifted `Quot` (lean4#15023).
- #669.
- #342 R2: rescue before whnf (lean4#15351) and opaque theorems (lean4#14896).
- #656-#667 byte-array and UTF-8 literals (lean4#16917).
- #677/#678 complete levels.
- #333, which is part of decided (b): v4.34.1 runs `whnf_core` (cheap projections) and
  `quick_is_def_eq` before `is_def_eq_proof_irrel` (`type_checker.cpp:1194-1202`) [checked].
  So (b)'s #333 component is a resource superset (upstream's `omega_demo2`) that must be named
  (item 5 vii).

### 1.3 What decided item (a) depends on

| Fix | Commit | In `7efab414`? |
|---|---|---|
| monomorphic large eliminator, `0 = 1` | `2ee12c467` | yes |
| `check_uniform_ind_occs` | `8dc0dec36`, `7719207bf` | yes, but on the ζ-reduced type: `uh_let_erase_*` still accepted until `b863c500f` (10-12) |
| raw `is_rec` gate for η and unit-like | `fb4726f39` | yes |
| outside major must mention a member (`is_nested`) | `0fbc4de3c` | yes |
| **stream recursor rules compared at all** (`genrec_rules_garbage`, `mutual_rec_rules_swapped`, `corner_rec_alien_rule` and 10 more: Lean 1, upstream 0 at `7efab414`) | #386 `09eedfe83` (11-03), #431 `8b78b0be1`, #645 `45f6fadd0` (12-03) | **no**. Port by hand, and compare syntactically, because upstream's comparison up to defeq still accepts six β-redex rule fixtures (Lean 1) |
| `all` lists required and validated | #640 `b39985264` | no; NDJSON only |
| supersets kept at HEAD, to name or narrow | `corner_checkdel_d_anc_bad` (`af685ccd1`), `corner_recpos_{merge_defeq,perm_names,split_copy}`, `corner_nestind_k53_callee_bad` (SEEDDEFEQ `b0f6e82f4`), `nested_aux_clash`, the large eliminator on `Sort u` (charter item 8) | — |

For (b): no follow-up fix to `8afe1815c` landed before 10-08 [measured: `git log` on
`Core`/`CoreC`]. `8afe1815c`'s base differs from IxCK's `3ca9e2fe7` `Core.lean` by PROJREJ,
`a51a3e386`, PUNIT `1bcb0eb0e`, SMALLFIX, DELMOD, CHECKDEL, DMASTER and PRELAND: +411/−1179 lines
over 12 files [measured: `git diff --stat 3ca9e2fe7 fc1faa011`]. PUNIT drops `proofIrrel`'s
`isUnitLikeTy` arm and `DefEq.unitLike` from `Rules/Rel.lean`. `con-leche-port.md` §5 misses
SMALLFIX and that rules change.

For (c): its value to IxCK is performance and the removal of an advice channel, not a soundness
fix (section 1.1).

---

## 2. Performance

The circuit memoises every call through the trace, so upstream's memo, hash, closure and
allocation work is CPU-only for it ("host" below). "Both" means it also cuts circuit steps.
Δ is `init-full` instructions unless another stream is named. All figures are [read] from the
commit or DESIGN record named.

| # | Change | Measured | Applies to | IxCK today | Dep. | Verdicts | Rec. |
|---|---|---|---|---|---|---|---|
| 1 | #342 annotation-free (`a2907eca2`, DESIGN 102890-102906) | −14.95 %; mathlib-prefix −17.55 %; Mathlib wall −16 %, RSS −26 % | both | absent (CF:1866-1881, 1685-1711, 1766) | is (c) | changes | decided |
| 2 | #558 knot as mutual functions (`d15d773fc`) | −9.1 % | host | CoreC has its own specialised direct-call knot (`CoreC.lean:2705-2800`) but writes a `CoreFnsI` per memo miss | — | none | after; `perf stat` `ixck` first |
| 3 | #556 official whnf arms (`bdcd976e5`) | −7.12 %; CFSG −23 % | stuck spine and literal answer: both; memo: host | CF has both (CF:1181-1195, 1676); CoreC lacks them (`CoreC.lean:722`) | — | none | host: after |
| 4 | #550 easy cases skip the memo (DESIGN 118318) | −4.44 % | host | CoreC memoises every input (`CoreC.lean:2496-2508`); CF skips values | — | none | host: after |
| 5 | #592 constructor shortcut (DESIGN 121838) | −3.33 % (R27 said −3.0 %, the phase-1 figure) | both | circuit has its own (CF:218-258, 1808-1834); CoreC only `Bool.true` | — | none (a `false` is a reject: completeness only) | host: after |
| 6 | #576 no (term, memo) pair for a leaf (DESIGN 120265) | −3.19 % (R27 listed it among the "smaller ones") | host | `SubstFast.lean:431-470` builds no pair | — | none | host: after |
| 7 | #585 ι peels the rule's λs (DESIGN 121093) | −2.09 % (`--jobs=8`); grind-ring-5 −5.15 % | both | **partial**: `.never` λs with closed arguments only (`CoreHelpers.lean:102-114, 148-155`); CoreC none | full form needs (c) | none | with (c) |
| 8 | #574 structural equality (DESIGN 120160) | −2.1 % | host | the circuit wraps in `ptr_eq` (`IxCCAiur/IxCCAiur/Main.lean:953-955`) | — | none | after |
| 9 | #583 β peel from the spine array | −1.98 %; app-lam +0.33 %, beta-ladder +0.47 % | host | CF does a bulk substitution on `.never` binders | (c) | none | with (c) |
| 10 | #342 R2 loops without continuation closures (`8a35dcbbb`) | −1.91 % | host | — | — | none | after |
| 11 | #572 whnfCore memo policy (DESIGN 120082) | −1.83 % net; the policy alone +2.69 %, one stream +41.5 % | host | n/a | — | none | after, if ever |
| 12 | #573 static ι facts (DESIGN 120355) | −0.68 %; grind-ring-5 −1.55 % | both | `IndCaps.sortZ` stored; family re-derived per step (CF:74-84) | replaces `slotsNeverFO` under (c) | none | with (c) |
| 13 | #591 one record lookup per ι step (DESIGN 121665) | −0.55 %, lookups −8.9 % (grind-ring-5 −24.3 %) | both | constructor re-found up to 3× (CF:205, 1678, 119); repeats are memoised, so about 2 rows saved per ι step [estimate] | — | none | after |
| 14 | #670 IHs reuse the prefix node | −0.65 % | host | circuit effect unknown | — | none | after |
| 15 | #361 eager memos | grind-ring-5 −30.13 %; init-full −0.07 % | host | free in the circuit | #353 | none | with #353 |
| 16 | #353 `eagerReduce` and the official order | **+1.14 %** | both | absent | — | IxCK less complete than v4.34.1 | after |
| 17 | CHEAPPROJ `8afe1815c` (DESIGN 96122) | **+4.8 %** | both | absent (CF:1240 full whnf) | is (b) | follows v4.34.1 `cheap_proj` | decided; **measured cost increase**: the owner must rule on it under the no-slowdown rule |
| 18 | #330 `b0a170c96` without `65e74db49` | **+3.3 %** | host | `LevelFast.lean:34` same shape | (b) | none | take both (item 6) |
| 19 | #658 proof majors | +0.48 %; grind-ring-5 +1.82 % | both | — | — | past v4.34.1 | do not take |
| 20 | #333 proof irrelevance first | −0.16 % / −0.26 % | both | CF reduces first (CF:1836-1845) | (b) | resource superset vs v4.34.1 | decided; name it |
| 21 | PERFREC, GENREC M3 | c05b 1428.4→69.8 G; nest30 −33 %; init-full −0.2 % | installer | n/a | (a) | per (a) | with (a) |
| 22 | #677/#678 levels | init −0.09 % / −0.03 %; `level_dup_chain` 60.19→0.097 G | both | budgeted Géran | — | superset vs v4.34.1 | owner ruling; after |
| 23 | #520, #496 | −0.39 %, −0.08 % (BvStruct −70 %) | both | present (CF:2016-2045; `SubstFast.lean:432`) | — | none | present |
| 24 | #551 pointer-first equality | −0.18 %; CCK4 −5.9 % | host | top-level `withPtrEq` only (`Name.lean:56`) | — | none | after |
| 25 | #336 exit without freeing the heap | 200-570 s wall on a 105 GB export | host wall | `ixck` returns from `main` (`Ix/Cli/IxckMain.lean:20`) | — | none | after; trivial |
| 26 | #495, #577, #579, #554, #669, #638 | each within ±0.15 % | — | — | — | — | not worth it |

No upstream performance change is a circuit win that needs neither (a) nor (c) and is worth taking
for 0.5. The circuit-relevant ones (#585, #573, #583) ride on (c), and #591 is worth about 2 rows
per ι step [estimate]. CHEAPPROJ (+4.8 %) is the one decided item with a measured cost: under the
no-slowdown rule it needs IxVM-C's own count before it ships. KEEPPROJ in the circuit (item 4) may
offset part of that cost [estimate].

### 2.1 R27's table, verified

| R27 claim | Verdict | Correction |
|---|---|---|
| annotation-free −14.95 % / −17.55 % | correct | its base, 482.54 G, is master on 10-12 (`a2907eca2`), not 10-05 |
| levels neutral; 60.19 → 0.097 G | correct | — |
| cheap projections +4.8 % | correct | — |
| proof irrelevance first, small | correct | −0.16 / −0.26 %. But it is **past** v4.34.1's order (section 1.2) |
| ι lookups and static facts −1 to −3 % | range correct | init-full ≈ −1.2 % (−0.55 −0.68); grind-ring-5 ≈ −3.1 %. The circuit carry-over is overstated (row 13) |
| #592 −3.0 % | wrong | −3.33 % (DESIGN 121838 vs 121747) |
| #576 among the "smaller ones"; #572 and #497 not listed | wrong | −3.19 %, −1.83 %, −1.73 % |
| "10-14 → 10-21, 400 → 381 G, not located" | located | 405.10 G after #353 (DESIGN 106035) → 381.26 G at `672e2e2cb` (DESIGN 106604). The only shipped-code changes in between are #355 (toolchain v4.35.0-rc3 → v4.35.0), #360 (a message) and #356 (proof): a toolchain effect [estimate by elimination] |
| "11-09 → 11-25: 381.8 → 253.4 G" | wrong source | 381.8 G is the `modular` branch (`a273ed7ec`). Master went 373.19 G (#550 base) → 253.90 G by 11-15 (#592): −32 % in six days |
| β-heavy 3× drop from removing the β certificate | unsupported | `--trusted` (which skips certification) fell as much: app-lam 70.86 → 23.44 G (PERF.md at `67f04630d` vs `6d7f0e266`); upstream records no cause |
| IxCK has #585's peel (`CoreHelpers.lean:144-155`) | partly | `.never` λs and closed arguments only; CoreC has none |
| IxCK has #592 (CF:249, 1808-1834) | circuit: correct | absent from CoreC and `Core.lean` |
| "CC predates all of these" | partly wrong | CoreC has its own direct-call knot (`CoreC.lean:2705`) |
| #349 "unsound skip in the old certificate logic" (R27 §2A) | wrong | an S0-prototype bug (section 1.1) |

### 2.2 Reverted, lost or not pursued upstream (do not retry)

| Attempt | Result | Why stopped |
|---|---|---|
| #633 lazy applied projections | −1.35 % | reverted by #637 `5a851da56`: ite-taken-branch 80.8 G became a timeout past 230 s; departs from the official kernel |
| #590 memo-free rule-body walk | −0.63 %, gfci −4.35 % | reverted `3a6545156`: a DAG blow-up (4,464 nodes become 38.8 M as a tree) |
| #575 open-addressing memo | +1.51 %, cbv_aes +5.43 % | lost |
| #587 proof erasure | ceiling 0.6-1.8 % | breaks 9-28 Init theorems |
| #586/#311 relevance shortcut | −0.03 % | not worth it |
| #588 minor's β fused into ι | loses memo hits; the variant keeping the key gives −0.1 to −0.2 % | not landed |
| #589 memo-free walks on loose-bvar trees | init-prelude +1.9 % | superseded by #590 |
| #584 | two of three prototypes | only "open" landed, as #585 |
| #366 primitive recursion as recursors | −3.0 %, but up to +105 % on adversarial streams | not pursued |
| #367 boosted native evaluation | — | parked: accepts beyond the official kernel |
| #549 P4 O(1) literal hash | no-parse variant +18 % on ck318 | rejected for robustness |
| FUSELOOP | +6.4 % on c05b | reverted (UNFUSE `8d9e53f14`) |
| #329 PRESIZE | no gain | not landed |
| #638 vendored C hash | +0.65 % | adds a C trust item |
| #361 first version | +0.75 % | a hoisted closure; redone |
| #677 first version with Lean's imax split | Init out of memory | rewritten as `imax (max u v) w` |
| #678 canonical stage alone | Std +1.49 % | needed the cheap stage in front |

---

## 3. Process and gates

### 3.1 Table

| Upstream (path, commit) | Ix today (path) | Gap | Rec. |
|---|---|---|---|
| Statement lock: `ConLeche/Challenge.lean` (#627 `0d2ca8012`), `comparator.json` (15 names, `enable_nanoda`), `tests/challenge.sh:43-71`, `scripts/selfcheck.sh` (#628) | `Audit/Roots.lean:1005-1210` `#guard_msgs` on statement text; `*Audit.lean` statement locks; `CheckClaimTheorems` hypotheses only | text-level only; no spec-only closure fence | **0.5** (item 7) |
| `IsModelTests.lean`, `Accepts.lean` (bytes-level no-`False`) | `Tests/Ix/Kernel/ModelLaws.lean`; `CheckNonVacuityWitnesses` (premise side) | no byte-level no-`False`; no `no_model` over the input | **0.5** (item 9) |
| Malformed is not empty: #650/#651, `DESIGN.md:128079-128140`; enforced by statement form and fixtures, not by a mechanical gate | host clean by reading; IxVM-C S1 open; rule unwritten | IxVM-C plus the rule | **0.5** (item 8) |
| `tests/arena.sh`, `e2e-expected.txt`: 699 fixture rows plus 18 compare rows, 351 comment lines naming official's verdict [measured] | `Tests/Ix/Kernel/Arena.lean`, `Tests/Ix/IxVM/MustReject.lean`, `Scripts/CheckIxckDifferential.lean` (4 sources, all Lean accepts); `ConLecheCases.lean` not in CI | no battery of Lean rejects | **0.5**, report-only (item 10) |
| OVERVIEW §14 departures index (#593 `600d3b583`) | `docs/claims.md:188-205` | 6-7 unnamed supersets (item 5) | **0.5** |
| `tests/no-local-paths.sh` | none; real hits in tracked files | — | **0.5** (item 11) |
| Charter items 7 and 9; upstream `CLAUDE.md` fixture rule | AGENTS.md §2 partial | Lean-citation rule | **0.5** (item 12) |
| `tests/plain-reach.sh` + `plain-reach-allow.txt` (#497 `81da36da6`; 590 named entries, each with a reason) | `Audit/Roots.lean:756-985` freezes **counts** of the runtime closure | names, and the spec/shipped split | after; about 150 lines [estimate] |
| `tests/pindump.sh` (regenerate and diff) | `CheckClaimTheorems` regenerates `claim-binders.md`; IxCC `check-trusted-externs` | freshness of the role table, prelude and closure manifests not verified | after; 0.5 for any data the trusted path reads [estimate] |
| `OleanCompare.lean`, `olean-compare.sh` (differential against Lean's loader) | `Ix/LeanExport/Compare.lean` (export vs native compile, content-exact); CI runs not verified | coverage | after; name it "tested, not proved" |
| `binary-link.sh` (no `initialize_Lean*`) | none | hygiene | after; tiny |
| `layering.sh`, `trust-surface.sh`, `Axioms.lean` | `Tests/Ix/Kernel/{Layering,TrustSurface,Axioms}.lean` (derived from upstream) | add a fence for the challenge closure, with item 7 | with item 7 |
| `quote-gate.sh`, `overview-links.sh`, `shake.sh`, `formalization.yaml` | not needed (0 `lean` quotes and 2 line anchors in Ix docs [measured]) | — | do not take |

### 3.2 Upstream fixtures and `Ix.LeanExport`

Counts:
- 683 plain `.ndjson` plus 44 `.ndjson.gz` [measured: `ls`; checked];
- 62 `scripts/mk_*` forgers, 61 `.py` and 1 `.sh`;
- forged fixtures: 129 by structure (lower bound) to about 310 named by a forger, 401 at most
  [estimate; list in `pg_forged.txt`].

D11's 393/280/40/4 split counts the 717 verdict rows (699 fixtures plus 18 compare rows), not
fixtures.

No measurement existed: `FixtureImport.lean` was never run (`E1-experiments.md:468`). The gates
reviewer emulated `Ix/LeanExport.lean:285-500` rule for rule in `pg_scan.py` (run with
`python3 -I`, 9 s) [measured by emulation, not by running the importer]. Of the 683 plain files:

| Class | Count | In scope for v4.34.1? |
|---|---|---|
| load as written | **509** (307 accept, 162 reject, 12 decline, 28 compare-only) | yes, modulo name collisions with `Nat`, `Eq`, `List`, `Quot` and name-only forgeries Ixon erases |
| indices out of sequence (forger appends) | 100 (includes `corner_rule_selfref`) | yes, after a test-side renumbering; the shipped reader should not change |
| minimal or foreign `meta` | 19 (includes `mutual_rec_motive_redex`) | yes, after a meta patch |
| feature flags (`ind_flags_*`) | 28 | no: Lean master |
| format 3.2.0 (byte-array and string literals) | 13 | no: past v4.34.1 |
| scanner or malformed tests | 12 | correct refusals |
| uncertain (UTF-8 / surrogate names) | 2 | malformed either way |

So about 628 of the 683 are in scope [estimate]. The families behind section 1.2 all load:
`restrict_*` 44/44, `uh_*` 9/9, `corner_*` 101 (29 more need renumbering), `nested_*` 39.

Separately: `ConLecheCases.lean` fed no upstream fixture directly. Every case was rebuilt by hand
(`E1-logs/cl2.log`).

---

## 4. Classification summary and interactions

- **Take for 0.5:** items 1-12 of section 0.
- **Take after 0.5:**
  - soundness rows S5 (syntactic recursor comparison), S12 (fix), S13-S17, S19;
  - host performance rows 2-11, 13-14, 24-25;
  - plain-reach and pindump-style freshness, `binary-link`, the olean-compare analogue;
  - the `Nat` size refusal (S8).
- **Do not take:**
  - #658, #334, #515, #632, #630, #669, the #342 R2 rescue order, the #656-#667 literal formats;
  - #677/#678 without an owner ruling;
  - #633, #590, #575, #587, #586, #366, #367, FUSELOOP (lost or reverted);
  - #362/#363 (IxCK's reserved projection names are stricter: completeness only);
  - #462 and #364 (pin design; IxCK uses roles).

Interactions:
- Item 1 duplicates part of (a). Do it once, in a form that reads the declared type before ζ, and
  have (a) reuse it rather than port `nestUniform` on the reduced type.
- Item 2 changes the same capability record as (a)'s `blockCapsAt`. If (a) lands in 0.5, take the
  gate there and drop the native-route second pass with the native route.
- Item 4 is a prerequisite of (b) in the circuit, and (b)'s +4.8 % needs its own IxVM-C count.
- (b) brings #333, a resource superset that item 5 must name. It also needs `65e74db49` (item 6)
  and the PUNIT rules change (section 1.3).
- (a) needs #386/#431/#645 forward-ported with a **syntactic** comparison. Upstream's comparison
  up to defeq is the S5 superset at a larger scale, and that conflicts with port 2's statement over
  the input.
- (c) is not a soundness prerequisite. Its circuit gains carry #585, #573 and #583.
- Item 10's battery supplies the fixtures for items 1-3, 5 and S12. Run them through `ixck` and
  IxVM-C `verify` before relying on the by-reading verdicts here.

---

## 5. Coverage

Log: 5,040 commits, of which 937 are merges and 4,103 non-merges. The non-merges are classified by
the paths they touch [measured: `git log --name-only`, `exec_areas.txt`]:
- 712 touch executed code;
- 2,155 touch proofs only;
- 519 touch docs only;
- 386 touch the whitepaper only;
- 284 touch tests only;
- 47 other.

| Range or path | How covered |
|---|---|
| all 5,040 subjects and bodies | keyword-grepped twice: soundness terms (`kw2.txt`, 191 hits, all subjects read) and figures (792 hit lines read by the performance reviewer) |
| 437 first-parent titles | all read |
| the 272 commits touching core kernel files (non-inductive `Kernel/`) | all subjects read by the coordinator; relevant hunks read for KEEPPROJ, PROJREJ, `25bdffa30` (proof-motivated `Bool` pin; N/A to roles), `8afe1815c`'s base |
| 168 fixture verdict changes (`e2e-expected.txt`, `arena-expected.txt`) | all examined |
| 2026-09-21..10-07 (2,294 commits) | subjects and bodies grepped. 10 bodies and diffs read in full or in hunks. The ~1,960 `uniform-inds` lane commits (NESTIND, GENREC, HOLE2, …) were grepped only, never diffed. Whitepaper commits: subjects only |
| 2026-10-08..11-07 (1,110) | grepped. 16 bodies read in full: the #338-#350 counterexamples, `e74d32ad8`, `b863c500f`, `7719207bf` |
| 2026-11-07..12-16 (1,726) | grepped. 29 bodies read in full; all 106 first-parent titles |
| DESIGN.md 79,200-129,719 (post-fork, 50,324 added lines) | fully keyword-grepped. Read in full in about 70 sub-ranges listed in the reviewers' notes, chiefly: 79203-79499; 91429-96719 (figure lines); 100700-106200; 106536-107760; 113701-113790; 116473-121870; 124170-126900; 128079-129600. Not read beyond the grep: most of the uniform-inds charter body (79499-91401), the #329 parallel records (96719-100456), the #440-#501 modular and `.olean` records, most #431/#480 detail |
| OVERVIEW.md | §9 and §14 read fully; §1-§8 not |
| SetTheory, SetModel, bridge | `SetTheory/Core.lean` diffed (unchanged); `SetTheory/` subjects; `bridge/` log. Proof files not read |
| PERF.md | at `ae0c0c4e`, `67f04630d`, `6d7f0e266`, HEAD. `perf-data/` listed, not read |

Not read:
- the source diffs of the 2,155 proof-only commits;
- most of the core diffs beyond the hunks named;
- the whitepaper;
- `REFERENCES.md`;
- upstream issues.

Nothing was run on IxCK. The verdicts in section 1.2 are by reading, and these fixtures would
settle them: `restrict_a27`, `uh_root_erase_nonunif`, `uh_let_erase_type`,
`ind_defhead_param_bad`, `stored_type_dom_redex`, `mutual_rec_motive_redex`, `iff_rec_opaque`,
`level_complete_equiv`, `proj_stuck_struct`, a `Const Nat T` η twin, and a K-major that whnf's to
`Eq.refl` only after the rescue fails.
