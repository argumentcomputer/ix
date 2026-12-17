# R27: con-leche performance work since the fork, judged for IxCK, IxVM-C and `ixck`

Read-only review. Upstream: `/home/sam/repos/clones/lean/con-leche`, HEAD `e3f386afa`
(2026-12-16). I did not fetch it, as the brief required. Fork point: `ae0c0c4e` (2026-09-21),
plus seven files taken at `3ca9e2fe7` (2026-09-30), as `IxCK/Kernel/NOTICE` records.
Ix tree: `/home/sam/repos/ix.e2e-soundness`, HEAD `29e4825e0`. Nothing was built, run or
measured. Every Ix figure below is my estimate unless it is quoted from upstream.

**What I read.** All of upstream's `PERF.md` and `perf-data/` (`meta.txt`, `table.tsv`,
`parallel.tsv`). `PERF.md` at the fork (`git show ae0c0c4e:PERF.md`) and at `67f04630d` and
`6d7f0e266`. The first-parent log `ae0c0c4e..HEAD` (437 commits). `DESIGN.md` is 129,719
lines: I read its headings and the records named below (#333, #342 S4-LAND, R2 and L10–L18,
#341, #344, #347, #353, #361, CHEAPPROJ, GENREC M3, DELMOD, and the #495–#678 performance
records). I also read upstream `ConLeche/Kernel/Core.lean:1560-1660` (lazy delta),
`Cached/StateC.lean` (the memos), `Kernel/PropWhen.lean` and `Kernel/Expr.lean:426`.

On the Ix side: `IxCK/Kernel/Checker/CoreFinal.lean` (the circuit's core, about 60 % of it),
`CoreHelpers.lean`, `Env/FinalEnv.lean`, `Level.lean:277-450`, `LevelGeran.lean`,
`Cached/StateC.lean:138-165`, and the call sites in `IxCCAiur/IxVM/ClaimVerify.lean`. From
IxVM-A I skimmed `KernelDefEq.lean`, `KernelWhnf.lean:1-300`, `KernelInfer.lean:80-140` and
`Ingress.lean:26-160`.

**What I did not read.** `OVERVIEW.md`, the whitepaper, any upstream or IxCK proof file
(`Verify/*`, `Model/*`), most of `DESIGN.md`, IxCK `Cached/CoreC.lean` in detail, and
IxVM-A's `KernelCheck`/`KernelModeled`. The semantics of `8afe1815c` are left to the sibling
agent.

---

## 1. What upstream measures and its headline numbers

**Method** (`PERF.md`, `perf-data/meta.txt`):
- metric: `perf stat -e instructions:u`, one run per cell, con-leche at `--jobs=1`;
- baseline: the official Lean v4.33.0 kernel (lean-kernel-arena `checkers/official-v4.33.0`);
- input: the same `lean4export` NDJSON streams for both checkers.

**Workloads:**
- six arena streams: `let-ladder`, `beta-ladder`, `init-prelude`, `grind-ring-5`, `app-lam`,
  and `init-full` (all of `Init`, 57,977 records);
- `mathlib-full`: all of Mathlib at mathlib4 `6f1ef4e5`, 691,203 records, a 6.07 GB stream.

Records also use `mathlib-prefix` (the cone of `Mathlib.Order.Filter.Basic`), CFSG modules and
the openai/math sets. Std appears only in #677/#678.

**Current figures** (con-leche `cfa7cd1df`, measured 2026-11-25, `PERF.md`), quoted exactly:

| stream | official v4.33.0 | con-leche | ratio |
|---|---|---|---|
| `let-ladder` | 6.13 G | 2.56 G | 0.42× |
| `beta-ladder` | 10.13 G | 4.94 G | 0.49× |
| `init-prelude` | 2.21 G | 1.11 G | 0.50× |
| `grind-ring-5` | 13.42 G | 8.65 G | 0.64× |
| `app-lam` | 29.41 G | 22.09 G | 0.75× |
| `init-full` | 439.85 G | 253.37 G | 0.58× |
| `mathlib-full` | 10.26 T | 5.06 T | 0.49× |

Other current figures:
- All of Mathlib: wall time 32.6 min (official) against 7.4 min (con-leche `--jobs=1`); peak
  RSS 11.41 GiB against 4.29 GiB.
- With more workers: 70.6 s at `--jobs=8`.
- Parsing costs the official run "about 306 instructions per input byte". Without its parse,
  con-leche is 0.76× on `init-full` and 0.60× on `mathlib-full`.

**At the fork** (`ae0c0c4e:PERF.md`, measured at `403a4152`, 2026-09-20, `--verified`):

| stream | at the fork | ratio to official | now |
|---|---|---|---|
| `init-full` | 453.96 G | 1.03× | 253.37 G |
| `mathlib-full` | 8.10 T | 0.79× | 5.06 T |
| `app-lam` | 70.66 G | 2.40× | 22.09 G |
| `beta-ladder` | 13.93 G | 1.38× | 4.94 G |
| `grind-ring-5` | 17.41 G | 1.30× | 8.65 G |

Since the fork, by my arithmetic: `init-full` −44 %, Mathlib −37.5 %, and the β-heavy streams
about 3× faster. The Lean toolchain moved from 4.33 to 4.36 over the same period, so not every
point is algorithmic.

**Where the gain came from**, reconstructed from the records (my attribution, not a single
upstream table):

| period | `init-full` | main cause | upstream record |
|---|---|---|---|
| 10-05 → 10-13 | 482.54 → 410.38 G (−14.95 %); mathlib-prefix 679.02 → 559.88 G (−17.55 %) | #342, the annotation-free checker | "S4-LAND" table |
| 10-13 → 10-13 | 408.34 → 400.55 G (−1.91 %) | #342 R2: loops without continuation closures | #342 R2 |
| 10-14 → 10-21 | 400 → about 381 G | not located | — |
| 11-09 → 11-25 | 381.8 → 253.4 G (about −34 %) | a run of per-step cost tasks, below | individual records |

The per-step cost tasks of the last period:
- #550 easy cases skip the memo: −4.44 %;
- #558 the cached knot as mutually recursive functions: −9.1 %;
- #556 the official `whnf` arms: −7.13 %, and CFSG −23 %;
- #574 structural equality in the official formulation: −2.1 %;
- #583 the β peel substitutes from the spine array: −1.98 %;
- #585 the ι step peels the rule's λs: −2.09 %;
- #592 the constructor shortcut: −3.0 %;
- smaller ones: #573, #591, #551, #576 and #670.

Upstream does not record the β-heavy streams' 3× drop separately. It falls between the 10-05
and 10-13 `PERF.md` tables, which bracket #342 and a few small tasks. The β certificate's
removal is the consistent explanation (my inference).

**How upstream keeps fast paths proved.** There is one specification tier, the plain `Kernel/*`
(fuel-free since 2026-11-28, `partial_fixpoint`). The shipped binary runs the cached tier
(`Cached/*`, #497/#498). Each cached function is proved to simulate the specification ("the
cached simulation (Theorem 1)", #356, by `vcgen`/`grind`). `tests/plain-reach-allow.txt` lists
the plain functions the binary may still reach.

A performance change lands only with its proofs repaired: every record above ends "no sorry,
no new axiom". Changes that would need a weaker statement were refused or reverted:
- #633, lazily compared applied projections, was reverted by #637 to stay with the official
  kernel;
- #590 was reverted (`3a6545156`);
- #575 (open-addressing memos), #587 (proof erasure) and #586/#311 (the relevance shortcut)
  were measured and not landed.

Upstream's own declared departures from the official kernel are indexed in OVERVIEW §14
(#593); I did not read it.

---

## 2. Upstream optimisations, with the Ix verdict

Abbreviations:
- **CF** = `IxCK/Kernel/Checker/CoreFinal.lean`, the code IxVM-C compiles, called from
  `ClaimVerify.lean:6905` through `FinalCheck.lean:626`;
- **CC** = IxCK's cached tier (`Cached/*`), which native `ixck` runs through
  `Admission.lean:270`.

"Steps" means executed kernel calls and memory operations in the circuit.

### A. The annotation-free checker (#340, #343, #344, #347, #349, #350, #342)

**Upstream.** Binders no longer carry `PropWhen` (upstream `Kernel/Expr.lean:426`: `lam
(type body)`, `forallE (type body)`). Four things went:
- the β certificate gate (`Core.lean:1033`, "uniform β, no certificate");
- the inference honesty checks on λ and ∀;
- the ι slot certificates: #347 lists which can go, and the F1–F3 records;
- the η datum comparison.

The model now reads the regime off the values (`piV`/`lamV`, #344). `PropWhen` survives only
as the reading of an inductive's sort.

Effect: `init-full` −14.95 %, mathlib-prefix −17.55 %, check wall time −16 % and peak RSS
−26 % on Mathlib (S4-LAND). Fully proved: the value-read model, about 40 lanes. Note that #349
found an unsound skip in the old certificate logic ("`Eq` casts fired with no certificate ...
11 redexes on init-full").

**IxCK has the pre-fork design throughout:**
- the β gate: CF:1866-1881 runs `inferIOFinal` and `defeqFinal` on every argument of a
  non-`.never` λ; also `CoreHelpers.lean:134-142`;
- the ι slot certificates: CF:1685-1711, and at projection firing CF:1271-1279;
- the η datum comparison: CF:1766;
- the honesty checks on every λ and ∀ in inference. The fallback is an extra `inferIOFinal`
  plus `whnfFinal` per λ (CF:2154-2175, ∀ at CF:2130), repeated in the io and telescope
  variants (CF:1972-2050);
- the annotate pass: CF:2348-2519, run on every value. It also expands `let` eagerly by
  substitution (CF:2487), because `whnfCoreFinal` rejects `letE` (CF:1161);
- the `preAnnotated` flag (CF:2364), which lets wire binder data through unchanged;
- binder-data sections on the wire, which add BLAKE3 compressions per record
  (`Benchmarks/BinderDataStats.lean`).

IxVM-A has the same machinery: `KernelWhnf.lean:43-110` `peel_beta_cert`, `KernelInfer.lean:97-107`
`lam_datum_ok` and `forall_datum_ok`. So removing it would speed up both backends.

**Verdict for the circuit.** This cuts steps, not just constant factors. Each gated β, each
certified ι slot and each λ honesty fallback is a whole sub-derivation (an inference plus a
definitional-equality check) that becomes trace rows. The circuit share is probably larger than
the CPU share (my estimate). Nothing here relies on mutable state.

**Proof cost:** very high. It replaces the model's reading of binders, upstream's `Model/` and
`Rules/` from about `a0f1865af` (2026-10-13). It is a re-sync of large parts of the proof
rather than a patch.

**W1 interaction:**
- it removes the pre-annotation advice channel, PLAN O3/O4 and finding 11 (roots arrive
  pre-annotated, so the `.proj` elaboration never runs) at the root;
- the core must then take `letE` (lazy ζ, as upstream and IxVM-A do) and `.proj` elaboration
  moves into inference;
- best decided before W1's proof steps (P1–P6), because both rewrite the same proofs.

### B. Cheap projections and `is_def_eq_core` restructured (`8afe1815c`, CHEAPPROJ, 2026-10-03)

**Upstream.** `whnfCore` gains a `cheap_proj` mode; definitional equality runs it on entry and
after each δ step; `tryUnfoldProjApp` and the proj/proj comparison `lazyDeltaProjReduction` are
added. Effect: "Init export: +4.8 % instructions". The two fixtures `proj_cheap_struct`
(`S` is Θ(2^17) to evaluate) and `proj_lazy_struct` went from exit 3 to "accept in
milliseconds".

**IxCK** reduces a projection's scrutinee with full `whnfFinal` (CF:1240) and has no
projection-application step in lazy δ (CF:1098-1144).

**Verdict.** A tail-risk fix: an exponential blow-up becomes linear on the affected
declarations, and average steps rise by a few percent (my estimate, from the +4.8 %). Proof
cost is medium; upstream's version touched "inversions, bridges, depth invariance, cached
simulation". Its semantics are the sibling agent's.

**W1 interaction:** W1 S5 turns `.proj` into projection-function applications.
`tryUnfoldProjApp` is exactly the rule for those, so it should come with S5.

### C. Level comparison: complete and without fuel (#677 `65745f482`, #678 `e3f386afa`)

**Upstream.**
- #677: a guarded normal form as a list of pieces, `leq_iff`/`isEquiv_iff`, about 280 proof
  lines. It deleted the `simplify`/`leqCore` cascade, the level fuel and the `lsimpC` memo.
- #678: a cheap stage `flat` (a sorted list of offset bases), then a canonical
  `Std.ExtHashMap` normal form with a per-node memo. Verify/Level grew from 485 to 1,698
  lines.

Measured effect:
- realistic streams are flat: Init −0.03 %, Std +0.61 %, Mathlib +0.01 %;
- pathological fixtures: `level_dup_chain` 60.19 G → 0.097 G, `level_dag_tower`
  2.053 G → 0.197 G;
- the first #677 version, which split `imax u (imax v w)` the way upstream Lean does, ran
  out of memory on Init; the rewrite `imax (max u v) w` keeps it linear.

**IxCK** keeps four `simplify` copies (`Level.lean:277-402`), and `leqCore` with fuel, its
memoised twins and a `none` result (`Level.lean:415`, `547`, `741`). Beyond a budget it answers
`false` (`Level.lean:445`, `LevelGeran.lean:133`). The circuit calls `isEquivListPure fuel`
(`LevelFast.lean:290`, CF:1114).

**Verdict.**
- Steps: small on average; removes the blow-ups.
- Code: deletes duplicates (one total `Bool` function instead of five or more copies and the
  `Option` paths).
- For the circuit, port #677's list form plus #678's `flat` stage. Skip the hash-map
  canonical form: memoised calls already give the per-node sharing, and a hash map does not
  fit the circuit cheaply.
- **More permissive than Lean:** upstream itself states that v4.37's level comparison is
  incomplete and v4.38's (lean4#15198) is complete. Ix pins v4.34.1, so a complete comparison
  accepts level equalities Ix's Lean kernel rejects. IxCK's Geran fallback already does this
  within its budget. The owner should rule on it under AGENTS.md §2, rule 4.

### D. Generated recursors and no modeller (DELMOD `4b5310049`, GENREC M3, #386/#410/#431)

**Upstream.**
- All blocks, nested ones included, go through one uniform fixpoint route.
- The modeller and the projection rewrite were deleted (−36k lines).
- Recursors are generated, and stored ones are compared with the generated ones up to
  definitional equality.

Measured effect:
- DELMOD: `init-full` 420.35 → 420.32 G, unchanged;
- GENREC: `complete_c05b_nest30_pi1000` 69.43 → 46.48 G (−33 %), `init-full` −0.2 %;
- #431: +0.01 %.

**IxCK/W1.** Model checking stays (`NativeFast.lean:2052` `checkModeledFO`). W1 deletes
recursor synthesis and supplies recursors and models as prover advice.

**Verdict.**
- Steps: small on Init, large on nested-heavy blocks.
- It would remove the model advice, the modeled checker variant, the projection rewrite and
  the universe remap: the largest soundness simplification on this list.
- Proof cost is extreme: upstream's nested arm took the NESTPLAN lanes, weeks of work. Out of
  scope for 0.5, but W1 should not close this door.

### E. Proof irrelevance before reduction (#333), proof majors not reduced (#658), K majors never reduced (#334)

**Upstream.** Proof irrelevance is tried before any `whnfCore`. Effect: `init-full` −0.16 %,
mathlib-prefix −0.26 %. #658 costs +0.48 %. Their real value is termination on proofs with no
normal form.

**IxCK.** CF:1836-1845 runs `whnfCoreFinal` on both sides before `propIrrelFinal` (CF:1037).
CF:1033 does try `proofFastPairFinal` (`FinalEnv.lean:457`) first, but that is syntactic only.

**Verdict.** Steps: small on average, removes a tail. The proof cost is moderate.

**More permissive than Lean, in the resource sense:** upstream calls `omega_demo2` "a
deliberate accept-superset". Official overflows its recursion there, so this is a resource
difference, not a logical one.

### F. `eagerReduce` and the official reduction order (#353), eager memos (#361)

**Upstream.**
- #353: arguments are reduced last to first, and `eagerReduce` gets its official meaning.
  Cost: `init-full` +1.14 %.
- #361: `grind-ring-5` 22.696 → 15.857 G (−30.13 %).
- Net on `grind-ring-5` against before #353: 16.67 → 15.86 G.
- #353 also made openai/math declarations that had hit fuel or memory limits accept.

**IxCK** has no `eagerReduce` handling (grep finds none under `IxCK/Kernel`).

**Verdict.** It matters for `decide`/`grind` certificates. In the circuit, memoised calls give
#361's memos for free. The direction of the step change is uncertain; measure it (F1 below).

### G. ι-step micro-work

| task | change | upstream effect |
|---|---|---|
| #573 | static ι facts stored at install | `init-full` −0.68 %, `grind-ring-5` −1.55 % |
| #591 | each record looked up once per ι step | −0.55 %; record lookups −8.9 % |
| #670 | induction hypotheses reuse the redex's prefix node | `init-full` −0.65 % |
| #585 | the ι step peels the rule's λs | `init-full` −2.09 %, `grind-ring-5` −5.15 % |
| #577 | ι on array spines | `init-full` −0.10 % |

**IxCK** already has #585's peel (`CoreHelpers.lean:144-155` `iotaApplyRhsFO`). In the
circuit each `finalFind?` (`FinalEnv.lean:220`) is a trie walk, so #591's halving of lookups
removes steps directly. Memo hits still cost a lookup row each.

### H. Per-step cost (#550, #556, #558, #572, #574, #551, #576, #634/#638)

These are mostly CPU costs: memo traffic, closures, hashing. The circuit already covers most of
them in other forms:
- CF already filters easy cases before calling (`classifyWhnfKind`, `exprNeedsWhnfCoreFO`,
  the literal answer at CF:1676);
- the IxCC compiler adds the pointer-first equality of #551/#574: it wraps reflexive
  equality functions in `ptr_eq` (`IxCCAiur/IxCCAiur/Main.lean:953-955`). `ptr_eq`'s false
  negatives fall back to the structural walk, so they are safe;
- #558's knot is already first-order mutual recursion in CF.

For native `ixck`, CC predates all of these. Upstream's measured total is about −34 % on
`init-full` (my arithmetic). Moderate proof cost (cached-simulation lemmas). They help `ixck`
only.

### I. Already in IxCK, or not worth porting

| item | status |
|---|---|
| constructor shortcut (#592) | IxCK has its own version on both sides: CF:249, CF:1808-1834 |
| binder-telescope congruence (#520) | present: CF:2016 `defeqTeleFinal` |
| loose-bvar cutoff (#496) | pre-fork, present: `bvarBoundFO` |
| projection bodies by one substitution (#495) | install-time: WideP −16.4 %, `init-full` −0.04 %. Use the idea when W1 S5 builds projection functions |
| `And` rescue removed (#669) | +0.02 %, perf-neutral; would delete CF:186-200 |
| reverted or not landed | #633 (lazy applied projections, −1.35 %, reverted by #637), #590, #575, #587, #586 |

### Unfolding order and hints

Upstream unfolds by the stored Lean hints, exactly as Lean does (`Core.lean:1566-1640`:
`ReducibilityHint.lt`, with the same-head argument shortcut at equal regular hints). It
computes no heights itself. IxCK does the same (CF:1102-1132). IxVM-A takes hints as advice on
channel 3 (`Ingress.lean:38-41`). Upstream offers no evidence that a checker-computed order
would be faster, so the hint advice channel stays.

---

## 3. IxVM-A against IxVM-C

IxVM-A techniques IxVM-C's compiled IxCK lacks, and the upstream ideas that point the same way:

1. **Lazy ζ in `whnf`** (`KernelWhnf.lean:256-258`), where IxCK expands `let` eagerly in the
   annotate pass. Upstream also has lazy ζ in the core. Port it together with A.
2. **Constants loaded on demand** (`Ingress.lean:88` `get_ci`: hash-checked and memoised per
   address), where IxCK installs whole blocks and walks a trie. Upstream has no analogue: it
   is not content-addressed. #591 (one lookup per ι) and #573 (static facts at install)
   reduce lookups in IxCK's model instead.
3. **Cheap congruence first** (`KernelDefEq.lean:146-196`: same head and levels before
   `whnf`), and a bounded lazy δ (fuel 16), then structural comparison, then a full-`whnf`
   fallback (`KernelDefEq.lean:428-485`). Upstream keeps the official order instead, with
   congruence only at equal regular hints. I would not port IxVM-A's order without
   measurements: a failed congruence attempt costs real argument comparisons.
4. **Native reduction always on.** IxVM-A has it; IxCK gates it behind capabilities
   (`FinalEnv.lean:187-218`). PLAN W1 already decides to keep the seam. Upstream's Nat set
   matches the official one (#519: `Nat.pow` at any exponent, the official maximum Nat
   size).
5. **Memoisation points.** Both lean on the circuit's memoised calls. Upstream's `constValAt`,
   `constTyAt` and `ruleBodyAt` memos (`StateC.lean:273-276`) correspond to a memoised
   `exprInstLevelParamsFO` call at CF:42 and `FinalEnv.lean:285`. That holds only while fuel
   is erased from the memo keys (FuelErase); upstream removed fuel from its specification
   entirely.

The upstream ideas that bring IxVM-C closest to IxVM-A are A, B (both A and C lack them) and
C. Both backends gain from A.

---

## 4. Ranked list for Ix

Effects are my estimates unless quoted. Each "Experiment" is native, needs no proving and no
circuit build, and instruments the Lean function named. Workload: an Init (or Init+Std) shard
run through the CF path. The simplest harness wraps CF's entry points with counters in a
scratch copy of `CoreFinal.lean`.

1. **A. The annotation-free checker.**
   - Circuit: −10 to −30 % of steps typically, up to about 3× on β-heavy terms. Upstream
     CPU: −15 % (Init) and −17.5 % (mathlib-prefix); `app-lam`/`beta-ladder` about 3×.
   - Native: similar to upstream.
   - Proof cost: very high.
   - Removes: the pre-annotation advice, the annotate pass, the binder data on the wire, and
     W1's O3/O4 and finding 11.
   - Risk: high (proof); semantically it follows upstream's proved fragment.
   - Experiment: count the calls under (i) CF:1867's non-`.never` branch,
     (ii) `iotaCertsSpineFinal`'s non-`.never` slots,
     (iii) the honesty fallbacks at CF:2164-2175 and CF:2130, and (iv) `annotateFinal`, as a
     share of all CF calls on Init. That share is an upper bound on the saving.
2. **C. Level comparison.**
   - Steps: about 0 on average; removes pathological blow-ups (upstream: 60.19 G → 0.097 G).
   - Proof cost: low to medium (the #677 form is about 280 lines).
   - Removes: four or more duplicate copies, the fuel and the `none` paths.
   - Flag: more permissive than v4.34.1's Lean kernel.
   - Experiment: histogram, on Init+Std, of which stage decides each
     `Level.isEquivListPure` and `leqCore` call (`==`, the simplify path, Geran, or the budget's
     `false`), plus upstream's `level_dup_chain` shape run through `Level.isEquivListPure`.
3. **B. Cheap projections and `tryUnfoldProjApp`.**
   - Steps: +3 to +5 % on average (upstream +4.8 %); removes exponential cases.
   - Proof cost: medium. Pair it with W1 S5.
   - Experiment: count the `whnfFinal` calls made from CF:1240 and their nested call totals on
     Init; and a port of `proj_cheap_struct` through CF.
4. **E. Proof irrelevance first, no head-normalisation of proof majors.**
   - Steps: −1 to −5 % (my estimate; upstream CPU −0.16 to −0.26 %).
   - Proof cost: medium.
   - Flag: an accept-superset on resource grounds.
   - Experiment: count the `defeqFinal` pairs at CF:1836-1845 whose `whnfCoreFinal` work is
     followed by a `true` from `propIrrelFinal`.
5. **G. ι lookups and static facts.**
   - Steps: −1 to −3 %.
   - Proof cost: low.
   - Experiment: `finalFind?` calls per `iotaRecFinal` on Init.
6. **F. `eagerReduce`.**
   - Steps: unknown sign; a large effect on `decide`/`grind` proofs.
   - Proof cost: medium.
   - Experiment: count `eagerReduce` occurrences in the Init+Std `.ixe`, and the CF calls
     spent on those declarations.
7. **D. Generated recursors, no models.**
   - Steps: large on nested blocks (upstream −33 % on a nested fixture).
   - Proof cost: extreme.
   - Removes: the model advice, `checkModeledFO`, the projection rewrite, the universe remap.
   - Experiment: the share of CF calls made under `checkModeledFO` and model declarations per
     claim.
8. **Lazy ζ in the core** (part of A, but separable).
   - Steps: removes the eager `let` expansion of CF:2457-2488. Upstream's `let-ladder`:
     0.42× official.
   - Experiment: count `annotateFinal`'s `.letE` arm and the `instantiate1FO` nodes it
     produces.
9. **H. Per-step cost in CC.**
   - Native only: about −30 % (upstream cumulative).
   - Proof cost: moderate.
   - Experiment: `perf stat` of `ixck` on Init+Std against `ixck-initstd.json`.
10. **#495-style projection bodies, for W1 S5.**
    - Steps: neutral on Init; −16 % on wide structures.
    - Proof cost: low.
    - Experiment: count the `instantiate` calls when projection functions are built for a
      1000-field structure.

Reverted or not landed upstream: #633, #590, #575, #587, #586 and #671.

More permissive than Lean, in some sense: C (logically, against v4.34.1) and E (on resources
only).
