# D14: scoping the annotation-free checker for IxCK (0.5)

This is a read-only study. Nothing was built, edited, fetched or checked out. The upstream clone is
`/home/sam/repos/clones/lean/con-leche` at `e3f386afa`. IxCK is
`/home/sam/repos/forks/ix-e2e-soundness` at `f92ec802`. "CF" means
`IxCK/Kernel/Checker/CoreFinal.lean` and "FE" means `IxCK/Kernel/Env/FinalEnv.lean`.
Each claim is tagged [read] (file:line or commit), [measured] (with its command) or [estimate].

## Recommendation

**Order and source.** Land (a), the uniform inductive route, and (b), cheap projections,
first, both from upstream `7efab414` (2026-10-04, Lean v4.33.0). That snapshot already
contains `8afe1815c`. Prefer it to `445b9cf4a`: its inductive payload differs from the
last annotated pre-series snapshot `49fee50cf` only by the 645 lines that the v4.35.0-rc3
rename touched.

**Then (c).** Remove the annotations in IxCK by reproducing upstream's #342 series. Use the
diff `49fee50cf..e74d32ad8` (2026-10-11 to 10-13, v4.35.0-rc3) as a reference, not as code to
copy. Stage it as upstream did:
1. model and rules lanes, with the annotated checker unchanged;
2. one switch, in which the model, the λ rule and every core copy change together;
3. deletions;
4. the wire and compile cleanup.

**Size.**
- Executed code: about +2.5k to +5k and −6k to −11k lines.
- Proof: about +55k to +90k and −60k to −95k changed lines across IxCK, IxCCAiur and IxCC.
- IxVM-A is excluded. It has to be frozen, ported (+20k to 60k) or retired, and that is the
  owner's call.
- All of these are [estimate]s. The basis is in §5.

**Why not the other orders.**
- This order (B) carries about 30k lines of rework on the inductive payload, guided by
  upstream's own diff.
- Taking the payload from `e74d32ad8` (C) avoids that rework. But it forces (a) and (c) into
  one landing and needs a backport from v4.35.0-rc3 to v4.34.1.
- Annotations first (A) re-proves about 72k lines of IxCK inductive proof that (a) then
  deletes.

**Wire.** The format can keep the `pw` tags and ignore them. Removing them is not needed for
soundness. Addresses stay unchanged only if the compiler keeps writing the same decided data.
I recommend instead one deliberate rotation of addresses at 0.5 to undecided sections, but
only once the IxVM-A decision is made.

**Timing.** Before any of this, measure the circuit step shares in §3, because (c) also adds
work that IxCK does not do today.

---

## 1. What upstream did

### 1.1 The series, in order

**Design tasks.** These changed the whitepaper fragment (`whitepaper/Fragment/`) only; no
`ConLeche/` code changed. [read: `git show --stat` of each commit]

| Task | Commit(s) | Date | Content |
|---|---|---|---|
| #337, #338 | branches `agent/337-nopw`, `agent/338-nocert`; not on master (DESIGN.md:103291-103300) | 10-11 | the β case split; the counterexample `uniform_beta_unsound` with the current model; restricted universes |
| #339 | `04ef6e80c`, `f701f4e74`, `c45cff432`, `fc4bd2b39` | 10-11 | uniform β as a choice of model (`Fragment/Uniform/*`, +1234 lines) |
| #340 | `51f7547cf`, `e6112dc61` | 10-11 | the whole fragment on the restricted model: uniform β, claims conditional on the point |
| #341 | `864ff25c9` | 10-11 | survey of what reads annotations: the λ and η comparisons dropped, the ∀ comparison needed |
| #343 | `3ceab0cbf` | 10-11 | ∀-congruence compares the sides' types, not their annotations |
| #344 | `3340eb813`, `63360b1ad` | 10-11 | fragment without annotations: the regime is read off the values (`piV`/`lamV`); `PropWhen.lean` deleted |
| #345 | `e9fedb356`, `12b1f8f2b`, `81277de78` | 10-11 | probe of the λ-congruence type check; three weaker sound forms |
| #346 | `63457a5a4` | 10-11 | the io grade without annotations: a hereditary claim |
| #347 | `be04f1dce` | 10-11 | which ι certificates can go |
| #349 | `cd80b9a9c`, `e702078b3` | 10-12 | the λ check at the innermost level only; ι by K with no certificate; case-3 counts |
| #350 | `01331dbed` | 10-12 | ι through projections with no certificate |

**The port (#342).** The branch tip is `02a512010`. It was merged as `e74d32ad8` on
2026-10-13: 564 commits since `3b37939f0`.
[measured: `git rev-list --count 49fee50cf..02a512010`; `git log --first-parent 02a512010`]

| Stage | Range or commit | `ConLeche/` shortstat |
|---|---|---|
| L0–L12 model and rules lanes, checker almost untouched | `3b37939f0..1ca89bf14` | 224 files, +14,184 −4,736 (Kernel and Cached only +262 −159) |
| S4 switch: the annotation-free checker and the value-read model | `a2907eca2` | 335 files, +14,727 −26,190 |
| S5a–S5d cleanup | `a2907eca2..4047c52f9` | 465 files, +14,549 −17,955 |
| R1–R5 review, W1/W2 whitepaper | `4047c52f9..02a512010` | 372 files, +10,493 −14,017 (R3 `ef909f490`, ITerm folded into Term: +8,215 −9,151) |
| **Whole series** | `49fee50cf..e74d32ad8` | **529 files, +41,516 −50,461** |

[measured: `git diff --shortstat <range> -- ConLeche`]

The largest pre-switch lanes [measured: shortstat against the first parent]:
- L10 (the ι licence) `8e13562d9`: +5,396 −895.
- L9 (per-valuation conditional claims, one β rule) `4554ffe53`: +2,465 −1,398.
- L5 (typed `WellDenoted`) `98b4c7f11`: +1,417 −780.
- L11b (η coherence) `1ca89bf14`: +1,299 −1,296.
- L-let `ffcaefd4a`: +762 −119.

**Executed code against proof.** The merge message states the following
[read: `git log -1 e74d32ad8`]:
- executed checker code (reached from `main`): 10,707 → 10,296 (−411);
- all checker code: 17,141 → 16,245;
- proof: 150,644 → 145,100, in 457 files, +39,214 −45,065.

By directory [measured: `git diff --shortstat 49fee50cf e74d32ad8 -- <dirs>`]:
- `Kernel/`, `Cached/`, `Frontend/`, `Driver/`: 62 files, +2,232 −5,256.
  - `Core.lean` +373 −746.
  - `Cached/*` +593 −1,143.
  - `PropWhen.lean` +75 −1,015.
  - `ExprOps.lean` +141 −636.
- Everything else: 467 files, +39,284 −45,205.

The effects reported in the merge message [read]:
- mathlib-full wall time −18%; check phase −16%; peak RSS −27%;
- `init-full` instructions −17%;
- no verdict changes on the 233-test Lean Kernel Arena.

### 1.2 The soundness argument that replaced the certificates

**The model.** [read: `e74d32ad8:ConLeche/SetModel/Ops.lean:241-255`,
`Semantics/Interp.lean:134-145`]
- `interp` reads `.lam A b` as `lamV ⟦A⟧ F` and `.pi A B` as `piV ⟦A⟧ B`.
- `piV` is the propositional product when every fibre over the domain is a truth value, and
  the function space otherwise.
- `lamV` is the point when every body value is the point, and the graph otherwise.
- `.letE v b` is read by substitution.

**The universes and the point.** [read: DESIGN.md:103291-103340 (#338/#339),
103676-103720 (#344)]
- `Sort 0` denotes the truth values. `Sort (n+1)` denotes the types of its universe, truth
  values included.
- The point `pt` is a derived set, `{{∅}}`. It satisfies three laws: it is not a truth value,
  it has at most one member, and no graph is a member of it.
- These are theorems in `SetTheory/Derive/Pt.lean` and `TypeU.lean`, not new class axioms
  (`SetTheory/Basic.lean` −4 lines).

**The theorem shape.** The motives are conditional on the point, one valuation at a time
[read: `e74d32ad8:ConLeche/Model/Rules/Motive.lean`, `RedSem`]:

```
RedSem m φ d e e' :=
  Frame d e → CtxOkS m φ d Δa e → denote m.acval env φ d e = some ea →
  Frame d e' ∧ LeavesSub e' e ∧ ∃ ea', denote … e' = some ea' ∧
    ∀ ρ, Sat V Δa ρ → LeavesGr m φ d e ρ → WellDenoted V ρ ea →
      interp V ρ ea ≠ pt → WellDenoted V ρ ea' ∧ interp V ρ ea = interp V ρ ea'
```

- `DefEqSem` is the same shape. It claims equality only where neither side is the point.
- The inference motives are not conditional: an inferred type is never the point.
- Unconditional variants (`RedSemU`, `DefEqSemU`) are concluded by ι, the K and `And` rescues,
  and λ-congruence.

**β.** `Red.beta_sound : RedSem m φ d (.app (.lam ty body) a) (body.instantiate1 a)` has no
premise [read: `e74d32ad8:ConLeche/Model/Rules/RedSound.lean:205-216`]. The argument runs:
1. a redex that is not the point has a λ that is not the point, because `app pt _ = pt`;
2. so that λ is a graph, which fixes its domain;
3. β is then `app_lamV` at a graded argument (`betaV`, `Model/Rules/RedSoundKit.lean:324`;
   `app_lamV`, `SetModel/Ops.lean:288`).

**Proof irrelevance and the main theorem.**
- The claim for proof irrelevance is vacuous.
- `model_exists` has the same statement text
  [read: `e74d32ad8:ConLeche/MainTheorem.lean:96-102`].
- `checkDecls_consts` became stronger: "the stored type is the declared type, no longer up to
  annotation and ζ" [read: merge message].

**The residual "certification tax"**, which upstream pays where the proof needs more than
Lean checks [read: merge message; Rel.lean diff]:
- λ/λ congruence and η compare the bodies' full-grade types, at the innermost level only.
  This is necessary in the value-read model: #344's `lam_congr_untyped_unsound` is a witness
  (DESIGN.md:103676-103781).
- ι on a family that may be `Prop` (case 3: `Quot.lift`, `Acc.rec`, `PUnit.rec`) checks the
  constructor's fields and compares its parameters and levels.

### 1.3 What changed in the rules tier and in `Expr`

**`Expr`.** `lam (type body)` and `forallE (type body)`; `BinderMeta` is gone
[read: R27:133-134; Rel.lean diff].

**`Rules/Rel.lean`** grew from 612 to 659 lines
[measured: `git show 49fee50cf:…/Rel.lean | wc -l`; constructor names compared with `comm`]:

| Relation | Removed | Added | Changed |
|---|---|---|---|
| `Red` | `betaGate`; certified `beta` (its `Infer` and `DefEq` premises) | `zeta`; `beta` with no premise | `proj`: syntactic `peelPis` arity instead of `Certs`; `iota`: every comparison and certificate guarded by `iotaCase3`, ctor certificate `CertsF`; `rescueK`/`rescueAnd`: `Certs` dropped, plus four premises saying the major is a proof; `rescueEta`: no certificate, guards on reserved names and on tower slots |
| `DefEq` | `lam` with `m₁.pw = m₂.pw` | `lams` via the new `DefEqLams` (`inner`/`outer`) | `forallE`: pw agreement dropped; `eta`: pw dropped, plus `b.ioNeutral`, plus the λ body's full-grade type compared with the ∀ body |
| `Infer` | `appSkip`; λ/∀ honesty premises | `letE` | — |
| Certificates | `Certs` (`nil`/`skip`/`cert`); `EtaProjCerts` | `CertsF` (full grade, case 3 only) | — |

New files [read: diff stat]:
- `Rules/Rigid.lean` (+86).
- `Model/Rules/ProofFastSound.lean` (+682): the head-symbol proof-irrelevance reader, sound
  without annotations.
- `Model/Rules/IORel.lean` (+230): the hereditary io claim.
- `Model/Rules/EtaSoundKit.lean` (+238).

Overall, `Model/Rules`: 16 files, +5,048 −3,610.

**The proof-irrelevance fast path survives without annotations**
[read: `e74d32ad8:ConLeche/Kernel/PropRead.lean:120-215` against
`49fee50cf:…/PropRead.lean:96-136`]:
- `typeSortPW` walks the ∀ telescope to its codomain instead of reading the outer binder's
  `pw`.
- `proofPW (.lam _ b)` recurses into the body instead of reading the λ's own datum.
- New arms: `bvar` heads under a telescope (`binderDom`), `.proj` (a "not a proof" answer
  only), and identity-wrapper unfolding (`outParam`, depth 4).

### 1.4 What changed in the model

These names were measured with `git diff -M --stat 49fee50cf e74d32ad8`.
- `Model/Annot` was deleted:
  - `Bit*`, `Valid*` and `EnvModel.lean`: about 1.6k lines;
  - `EnvModelM`, `Laws` and `Lfp*`: moved to `Model/Env`;
  - level and LpDef files: moved to `Model/Reading`;
  - `BitInst`: moved to `Verify/Denote/Inst.lean`.
- `denoteMeta` became `denote`, and `ITerm` became `Term` (R3).
- `EnvModelM` now lives in `Model/Env/EnvModelM.lean` (+289-line diff).
- `Model/Inductives`: all 155 files touched, +12,528 −11,410.

### 1.5 Later fixes and reverts

[read: `git log --first-parent e74d32ad8..e3f386afa` with greps]

**Fixes and adjustments after the series:**
- #352 `98d83c3fb` (10-14): R2's order, which rescues the structure-η/`And` major before its
  whnf (lean4#15351), caused large regressions:
  - LaughlinFock: 22.7 GB → over 42 GB;
  - AuslanderReiten: +33% instructions.
  - DESIGN.md:105821-105900.
- #353 `05c734ec2` (10-14): official reduction order (arguments last to first, fuel and
  stack, `eagerReduce`). init-full +1.14%.
- #354, #355: fuel; v4.35.0.
- #480 3b `1966077f9`: the η and unit laws read no type.
- #520 `80a7fba01`: Π/λ congruence in the official `is_def_eq_binding` shape. The rules tier
  is unchanged and the innermost body-type check is kept (`e3f386afa:Kernel/Core.lean:1445-1452`).
- #669 `1982aee70`: structure η at every instance, propositions included, following *lean4
  master*. The `And` rescue goes.

**Reverts:**
- Inside the series, L2B's per-field sorts were reverted (`68bacf45a`, exact inverse of
  `ad35cc057`).
- After the series, no part of #342 was reverted. The reverts found are #590, #633/#637 and
  #671/#672, all unrelated.

**Not to port.** R2's rescue order and #669 follow Lean behaviour newer than v4.34.1
(lean4#15351, lean4#16595/#17106) [read: commit messages]. They must not be ported. IxCK's
current rescue order was not read.

---

## 2. What it means in IxCK

### 2.1 Executed consumers

The figures are matching lines for
`BinderMeta|\.pw\b|\bpw\b|[aA]nnot|betaGate|preAnnot|preOk|iotaCert|lam_datum|forall_datum`
[measured: `grep -cE` per file].

**The four core copies, plus Silent.**

| File | Lines | Matches | What reads annotations |
|---|---|---|---|
| `Cached/CoreC.lean` | 2894 | 207 | host fast core: the same sites as `Core.lean` |
| `Core.lean` | 2114 | 143 | host spec core: annotate pass, β gate, certificates, honesty |
| `Checker/CoreFast.lean` | 2392 | 85 | first-order indexed core: same structure as CF |
| `Checker/CoreFinal.lean` | 2536 | 76 | the circuit core, listed below |
| `Checker/Silent.lean` | 471 | 63 | skips `annotPwPi`/`annotPwLam` when `preAnnotated` |

**Sites in `CoreFinal`.** [read]
- β gate: CF:1866-1881. At a non-`.never` binder it runs `inferIOFinal` on the argument and
  `defeqFinal` against the domain; on `false` the redex is left stuck.
- io application spine: CF:1898-1931. The same certificate per argument; on `false` it
  errors. Lean's `infer_only` checks no arguments.
- ι slot certificates: `iotaCertsSpineFinal` CF:1685-1711; projection firing CF:1270-1279
  (`slotsNeverFO` fast skip).
- pw agreement in λ/∀ congruence: CF:1602 and CF:2040 (a mismatch is `.error`). η: CF:1766.
- Honesty in inference:
  - ∀: CF:1339, 1956, 2130, 2275.
  - λ: CF:1354-1373, 1982-2009, 2154-2175, 2311-2338. When `lamPw` and `typeSortPWFinal`
    are unknown, the fallback is `inferIOFinal` plus `whnfFinal`.
- `letE` is rejected by `whnfCoreFinal`, `inferIOFinal` and `inferFinal`: CF:1161, 1231,
  1318, 2109.
- `annotateFinal`: CF:2348-2519.
  - Skips in O(1) when the term is pre-annotated, let-free and closed (CF:2364, 2382, 2419,
    2491).
  - Computes pw at each binder: CF:2399-2413 and 2436-2453.
  - ζ-expands `let` eagerly, with an `inferFinal` and a `defeqFinal` check on the value:
    CF:2457-2488.
  - Elaborates `.proj` by inferring and head-normalising the scrutinee's type: CF:2489-2519.

**Shared readers and data.**
- `Env/FinalEnv.lean:395-467`: `typeSortPWFinal` (`.forallE _ _ m => m.pw`),
  `proofPWFinal` (`.lam _ _ m => m.pw`) and `proofFastPairFinal`. They are used at CF:1034,
  1490 and 1803.
- `PropRead.lean`, the spec reader: 13 matches.
- `PropWhen.lean`: 966 lines, 64 matches. Level substitution of `pw` (`substPW`).
- `Expr.lean:326-400`: `BinderMeta` = `pw` plus a `display` field of type
  `Squash BinderDisplay` (a subsingleton). `Expr.lam`/`forallE` carry an `m : BinderMeta` at
  `Expr.lean:690-691`.
- Level-instantiation short-circuits count pw parameters: `EqFast.lean`, `SubstFast.lean`
  (R28:233).

**`Checker/FinalCheck.lean`.** [read: :167-283, :325-404, :546-632]
- `preAnnotated` is threaded through every `check*Final`.
- On a pre-annotated root, `annotateFinal` is followed by a full `inferFinal`.
- `checkDivModRetryFinal` retries without pre-annotation.

**Other executed IxCK code.**
- `Checker/NativeFast.lean` (65 matches): native inductive install, generates annotated
  recursors.
- `Inductives/` (11 files, 153 matches).
- `Checker/Indexed.lean` (64) and `Checker/TrieCheck.lean` (56).

**The host Ixon reader ignores binder data.** `IxCK/Kernel/Ixon/Reader.lean:127-131` says every
binder gets `pw := .never` (`BinderMeta.leanNever`, Reader.lean:999-1188, 2798-2800); the reader
does not read the record's binder-data section. The host `ixck` path re-annotates [read].

**The circuit wire path reads binder data.** [read]
- `IxCCAiur/IxCCAiur/IxVM/IxonWire.lean:5360-5380`:
  - `annotateWExprSlotFuel` attaches each v5 `BinderBlock` datum to its binder, producing
    `.okPre` roots;
  - on failure it falls back to `convertRootUnannotFallback`.
- `ClaimVerify.lean`:
  - `effPreForDecls`/`evPreOk` (:3890-3910);
  - `zetaElimAssumedFuel`, which keeps pw while removing `let` (:3912-3940);
  - `finalizeAssumedExpr`;
  - `planAnnotExpr`/`planDeclCisFinal` (:5182-5360);
  - `runCertifiedKernelTrie preAnnotated` (:6900-6905).
- In IxCCAiur: 19 files, 635 matching lines (IxonWire 136, PrimEqnsBridge 105,
  ConditionalSound 78, ClaimVerify 71, PartitionGlue 68, WireLift 57)
  [measured: grep for `BinderMeta|\.pw\b|preAnnot|BinderBlock|BinderNode|annotateFinal|okPre|okUnannot|evPreOk|binderData|KernelAnnotate`].

**`ix compile` computes binder data by running the kernel.**
- `Ix/Compile/KernelAnnotate.lean` (1,312 lines) installs the input in IxCK, in Source mode on
  a task beside the compile, and runs IxCK's annotation pass (`annotateBodyI`) [read: :1-60].
- `Ix/CompileM.lean:1510-1650`: `withBinderSection`, `sectionFor`. A safe record with an
  undecided binder fails the compile.
- `Ix/CompileCertified.lean:160-312`: the `binderData` flag. When it is off, every record
  carries the undecided section.
- Also `Ix/Compile/BinderData.lean` (789 lines), `Ix/IxVM/PwHints.lean` (901 lines) and
  `Benchmarks/BinderDataStats.lean`.
- `Ix` overall: 41 files, 391 matching lines.

**IxVM-A, the hand-authored circuit.**
- `peel_beta_cert`, `lam_datum_ok`, `forall_datum_ok`: 17 sites in `IxVM_A`; 12 files across
  IxVM-A and its refinement mention them.
- Ixon binder deserialisation: `Ix/IxVM_A/Refinement/DeserializeBinders.lean`, 1,280 lines.
- [measured: grep]

**IxCC.** It imports IxCK's Rules and Model. `IxCCGrounding/Forward.lean` builds
`Rules.Red.betaGate` derivations (:3629, 3701, 3809). Its theorem `red_denotes_exists`
(:140-160) concludes "`e₁` and `e₂` denote the same set" unconditionally. IxCC as a whole has
85 files and 671 matching lines; 379 lines mention `PropWhen`/`pw.holds` [measured].

### 2.2 Proof consumers

[measured: `grep -rlE <pattern> IxCK/Kernel | wc -l`, and `grep -rhE … | wc -l`]

| Pattern | Files | Lines |
|---|---|---|
| `AnnotTerm` (the model's annotated term) | 240 | 4,434 |
| `denoteMeta` | 177 | 3,292 |
| `BinderMeta` | 202 | 813 |
| `\.pw\b` | 105 | 700 |
| `Annot` relation (`Rules/Annot.lean`) | 101 | 233 |
| `Certs` / `EtaProjCerts` | 41 | 267 |
| `betaGate` | 35 | 154 |
| `appSkip` | 18 | 28 |
| `lamPW` | 15 | 27 |
| `preAnnotated` / `preOk` | 13 | 357 |
| broad pattern (any of the above plus `annot`/`honest`/`iotaCert`) | 558 | 15,871 |

**Comparison with upstream.** The same broad pattern on upstream `49fee50cf` matches 462 files
and 11,805 lines (`git grep -cE`). IxCK's annotation surface is therefore about 1.34 times
upstream's, in a 391,747-line kernel against upstream's 248,649 lines
[measured: `git archive 49fee50cf ConLeche | tar -xO | wc -l`].

**By directory** (files, total lines, matching lines):
- Model: 241, 109,405, 5,485.
- Verify: 134, 110,848, 3,256.
- Semantics: 60, 27,847, 1,520.
- Binding (native-op equations over `Red`/`DefEq`): 6, 14,350, 496.
- Rules: 8, 4,168, 93.
- Checker: 11, 12,959, 518.
- Cached: 9, 7,081, 346.

**A mechanical item.** 3,729 lines in 305 IxCK files match `.lam ` or `.forallE `
[measured]. If the constructor arity changes, all of them need touching; the same applies in
IxCC, IxCCAiur and IxVM-A.

**IxCK's model is the fork-era design** [read]:
- `Semantics/Interp.lean:150-162`: `interp : (Nat → V) → AnnotTerm → V`, with
  `lamR v`/`piR v` read off the annotation's regime `v`.
- IxCK-only term constructors `.chain` and `.bgraph`.
- `Model/Annot/` (16 files, 4,540 lines) holds `EnvModelM` at `Model/Annot/EnvModelM.lean:69`.

**IxCK's rules tier** (`Rules/Rel.lean`, 945 lines) has the pre-series annotation-dependent
constructors [read]:
- `Red`: `betaGate` :235, `beta` :240; `Certs` in `proj` :377, `iota` :407-409, and the
  rescues :443-506.
- `DefEq`: `forallE`/`lam`/`eta` with `pw` agreement (:589-621); certificates in
  `structEta`/`structUnit`/`proofIrrelTy`/`unitLikeTy`/`structEtaTy` (:672-746).
- `Infer`: `forallE` :833 and `lam` :848 with honesty; `lamPW` :861; `appSkip` :880.
- `Certs` :903-914; `EtaProjCerts` :926-941.
- It has no `zeta`, no `Infer.letE`, no `DefEqLams` and no `CertsF`.

### 2.3 IxCK-only mechanisms with no upstream counterpart

1. **The first-order cores' proofs**, which target `Rules` directly
   (`Verify/CoreFast.lean:1-20`: "produces a derivation in `Rules.{Red,Infer,DefEq,Annot}`")
   [read]. The files:
   - `Verify/CoreFast` 7,566 lines, `Verify/CoreFinal` 7,213, `CoreFastThmBlind` 2,397,
     `FinalCheck` 2,746;
   - `EqFast`/`SubstFast`/`NativeFast`/`Indexed`/`TrieCheck`/`Silent`, about 10.3k;
   - together about 32k lines [measured: `wc -l`].

   Upstream's bridge goes from a monadic core and a cached tier; it is a guide, not a source.
   The bit-for-bit equivalence of CoreFinal and CoreFast at counter 0 (Verify/CoreFinal.lean,
   header) is structural and should mostly survive [estimate].
2. **The annotation as a checked sort summary** (FE:395-467). Upstream's annotation-free
   reader (`PropRead.lean` and `ProofFastSound.lean`, §1.3) is the counterpart for the spec.
   Its first-order twins in FinalEnv and Indexed, and their equalities to the spec reader, are
   IxCK's to write.
   - IxCK-native option: for a constant head, the install already infers the sort `u` of the
     constant's type. The zero-ness of `u` equals the zero-ness of the codomain, since
     `zeronessOf (imax a b) = zeronessOf b`. Storing that zero-ness per constant at install
     keeps the O(1) answer, with no advice, and its soundness is the slow path's own argument.
     This is a proposal, about 0.5k to 1.5k proof lines [estimate].
3. **The pre-annotation flag and `preOk`.**
   - `preAnnotated` in FinalCheck and CF.
   - `evPreOk`/`effPreForDecls`, `.okPre`/`.okUnannot` and `zetaElimAssumedFuel`/
     `finalizeAssumedExpr` in IxCCAiur.
   - The DivMod retry.

   All of it is deleted, not re-proved. Deleting it also removes R28's residual: assumed
   `.okUnannot` roots get `pw` from infer-only run on unchecked terms (R28:241-242). It
   removes PLAN's O3/O4 and W1 finding 11 too (R27:174-178).
4. **IxCK-only rules constructors**: `natOffset`, `strLitFold`, `deltaThm`, `eqProof`,
   `proofIrrelTy`, `unitLikeTy`, `structEtaTy`, `instClosed`/`transClosed`/`defEqClosed`,
   `PiRed`. Each needs re-proof at the point-conditional motives. Upstream has some of them
   later (#515 unit-like) [read: constructor list]. The closed-term rebasing constructors are
   annotation-neutral [estimate].
5. **IxCC grounding.** `red_denotes_exists` and the `Red.betaGate` constructions. Under
   conditional motives a reduction claims nothing about a subject that is the point, so the
   IxCC statements need a premise or a derivation that the subject is not the point. For
   non-proof data this is available from typing at a non-`Prop` sort. It is not free:
   `False → Nat` denotes `{pt}` (DESIGN.md:103700-103710) [read], [estimate].
6. **IxVM-A refinement.** It targets IxCK's annotated rules tier: 87 files name
   `Red`/`DefEq`/`Infer` and 155 mention `BinderMeta`, out of 810 files and 487,984 lines
   [measured].
7. **Stored values.** `Ixon/Installed.lean:11` and `Ixon/Values.lean:18` say "the value is the
   stored one, i.e. the checker's annotation of the declared" [read]. Annotation-free, the
   stored value is the read value. This is a fidelity gain: upstream's `checkDecls_consts`
   got the same strengthening.

### 2.4 Does the Ixon format change?

**What is on the wire.** The binder-data section of each block record carries, per `lam` and
`all` binder, a `PropWhen` tag and the binder's mode [read: `IxCK/Ixon/Types.lean:209-275`]:
- the tags are `never` 0, `zero` 1, `ifAllZero` 2 (with parameters), `share` 3 and
  `undecided` 4;
- the mode is in the high five bits of the node byte;
- the section is "part of the record's bytes, so the record's address covers both";
- sharing entries have one variant per distinct node list, because a shared term is walked once
  per context (`Ix/Compile/KernelAnnotate.lean:49-60`).

**Is removing the tags necessary?** No, not for soundness. The checker can ignore the tags.
Honest addresses stay unchanged only if `ix compile` keeps writing the same decided data, and
today that data comes from IxCK's annotation pass, which (c) deletes. The options:

| Option | Addresses | Work | Notes |
|---|---|---|---|
| (i) keep v5 bytes; the checker ignores pw; the compiler still computes decided pw | unchanged | keep an untrusted pw-computing annotator on the compile side, rebuilt on the new kernel's inference (about 0.5k to 1.5k lines [estimate]) | pw becomes free data inside hashed bytes. This is compliant with AGENTS.md ("bound by the claim hash"), but it is dead data and a compile-time kernel run. A frozen IxVM-A needs this option. |
| (ii) keep v5 bytes; the compiler writes undecided (0x04) sections (the existing `binderData` off path, `CompileCertified.lean:183-185, 297`); the reader may require tag 4 | every record with a binder changes | delete `KernelAnnotate`, `BinderData`, `PwHints` (about 3.0k lines); rotate role tables, the default role table, prelude, fixture and pin addresses | one rotation; no codec change; canonical bytes |
| (iii) a v6 binder section without pw (modes only, pw-only variants collapsed) | every address changes | Rust `crates/ixon`, IxVM-A's Ixon (de)serialisers, IxCCAiur `IxonWire`, `Ix/Cert/*` wire proofs | the cleanest result, and the most work; not needed for 0.5 |

**My recommendation.** (ii) at 0.5, together with whatever else rotates at 0.5. Choose (i) if
IxVM-A is to stay frozen on the annotated design, or if address stability across 0.5 is a hard
requirement. This is the owner's decision.

---

## 3. Circuit effect (IxVM-C)

All of this is from reading the code. No counter was run; E1 item 12 is "partial: static reading
only", and the `E1_BINDERS` counter was not run (E1-experiments.md:466).

**Work that disappears** [read]:
1. **The β certificate.** One `inferIOFinal` plus one `defeqFinal` per β-reduced argument at a
   non-`.never` binder (CF:1866-1881). Each one is a whole sub-derivation in the trace.
2. **io application-spine certificates.** One inference plus one defeq per argument at a
   non-`.never` binder (CF:1898-1931). Lean's `infer_only` runs none.
3. **ι slot certificates.** `iotaCertsSpineFinal` on the recursor and constructor spines for
   every ι step (CF:1685-1711), and at projection firing (CF:1270-1279). After the change they
   run only at case 3, which upstream measured at 14 of 1,663,572 ι steps on init-full and 80
   of 1,966,560 on mathlib-prefix (DESIGN.md:104080-104092) [read].
4. **Honesty fallbacks.** Per λ in inference, when the datum is not readable: `inferIOFinal`
   of the body's type plus `whnfFinal` (CF:1362-1373, 2162-2175 and the telescope variants).
   The O(1) comparisons per ∀ and λ go too.
5. **`annotateFinal`.** In the circuit it is mostly an O(1) skip on pre-annotated roots, so the
   saving there is small. Removing it also removes the eager ζ (`inferFinal` plus `defeqFinal`
   per `let`, then re-annotation of the substituted body, CF:2457-2488) and the `.proj`
   elaboration (CF:2489-2519).
6. **Wire.** The binder-tree attachment in `IxonWire` and `effPreForDecls`. Under option (ii)
   the binder section shrinks a little. Its hashing stays: modes are in it.
7. **pw substitution** at level instantiation, and the counting of pw parameters in the
   short-circuits.

**Work that appears** [read: upstream Rel.lean and Core.lean]:
1. **λ/λ congruence, at the innermost level.** Two *full-grade* inferences and one defeq of the
   bodies' types (`defeqLamsInner`, `e74d32ad8:Kernel/Core.lean:1310-1316`). Today this is an
   O(1) pw comparison (CF:1602). Lean does none of it. Aiur's cross-declaration call memo (CF
   header :17-18) absorbs repeats, but not first calls.
2. **η.** One full-grade inference of the λ's opened body plus one defeq against the ∀ body.
   Today it is an O(1) datum comparison (CF:1766).
3. **Proof-irrelevance reader.**
   - `typeSortPW` on a ∀ becomes a walk of the telescope, instead of O(1).
   - `headProofPW` on a constant walks the constant's whole stored type, instead of reading its
     outer binder.
   - λ-headed terms recurse into the body. Some now answer `none`, for example a body headed by
     a bound variable (`headProofPW (.bvar)`), and that falls to `propIrrelFinal`'s slow path:
     an io inference of each side, of each side's type, and a whnf to a sort.

   This is the one place where inference appears where the summary used to answer. The §2.3
   item-2 proposal (per-constant zero-ness stored at install) recovers the constant case.
4. **Lazy ζ.** ζ in `whnfCore`, and `Infer.letE` (full grade: value type against the declared
   type). It is roughly the same work as today's eager expansion but keeps sharing. Upstream's
   #352 "cause C" shows that substitution of let values can hurt elsewhere
   (DESIGN.md:105850).
5. **ι case 3.** `CertsF` (full grade) on case-3 families. These are rare (item 3 above), but
   `Acc.rec`/`Quot.lift`-heavy workloads would pay it.
6. **K/`And` rescues.** The major's proof-hood check (io type, its io sort, whnf to `Prop`)
   replaces `DefEq fab major`. Roughly neutral.

**Direction** [estimate]:
- Fewer steps on β-heavy and inference-heavy workloads, and on ι-heavy workloads outside case 3.
  This agrees with upstream's −17% on init-full, which includes the λ tax.
- In the circuit the removed items are whole sub-derivations, so the share removed is likely
  larger than the CPU share (R27:165-168).
- **Possible slowdowns:**
  - comparisons dominated by λ/λ congruence or η, with distinct bodies, where the new
    full-grade inferences are not memo hits;
  - proof-irrelevance checks on λ terms that now fall to the slow path;
  - `Acc`/`Quot` case-3 reductions.

  Any of these could breach "IxVM-C may not get slower" on some workloads. That has to be
  measured before (c) is committed, and again before the pins rotate.

**Counters** (per-function trace rows, or call counts in a counting copy of CF, on an `Init`
shard and a Mathlib slice):
- C1: calls under CF:1869-1881 (β certificate).
- C2: calls under CF:1900-1931 (io application certificates).
- C3: `iotaCertsSpineFinal` calls and sub-calls, and `slotsNeverFO` hits (CF:1270-1279,
  1685-1711).
- C4: λ honesty fallbacks (`lamPw = none` and `typeSortPWFinal = none`).
- C5: `annotateFinal` node visits and sub-calls, split by `preAnnotated`; `IxonWire` binder-node
  visits; BLAKE3 compressions on binder sections (`Benchmarks/BinderDataStats.lean`).
- C6: `proofFastPairFinal` outcomes (`.yes`/`.no`/`.slow`), and the same calls run through an
  annotation-free reader, with the slow-path inferences each flip induces.
- C7: λ/λ congruences that reach the innermost level, and `etaCertFinal` calls, counted by
  distinct argument tuples (memo-adjusted).
- C8: ι steps split K / case 2 / case 3.
- C9: `let` nodes met by `annotateFinal` and by `zetaElimAssumedFuel`.

Thresholds as in D11 §2: C1–C5 under about 5% would argue against (c) on performance grounds.
C7 plus C6's flips larger than C1–C4 would mean a slowdown.

---

## 4. Interaction and order with (a) and (b)

**What upstream's series did to the inductive payload.** The payload is `Model/Inductives`,
`Verify/Inductives`, `Semantics/Tower`, `Semantics/Inductives` and `Model/Annot`.

| Range | Shortstat | Notes |
|---|---|---|
| `7efab414..e74d32ad8` | 224 files, +16,020 −21,958 | |
| `7efab414..49fee50cf` | 114 files, +645 −645 | exactly the v4.35.0-rc3 rename: `c1ea11cb0` touches 114 payload files, +644 −644 |
| `49fee50cf..e74d32ad8` | 224 files, +15,520 −21,458 | |
| including the destinations of `Model/Annot` (`Model/Env`, `Model/Reading`, `Verify/Denote`), with `-M` | 239 files, +18,340 −17,915 | |

[measured: `git diff [-M] --shortstat`]

Per directory in the series:

| Directory | Size at `7efab414` | Series change |
|---|---|---|
| `Model/Inductives` | 67,780 lines | 155 files, +12,528 −11,410; every file touched; 59 files with over 100 changed lines (20,219 lines) |
| `Verify/Inductives` | 15,239 | +1,133 −1,533 |
| `Semantics/Tower` | 6,602 | +1,632 −1,692 |
| `Semantics/Inductives` | 1,824 | +227 −359 |
| `Model/Annot` | 6,464 | all removed or moved |

The payload is 97.9k lines in all, which matches the "about 100k" figure. About 17% of its
lines were rewritten, and no file was left alone. [measured]

**IxCK's own inductive proof** today [measured: `wc -l`]:

| Location | Files | Lines |
|---|---|---|
| `Model/Ind*.lean` | 48 | 18.8k |
| `Model/Inductives` | 79 | 31.3k |
| `Semantics/Tower` | 22 | 12.9k |
| `Semantics/Inductives` | 12 | 5.1k |
| `Verify/Inductives` | 17 | 4.1k |
| **Total** | | **about 72k** |

(a) replaces most of it.

**The three orders.**

| Order | Rework | Toolchain | Every stage sound and building? |
|---|---|---|---|
| **A**: annotations first, then inductives | re-prove about 72k lines of IxCK inductive proof (native route plus the modeled route, which has no upstream reference diff) under the new model, then delete them when (a) lands; at upstream's churn ratio that is at least 12k+/12k− of wasted work, plus the modeled route unaided [estimate] | none | yes, but slowest |
| **B**: inductives from `7efab414`, then annotations | replay upstream's payload diff `49fee50cf..e74d32ad8` (+15.5k −15.0k in 199 files, plus the `Model/Annot` reorganisation) on the ported payload; semi-mechanical if (a) keeps upstream's file structure under the rename map; IxCK-specific glue (its extra model laws, `chain`/`bgraph`, the fourteen model laws of D10) written twice, about 3k to 8k lines [estimate] | v4.33.0 code on v4.34.1; the only delta to the v4.35 tree is the deprecated-name rename, and v4.34.1 accepts both spellings (IxCK still uses `if_pos` 4,601 times and the new names 135 times [measured]) | yes: (a) lands alone; (c) is staged as upstream did |
| **C**: payload from the first post-series snapshot onto an annotation-free IxCK | none on the payload; but an annotation-free IxCK needs inductives in the new model, so either (a) and (c) land as one change or A's waste is paid | backport from v4.35.0-rc3 to v4.34.1 | only if (a) and (c) are one landing (or an intermediate that rejects every inductive, which is sound but useless) |

**The first post-series snapshot** is `e74d32ad8` (2026-10-13, `leanprover/lean4:v4.35.0-rc3`).
The first one that also has the official reduction order is `05c734ec2` (#353, 2026-10-14, same
toolchain; its payload change is +170 −168). `b5d7c9f38` moved to v4.35.0 on 10-15.
[read: `git show <c>:lean-toolchain`]

**Does post-series code compile on v4.34.1?** Unmeasured. Most likely yes, with small fixes.
- The v4.33 → v4.35.0-rc3 bump `c1ea11cb0` changed 247 `ConLeche/` files (+2,211 −2,199).
  4,374 of its 4,410 changed lines are the deprecated-name renames from v4.34.0-rc2
  [measured: grep over `git show c1ea11cb0`].
- The v4.35-specific changes were few [read: commit message]:
  - `have` became a non-dependent `let` (`Yields.letFun`/`ofDecCases`, `Verify/Cached/AgreeFloor`);
  - the `Decidable` structure changed;
  - one `congr 1` now closes a goal by itself (`Verify/Shift`).
- `e74d32ad8` uses `grind` 17 times and `vcgen` none; `vcgen` arrived later, in #356.
  [measured: `git grep -w`]
- Backporting therefore risks tens to low hundreds of sites [estimate]. The settling experiment
  is to build `e74d32ad8`'s `ConLeche/` on v4.34.1 in scratch. That is a cold build and needs
  the owner's agreement.
- Later bumps (#604 to v4.36, #675 to v4.37) changed `withPtrEq` and `vcgen` behaviour [read].
  They are irrelevant to `e74d32ad8`.

**Choice.** Order C saves about 30k lines of payload rework, but forces one landing of about
130k lines of combined model, rules and payload churn, plus a backport. Order B costs the 30k
lines, with a reference diff for every shared file, and keeps (a) shippable even if (c) slips.
B is recommended.

Source snapshot for (a)+(b): `7efab414` rather than `445b9cf4a`.
- `445b9cf4a..7efab414` changes the payload by another +591 −867 lines in 38 files
  [measured].
- `7efab414` contains `8afe1815c` (D10).

---

## 5. Size and staging

### 5.1 Sizes

All of these are [estimate]s, with the basis given for each.

**Executed code (IxCK/Kernel, IxCCAiur, Ix):**

| Item | Author | Delete | Basis |
|---|---|---|---|
| Four core copies (Core, CoreC, CoreFast, CoreFinal), plus Silent | +1.5k to 2.5k | −3k to 5k | upstream changed +966 −1,889 on its two tiers (Core and Cached); IxCK has four, plus the annotate passes (CF:2348-2519, about 170 lines a copy) |
| Shared: Expr, ExprOps, PropWhen, PropRead, FinalEnv/Indexed readers, CoreDefs, inductive caps (`sortZ` and `iotaCase3`) | +0.7k to 1.5k | −2k to 3.5k | upstream `Kernel/` excluding Core: about +1.3k −3.4k |
| FinalCheck, IxonWire, ClaimVerify plumbing | +0.1k to 0.5k | −1k to 2.5k | §2.1 sites |
| `ix compile` annotator | 0 (option ii) or +0.5k to 1.5k (option i) | −3.0k (option ii) | `KernelAnnotate` 1,312, `BinderData` 789, `PwHints` 901 |
| **Total** | **+2.5k to 5k** | **−6k to 11k** | |

**Proof:**

| Item | Changed lines | Basis |
|---|---|---|
| Inductive payload replay (order B) | +15.5k −15.0k | measured upstream diff |
| Rest of the shared model, rules, semantics, cached simulation and bridge | +24k to 36k, −24k to 35k | upstream's non-payload churn of about +23.7k −23.6k, scaled by 1.0 to 1.5 for IxCK's 1.34× annotation surface and its extra constructors |
| First-order cores' proofs (no counterpart) | +10k to 19k changed, out of about 32k | 30–60% of the files listed in §2.3 item 1 |
| `AnnotTerm` → `Term`, `denoteMeta` → `denote` | rename-scale, included above | upstream R3 was +8.2k −9.2k |
| IxCCAiur proofs | 2k to 6k | 635 matching lines (§2.1) |
| IxCC grounding | 2k to 6k | 85 files, `red_denotes_exists`, three `betaGate` sites |
| Binding | 1k to 3k | 496 matching lines |
| **Total (IxVM-A excluded)** | **about +55k to 90k, −60k to 95k; net about −5k to −10k** | |
| IxVM-A refinement, if ported | 20k to 60k | 199 files mention annotations |

**Elapsed time.** Upstream did #337–#350 and #342 in three days (10-11 to 10-13), in 564
commits, with about 40 parallel lanes [read: log]. IxCK's surface is about 1.5 to 2.5 times
larger and includes circuits. No work rate is measured, so I give no calendar estimate.

### 5.2 Staging

The branch stays sound and building at every merge. Pins rotate once, at the end.

0. **Measure only.** Counters C1–C9 on an `Init` shard and a Mathlib slice. This needs a
   counting copy of CF, a few hours of work (E1:466). Also the v4.34.1 build probe of
   `e74d32ad8`. Both need the owner's agreement for the cold builds.
1. **(a)+(b) from `7efab414`.** Its own plan. It deletes IxCK's modeled route and native-route
   proofs.
2. **Model lanes, annotated checker unchanged.** These are upstream's L0–L8, L-let, L5, L7 and
   L12 (`3b37939f0..1ca89bf14`: +14.2k −4.7k, checker +262 −159).
   - Point laws and `typeU` (derived, not axioms);
   - strict carriers and lfp types;
   - typed `WellDenoted`/`CtxOk`/`InferSem`;
   - `let` in the reading, `Denotes` and rules (`Red.zeta`, `Infer.letE` added and proved;
     no checker uses them yet);
   - the inductive fibre law.

   Sound because the checker is unchanged and only new rules are added, each with its proof.
3. **Conditional motives, annotated model still in place** (L9–L11b).
   - Drop the β, ι, io and η certificate premises from `Rules`. The annotated checker still runs
     them; its bridge just forgets them.
   - Keep the pw-agreement λ rule. It is sound while the model still reads annotations.
4. **The switch** (upstream S4, `a2907eca2`: +14.7k −26.2k).
   - The value-read model.
   - `DefEqLams` with innermost body types, and typed η, in **all four core copies at once**,
     because the pw-agreement λ rule is unsound in the value-read model (#344).
   - Bridges for the four copies; IxCCAiur and IxCC statements.

   `Expr` may keep a display-only `BinderMeta` (the `Squash` field), and stop carrying `pw`, so
   that the 3.7k pattern lines stay as they are. This is the largest stage.
5. **Deletions, one copy at a time.** β gate, io certificates, slot certificates, honesty
   checks, `annotateFinal`, `preAnnotated`/`evPreOk`, `zetaElimAssumedFuel`, and the DivMod
   retry. Each is a pure deletion against rules that no longer need it.
6. **Wire and compile** (§2.4 option), then the PropRead first-order twins, optionally the
   per-constant zero-ness at install, and IxVM-A according to the owner's decision. Then rotate
   the IxVM-C pins (and the addresses, under option ii) once.

Do not port upstream's R2 rescue order (lean4#15351) or #669 (lean4 master behaviour).

### 5.3 Main risks

1. **The IxCK-only proof surface.** About 32k lines of first-order-core proofs, plus the
   IxCCAiur and IxCC proofs, have no upstream source. They must be rewritten against motives
   that say nothing about the point. Stage 4 cannot be split by core copy.
2. **The IxVM-C step count.** The new full-grade inferences at λ/λ congruence and η, the
   walk-based reader's extra slow paths, and case-3 `CertsF` could outweigh the removed
   certificates on some workloads. The owner's "may not get slower" cannot be checked until
   C1–C9 exist.
3. **Coupling with consumers.**
   - IxVM-A refines the annotated rules tier (199 files). It has to be frozen (which keeps an
     annotated twin and decided pw on the wire), ported, or retired.
   - IxCC's grounding relies on unconditional reduction soundness.
   - The wire option couples to IxVM-A and to address rotation.
4. **Toolchain** (orders C, or copying post-series code): v4.35.0-rc3 to v4.34.1 is unmeasured.
5. **Schedule.** (a), (b) and (c) are each large. Under B, (c) is the part that can slip without
   blocking 0.5's inductive work.
6. **Permissiveness.** Upstream's annotation-free checker is Lean's algorithm plus *stricter*
   checks (the λ and η types, case 3). That is a completeness cost, not permissiveness.
   - The `proofFast` "both are proofs" answer still has no common-type check. This is R26 H,
     and it is unchanged.
   - Upstream's later changes follow lean4 master (R2, #669) and must stay out.

### 5.4 To be decided by the owner

1. The order (B recommended) and the source snapshots: `7efab414` for (a)+(b); the reference
   diff `49fee50cf..e74d32ad8`, plus `05c734ec2`'s order, for (c).
2. The wire option: (i) stable addresses with a compile-side annotator; (ii) one rotation to
   undecided sections; or (iii) v6.
3. IxVM-A: freeze, port or retire.
4. Whether to accept the λ/η body-type tax and case-3 `CertsF` as upstream did, or to fund the
   IxCK-native mitigations: per-constant zero-ness at install, and #345's weaker forms
   (DESIGN.md:103781-103830).
5. `Expr`: keep a display-only binder field or drop it.
6. Whether IxVM-C may be slower between stages 4 and 5, on the branch only.
7. Two cold builds for stage 0: the counting CF copy run, and the v4.34.1 probe of `e74d32ad8`.
8. Whether this decision moves ahead of W1's proof steps P1–P6, which rewrite the same proofs
   (R27:174-180, PLAN:833-963).

---

## What I did not read

- **Proof bodies.** I read none of them, in upstream or IxCK, beyond `Red.beta_sound` and the
  motive definitions.
- **Upstream design records.** DESIGN.md records only for #338–#345, #349, #352 and #353, and
  only in part. Not the #342 L-lane records beyond their headings.
- **Upstream's bridge files** (`Verify/Rules/*Bridge`) and the cached simulation.
- **IxCK host code.** `Core.lean` and `Cached/CoreC.lean` were read through grep counts only.
  Its rescue order, in any copy, was not read.
- **IxCK proof files.** Not `Verify/CoreFast.lean` and `Verify/CoreFinal.lean` beyond their
  headers. Not IxCK's `Model/Annot`.
- **Downstream code.** IxVM-A's circuits and refinement, IxCC beyond `Forward.lean`, and
  IxCCAiur's proofs, all read by grep only.
- **Rust.** `crates/ixon` serialisation and the semantics of variant collapse.
- **Addresses under (a).** Whether (a) changes any address.
- **Measurements and builds.** No counters run and no builds made, so the toolchain answer is by
  reading only.
