# D13: Rung 2, completing the proof-transfer study (D12 §7 and §9)

Status: **interim, read-only.** Nothing was built, edited or committed. Claims are tagged as in
D12: **[read]** (proof or definition bodies read), **[measured]** (scripted count; the command is
given), **[header]** (module docstring only) or **[estimate]**.

Sources.
- Upstream: `/home/sam/repos/clones/lean/con-leche` at `e3f386afa`, read through `git show` and
  `git archive` only. Snapshots were extracted to
  `/tmp/claude-30033/s/547012732037/scratchpad/d13/{s1,oct4,fork}` (S1 `445b9cf4a`, `7efab414`,
  fork `ae0c0c4e`).
- IxCK: `/home/sam/repos/forks/ix-e2e-soundness/IxCK/Kernel` at `f92ec802`, on branch
  `sb/e2e-soundness`.
- The host kernel tree with cheap projections: `/home/sam/repos/forks/ix` at `ed26ff03`, with
  42 changed files (+4,383/−3,170) uncommitted. Every one is in the base kernel (`Core`, `Knot`,
  `InferLemmas`, `Deep`, `RedBridge`, `DefEqBridge`, `Cached/*`) and none is in an inductive
  route **[measured: `git -C /home/sam/repos/forks/ix diff --stat`]**.
- Scripts: `/tmp/claude-30033/s/547012732037/scratchpad/d13tools/{closure.py,runlemmas.py}`.
  Outputs: `…/d13/{payload.txt,payload.oct4.txt,runlemmas.final.tsv,runlemmas.classified.tsv}`.

The payload was recomputed and matches D12. The import closure of
`Model/Inductives/DeclBlockStep.lean` at S1 has 489 files and 205,789 lines. Of these, 234 files
(104,317 lines) are absent from the fork and from IxCK
**[measured: `closure.py s1 ConLeche.Model.Inductives.DeclBlockStep`, then a path filter against
`fork/` and `IxCK/Kernel/`]**. At `7efab414` the payload is again 234 files, 104,190 lines: it
gains `Kernel/Basis/And.lean` and loses `Model/Inductives/BlockPosRunCont.lean` **[measured, same
method]**.

---

## 0. Verdict

**Go, with conditions. Port from `7efab414`, not from S1.**

- **Snapshot.** `7efab414` is S1 plus two changes, and both are ones IxCK wants.
  - The cheap-projection merge (`8afe1815c`): `whnfCore` gets a mode argument, which is the shape
    of IxCK's new host kernel.
  - Tasks #326/#327: the lfp clause records accessibility instead of monotonicity. This deletes
    the second positivity consumer (`blockCtorPos_of_run`, `monoTuple_of_holes`,
    `blockFitsMono_of_pos`, `BlockPosRunCont.lean`).

  Both snapshots are on Lean v4.33.0. Nothing between them is a soundness fix (§3, §4)
  **[read: commit subjects and messages in `445b9cf4a..7efab414`]**.
- **Ordering with annotation removal.** The other 0.5 work item changes the choice. If IxCK
  removes binder annotations from its base *before* the port, and does so the way upstream did,
  port the payload from `e74d32ad8` instead (§3). Otherwise about 16% of the payload's lines are
  edited twice.
- **Nothing found makes the port unsound.** The obstacles are engineering ones. One of them is new
  since D12 and sets the conditions below.
- **What is new since D12.** IxCK's rules tier is not a model of `whnf`.
  - IxCK's `Rules.Red` has 9 constructors that S1's lacks: `appArg`, `deltaThm`, `eqProof`,
    `defEqClosed`, `natZeroLit`, `strLitFold`, `natPred`, `natAddSucc`, `natAddZero`.
  - IxCK's `Rules.DefEq` has 8 more: `natOffset`, `unitLike`, `proofIrrelTy`, `unitLikeTy`,
    `structEtaTy`, `eqProof`, `instClosed`, `transClosed`.

  All of these are there for the IxVM refinement **[read: `Rules/Rel.lean:201-500`; constructor
  lists compared with `awk` over both `Rules/Rel.lean`]**. So a relation-level restatement keeps
  every *semantic* fact the payload uses about reduction, because IxCK proves `red_sound` for its
  wider rules. It loses three *syntactic* facts the payload proves of the reference functions:
  - functionality (two runs on the same input give the same output);
  - "reduction introduces no member constant";
  - unconditional scoping of a reduct.

  The IxVM circuits consume inductive routes at `rulesJ`/`rulesJND` (§6), so the theorem must
  hold there. The facts above must therefore come from the record's structure or from cheap
  executed checks, not from properties of `J`. See §1 and §2.
- **Conditions.**
  1. The D12 §8.3 experiment, re-scoped as in §7.3.
  2. An owner decision on IxVM-A, which D12 did not size (§6, §7).
  3. An owner decision on retiring the native route (§6). I recommend retiring it.

---

## 1. The run lemmas

### 1.1 Regenerated list

D12's file `runlemmas.txt` is gone, and its exact selection rule is not recorded. I used this one:

- (a) a theorem in a base (non-payload) closure file whose statement, before `:=`, mentions a
  reference-run function: `inferTypeCore`, `inferTypeIO`, `whnf`, `whnfCore`, `isDefEqCore`,
  `annotateCore`, `ensureSortCore`, `fueledOps` or `pureFns`;
- (b) any closure theorem whose name starts with one of those function names (plus
  `checkConstantVal_` and `annotate_`), including payload-local ones.

A use is a whole-word occurrence of the short name in a payload file, with qualified uses
counted and the definition line excluded.

**Result: 84 lemmas, 278 uses, 40 payload files.** Of these, 59 lemmas (188 uses) are defined in
the base and 25 (90 uses) in the payload **[measured: `runlemmas.py` plus the name-prefix grep;
table in `runlemmas.final.tsv`]**. D12's 67/247/73 used a different, unrecorded rule; its 73 files
look like the broader count below.

Broader footprint: 86 payload files (51,015 lines, `Verify/Cached` excluded) mention a run
function, and 55 mention `fueledOps`. In total, `fueledOps` occurs 344 times, `whnf` 114 and
`inferTypeCore` 111 **[measured: `grep -lE 'fueledOps|\binferTypeCore\b|\bwhnf\b|…'` over the
payload]**.

### 1.2 Classes, at the rules package `rulesJ`

Per-lemma table: `runlemmas.classified.tsv` (class, name, uses, files, where defined,
counterpart). **[read: each counterpart was opened in IxCK; each S1 lemma's statement was read for
the hard classes, otherwise judged by its name and file]**

| class | lemmas | uses | meaning | IxCK counterpart |
|---|---|---|---|---|
| V: vanish | 9 | 38 | fuel bookkeeping: `inferTypeCore_zero/succ/mono/pos`, `inferTypeCoreIO_succ`, `ensureSortCore_mono`, `whnf_mono`, `isDefEqCore_succ`, `fueledOps_inferType` | none needed: `J` has no fuel |
| V*: vanish with N | 4 | 12 | `whnfCore_succ`, `whnf_def`, `inferTypeIO_on/off`, used only inside `NfMemberFree`'s knot induction | — |
| B: bridge | 3 | 20 | `inferTypeCore_bridge` (15 uses), `whnf_bridge`, `isDefEqCore_bridge` | identity at `rulesJ`; at `runJ` the bridge itself (IxCK has `Verify/Rules/Bridge.lean:40-52`) |
| S+: scoping, exists | 7 | 42 | `acceptedReads_of` (15), `annotate_syntax`, `annotateCore_WScoped`, `inferTypeCore_WScoped`, `annotateCore_noProjAt`, `inferTypeCore_projSlotsOk`, `inferTypeCore_noProjAt` | `JudgeSound.accepted`, `JudgeFrames.annot_*`, `InferFrameJ`, `JudgeInv.annot_noProjAt`, `infer_projSlots` (`Model/JudgeRules.lean:443`) |
| S−: scoping, missing | 3 | 11 | `whnf_WScoped`, `whnf_looseBVars`, `whnf_fvarLeaves` (unconditional) | **none**. `RedSem` (`Model/Rules/Motive.lean:71`) gives the reduct's frame only for a subject that reads and is graded |
| S~: depth | 3 | 5 | `inferTypeCore_depth_inv`, `isDefEqCore_depth_inv`, `whnf_depth_inv`: *the same run* at two depths | partial: `infer_tr`/`red_tr`/`defEq_tr` (`Rules/Transport.lean:199-491`) transport a derivation; the equation-of-runs form does not exist |
| I+: inversion, exists | 14 | 46 | `inferTypeCore_{forall,app,app',const,fvar,sort}_inv`, `inferTypeCore_forallE_eq`, `ensureSortCore_inv/sort/sort_eq`, `whnf_sort`, `whnf_forallE_eq`, `whnf_sort_eq`, `inferTypeCore_mkAppN_sort` | `Infer.*_inv`, `Red.rigid`, `Red.sort_eq` (`Rules/Inversion.lean:55-174`); `JudgeInv` (`NativeJudge.lean:56`); `infer_spine_sortR` (`JudgeRules.lean:505`) |
| I0: inversion, new but easy | 15 | 54 | `inferTypeCore_{lam,letE,proj}_inv`; `inferTypeCore_mkAppN_fn_inv` (10), `_mkAppN_args`; payload telescope lemmas `inferTypeCore_openPis_body` (10), `_forallE_peel`, `_forallE_dom'`, `_openPis_sortZ/dom/dom_sort`, `_mkAppN_endsInSort_len`, `_forallE_dom_sort`, `_forallE_dom`; `whnf_facts` | none yet. Each is a `cases` on `Infer` (which has no `letE` rule) or iterated `Infer.app_inv`/`forallE_inv`; `whnf_facts` is already `red_sound` upstream |
| F: functionality | 1 | 3 | `inferTypeCore_spine_defeq` (two runs of the head's inference equated) | **none**: `Infer` at `.app` is not functional (its `Red tf (∀…)` premise is not) |
| N: member-freeness | 3 | 8 | `whnf_occDeep`, `whnf_nestOcc_zero`, `inferTypeIO_occDeep_of` | **false at IxCK's `rulesJ`**, see below |
| N*: vanish with N | 12 | 12 | `whnf_app_inv`, `whnfStep_inv`, `whnf_proj_inv`, `majorToCtor_inv`, `prepareMajorFueled_ind`, `projLitToCtorFueled_inv`, `litMajorToCtorFueled_inv`, `inferTypeCoreIO_{app,lam,letE,proj,forall}_inv`, all used only in `NfMemberFree.lean` | — |
| R: installer records | 10 | 27 | `checkConstantVal_inv` (12), `_typeWF`, `_lps`, `isDefEqCore_self`, `checkBlock{Tail,Pass,Ctors,Positivity,Classes}_datF`, `classRecTysOk_datF` | replaced by the restated record (`ConstantValCheckJ`, `ConstantValCheckJ.typeWF` at `NativeJudge.lean:96`) and by IxCK's own twin-equality proof |

Totals: 84 lemmas and 278 uses. They split three ways:

- **No work: V, V\*, B, S+, I+ (37 lemmas, 158 uses).**
- **Easy new rules-tier lemmas: I0, S~ (18 lemmas, 59 uses).**
- **Hard: S−, F, N plus the N\* and R families (39 lemmas, 61 uses).** The hard ones are listed
  next.

### 1.3 The hard ones

1. **Member-freeness (`NfMemberFree.lean`, 1,508 lines) [read: 1-80, 580-640, 900-1000].**
   - What it proves: `whnfPres_occDeep` is a joint fuel induction over `whnfCore`, `whnf`,
     `inferTypeCore` and `inferTypeCoreIO`, showing that reduction introduces no constant of the
     block being checked. `posD_nfFree` lifts this to the walk's normal forms.
     `memberCtorD_nestOcc_zero` feeds it to `BlockHoleGrade.lean:589`, where the datum's field
     shapes are built **[read]**.
   - Why it fails at IxCK's `rulesJ`: `Red.eqProof` lets a member-free constant `c` reduce to
     `K c T`, given `rfl : c = K c T` with `K := fun a _ => a` and `T` a member former already
     stored. `Red.defEqClosed` is similar **[read: `Rules/Rel.lean:279-306`; the counterexample
     is mine, not compiled]**.
   - Fix **[estimate]**: the installer tests each stored, normalised constructor type with
     `occDeep memberNames = false` (one syntactic scan per constructor). The proof then reads the
     test instead of the induction.
   - This test never fails on honest input. The executed whnf is a function, and upstream's
     induction is a proof of that.
   - IxCK's native route already solves the same problem differently: it re-checks a normalised
     constructor from scratch (`normCtorVal`, `Inductives/SumInstall.lean:194-204`) **[read]**.
2. **Functionality [read: `PosDerivFun.lean` 1-40; grep sites].**
   - `posD_fun`: "every rule reads the kernel's whnf of its input (a function)". It ties the
     walked normal form that the recursor stage reads from the run's record (`NestCtorNf`, K.53′)
     to *any* derivation of that constructor. It is used by `PosDerivInv.lean`.
   - Model files also equate two runs: `BlockRecPreRun.lean:1370-1371`,
     `GenClsFrame.lean:241,253,1214`, `GenRecParams.lean:101`, `StructFrameKit.lean:114,128`. That
     is 8 `Except.ok.inj (h.symm.trans h')` sites on inference or sort runs in 4 files, a lower
     bound **[measured: `grep -n "Except.ok.inj"` over the `Model/` and `Semantics/` payload files
     at `7efab414`]**.
   - Constant-headed sites can use the rules-tier uniqueness that `infer_spine_sortR` already
     takes as `huniq`. Application-headed sites cannot.
   - Fix **[estimate]**: the restated record carries the one run's normal-form table together
     with the derivation that produced it, so consumers never compare two derivations. This
     reworks `PosDerivInv` (1,120 lines) and `PosDerivFun` (255), plus the sites above.
3. **Unconditional scoping of reducts** (S−; also `NestNfScope.lean`, 16 `Except.ok.inj` uses).
   - At sites where the subject reads, `RedSem` already gives the frame. Elsewhere, either an
     induction over the mutual `Red`/`DefEq`/`Infer` (25 + 29 + 11 constructors) is needed, or an
     executed `wscopedB` test on the reduct **[estimate]**.
   - I did not check whether `Red` preserves scoping unconditionally. `eqProof`'s right side is
     only known to be inferred.

---

## 2. `Judgements.whnf`

**Adding the field is mechanical. Using it is not (§1.3).** [read: `Semantics/DeclJ.lean` in
full; `Model/JudgeRules.lean:1-140, 520-639`; `Model/IndRenRecord.lean:30-80`;
`Model/PartitionCoherence.lean:40-110`; `Verify/Silent.lean:1760-1800`;
`Verify/CoreFastThmBlind.lean:1370-1420`; `Verify/InductivesFast.lean:190-230`;
`Model/ClaimsJ.lean:75-109`; `Model/JudgeSound.lean`; `Model/Inductives/NativeJudge.lean`]

Sites that must supply the field, and what discharges each:

| site | new field | discharged by |
|---|---|---|
| `runJ` (`DeclJ.lean:64`) | `whnf μ env F d e = .ok w` | definition |
| `rulesJ` (`JudgeRules.lean:66`) | `Red env d e w` | definition (its `sort` is already `Red … (.sort u)`) |
| `rulesJND` (`CoreFastThmBlind.lean:1378`) | `RedND env d e w` | definition |
| `renameJ`, `shapeJ` (`IndRenRecord.lean:44,54`) | `J.whnf` | definition |
| anonymous `J0` (`CoreFastThmBlind.lean:1403`) | `True` | trivial |
| `JudgementsHom` (+ `rulesJND_to_rulesJ`) | map | `redND_self` |
| `RulesPack` (+ `rulesPack_rulesJ`, `hJ0`) | `Red → J.whnf` | identity / trivial |
| `FastOpsPack` (+ `fastOpsPackNat_of_rulesPack`) | `ops.whnf = .ok w → J.whnf` | `whnfFast_soundP` (`Verify/CoreFast.lean:6682`, concludes `Rules.Red`) |
| `JudgementsWeaken` (+ `rulesJND`, `rulesJ` instances) | weakening | `RedND.weaken_thmBlind`, `Red.weaken` (`Rules/Transport.lean:639`) |

That is 6 instance definitions and 4 per-field structures with about 6 instances, each discharged
by an existing lemma **[measured: `grep -rn "Judgements md where"` and per-structure greps]**.

No existing theorem generic in `J` needs a new case. They read only the record fields they
mention, and no existing record mentions `whnf` **[read: `DeclJ.lean`; spot-checked the `mapJ`
and `weaken` families]**. The `mapJ`/`weaken` lemmas are needed only for the new block record.

New property fields: a `whnf` claim in `JudgeSound` with `RedSem`'s shape. It holds at `rulesJ`
by `red_sound` (`Model/Rules/Sound.lean:46`) and at `runJ` by `whnf_bridge` plus `red_sound`
(verified mode). The frame fields, if kept, hold at `runJ` from `whnf_WScoped`/`whnf_looseBVars`/
`whnf_fvarLeaves` (`Verify/InferLemmas.lean:3205`, `InferLeaves.lean:699-713`), and at `rulesJ`
only with §1.3 item 3.

Size: 0.2-0.4k mechanical lines plus 0.3-1k for the claim and frames **[estimate]**.

**`PosD` over it.** At `7efab414`, `PosD` has 12 rules. Its premises use `ops.whnf` 6 times,
`ops.inferType` twice, `ops.ensureSort` once, and the pure `nestInstType` 3 times **[measured:
`awk '/^inductive PosD/,…' | grep -o 'ops\.[a-zA-Z]*'`]**. Replacing `ops` by `J.whnf`, `J.infer`
and `J.sort` is a textual change. The semantic consumers (`posD_red`, `whnf_facts`, `red_whnf`)
already go through `whnf_bridge` and `red_sound`, so at `rulesJ` they lose a step
**[read: `NestPosRed.lean:187-213`, `PosDerivNodes.lean:219-232`]**. Three properties used of
`PosD` do not restate: functionality, member-freeness and unconditional scoping (§1.3). The
inversion `nestPos_deriv` is generic in `ops : CheckerOps CheckM`; generalising its monad to
IxCK's `SilentM` is part of the first-order twin.

---

## 3. Which snapshot

Payload changes. All `git diff --shortstat` over the directories `Model/Inductives`,
`Verify/Inductives`, `Semantics/Tower`, `Semantics/Inductives`, `Model/Annot` unless a file list
is named **[measured]**:

| range | result |
|---|---|
| S1 → `8afe1815c` (cheap projections) | 2 files, +13/−14. Over the payload file list: 8 files, +30/−31. The proof edits are `NfMemberFree.lean` (23 lines) and `GenRecStage.lean` (`isDefEqCore_self`, 4); the rest is the `whnfCore` mode argument in `Kernel/Inductives/*` |
| S1 → `7efab414` | 38 files, +591/−867. Over the union of both payload lists: 47 files, +819/−946 (the brief's 44/+660/−885 used another file set) |
| commits in it touching the payload | only #326 (`c48569775` +42; `f16b10962` +199/−153; `0351da5dd`), #327 (`ea84210ef` +557/−872) and the cheap-projection merge (`4cb6dda5c` +13/−14) **[measured: `git log --first-parent --shortstat 445b9cf4a..7efab414 -- <payload>`]** |

#326/#327 are a simplification **[read: commit messages]**:

- `functor` (monotone ∧ maps ∧ closed) becomes `maps` plus `acc : AccW`, with closure and
  monotonicity derived;
- the positivity-to-monotonicity path is deleted;
- the result is net −227 lines on the payload (the four commits sum to +799/−1,026).

`#327` is labelled "(spike)", but it is on master's first-parent line.

**So `7efab414` is the better source.** Its `whnfCore` matches the cheap-projection host kernel.
The payload's few run-tier edits for it are already made. It has one positivity consumer
(accessibility) instead of two.

**Look-ahead: annotation removal.** The series #339-#350 completes with `e74d32ad8`
(2026-10-13, "Task #342: con-leche without binder annotations"), on `v4.35.0-rc3`. The toolchain
bump is `c1ea11cb0` (2026-10-04, v4.33.0 → v4.35.0-rc3, not v4.34) **[measured: `git log
--first-parent 7efab414..e3f386afa`, `git show <rev>:lean-toolchain`]**.

| `git diff --shortstat` over the five directories | files | + | − |
|---|---|---|---|
| `7efab414..e74d32ad8` | 224 | 16,020 | 21,958 |
| of which the toolchain bump `7efab414..c1ea11cb0` | 114 | 644 | 644 |
| of which annotation removal `c1ea11cb0..e74d32ad8` | 224 | 15,521 | 21,459 |
| per directory (`7efab414..e74d32ad8`): `Model/Inductives` | 155 | 12,813 | 11,695 |
| `Verify/Inductives` | 33 | 1,299 | 1,699 |
| `Semantics/Tower` | 5 | 1,669 | 1,729 |
| `Semantics/Inductives` | 6 | 239 | 371 |
| `Model/Annot` (deleted as a directory; files moved to `Model/Env`, `Model/Reading`, `Verify/Denote`) | 25 | 0 | 6,464 |

Restricted to the 234 payload files, with renames followed (`git diff -M --numstat 7efab414
e74d32ad8 -- ConLeche`, mapped back), **228 of 234 files change, +14,168/−16,810: 16% of the
payload's 104,190 lines are deleted or rewritten**. By layer: `Model/Inductives` 17%,
`Verify/Inductives` 11%, `Semantics/Tower` 26%, `Model/Annot` 28%, `SetModel` 7% **[measured]**.

A sample diff (`BlockModelRecords.lean`) shows mostly mechanical edits: `AnnotTerm` becomes
`Term`, binder-data components are dropped (`.map (·.2.2)`), and projections shift (`.2.2.1` to
`.2.1`). There are also deleted lemmas and new invariants (the "restricted model" `typeU`,
level-indexed `PUnit`) **[read: diff of one file; commit subjects]**.

So: porting the annotated payload and then removing annotations in IxCK re-edits about 15-17k
payload lines, touching nearly every file. This is not a large part of the *proof ideas*, but it is
a second full pass over the text **[estimate from the upstream figure; IxCK's own removal design
may differ]**.

The way out: if IxCK's annotation removal lands first and follows upstream's design, port from
`e74d32ad8`. That needs a v4.35.0-rc3 → v4.34.1 back-port of the payload's toolchain edits: 644
lines each way in these directories, almost all deprecated-name renames (`if_pos` →
`ite_eq_left`, `Nat.div_eq` → `Nat.div_eq_ite`) **[read: `c1ea11cb0` message]**.

---

## 4. #443 (`d260c8fbe`)

**S1 does not use the vacuity argument and is not affected.** [read: the commit, and DESIGN
"#443", "#443 cont.", "#443 cont. 2" at `d260c8fbe~1`, lines 111496-111700]

- Task #443 (2026-11-06) set out to discharge `FormerRuns` (#463). That hypothesis came with
  modular checking: an importer re-reads a home module's run of a *definition-headed* former's
  telescope (`familyTelescope`, #480).
- The vacuity route was option (e): reading those runs only "along fits". It fails for a
  container's group mates. The repair, (g), runs `familyKeyCheck` for every group member in
  `nestFrame`.
- At S1, none of this machinery exists:
  - `FormerRuns`, `FamilyRead` and `familyKeyCheck` do not occur **[measured: `grep -rn` over
    `s1/ConLeche`]**;
  - `nestFrame` types only the head's instantiation (`ops.inferType … (mkAppN (.const head us)
    ds)`), and the hole types come from stored formers' syntactic telescopes (`nestInstType`;
    `nestArity`: "a stored inductive's type is a syntactic telescope ending in a sort")
    **[read: `Kernel/Inductives/Positivity.lean:1290-1360` at S1]**.

  So S1's sorry-free theorem neither needs nor uses the argument. It is neither unsound nor
  incomplete on this account. The same holds at `7efab414`, which predates #463/#480.
- **Residual risk for IxCK [estimate]:**
  - IxCK's native route accepts formers declared at a definition (task #195,
    `NativeParts.lean:575-590`), and IxCK glues partition leaves (`Model/PartitionCoherence.lean`).
  - If the ported route must accept definition-headed formers, and leaves re-read one another's
    telescope runs, IxCK meets #443's situation. It should then take (g) as executed code: one
    spine check per mate per frame, ±0.01% upstream.

---

## 5. `unitLike` and `PUnit`

**No payload proof depends on `DefEq.unitLike` being absent. Coverage depends on `PUnit` not being
pinned.** [read/measured]

- **`DefEq.unitLike`.** S1's rules `DefEq` has `structUnit`, but no `unitLike`/`unitLikeTy`; IxCK
  has all three. The payload never inverts `Rules.DefEq`, `Red` or `Infer` directly: 4
  occurrences, in `RecCheckScope`, `BlockRecTyping` and `BlockRecRule`. It consumes them through
  `infer_sound`/`defeq_sound`/`red_sound` (28 uses), which IxCK proves for its wider rules
  **[measured: grep for `Rules\.(Red|Infer|DefEq)` and `*_sound` over the payload]**. The
  capability `caps.unitlike` and its law `UnitLaw` exist at S1 too (`BlockCaps.lean`,
  `StructFrameKit.lean:349`).
- **`PUnit`.** S1 keeps the term-layer constants `.punit` and `.punitUnit` (tower terminators)
  but has no `.punitRec`, and its `BasisKind` is `eqK natK emptyK falseK quotK`. IxCK's is
  `eqK natK punitK emptyK falseK quotK`, with `BConst.punitRec` **[read: `Term/Syntax.lean:130-182`
  both sides; `Kernel/Env.lean:334/343`]**.
  - `LfpCover.cover` needs a recorded lfp block for every stored inductive except `Quot`
    (`Model/Cover.lean:374`). The hand-written basis clauses in `Model/BasisLfp.lean` (669 lines)
    cover only `Empty`, `False`, `Nat` and `Eq` **[read: header]**.
  - So IxCK needs either a hand clause for `PUnit` (about 0.1-0.3k lines on the `lfp0` pattern;
    note `injNePt`'s comment that pinned `PUnit` "denoted `pt`", `BlockLfp.lean:317-320`) or to
    unpin `PUnit` **[estimate]**.
- **Smaller dependencies.**
  - `reservedBasisNames_str_rec` (`BlockDatum.lean:153`) is proved by `simp +decide` over the
    concrete list, so it must be re-proved for IxCK's list and keys.
  - `BConst` gains `.lfpTuple k` additively; any exhaustive match over `BConst` in the payload
    gains a `.punitRec` arm (not counted).
  - `NfMemberFree`'s rescue analysis (`majorToCtor_occDeep`) is moot under §1.3.

---

## 6. Cover for IxCK's other routes, and how many routes

**The encodings agree at the set level, so a k = 1 bridge is possible. But one route is cleaner
and is what "fix the kernel once" asks for.** [read]

Comparison of IxCK's native carrier with `LfpClause` at `7efab414`'s S1 ancestor
(`Model/Annot/BlockLfp.lean:120-335`; IxCK `Semantics/Tower/FixLeafI.lean:1-40, 200-300`,
`FixFamI.lean:1-40`):

- **Shared atoms.** `sumSet`, `inj i a = spair (vnat i) a` and `mkTower` are the fork's on both
  sides (`SetModel/TaggedSum.lean`).
  - Both fibres are "tagged towers of constructor fields ending in an index check".
  - IxCK's chain ends in `idxEqAV (eqsXI …)`, the constructor's index expressions against
    `projAV l t`. Upstream's `HFits` has `interp … (resIdx …)[l] = projS l t`.
  - Both use the point at `w = 0` (`LfpClause.mkZero`; IxCK `fixFunVI_closed_zero`).
- **What a k = 1 bridge would need [estimate 2-4k]:**
  - `lfpFamSet … = lfpTuple … 1 … 0`, by leastness both ways;
  - upstream's "fields with holes" built from IxCK's classified slots (`slotXI` with
    `tuplerAV`), with a reading lemma per slot kind;
  - **accessibility**, since `7efab414`'s clause records `acc : AccW`. IxCK has monotonicity
    (`fixFunVI_mono`) and a closed-family witness, not accessibility;
  - `fieldsOk` (`FieldsOkB`), `idxOk`, `resIdxFit`, `pars*`;
  - `LfpStored`/`LfpReads`/`LfpCtorReads` against IxCK's *normalised* stored constructors (unread);
  - `IndCaps.all` for `LfpCover.all`, and `LfpOwn`.
- **What re-routing deletes [measured: `wc -l` over file globs; an upper bound, since `Struct*`
  files may be shared with structure tables]:**

  | part | files | lines |
  |---|---|---|
  | `Inductives/{Native,Sum,Struct}*` | 9 | 3,148 |
  | `Verify/NativeFast.lean` + `Verify/InductivesFast.lean` | 2 | 3,818 |
  | `Model/Inductives/{Fix,Native,DeclNative,Sum,Struct}*` | 69 | 27,594 |
  | `Semantics/Tower/Fix*` + `Semantics/Inductives/DeclNative*` | 15 | 10,337 |

  That is about 45k lines.
- **Reasons for one route:**
  - AGENTS.md "one copy, one decision": positivity would otherwise be implemented twice
    (`recPositivity` and the walk), and R28 M4 stands.
  - R28 must-fix 3: the native route accepts a forged one-recursor family on
    `T | mk : (fun _ => T) (Option T) → T`.
  - A kept fast path needs "one equality or refinement theorem" to the general one. Native
    acceptance implying uniform acceptance with the same output is a third proof, not a saving.
  - Upstream did exactly this at FLIP: "k = 1 is an instance of the general route".
- **Reasons to keep it:**
  - measured circuit cost at k = 1, if the ported walk is slower;
  - the existing IxVM refinements. Both circuits consume the routes at the rules tier:
    `IxCCAiur/IxVM/RouteAgree.lean:911` (`IndRoutesJ rulesJND`) and
    `IxVM_A_Refinement/Assembly/NativeBlockRegister.lean:213` (`IndRoutesJ rulesJ`).
    60 IxVM-A refinement files (47,561 lines) mention the native route and 229 mention the
    modeled one **[measured: `grep -l 'DeclNativeRunJ|nativeParts?|NativeParts|checkNative'` and
    `grep -l 'DeclIndRunJ|Modeled|modeled'` over `IxVM_A_Refinement`]**.

**Recommendation.** Route single blocks through the ported installer and delete the native pair,
subject to a k = 1 circuit measurement (the no-slowdown constraint). The recursor-twin route
(`DeclRecTwin`, recursors only) installs no `indInfo`, so coverage is unaffected. It still has to
be reconciled with generated recursors (unread).

---

## 7. Sizes (revising D12 §8.1)

### 7.1 Port from `7efab414`

| item | lines | kind | basis |
|---|---|---|---|
| payload taken as text | ~101.3k | imported | 104,190 minus `Verify/Cached` 2,853 **[measured]** |
| of which changed while adapting to `rulesJ` | 10-20k | rework | §1: hard classes, 55 files parameterised by `fueledOps`, `PosDerivInv`/`PosDerivFun`, `NfMemberFree` replaced **[estimate]** |
| mechanical adaptation (`md`, `Key`, `LevelParam`, `letE`, `BinderMeta`, deprecations) | touches most of the 101k | mechanical | D12 §5b; deprecations ≈ `c1ea11cb0`'s 644 lines **[estimate]** |
| base pulled along, plus a `PUnit` clause | 2.1-4.3k | new/changed | D12 §5b + §5 **[estimate]** |
| `Judgements.whnf` and friends | 0.5-1.4k | new | §2 **[estimate]** |
| executed member-freeness and scope checks, with their proofs | 0.03-0.1k executed, 0.2-0.5k proof | new | §1.3 **[estimate]** |
| cover for other routes | ~0 if re-routed; 2-4k if bridged | new | §6 **[estimate]** |
| first-order twin, equality, `rulesJ` inversion | 13-22k | new | D12 §5c, unchanged **[estimate]** |
| **authored or changed** | **26-48k** (re-routed); **28-52k** (bridged) | | on top of ~101k imported |
| deleted | up to ~45k native stack + D11's ~30k modeled proof | | §6 **[measured upper bound]**, D11 |
| annotation removal after the port | +15-17k changed | | §3 **[measured upstream; estimate for IxCK]** |
| IxVM-A refinement of the new route | **unsized** | | §6; today's native refinement alone is 60 files / 47.6k lines **[measured]** |

Main risks, revised: (1) §1.3, the relation-level package; (2) IxVM-A; (3) ordering with
annotation removal.

### 7.2 Re-derivation

D12's 45-90k **[estimate]** is unchanged.

### 7.3 The experiment, re-scoped (one week, described only)

- **Days 1-2:** as D12 §8.3, but from `7efab414`: `LfpTuple`, `SetModel/{Access,GraphRec,
  HoleClose,NestRec,NestRecCls,UnionRec}`, `HoleMono`, `BlockLfp`, `BlockLfpMono`, the
  `lfpTuple` constant.
- **Days 3-5:**
  - add `Judgements.whnf` (§2);
  - restate `PosD` over `J`;
  - port `posD_red` and `posD_acc`'s `const`/`pi` cases at `rulesJ`;
  - **and** restate one functionality consumer (`GenRecParams.inferTypeCore_spine_defeq` or the
    `NestCtorNf` tie in `PosDerivInv`) with the run's table carried in the record. This decides
    §1.3 item 2, the one D12's experiment would not have met.
- **Output:** churn per layer; for each of §1.3's three facts, whether the record-or-check
  workaround closes it; go/no-go.

---

## 8. Still unread or unsettled

- `Positivity.lean`, `GenRec.lean`, `RecCheck.lean` and `BlockInstall.lean` bodies, at either
  snapshot; also D12 §9 step 4 (the front gate `G`).
- `PosDerivInv.lean` beyond theorem headers. How deep the `NestCtorNf`/`posD_fun` dependence goes
  is estimated, not read.
- `NestNfScope.lean`: whether its 16 uses need unconditional scoping or only `RedSem`'s
  conditional form.
- Whether IxCK's `Red` preserves `WScoped` unconditionally.
- `LfpStored`/`LfpReads`/`LfpCtorReads` (`EnvModelM.lean` after line 260) against IxCK's
  normalised native constructors. This decides the k = 1 bridge's real size.
- Structure projections and η on the uniform route (`BlockStageTables`, `DeclBlockEta`). These
  are D12 §1.8 and §9 step 5, with the `projAV`/`projNodeAV` conflict.
- IxVM-A: whether it stays in 0.5, and the cost of refining a positivity walk and recursor
  generation there.
- The recursor-twin route under generated recursors.
- `e74d32ad8`'s payload against the design IxCK's annotation removal will take.
- Circuit cost of the ported walk at k = 1.
