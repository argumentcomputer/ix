# D10: port upstream con-leche work onto IxCK, or re-base IxCK on upstream?

Read-only sizing study for PLAN decision 14. Nothing was built, run through `lake`, or edited.

Trees:
- Ix: `/home/sam/repos/ix.e2e-soundness` at `29e4825e0` (branch `sb/e2e-soundness`), Lean v4.34.1.
- Upstream: `/home/sam/repos/clones/lean/con-leche` at `e3f386afa` (2026-12-16), Lean v4.37.0. The
  clone was not fetched (the brief forbids it), so "HEAD" below means `e3f386afa`.
- Fork point: `ae0c0c4e` (2026-09-21, Lean v4.33.0), plus seven files at `3ca9e2fe7`, as
  `IxCK/Kernel/NOTICE` records.

Options, as the brief names them:
- **(P)** keep the IxCK base and port selected upstream work onto it.
- **(R)** take upstream HEAD as the kernel and re-apply Ix's additions on top.

Effort classes: **days** (under one week), **weeks** (one to six), **months** (more than six weeks),
all for one agent working serially with build cycles of tens of minutes. They rest on an assumed rate
that I did not measure: 1.5 to 4k lines per day for proof that is adapted from an existing proof, and
0.5 to 1.5k lines per day for new proof. Halve or double the rate and every figure moves with it.

## 0. Answer

**Recommended: (P), in one specific form, and not (R) for 0.5.** Merge IxCK forward to the last
upstream commit that is still on IxCK's toolchain line, `7efab414` (2026-10-04, Lean v4.33.0, 2,286
commits after the fork). That commit already has the uniform inductive route, the deleted modeller,
generated recursors and cheap projections, and still has the annotated checker. Then stop and decide
again.

| | Size | What it reaches |
|---|---|---|
| (P), first stage: merge to `7efab414` | 4 to 6 months | no models, no channel 7, no projection rewrite, cheap projections |
| (P), every port in section 4 | 7 to 11 months | the above plus annotation-free checker, theorem over input, level code |
| (R) to HEAD | 7 to 12 months, **plus** a repository-wide toolchain move of unknown size | everything upstream has |
| PLAN W1 as designed (D8), for comparison | 1.5 to 3 months | models stay prover advice, confined by new checks |

The three reasons, each measured below:

1. **(R) has a prerequisite outside the kernel.** Upstream HEAD needs Lean v4.37.0; Ix is 4.18
   million lines of Lean on v4.34.1. No upstream commit after 2026-10-04 is on v4.34 or older
   (section 5.1).
2. **The uniform route alone leaves the rules tier almost untouched; everything after it does not.**
   At `7efab414` `Rules/` differs from the fork by +56/−94 lines and one removed constructor. At HEAD
   11 constructors are removed and 39 added, and binders lose their annotation. The rules tier is the
   target of the first-order cores' proofs (43k lines) and of IxVM-A's refinement (488k lines)
   (sections 1.3, 3).
3. **Most of what (R) deletes is deleted by that first stage already:** 70k of the 109k inherited
   lines upstream has deleted, and the 16k lines of Ix's own modeled-route files (section 5.3).

(R) is the better end state: one coherent, gated tree of 275k lines instead of 392k, three core
variants instead of five. It becomes the right choice if the facts in section 8.3 change.

## 1. The divergence, measured

### 1.1 Upstream since the fork (`ae0c0c4e..e3f386afa`)

5,040 commits, 437 on the first-parent line. Whole repository: 2,789 files changed, +1,251,600 /
−209,633 lines.

| Top-level directory | Files | Added | Removed |
|---|---|---|---|
| `tests/` | 1,556 | 726,224 | 3,467 |
| `ConLeche/` | 1,005 | 240,233 | 182,847 |
| `pins/` | 8 | 170,147 | 15,976 |
| root files (`DESIGN.md`, `OVERVIEW.md`, ...) | 15 | 53,156 | 2,280 |
| `whitepaper/` | 95 | 50,617 | 0 |
| `scripts/` | 71 | 10,270 | 769 |
| `docs/` (deleted) | 5 | 0 | 3,401 |

Inside `ConLeche/` (`git diff --no-renames --name-status`): 520 files added, 300 deleted, 189
modified. Rename detection at 50% similarity finds four renames. Of the 492 files there at the
fork, **three are unchanged** at HEAD (all in `SetTheory/`).

| Subsystem | Fork: files / lines | HEAD: files / lines | Added | Removed | A / D / M files |
|---|---|---|---|---|---|
| `Kernel/` top-level files | 28 / 13,644 | 28 / 11,586 | 7,247 | 9,305 | 7 / 7 / 21 |
| `Kernel/Inductives/` | 10 / 3,983 | 16 / 4,625 | 4,408 | 3,766 | 12 / 6 / 4 |
| `Kernel/Basis/` | 8 / 660 | 7 / 646 | 149 | 163 | 0 / 1 / 7 |
| `Cached/` | 7 / 5,361 | 16 / 8,565 | 6,403 | 3,199 | 10 / 1 / 6 |
| `Frontend/` | 20 / 16,287 | 36 / 11,719 | 9,253 | 10,776 | 31 / 15 / 5 |
| `Driver/`, `Json/` (new) | 0 | 26 / 6,972 | 6,972 | 0 | 26 / 0 / 0 |
| `Rules/` | 2 / 842 | 5 / 1,686 | 1,296 | 452 | 3 / 0 / 2 |
| `Model/` | 183 / 74,668 | 244 / 83,514 | 81,836 | 72,990 | 211 / 150 / 33 |
| `Verify/` | 128 / 69,578 | 248 / 122,406 | 105,739 | 55,956 | 175 / 55 / 73 |
| `Semantics/` | 66 / 23,264 | 27 / 7,576 | 6,598 | 22,286 | 18 / 57 / 9 |
| `SetModel/` | 8 / 2,610 | 21 / 5,975 | 5,183 | 1,818 | 16 / 3 / 5 |
| `SetTheory/` | 16 / 2,231 | 19 / 3,079 | 1,425 | 569 | 3 / 0 / 14 |
| `Term/` (deleted) | 3 / 515 | 0 | 0 | 515 | 0 / 3 / 0 |
| **All `.lean`** | **493 / 218,172** | **713 / 274,642** | | | |

Upstream's kernel today, executed against proof: about 44k lines are executed (`Kernel/` 16,857,
`Cached/` 8,565, `Frontend/` 11,719, `Driver/` 6,764, `Json/` and `Main.lean` 311); about 228k are
proofs, the rules tier and the set-theory layer.

How much of the fork-point text survives, by content and not by path: of the 131,122 lines longer
than 30 characters at the fork, 22,535 (17.2%) occur anywhere under `ConLeche/` at HEAD. Of 8,085
declaration names at the fork, 2,554 (32%) are still declared.

The largest merges on the first-parent line, `ConLeche/` only:

| Commit | Date | What | Files | Added | Removed |
|---|---|---|---|---|---|
| `445b9cf4a` | 09-30 | uniform inductive route merged (includes `4b5310049`, the modeller's deletion) | 695 | 113,542 | 94,586 |
| `8afe1815c` | 10-03 | cheap projections | 31 | 3,843 | 2,622 |
| `c1ea11cb0` | 10-04 | toolchain v4.33.0 to v4.35.0-rc3 | 247 | 2,211 | 2,199 |
| `e74d32ad8` | 10-13 | task #342, no binder annotations | 529 | 41,516 | 50,461 |
| `701d72aef` | 11-06 | task #480, the install reads the declaration group | 368 | 26,369 | 23,363 |
| `2969ec20a` | 11-21 | modular checking, challenge, theorems over the input | 325 | 53,663 | 4,950 |
| `5971f6e66` | 11-28 | pure tier without fuel | 219 | 7,592 | 11,670 |
| `ac7b9899d` | 11-29 | `Term` layer removed | 526 | 73,935 | 120,407 |
| `1b8e4fc30` | 12-10 | byte array literals (lean4#16917) | 158 | 10,888 | 2,141 |
| `65745f482`, `e3f386afa` | 12-16 | level comparison, tasks #677 and #678 | 62, 6 | 2,393 | 1,198 |

### 1.2 IxCK since the fork

This is a census of all 736 `.lean` files under `IxCK/Kernel/` (391,747 lines), not a sample. Each
file was mapped to `ConLeche/Kernel/X` or `ConLeche/X` at the fork (the seven NOTICE files at
`3ca9e2fe7`), both sides had `ConLeche`, `ConLeche.Kernel` and `IxCK.Kernel` rewritten to
`Ix.Kernel` and trailing blanks stripped, and `diff` counted lines.

| Class | Files | Lines in IxCK | Detail |
|---|---|---|---|
| Identical to the fork | 27 | 8,489 | all proofs |
| Modified from the fork | 419 | 196,206 | Ix added 29,296 lines and removed 20,474 of upstream's 187,384 |
| Ix-only (no file at that path upstream) | 290 | 187,052 | |

Totals:
- **Ix-only lines: 187,052.** Executed about 32.8k; proofs 133.5k; rules 3.3k; generated role data
  13.8k (`Ixon/RoleData.lean`); `X86/` 3.7k.
- **Ix's edits inside inherited files: 29,296 added lines.** Executed 10,238; proofs 17,966; rules
  and statements 1,092.
- **Upstream text still unchanged in IxCK: 175,399 lines** (45% of the tree).

How far the 419 modified files moved (added plus removed, over twice the upstream length): 52 files
under 2%; 168 between 2 and 10%; 165 between 10 and 30%; 34 over 30%. The largest: `Level.lean`
(+1,493), `Model/Inductives/FixStageRec.lean` (+1,084), `Cached/CoreC.lean` (+1,061), `ExprOps.lean`
(+1,024), `Frontend/InModel/Nested.lean` (+817), `Expr.lean` (+647).

**NOTICE is accurate in substance and stale in its counts.** It says 43 identical and 402 differing
of 445 inherited modules, and "over 220" of Ix's own. Today it is 27, 419, 446 and 290.

`IxCK/` outside `Kernel/` is all Ix's: `Ixon/` 14,019 lines, `Resource/` 68,988, `Fixtures/` 2,393.

### 1.3 The two together

What upstream has since done to the 446 files IxCK inherited:

| Upstream status at HEAD | Files | IxCK lines |
|---|---|---|
| Deleted | 282 | 109,356 |
| Modified (upstream removed 66,477 of their 91,301 fork lines) | 161 | 94,880 |
| Unchanged | 3 | 459 |

Only 6.8% of IxCK's substantive lines (16,411 of 241,884) occur anywhere in upstream HEAD.

A textual three-way merge, per inherited file that upstream changed (base: the fork; ours: IxCK,
normalised; theirs: the upstream commit named), run with `git merge-file -p` on scratch copies. A
clean textual merge says nothing about whether the result compiles.

| Upstream target | Files changed upstream | Merge clean | Conflicted | Conflict hunks | Lines inside conflict regions |
|---|---|---|---|---|---|
| `445b9cf4a` (09-30, uniform route) | 251 | 51 | 200 | 766 | 28,131 |
| `7efab414` (10-04, plus cheap projections) | 253 | 49 | 204 | 872 | 32,379 |
| `e74d32ad8` (10-13, annotation-free) | 244 | 23 | 221 | 2,056 | 61,954 |
| HEAD | 161 | 12 | 149 | 1,213 | 94,684 |

At HEAD the conflict regions are as long as the files themselves. A merge to HEAD is not a merge.

The rules tier (`Rules/Rel.lean`), by constructor name:

| Upstream target | `Rules/` diff from fork | Constructors removed | Added |
|---|---|---|---|
| `445b9cf4a` | +48 / −85 | 1 (`DefEq.unitLike`) | 0 |
| `7efab414` | +56 / −94 | 1 | 0 |
| `e74d32ad8` | +374 / −309 | 9 (`Red.betaGate`, `Infer.appSkip`, `DefEq.lam`, `Certs.*`, `EtaProjCerts.*`) | 8 |
| HEAD | +1,296 / −452 | 11 (also `Red.rescueAnd`, `Red.strLit`, `DefEq.structUnit`) | 39 |

IxCK's own `Rel.lean` keeps all 53 fork constructors and adds 28.

## 2. Ix's additions, itemised

"Depends on" is by import lists and by reading file headers. The last column says what (R) does with
the item: **as is**, **rewritten** against upstream's new interfaces, or **deleted**.

| Addition | Size (lines) | Depends on in the kernel | Still upstream at HEAD? | Under (R) |
|---|---|---|---|---|
| Ixon codecs and their proofs (`IxCK/Ixon/`) | 14,019 | nothing in the kernel | n/a | as is |
| Ixon reader, role table, prelude (`Kernel/Ixon/`) | 6,259 plus 13,751 generated | `Expr md`, `Key md`, `Declaration`, `Frontend/InModel`, `Frontend/Prepare` | record types yes, changed; `InModel` deleted | rewritten: it must emit upstream's declaration groups, with recursor records |
| Admission, audits (`Admission*`, `Audit/`) | 9,307 | `Cached/Policy.checkDecls`, `MainTheorem.model_exists`, `Verify/Cached` | `checkDecls` yes; the theorem is now `IsModel` over the input | rewritten, and simpler: upstream's statement is the one W1 rows 1 to 3 ask for |
| Moded keys (`Key.lean`, `Mode`, `Expr md` in every file) | 1,021 plus most of the 29k edit lines | everything | no: upstream keys are `Name` | either re-applied to all 713 upstream files (repeats the fork), or replaced by an injective encoding of addresses as `Name` |
| Key renaming and run union (`Verify/Rename/`) | 13,817 | a walk over every core body and installer | no equivalent; upstream has `Model/Copies`, `Model/BasisRename` for modules | rewritten or deleted; with a theorem over the input a semantic renaming lemma may replace the walk (not verified) |
| Roles, primitives by specification (`Roles`, `RoleEquations`, `BasisGen`, `PinGen/Certs` edits) | about 3,000 | basis install, `DeclCheck` | upstream kept `NatOpPins` and names; basis blocks now go through the uniform installer (#493) | rewritten; under the `Name` encoding a role is a renaming onto upstream's reserved names |
| First-order cores, executed (`Checker/`, `Env/`) | 16,603 | `Rules`, `Expr md`, `ConstantInfo`, `Inductives/NativeInstall` | types changed; native installer deleted | rewritten from upstream's `Core.lean` and `Kernel/Inductives/` |
| First-order cores, proofs (21 Ix-only files in `Verify/`: `CoreFast` 7,566, `CoreFinal` 7,213, `FinalCheck` 2,746, `NativeFast` 2,687, ...) | 43,319 | `Rules.{Red,DefEq,Infer,Annot}`, `Model`, `Cached.StrongModel` | 11 rule constructors gone, 39 new; `Annot` gone | rewritten |
| Native Int, BitVec, String reduction (`Binding/`, `Checker/PrimOps`, `Rules/PrimEqn`, `Verify/PrimOps`) | 14,449 + 764 + 340 + 1,205 | `Rules.Red`, `Denotes`, `PropWhen` | `Denotes` and `Model` replaced by `Expr.eval` and `IsModel` | rewritten: extra `Red` rules need new soundness cases in upstream's model |
| IxVM-targeted rules (`eqProof`, `instClosed`, `transClosed`, `PiRed`, `natOffset`, ...; `Rules/{ThmBlind,Transport,TransportKit,Inversion,NatOffset}`, `Model/Rules/*`) | 3,338 plus their soundness | `Rules/Rel.lean`, the model | rules tier rewritten | rewritten |
| Modeled route and generators (`Inductives/Modeled`, `Frontend/InModel*`, `Frontend/ProjRec`, twins, wraps, and their proofs) | 15,655 Ix-only plus 4,599 modified, in 42 files | the modeller upstream deleted on 09-26 | no | **deleted** |
| Stronger model (14 laws; `Denotes.lean` +498, `Model/` 36,935 Ix-only) | about 37k | `Term` layer, `Semantics/Tower` | both deleted upstream | mostly deleted; `IsModel` states delta, iota and the rule equations over the input. `Model/PartitionCoherence` (4,639) is rewritten or replaced by upstream's modular theorem (not verified) |
| Level work (`Level.lean` +1,493, `LevelGeran`, `Checker/LevelFast`, their proofs) | about 3,000 | `Level` | replaced by #677 and #678 | deleted, except a first-order level comparison |
| Cached-tier engineering (stack-safe loops, telescope fuel, 64-bit hash, level interning; `Cached/` +2,255) | about 2,300 | `Cached/CoreC`, `StateC` | upstream rewrote the cached tier (#497, #498, #558) | deleted; whether upstream handles Ix's large inputs as well is unmeasured |
| Typing tier (`Tier/`, `Verify/Tier`) | 1,414 | `Frontend/ProjRec`, `Inductives/StructParts` | `ProjRec` deleted | rewritten |
| `X86/` | 3,721 | `Checker` | n/a | as is, if its import survives |

## 3. Downstream breakage under (R)

Counts: import lines of `IxCK.Kernel.*`, classified by what upstream did to the imported module; and
distinct IxCK declaration names (eight characters or longer) that occur in the consumer, classified
by the defining file. The name counts over-count where a short name collides with an unrelated one.

| Consumer | Size | Imports of kernel modules: Ix-only / upstream-modified / upstream-deleted | IxCK names used: Ix-only / inherited | Of the inherited names, still declared at HEAD |
|---|---|---|---|---|
| IxVM-C tree (`IxCCAiur/IxCCAiur/IxVM/`) | 26 files, 103,789 lines | 52 / 13 / 4 (all of `IxCCAiur`) | 1,283 / about 300 | 62% |
| IxVM-A refinement (`IxVM_A_Refinement/`) | 810 files, 487,984 lines | 127 / 86 / 75 | 986 / about 900 | 41% |
| IxCC (`IxCC/`), of which `Src/KernelFront/` is 5 files, 3,387 lines | 27 importing files | 12 / 18 / 5 | front end: 58 / about 45 | 63% |
| `Ix/Cert/` | 435 files, 240,190 lines; 47 import IxCK | 53 / 16 / 0 | 401 / about 270 | 49% |
| `Ix/KernelFidelity/`, `Ix/HostAdmission/` | 8 files, 2,223 lines | through `Ix.*` only | 74 / 25 | not computed |

A surviving name is not a surviving statement: every statement that mentions `Expr`, `Env` or a
binder changed type when `BinderMeta` and moded keys went.

**IxVM-C.** The three executed files (`PureVerify`, `ClaimVerify`, `IxonWire`; 16,662 lines) import
only `Checker.lean`, `Checker/EqFast`, `Checker/FinalCheck` and `Checker/Silent`. So the verifier's
executed contact with the kernel is the first-order cores and the declaration checker's types.

- **Upstream's checker cannot be compiled into the circuit directly.** Its specification tier is a
  `partial_fixpoint` knot over a record of closures in a monad (`Kernel/TypeChecker.lean:55-100`);
  its executed tier keeps memo tables in state. `Checker/CoreFinal.lean:17-21` and
  `Checker/NativeFast.lean:13-20` state what the circuit needs: no closures, one-level matches, no
  monadic binds, no `List.map`. The cores must be **rebuilt** from upstream's bodies, not dropped.
- The rebuilt cores are smaller in one way (no annotation pass, no beta or iota certificates) and
  larger in another: upstream's inductive installer is 4,625 executed lines against 2,063 in
  `NativeFast.lean`.
- Only 2,112 of the tree's lines mention a model, in 21 files, and 42 of the 815 definitions in the
  three executed files are model-named. The tree's coupling to the modeled route is small; its
  coupling to `Expr md`, `FinalEnv` and the `FinalCheck` theorems is not.

**IxVM-A.** `IxVM_A/` (the circuit, 64,742 lines) imports nothing from IxCK. Its refinement does:
127 files import IxCK, 104 name rule constructors, 168 mention `BinderMeta` or `PropWhen`.

- Constructors it uses that are gone at HEAD: `Red.betaGate` (11 uses), `Red.strLit` (12),
  `DefEq.lam` (8), `Infer.appSkip` (5). Types it uses that are gone: `BinderMeta` (460 uses),
  `NativeParts` (138), `nativeCapsAt` (189), `projTableName` (237).
- IxVM-A itself implements the annotated design (`peel_beta_cert`, `lam_datum_ok`; R27 section 2A).
  Under (R) it either keeps a frozen copy of today's IxCK as its specification, or its circuit is
  redesigned and 488k lines of refinement are repaired. The second is months and I do not size it.
- At `7efab414` the rules tier loses one constructor, `DefEq.unitLike`, which this tree never names
  (grep: 0 uses; it uses Ix's `DefEq.unitLikeTy`). Its 75 import lines of modules upstream deleted
  (model and inductive files) still break.

**IxCC.** `KernelFront/Annotate.lean` asks "the kernel's annotation pass" and `Cached.coreKnotI`
for relevance. Upstream has no annotation pass. The front end must compute relevance from inference
alone, and its proof (`Proof.lean`, 955 lines) follows. `IxCC/docs/trusted-externs.json` names 569
IxCK source files; all are re-recorded and re-reviewed.

## 4. Option (P), port by port

"Parallel cores" lists the IxCK variants that need the same change: `Core.lean` (specification),
`Cached/CoreC.lean` with its loop twins, `Checker/Silent.lean`, `Checker/CoreFast.lean`,
`Checker/CoreFinal.lean`.

| # | Port | Upstream source | To bring over | Replaces or deletes in IxCK | Parallel cores | Needs first | Class |
|---|---|---|---|---|---|---|---|
| 1 | Uniform inductive route, generated recursors, positivity | `445b9cf4a` (695 files, +113.5k / −94.6k); 241 new files of 107k lines at `7efab414`: `Model/Inductives` 66k, `Verify/Inductives` 15k, `Kernel/Inductives` 4.6k | 4.6k executed, about 100k proof, each file adapted to moded keys | 171 inherited files (70,370 lines) and the 42 modeled-route files (20k); 200 files conflict (section 1.3) | `NativeFast` rewritten as a first-order installer (est. 4 to 6k executed, 4 to 8k proof); cores untouched | nothing: it landed before every other item here | **months (3 to 5)** |
| 2 | Annotation-free checker | `e74d32ad8` and tasks #339 to #350 (529 files, +41.5k / −50.5k), on Lean v4.35 | about 40k of rewritten model and rules proof | `BinderMeta` in 248 IxCK files; the annotation pass; beta and iota certificates; binder data on the wire | all five, and `Verify/{CoreFinal,CoreFast,CoreFastThmBlind,Silent}` (19.4k) | port 1 in practice, or the modeller must be ported too and then deleted | **months (2 to 4)**, excluding IxVM-A |
| 3 | Main theorem over the input | `1ffa3ea27` (+506 / −93), `IsModel.lean` 298, records and bridge about 1.4k | 2 to 4k | `MainTheorem.model_exists` over the checker's `env` | none | clean only after port 1 (no auxiliary keys); upstream's version reads `Expr.eval`, IxCK has `Denotes` | **weeks (2 to 4)** |
| 4 | Cheap projections, proof irrelevance first | `8afe1815c` (31 files, +3.8k / −2.6k), `61f4c5ffc` (+106 / −54) | 4k upstream-shaped, plus the Ix cores | the `.proj` arm and defeq entry | all five (R25 E2, E3) | none; included in `7efab414` for the upstream-shaped files | **weeks (2 to 4)** |
| 5 | Level comparison | `65745f482` (62 files, +634 / −862), `e3f386afa` (+1,759 / −336) | 1 to 2k; skip the hash-map normal form in the circuit (R27 C) | `Level.lean`'s four fast copies, `LevelGeran`, the fuel paths | `Checker/LevelFast` | none | **weeks (1 to 2)** |
| 6 | Statement lock | `0d2ca8012` (33 files, +800 / −593), `comparator.json`, `tests/challenge.sh` | small; needs a comparator (upstream uses its own binary) | the regenerable binder inventory | none | none | **days** |
| 7 | Malformed is not empty | `03d986189`, `1dd13d8cb` | an audit of Ix's own readers; little code moves | fall-backs (W1 S1) | none | none | **days** |
| 8 | Conformance fixtures | `tests/e2e-expected.txt` (3,828 lines; 683 fixtures per R26), 62 forger scripts | a writer from forged raw records to Ixon; Lean v4.34.1's verdict for each | nothing | none | useful before port 1 | **weeks (1 to 2)** |

Dependencies between ports: 1 does not need 2 or 5 (it predates both). 2 needs 1. 3 is cheap only
after 1. Taking port 1 from HEAD instead of from `445b9cf4a` is not possible alone: HEAD's
`Model/Inductives` (140 files, 50,468 lines) imports the post-`Term` semantics (`Semantics.Eval*`),
the fuel-free knot (`Verify.Knot`) and the annotation-free `Verify.InferLemmas`. The executed files
(`Kernel/Inductives/`) import only `Core`, `Expr`, `ExprOps`, `FEnv`, `Install`, `DeclCheck` and
`CheckerBase`, so the code can be lifted and the proofs cannot.

Weakness of the early source: after `445b9cf4a` upstream changed the route in 125 commits (31
merges), and its proofs by +54.9k / −69.7k in 313 files. Fixes that matter to Ix's rule 4 must be
forward-ported by hand, chiefly #645 (`45f6fadd0`, the input's recursor rules are compared; at
09-30 any rules are accepted and the generated ones installed).

**Total.** Ports 1, 3, 4, 6, 7, 8 plus the IxVM-C side (delete channel 7, producer and wire change,
two to five weeks): **4 to 6 months.** All eight: **7 to 11 months.** The remaining W1 work (one
builder, one driver, the capstones) is on top in either case.

## 5. Option (R)

### 5.1 Prerequisite: the toolchain

Upstream moved to v4.35.0-rc3 on 2026-10-04 (`c1ea11cb0`, 247 files), v4.36.0 on 11-17, v4.37.0 on
12-15 (`67bea99dc`, 53 files). HEAD uses `withIsExclusive` (lean4#15323), `mixHash32`
(lean4#16107), `@[extern "lean_nat_hash"]` (lean4#16146) and the `vcgen` tactic 385 times.

- **Backport HEAD to v4.34.1:** unknown. I could not check whether v4.34.1 has `vcgen` (the local
  lean4 clone has no release tags). Upstream's pinner projects carry plain-Lean versions of the three
  runtime items for v4.33.0 and v4.34.0-rc2, so the executed code backports; the proofs are the risk.
- **Move Ix to v4.37.0:** Ix is 7,993 Lean files and 4,179,363 lines, with Mathlib pinned at
  v4.34.1 and the IxCC seed pinned at v4.34.1 in the trust ledger. Upstream's own two-version move
  touched 1% of its lines. Size for Ix: unknown without trying; it rotates every key and pin by
  itself.

### 5.2 Work, by item

| Item | Class | Note |
|---|---|---|
| Toolchain (5.1) | unknown; weeks to months | gates everything |
| Vendor upstream at one pinned commit; build under the 30 GB cap | days | build time and peak memory unknown |
| Keys: address-to-`Name` encoding, roles as a renaming, prelude | weeks (2 to 4) | the design choice that decides whether upstream's files stay unmodified |
| Ixon reader emitting upstream declaration groups; admission and audits over `IsModel` | weeks (3 to 6) | closes W1 rows 1 to 3 by instantiation |
| First-order cores and installer, with proofs into upstream's rules | **months (2 to 3)** | 16.6k executed and 43k proof today; the largest item |
| Native Int, BitVec, String and the IxVM rules, re-proved in upstream's model | weeks (3 to 6) | edits upstream's `Rules/Rel.lean` |
| IxVM-C verifier and its 104k-line tree | months (1.5 to 3) | includes W1's builder, driver and capstone work |
| IxCC front end and ledger | weeks (2 to 4) | 569 files re-recorded |
| `Ix/Cert/`, fidelity, host admission | weeks (3 to 6) | |
| Conformance layer (5.4) and fixtures | weeks (3 to 6) | |
| Typing tier, shard composition | weeks (2 to 4) | |
| `ixck` on Mathlib-size input | days to measure | Ix's cached-tier engineering is lost; upstream reports 4.29 GiB peak on Mathlib from an export, not from Ixon |
| IxVM-A | frozen on a copy of today's IxCK, or months | not in the total |

**Total: 7 to 12 months plus the toolchain item.** Nothing in-circuit ships until the cores and the
IxVM-C tree are done. Building it as a second package beside IxCK keeps the tree green meanwhile.

### 5.3 What (R) deletes

| Deleted | Files | Lines |
|---|---|---|
| Inherited files upstream has deleted (`Term`, `Semantics/Tower`, `Model/Ind*`, modeller) | 282 | 109,356 |
| Ix-only modeled-route, twin and wrap files | 35 | 15,655 |
| Ix-only model files that exist for the 14-law model or the `Term` layer | part of 81 | up to 36,935 |
| Level, cached-tier and annotation engineering | | about 6,000 |
| IxVM-C: channel 7, universe remap, promotion loop, pre-annotation handling | | 1.5 to 2.5k executed (PLAN's estimate) |

The first stage of (P) already deletes 171 of the 282 files (70,370 lines) and all of the second row.
Net size: upstream's tree is 274,642 lines against IxCK's 391,747, before Ix's layers are re-added.

### 5.4 Risks

- **Acceptance wider than Lean's.** Upstream's criterion is consistency. Cases it lists
  (`OVERVIEW.md` section 14, lines 1618-1670; `DESIGN.md:79459-79542`), each needing an Ix
  reject-only check or a narrowing patch, with a fixture carrying Lean v4.34.1's verdict:
  - Conversion: large eliminator on a one-constructor family whose sort may be `Prop`; wider
    unit-likeness (#515); structure eta at proposition instances (lean4#16595, #669); eta-expansion
    of a partially applied K-like recursor (lean4#15374); complete level comparison (Lean's own only
    from v4.38); comparison continuing after proof irrelevance fails; quotients at
    `Sort (max 1 u)` when the input declares them (lean4#15023); the string-literal ordering.
  - Inductives: a container reached only by reduction, where the input carries its recursor;
    nested occurrences equal only up to reduction (`corner_checkdel_d_anc_bad`); auxiliary recursors
    renamed or duplicated (`corner_recpos_perm_names`, `corner_recpos_split_copy`); a call landing
    at a definitionally equal class (`corner_recpos_merge_defeq`, `corner_nestind_k53_callee_bad`);
    recursor types compared up to definitional equality (`mutual_rec_motive_redex`); a non-uniform
    parameter that occurs only inside a `let` (`uh_let_erase_type`, `uh_let_erase_value`).
  - The first list is new with (R). The second comes with the uniform route under either option.
    IxCK already has the first and the sixth item of the first list (R26, items F and H).
- **Upstream tracks lean4 master, not a release.** Byte array literals and feature flags are
  input-driven and inert on a v4.34.1 export; the eta widenings are not.
- **Pace and tags.** 59 commits a day on average, 160 in the last 14 days. No release tag (the five
  tags are parked branches). Pin one commit and do not follow.
- **Licence.** Apache-2.0. Keep `LICENSE-CON-LECHE`, keep upstream's notices, mark modified files,
  and rewrite `NOTICE` for the new origin. A vendored, unmodified upstream makes this easier.
- **Interfaces keep moving.** `Rules/Rel.lean` changed by 861 diff lines in three months. A later
  sync breaks the first-order cores' proofs again, whatever the layering.

## 6. Hybrids

| Hybrid | Possible? | Why |
|---|---|---|
| Re-base only `Kernel/Inductives/` and `Model/Inductives/` from HEAD | No | the proofs import the new semantics, the fuel-free knot and the annotation-free lemmas (section 4) |
| The same from `445b9cf4a` or `7efab414` | Yes; this is port 1 and the recommendation | same `Expr`, same `Term` layer, same toolchain line as the fork |
| Re-base everything except the first-order cores | No, as stated | the cores' proofs target rules that change, and the cores read binder annotations upstream removed |
| Keep today's cores over the new kernel through a theorem "old rules derive new rules on erased terms" | Unverified | `Red.rescueAnd`, `DefEq.structUnit` and `Red.strLit` have no new counterpart by name; the environment types differ (projection tables left the constants, #362) |
| Upstream's `Positivity.lean` and `GenRec.lean` as an executed check on today's modeled route (R26 port 3) | Yes; weeks | the executed files import only core modules; keeps models as advice and adds per-block work |
| Upstream HEAD, unmodified, as a second host checker used only as a differential oracle | Yes; days to weeks | needs no proof import, so the toolchain can differ; it is a test, not a release path |

## 7. Effect on the soundness plan

| | (P), first stage | (R) |
|---|---|---|
| W1 steps that disappear | S3 (replaced by the route itself), S4, S5 with D6, S6, the model parts of S2 and S7 | the same, and every annotation item |
| Findings closed (R26 section 2.5) | rows 8, 10 to 14, 16, 19, 20, 23 to 27, 30, 32; choices O1, O5, O6, O8; finding 11 goes because `.proj` needs no elaboration (by reading) | the same, plus O3, O4, and rows 1 to 3 by upstream's statement |
| W1 steps that remain | S0, S1, S7 (one builder), S8, S9, S10, S11, S12, S13; proofs P2 to P6; the native Int/BitVec/String seam | the same goals, proved again over new cores |
| New work | first-order installer; forward-port of #645; reject-only checks for the inductive list in 5.4; producer stops emitting models and must ship recursor records; O2 becomes "syntactic or definitional comparison against the generated recursor" | all of section 5.2 |
| IxVM-C circuit cost | modeled blocks: cheaper, medium confidence in direction, low in size (D9 estimates 7 to 30 times; upstream measured no change on `Init`, which has one nested block). Native blocks: unchanged if IxCK keeps its native route for them. Cheap projections: a few percent up (upstream +4.8% on `Init`), which needs the owner's ruling | adds the annotation-free gain (R27 estimates 10 to 30% fewer steps); new cores, so nothing is known until they exist |
| Key rotations | one, at the end: `ixvm-c`, `aggregation-c`, IxCC ledger; the wire format changes | the same, plus everything the toolchain move rotates |
| IxVM-A | refinement proofs about modeled blocks break; rules survive | frozen on old IxCK or redesigned |
| `sb/ixcc-unify` | zero IxCK diff from `fe7a3d74f` (checked); it edits the closure manifests and `trusted-externs.json`, which every kernel step re-records. Merge it first | the same; a side package touches no manifest until the switch |

W2 to W8 are unaffected by either option.

## 8. Recommendation

### 8.1 What to do

1. Do not start (R) and do not port from HEAD.
2. Freeze the W1 steps that patch what the uniform route deletes: S3 to S6, D6, the advice-isolation
   half of S2. Keep going on the steps no kernel choice affects: S0, S1, S9, S11, the conformance
   fixtures, the statement lock, the malformed-input audit.
3. After the experiment below, merge IxCK to `7efab414` in a side directory, with the first-order
   installer, then re-decide ports 2, 3 and 5 from R27's counter measurements.

### 8.2 First step: an experiment that implements nothing

Build upstream, unmodified, at `7efab414` and at HEAD in a scratch copy outside every repository,
each on its own toolchain. Export `Init`, `Std` and the honest nested and mutual corpus of E2 with
`lean4export` under Lean v4.34.1 (upstream ships pins for v4.34.0-rc2). Record, per commit:

- verdicts, and every decline, against `ixck` on the same environments;
- upstream's verdicts on its own inductive fixtures next to Lean v4.34.1's, which gives the
  conformance gap list of section 5.4 as data;
- instructions spent per nested block, against `ixck`'s modeled route on the same block;
- build time and peak memory under the 30 GB cap.

This is two cold builds of about 240k and 275k lines; ask before starting them. In parallel, and
equally free of plan work: R27's native counters for the share of `CoreFinal` calls under
`checkModeledFO` and under the annotation machinery.

### 8.3 Facts that would change the recommendation

- The owner moves Ix to Lean v4.37 or later for other reasons, or a probe shows the move is days.
  Then (R) loses its prerequisite and beats "(P), every port".
- IxVM-A leaves the tree, not just the release. That removes the 488k-line consumer that holds the
  old rules in place.
- The counters show the annotation machinery is a large share of circuit steps (say over a quarter).
  Then the annotation-free checker is worth its cost, and that cost is close to (R)'s core rebuild.
- `7efab414`'s route declines honest Ix blocks, or its first-order form costs more than the modeled
  route. Then fall back to D8 with upstream's positivity and recursor generation as checks.
- The uniform route's 10-04 proofs cannot supply IxCK's fourteen model laws without large new proof.
  Then the first stage grows toward (R)'s size.

## 9. What cannot be known without building

- Whether Ix's tree builds on v4.37, or upstream's on v4.34.1.
- Whether the 107k lines of new files at `7efab414` elaborate after adaptation to moded keys, and
  how long and how much memory they take.
- Whether IxCK's stronger model (iota as set equality, eta, projection tables) follows from the
  uniform route's canonical carriers at that commit.
- The circuit cost of a first-order uniform installer, on native and on nested blocks.
- Whether the generated recursors equal Lean's syntactically (decides O2).
- Whether upstream's cached tier handles Ix's largest inputs within memory.
- Any indirect dependence of IxVM-A's refinement on the model files port 1 deletes.

## 10. Method and limits

- Section 1.2 is a full census, not a sample. Line diffs are after namespace normalisation only; a
  systematic rename other than the namespace counts as a change.
- "Executed" and "proof" are by directory, not by declaration.
- Consumer name counts are textual and include collisions; import counts are exact.
- Effort classes are estimates from line counts and the stated rate. I did not read the proofs.
- Not read: most of upstream's `DESIGN.md`; any upstream proof file; `IxVM_A_Refinement` beyond
  import and name counts; IxCC beyond `KernelFront` headers; D8 and D9 beyond their step tables.
