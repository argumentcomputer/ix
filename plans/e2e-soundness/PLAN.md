# Ix 0.5 end-to-end soundness plan

Revision 4, 2026-12-17. Branch `sb/e2e-soundness`.
No plan step after commit `29e4825e0` is implemented. Section 0 gives the state at handoff.
This revision is for review before implementation starts.

What revision 4 changes:

- **The kernel is fixed once for 0.5** (owner). W9 is rewritten as one kernel plan with stages
  K0 to K6: one checked inductive route with no prover-supplied models, Lean's cheap
  projections in every core, aligned step budgets, and, only on a measured win, an
  annotation-free checker.
- **IxVM-A stays, fully proved** (owner), as an independent route beside IxVM-C and a possible
  way to bootstrap trust in the IxCC compilers. It is no longer a candidate for `ix dev`.
- **W1's work on the modeled route is superseded.** Steps S3 to S7, design D6 and decisions 9,
  10 and 16 hardened a route that K3 deletes.
- **The projection fix exists for the host kernel**, reviewed (R29), not yet on this branch.
- **Seven new notes**: R29, R30, R31, D13, D14, D15, D16, and the census E2. They correct
  revision 3 in several places; the corrections are listed at the end of W9.
- **The x86 checker added by `a89e4e41` is removed** (owner): it has no consumer.

Revision 3 (same day) folded in the revised IxVM-C design (D8), reviews R13 to R23, and an
external four-agent review of revision 2, whose code claims were checked against the tree
(R23). Items marked "external" were confirmed unless a correction says otherwise. What it
changed, still in force:

- **Order: prove first, rotate last** (section 6). Key rotation waits until the proofs build.
- **Recursion assumption:** name `ChildExtractionAfter` and prove `AcceptedSound`; assuming
  `ChildKnowledgeAfter` directly risks a vacuous capstone (section 1).
- **A second active branch, `sb/ixcc-unify`.** Its purpose, stated by the owner, is to
  retire all three certificate modes in favour of one, with full arbitrary-precision number
  support everywhere. It carries a rebase of the trap-freedom work and a port of the IxCC
  half of the Mode 0x03 hardening. Its current state (R23): the unified path is still opt-in
  and refuses `--stdin`, the `--stdin` work is uncommitted, and Route D is not started. The
  two branches conflict in three files (section 9). Consequence: no work goes into Modes
  0x01 and 0x02, and the EP1 ELFs are rebuilt only on the unified mode.
- **Release surface:** `--ixvm-vk` and `--aggr-vk` are pinned paths and stay in release;
  producer and verifier flags move together (W6).
- **A proposed minimal release core** (section 8, decision 2).

## 0. State at handoff (2026-12-17)

**Read this section first.** W9 is the kernel plan and supersedes the parts of W1 it names.

**What exists.**

- Branch `sb/e2e-soundness`. The last code commit is `29e4825e0` (delete the unused
  verifier copies, test the shipped entry point). No plan step after it is implemented.
- Test and probe files added by experiments, none imported by a library root:
  `IxCCAiur/IxCCAiur/IxVM/{RouteAgree,ModeledProjFixture}.lean` and
  `IxCCAiur/tests/{ConLecheCases,FixtureImport,KernelDrivers,ParamsOfEnv,Regressions}.lean`.
  Their status is in `E1-experiments.md`.
- **A port of upstream's cheap-projection change to the host kernel**, outside this branch:
  42 files on a branch `cheap-proj` cut from `ed26ff03`, uncommitted, sharing no file with
  this branch. It builds except for pins. R29 reviewed it: sound and faithful to upstream,
  not mergeable until its pins are regenerated and six findings are fixed (K1).
- This plan and its supporting notes (designs `D*`, reviews `R*`, probes `I*`, experiments
  `E*`, the audit `REPORT.md`). Notes were written by review agents, mostly from reading; each
  says what it did not check.
- Pins and keys are untouched; pin gates that were red stay red.

**Where the design stands.**

| Area | State |
|---|---|
| Kernel (W9) | One plan, stages K0 to K6, sized from seven reviews. Three things gate it: a one-week experiment on whether upstream's inductive proof transfers to IxCK's rules tier; step counters that decide the annotation-free checker; a circuit measurement that decides whether single blocks share the new route |
| IxVM-C verifier (W1) | The modeled-route steps are superseded by K3. The driver, `CheckEnv`, fallback and capstone steps stand |
| IxVM-A | Stays, fully proved (owner). Scoped in D16; its work is part of every kernel stage |
| Recursion soundness (W8) | `ChildKnowledgeAfter` is vacuous as used. Aggregated and shrunk proofs have no soundness theorem with satisfiable hypotheses. A relativised-oracle theorem is proposed, unreviewed |
| Aggregation (W2) | Acyclicity is assumed, not derived; owner and assumer readings can diverge; several join shapes are uncovered |
| Accept paths (W6) | 84 inventoried; none prints a covering theorem; dispositions proposed |
| Offline facts (W7) | Characterised; the checker for `hRunTrans` exists and is kernel-checked only in a temporary directory |
| EP1 and certificate modes (W3) | Depends on `sb/ixcc-unify`, whose purpose is one mode with arbitrary-precision numbers |

**Results of the experiments (`E1-experiments.md`; executed on the current code).**

- **A self-referential recursor rule is accepted on the modeled route.** Native `verify`
  accepts the mutual pair `MColor`/`MOther` whose field-free rules reduce to themselves.
  Checking a constant whose type reduces through that rule ran 6.5 minutes without
  answering and was stopped. Lean rejects such a recursor. On the native route the producer
  refuses the forged recursor, so the verifier was never reached there.
- **A large eliminator on `Foo (α : Sort u) : Sort u` is accepted** by IxCK and native
  `verify`. No wrong consequence was found; the experimenter argues there is none, since at
  `u = 0` every field is a proof. It is still a divergence from Lean v4.34.1.
- **A recursor motive written as a beta redex is accepted on the modeled route**, but the run
  did not show the forged type reached the compiled form. Unconfirmed; rerun
  `E1_CL_CASES=mutredex` before calling it a finding.
- **Two advice mutations are accepted, neither escalated:** swapping two projection models
  (only derived model keys change), and omitting an owned block's constructor-projection
  leaf (identical final environment). Every other mutation tried is rejected.
- **The current gate holds on honest input:** 24 `Check` claims and the all-subjects
  `CheckEnv` accept; a shard claim is rejected when it owns a member without its block and
  accepted once blocks are owned.
- **The two kernel drivers agree** on 45 claims.
- IxCK's cached reference fold rejects even honest modeled controls, so it is no second
  opinion for modeled blocks.
- The producer hangs under the interpreter when the environment contains a well-founded
  definition (`PTree.size`).
- Not run: the isolation and loose-input regressions and the fixture import (code written,
  never executed); the counting copy of the core; the per-block cost split; anything needing
  a build of this tree.

**Measurements added in revision 4.**

- **Block census** (E2, from compiled `.ixe` files): 3 of 871 inductive blocks in Init+Std and
  51 of 6,133 in Mathlib are on the modeled route. Of Mathlib's 51, 39 are `Lean.*`, 4 Aesop,
  1 ProofWidgets, 1 Batteries and 5 Mathlib's own. 552,670 of Mathlib's 661,304 definition
  records reach one transitively.
- **Host cost of the projection port**: within run-to-run spread on Init+Std (W9).
- **A real failing input**: one declaration of a Mathlib-scale project
  (`Data.heightLe_inv_ratio`) exhausts the host kernel's budget today and checks with the
  port. By reading, the circuit cores would not answer on it: they share the strategy and
  have no effective budget.

**Owner directions that bind whoever continues.**

- IxCK is its own kernel: no merge with or re-base on upstream con-leche. Specific upstream
  files and theorems may be ported or rewritten in IxCK's own code.
- Ideas may come from any released Lean version; the toolchain stays on v4.34.1.
- Rule 4 (section 2): strict means faithful to the checker's theory and rules, fully sound,
  as complete as possible, unless there is a critical performance reason.
- IxVM-C may not get slower.
- `ChildKnowledgeAfter` is treated as unjustified; nothing may be called sound on the
  strength of it.
- The kernel is fixed once, for 0.5.
- IxVM-A stays, as a fully proved alternate route.
- Annotations are removed only if that is a measured win for both soundness and performance.

**Next steps, in order.**

1. Review of this revision by the owner.
2. K0: the gates and measurements, including the one-week inductive-port experiment and the
   step counters. Several need a cold build of IxCK and IxCCAiur.
3. K1: the host projection port with R29's fixes, and the x86 removal.
4. K2 and K3 in parallel; then the K4 decision from the counters.
5. Owner decisions in section 8 that are still open. Of revision 4's four, only decision 23
   (annotation removal) is open, and it waits for the counters.

**Reference material outside the tree.** Lean v4.34.1 kernel sources are read from the
`v4.34.1` tag of a lean4 clone (`git show v4.34.1:src/kernel/<file>`: `inductive.cpp`,
`type_checker.cpp`, `level.cpp` and headers). Upstream con-leche is the public repository
`leanprover/con-leche`; the reviews read it at `e3f386afa`.

## 1. Goal

For every way a user of a **release** command obtains an "accept", there is one Lean theorem
saying "accept implies the claim holds", where:

- the theorem is about the function that actually runs;
- its only hypotheses are the executed accept plus named assumptions;
- no input chosen by the prover is assumed well-behaved;
- no unverified script, CLI code, environment variable or cache sits between proof and verdict.

**Release rule.** An accept path with no such theorem does not ship in a release command. It is
removed, or moved under `ix dev` and labelled as unproved. Section 5, W6 lists the paths this
affects; there are more of them than the first inventory found.

**Named assumptions.** Revision 1 listed BLAKE3 collision resistance, STARK soundness in the
random-oracle model, the x86 machine model and `OmegaUniverses`. The reviews found more that
the stack relies on and nothing names:

| Assumption | Where it enters | Options |
|---|---|---|
| Extraction for the recursive STARK (`ChildKnowledgeAfter`) | every aggregated or shrunk proof | **Vacuous as used; no safe form exists today (R24, W8).** Soundness below the root is not proved; it is the hypothesis |
| Fiat-Shamir with a concrete hash in place of the random oracle | every STARK | name it (external) |
| Lean to Ixon correspondence: `ix compile`, the host reader, IxCK's rules versus Lean's | every claim about a Lean environment | name it, or scope the release claim to "the Ixon environment with this root" (external) |
| The Lean kernel and axioms used to check the proofs, and the strength of `OmegaUniverses` | everything | name it (external) |
| Offline facts about pinned artifacts not checked in the kernel (W7) | every IxVM-C path | name one per artifact, or prove |
| x86 model agreement with real processors, CPU features, OS | every certified ELF | name it; tested, not proved |
| Correctness of the Lean compiler, runtime and Rust FFI for the `ix` and `ixck` binaries | every verdict not produced by a certified ELF | name it for `ix verify`; the certified EP1 ELF is the path that avoids it |
| Rust BLAKE3 substituted by `implemented_by` | `ixck` and the pure host path (M5) | remove from trusted paths (performance cost) or name it |

"100% confident" means the theorem's assumptions are exactly a written list. Which list is the
owner's decision (section 8).

## 2. Rules the work follows

The ten rules in `AGENTS.md` section 2 on the branch. The ones that shape this plan most:

1. Prove about the executed function, never a parallel description of it.
2. Remove prover freedom in code before proving it harmless.
3. One copy, one decision; tests call the shipped entry point.
4. Strict, unless there is a critical performance reason. The owner's definition
   (2026-12-17): "arguing with high confidence that the checker faithfully obeys its
   typechecking theory and rules, is fully sound and as complete as possible". Ideas may
   come from any released Lean version while the toolchain stays on v4.34.1; soundness is
   never weakened arbitrarily. Read here as: a rule that differs from Lean v4.34.1 is
   allowed when a released Lean version or IxCK's own proved theory justifies it, it is
   named with its source, and it gives the prover no choice. Rejecting honest input counts
   against a design, since completeness is part of strictness.
5. Nothing is deferred past 0.5 because it is hard.
6. Where IxVM-A is simpler or stronger than IxVM-C, IxVM-C converges on IxVM-A.

## 3. Decisions already made

| Decision | Source |
|---|---|
| All work converges on one branch, a fast-forward of `sb/fix-ixvm-c-c1` | owner |
| IxVM-C may not get slower than it is today; verifier-generated models are out unless measured free | owner |
| Kernel projections: block shape decides the route, one modeled checker, projection types from the public constructor, no eta on modeled structures | owner approved (D6); superseded in revision 4: K3 deletes the modeled route |
| Reducibility hints stay as a prover channel and are erased from statements | D1b |
| IxCK is not aligned with upstream con-leche: no merge, no re-base; useful ideas are taken singly and may be rewritten in IxCK's own code | owner |
| Ideas may come from any released Lean version; the toolchain stays on v4.34.1 | owner |
| One `AGENTS.md` | owner |
| The kernel is fixed once for 0.5: one checked inductive route with no prover-supplied models, cheap projections in every core (W9) | owner, 2026-12-17 |
| IxVM-A stays, as a fully proved alternate route and a possible bootstrap for IxCC | owner, 2026-12-17 |
| Binder annotations are removed only on a measured win for both soundness and performance | owner, 2026-12-17 |
| The x86 checker of `a89e4e41` is removed if unused; it is unused | owner, 2026-12-17 |
| One inductive route for every block, unless a big performance overhead is measured (decision 20) | owner, 2026-12-17 |
| Old Rust-compiler `.ixe` files are not supported; the Ix frontend's blocks are (decision 21) | owner, 2026-12-17 |
| Breaking changes to constant addresses are acceptable if annotation removal goes ahead (decision 22) | owner, 2026-12-17 |
| Aggregation is fully certified end to end; the recursion theorem is proved, not assumed (decision 13) | owner, 2026-12-17 |
| Everything outside W9 is handed to a second contributor (`HANDOFF-non-kernel.md`) | owner, 2026-12-17 |
| The whole pipeline is certified end to end and as complete as possible: every accept has a theorem, features are proved and not moved under `ix dev`, key-to-program links are proved (decisions 2, 3) | owner, 2026-12-17 |

## 4. Done so far

| Commit | Author | What |
|---|---|---|
| `05f10abcd` | other contributor | H1 checks in scripts only; M1 in the Rust compact decoder only; M4 closed; M2 label; M5 to M9 documented |
| `cf8f56bf3` | other contributor | Mode 0x03 runs the four missing checks in the verifier function (no theorem or fixture yet); L1 label; L8 in CLI glue; L6, L10 documented |
| `bc0bd5f31`, `2d8ec6b8a`, `fcd722b1a` | this session | `AGENTS.md`: ten soundness rules, single file |
| `bd5dc3815` | this session | `ConvRefs.lean`: every key in a decoded record comes from the key tables |
| `29e4825e0` | this session | Deleted both unused verifier copies (197 definitions, 9,280 lines); fixtures call the shipped `verify`. Reviewed (R13): no shipped body changed, no capstone changed, no test weakened |

Follow-ups from the deletion review: port `parseATree_refines_assumptionTreeDe` to the shipped
parser (it existed only for a deleted copy; no capstone used it); fix two stale comments and
two dangling name strings; regenerate the stale generated data at the rotation.

Findings confirmed since the audit:

| Finding | Evidence |
|---|---|
| The first advice-isolation design would reject honest proofs | measured on the producer; `verify` itself not run |
| Projection rewrite accepts `rfl` proofs Lean rejects | reading |
| Three inductive checkers install three different environments; a mistyped projection model is accepted by the reference checker | executed |
| `PartitionCanonicalPreAnnot` is false for honest runs | reading, confirmed by a second reviewer |
| Owner and assumer can install different values for one address | reading, confirmed by a second reviewer; no false statement derived |
| A `CheckEnv` control was passing against a deleted copy; neither backend enforces containment without an assumption tree | executed (IxVM-C), reading (IxVM-A) |
| No gate compares IxVM-A and IxVM-C | reading |
| Join shapes 6 to 9 skip the disjointness checks | reading |
| No accept path on either backend has a theorem joining acceptance to the claim | reading |

## 5. Workstreams

### W1. IxVM-C verifier convergence

Target: IxVM-C keeps IxCK's kernel, drops every mechanism IxVM-A shows to be unnecessary, and
gets a fidelity capstone with two hypotheses. Step detail is in `D7-converge-plan.md`, which is
design by reading and under review (R18, R14).

**Revision 4: what in this workstream is superseded.** W9 stage K3 deletes the modeled route,
channel 7, the universe remap, the auxiliary keys and the projection rewrite, in IxVM-C and in
IxVM-A. Therefore:

- Steps S3 to S7 below (admissibility on the modeled route, routing by block shape, D6's
  projection functions, the dual reading, one builder for modeled installs) and design
  choices O1 to O6 and O8 are not built. Gate G in K3 takes S3's place.
- The rows of the findings tables that concern models as advice are closed by deletion.
  Review R26 lists them as rows 8, 10 to 14, 16, 19, 20, 23 to 27, 30 and 32. R28 says rows
  12 and 16, and R22's B1 and B3, are not closed by removing models; those stay open until
  checked against K3's installer.
- What stands: S0 (gates, including the differential run against IxVM-A), S1 (fallbacks on
  absent assumed records reject), S8 (one driver), S9 (`CheckEnv` containment), S10, S12, the
  native-shortcut decision, the target theorems, and the rows not in R26's list: 1 to 7, 9,
  15, 17, 18, 21, 22, 28, 29 and 31. S11 (IxVM-A) is replaced by the IxVM-A subsection of
  W9. S13 is K6.
- The tables below are kept as written in revision 3, because the notes cite their row
  numbers.

**Design decisions**

| Topic | Decision | Why |
|---|---|---|
| Channel-7 key slots | Every record is read once, plainly, at its address key. A slot is read a second time at its auxiliary model key. No public key is renamed | Removes the freedom C1 used instead of proving it unreachable |
| Universe remap | Three copies become one function, applied only to model readings, with the exact-level-count guard | Outright deletion means renaming how IxCK identifies models (538 uses in 97 files) for no soundness gain |
| Modeled or native | One byte-level predicate on the authenticated block. The kernel routes by block shape; the builder makes the shape a function of that predicate | Deletes the model-presence route and the agreement checks added for C1 |
| Builders and drivers | One builder for owned and assumed declarations, one driver, no promotion loop | "Assumed equals owned" holds by construction |
| Native Int, BitVec, String | **Changed from D7: keep and prove the seam**, unless a measurement shows the cost of disabling is negligible | `FormalAggregate.lean:932-950` records that IxVM-C claims without native reduction exceed the record ceiling on real environments |
| Advice reference checks | Unconditional | As IxVM-A |
| Recursor synthesis | Deleted; the canonical recursor record must be supplied | One source of recursors |
| `CheckEnv` containment | Always enforced, in both backends, after a closure scan of honest roots | A root then denotes a reference-closed set |
| IxVM-A | Block-reference check unconditional; refuses unsafe or partial records and owned non-standard axioms | Takes the points where IxVM-C is stronger |

**Steps (revised design, `D8-converge-revision.md`).** D8 supersedes D7's step list,
capstones and native-shortcut decision; D7's sections on the dual reading, the classifier,
the single builder, `CheckEnv` and IxVM-A stand. D8 is design by reading and is being
attacked (R22) before anything is implemented. Nothing below has been built.

| Step | Change |
|---|---|
| E1 to E11 | Experiments first (in progress; no existing file is changed) |
| S0 | Gates: native `verify` positive fixture, mutation pass, differential run against IxVM-A |
| S1 | Fall-backs on absent assumed records reject |
| S2 | Advice disjointness unconditional and per-block isolation. This alone stops C1 and makes the later dual-reading refactor verdict-neutral |
| S3 | Modeled-route admissibility as an executed check: positivity, Lean's nested rule, canonical recursors. Restores "never more permissive than Lean" |
| S4 | Kernel routes by block shape |
| S5 | Projection functions from the public constructor (D6), with roots that reference a modeled block marked unannotated |
| S6 | Plain public readings (the dual reading) |
| S7 | One builder |
| S8 | One driver: first redefine the old driver through the shared step function, then delete it |
| S9 | Strict `CheckEnv` containment |
| S10 | One source for the "Nat natives on assumed roles" flag |
| S11 | IxVM-A changes |
| S12 | Divergence register |
| S13 | Re-pin (rotation A) |
| P1 to P6 | Proofs, after the executed code has stopped changing |

S1, S2, the first half of S8, S9 and S11 are independent of each other; the rest are in
order.

Target theorems as D8 states them:

- **Single leaf** (`verify_leaf_fidelity`): `verify` returned accept; the claim kind is
  Check, CheckEnv, Eval or Binding; the set-theory assumption. Fidelity is stated about the
  environment the verifier built, through a decoder whose type takes no advice. Typing
  meaning is relative to any base environment that has a model, contains the assumed
  constants and satisfies the native-reduction side conditions. A self-contained claim needs
  no base.
- **Aggregate** (`aggregate_fidelity`): the root verifier returned accept; the root claim is
  unconditional with validator 3 or 10; two existing tree-coverage and child-key predicates.
  The failure alternative is the existing BLAKE3 collision witness. Composition is by leaf
  order.

Open in D8: the Nat-operation certificate on assumed roles has no definition yet; whether
the two tree predicates in the aggregate theorem are executed checks or assumptions; several
small helpers are specified only by reference to existing bodies.

D8 also reports that reviewers were wrong in places: no canonical comparison of recursor
rules exists on the modeled route (which widens finding 10 below), and only about eight
lemmas unfold the old driver, so the 61k-line figure in finding 18 overstates the migration.

Riskiest steps: S3 (1.2 to 2k new executed lines ported from IxVM-A, may reject honest
inputs); S7 with S8 (builder unification, repairs land in the largest proof file); the
aggregate proof when two leaves own one modeled block with different models.

Design choices inside D8, each with its recommendation first:

| # | Question | Recommended | Alternative |
|---|---|---|---|
| O1 | Where models come from | Keep prover advice, with the new checks | The verifier generates models itself |
| O2 | Recursor type comparison | Definitional equality | Syntactic |
| O3 | Which pre-annotated roots are re-annotated | Those referencing a modeled block | Every root containing a projection |
| O4 | Pre-annotation flag | All-or-nothing for self-contained claims until a lemma lands | Per step now |
| O5 | Two leaves owning one block | Prove the redundancy harmless | Canonical models |
| O6 | Eta on non-recursive mutual members | Accept the regression | Port eta |
| O7 | Old capstones | Delete | Keep as corollaries |
| O8 | Modeled types nested in modeled containers | Reject | Follow |

Still prover-chosen afterwards, each to be listed with the check that confines it: which
authentic records serve as models, the recursor block of a modeled block, model witnesses,
reducibility hints, omission of assumed records.

**Changes forced by the reviews of D6 and D7 (R14, R18).** Both were read-only. The step
table above is not to be started as written; a revised design (D8) is being written and will
be attacked again before any circuit-changing step.

What held up:

- The dual reading stops C1: the subject refers to `D` through its plain key, and `D`'s
  checked plain reading makes `D.{0,1}` ill-formed.
- Replacing `.proj` by a projection-function application is never more permissive than Lean
  in any case tried. Every difference is stricter (structures in `Prop`, `Sort u` structures,
  indexed families). The model laws D6 lists are complete. IxVM-A already pins the model
  shape this way.

What must change:

| # | Finding | Change |
|---|---|---|
| 1 | The target theorem (`LeafMeaning`) never mentions the executed environment and fixes only the subjects, so it would not have caught C1 | Restate: every public key of the environment holds the plain reading of its address |
| 2 | It quantifies over every base environment, including ones that contradict the bytes, so it is unprovable | Restrict the base to plain environments free of auxiliary keys |
| 3 | It filters out auxiliary keys, but models and projection functions live at such keys and public meaning needs them | State the model over the whole environment; confine fidelity to public keys |
| 4 | With validators 4 and 11, native Nat reduction runs on assumed Nat roles; a role bound to the wrong record makes a two-hypothesis theorem false | Those leaf theorems carry a binding premise, discharged by the binding proof at aggregation |
| 5 | Eval and Binding meaning, stated by today's capstones, is dropped | Keep them in the statement |
| 6 | `StarkBreak` is defined nowhere; the collision disjuncts are applied to the wrong arguments | Each disjunct names a computable extractor and its witness |
| 7 | S4 deletes the "slot is not assumed" check while assumed builders still install unchecked records at auxiliary keys until S12: an intermediate verifier more permissive than today's | Keep the check until S12, or move owned model steps into S4 |
| 8 | The recursor block advice selects the public recursors of a modeled block, contrary to D7's claim that advice reaches only auxiliary keys | Derive the public recursor list from the block, or prove the accepted list is the canonical one |
| 9 | Omitting an assumed record changes what is installed (a fallback to the block's own constructors) | Both fallbacks reject |
| 10 | The byte-level "is modeled" rule is not Lean's nested-inductive rule, and the modeled route has no positivity check, so with a model it can accept blocks Lean rejects, such as `mk : (α : Type) → List (α × T) → T` | Add Lean's rule as an executed check (more permissive than Lean is not allowed) |
| 11 | Wire roots arrive pre-annotated and the annotation pass returns their `.proj` subterms unchanged, so the `.proj` elaboration never runs on the shipped path; deleting the rewrite would break every nested or mutual projection | The wire converter marks roots containing a projection into a modeled block as unannotated, or expression metadata carries a has-projection bit |
| 12 | Assumed modeled blocks install no projection functions | Install them from the bytes; force assumed values through annotation |
| 13 | IxCC's kernel front end throws when `.proj` meets an application | Extend it in the same step |
| 14 | The renaming map in D6 covers recursor names, needing an unproved "recursor equals its model" lemma | Restrict the map to types, constructors and projection functions |
| 15 | Eligibility omits IxVM-A's negative-occurrence condition | Add it |
| 16 | Three "is modeled" predicates disagree on a single non-nested type with two recursors | One predicate, with the differential gate covering it |
| 17 | Proofs written at S4, S5, S7 are about code S12 and S13 delete | Executed steps land with fixtures and minimal proof repair; new proofs only after S13 |
| 18 | The single-driver proof migration was estimated at 1 to 2k lines; `runCertifiedKernelTrie` appears 184 times in 14 files (about 61k lines) | First make the two drivers equal by a proved equality and transport the existing proofs; delete the old driver last |

Four further findings from the external review, sent to the D8 reviewer (R22) to check
against the revised design:

| # | Finding (external) | Consequence |
|---|---|---|
| 19 | The modeled checker never checks that recursors are canonical, and its iota-rule check lets a prover turn any propositional equality into a definitional rule. Consistent in the model, but more permissive than Lean | "Prove the accepted list is canonical" (row 8) is false. Canonical recursors must be derived or checked in executed code; not yet budgeted |
| 20 | Porting Lean's nested-occurrence rule fixes routing only. The modeled checker accepts non-strictly-positive mutual blocks such as `A : Prop \| mk : ((A → False) → False) → A` with `B : Prop \| mk : B` | A real positivity check needs weak-head normalisation (about 400 lines in Lean's kernel); a syntactic one may reject honest type synonyms. Budget it, or record the divergence |
| 21 | The wire decoder cannot know whether a block is modeled, and the pre-slot checks compare the annotated value against the raw one syntactically; the assumed path skips annotation on pre-annotated roots | Row 11's fix needs a named place for the marking and changes to the pre-slot comparison and the assumed path |
| 22 | One builder makes owned and assumed declarations read alike, not install alike: owned goes through the checker, assumed through a separate install with normalisation | "Assumed equals owned" still needs a determinism theorem. Also, a base environment free of auxiliary keys does not compose: shard 1's models become part of shard 2's base. Require disjointness from the leaf's own new keys instead |

On row 18 the external review and D8 disagree with each other: the review says prove the leaf
theorem directly from the interleaved driver's existing soundness lemma and delete the old
driver's files; D8 says redefine the old driver through the shared step function first. R22
is asked which is cheaper and sound.

**Second attack on the design (R22 on D8, read only).** Verdict: the theorem shapes are right
and most earlier findings are resolved, but D8 needs another revision, not a new design.

| # | Finding | Fix |
|---|---|---|
| 23 | The leaf theorem compares assumed and owned constants exactly, but an assumer never parses proof bodies and hints differ per leaf. Honest input: leaf 0 owns `theorem t : True`, leaf 1 assumes `t` | Compare up to the existing coherence relation with hints erased; drop theorem values |
| 24 | Two leaves that own the same modeled block with different models make the leaf theorem false for one of them | Needs agreement on model keys across leaves, or models that are not prover-chosen (decision 10) |
| 25 | The fidelity clause cannot be proved for an honest nested block: the recursor record is loaded but never enters the list the witness ranges over | Range the witness over every loaded, hash-checked record |
| 26 | The advice-disjointness step (S2) cannot be implemented as written: one reading lets the test suite's own pattern through, the other rejects the 1,766 honest records found earlier. "S2 stops C1" is moot, because the C1 input is already rejected by the level guard on the branch | Use the earlier slot-reachability rule, run after collection |
| 27 | The per-block isolation rule, read literally, rejects every honest payload, since models reference the payload's own helper records | Allow references to the payload's own advice list |
| 28 | Eval has a compositional arm, so its meaning cannot be unconditional | Make it relative to a base, or reject compositional Eval |
| 29 | The aggregate theorem's per-leaf hypothesis hides the probabilistic STARK bound, and its child-key predicate is a property of prover-supplied key bytes | Name the bound; name the executed check that pins each child key |
| 30 | Positivity must check one universe across the flattened family (`T : Type \| mk : Nonempty T → T` is rejected by Lean) and say where normalisation runs | Add to the admissibility check |
| 31 | Two steps accept inputs the previous verifier rejected (the projection step, and the driver step, which turns on a string shortcut for self-contained validator 4 and 11 claims) | Relabel them as widening steps and gate each with a justified diff |
| 32 | The annotation rules have no constructor for the projection function | Add it with the projection step |

Also: the Nat-operation certificate is unnecessary, because the existing model predicate
already excludes a mis-bound Nat role; 16 lemmas unfold the old driver, not 8; rejecting
modeled types nested in modeled containers rejects `Lean.Elab.InfoTree`, so that choice does
cost honest code.

On the external review's rows 19 to 22, R22 agrees the leaf theorem should be proved directly
from the interleaved driver's soundness lemma (drop the "redefine the old driver" step), and
agrees with erasing theorem values, but not with requiring disjoint owners: the Binding leaf
and shapes 6 to 9 overlap honestly.

**The main open design question: who produces the models.** R22 recommends that the verifier
generate the models for nested and mutual blocks itself, instead of taking them as prover
advice and checking them.

| | Prover-supplied models (today, D8) | Verifier-generated models |
|---|---|---|
| Channel 7 | kept, with new checks | deleted (about 1.5 to 2.5k executed lines) |
| Findings removed | none | 24, 26, 27, the cross-leaf redundancy lemma, the honest-record collision problem |
| C1's class of bug | confined by checks | gone with the advice |
| New code | positivity, canonical recursors, isolation | a first-order port of the model generators (3.1k lines in IxCK today; estimated 3 to 5k) |
| Models still kernel-checked | yes | yes |
| Circuit cost | checking only | generation plus checking; not measured |

**Owner's constraint (2026-12-17):** IxVM-C may not get slower than it is today, and
verifier-generated models are expected to be very slow. That option is therefore out unless
a measurement shows it costs nothing.

IxVM-A also takes models as prover advice on channel 7; it differs in how it handles them:
it validates one payload per block family with one function, compares the model to the block
structurally, never installs it, and has no environment. C1 lived in IxVM-C's extra
machinery for installing models by name (key renaming, universe remap), not in the advice
itself. The study (D9) now compares:

1. today's install-by-name design with more checks (D8);
2. IxVM-C keeps prover-supplied models but validates them the way IxVM-A does, ideally by
   porting IxVM-A's checks instead of inventing new ones;
3. longer term, a structural check plus a once-proved theorem that admissible blocks have
   models, with no per-block model at all.

Any option that adds per-block circuit work must say how much.

**Study result (`D9-verifier-generated-models.md`; read only, every cost an estimate).**

- `ixck` and IxCC already generate models themselves, and their accept theorem is stated on
  that function. Generated models are the reference behaviour; channel 7 is a deviation used
  only by the two in-circuit verifiers. No theorem says the generators are complete.
- IxCK refers to installed model names 541 times in 98 files: about 57 on the executed path,
  392 in proofs. So "never install" needs an adapter in the verifier, not a kernel change.

| | Harden today's design (D8) | IxVM-A-style adapter | Verifier generates | No models (metatheorem) |
|---|---|---|---|---|
| Executed lines | +1.3 to 2.1k, −0.3k | +1.5 to 2.5k, −0.7 to 0.9k | +3 to 5k, −1.6k | +1.4 to 2.3k, −2.6k |
| Cost of a modeled block versus today | +3 to 15% | +3 to 15% | 0.8x to 2x | 7 to 30x cheaper |
| Cost per run | adds a reachability walk | none; cheaper when sharded | none | none |
| Isolation and honest-collision problems (rows 26, 27) | a new check | gone | gone | gone |
| Cross-leaf model disagreement (row 24) | a proof | a simpler proof | gone | gone |
| New proof | isolation lemmas | "public installs are a function of the bytes" | nothing hard | a metatheorem, tens of thousands of lines |

- The 3 to 15% is the structural admissibility check (positivity, canonical recursors) on
  modeled blocks only; native blocks pay nothing. It is unavoidable under "never more
  permissive than Lean" while models are prover-supplied. The only alternative is to record
  the divergence. Confidence in the direction is medium, in the number low.
- IxVM-A has a smaller version of the same gap (by reading, needs fixtures): it checks
  positivity and canonical recursors for a block's own constructors, but not positivity or
  universe on flattened auxiliary members, for example `T | mk : Bad T → T` with
  `Bad α := ((α → False) → False)`, and `T : Type | mk : Nonempty T → T`.

Recommended by the study: the IxVM-A-style adapter now; the no-models metatheorem as the
long-term goal; verifier generation only if its timing experiment shows no cost. The adapter
is the dual reading plus the admissibility check, with the advice rules ported from IxVM-A.
It deletes the global advice set, the slot map, the recursor-block map, the slot validity
check and the promotion loop.

This conflicts with the owner's constraint as stated ("may not get slower"): both remaining
options add an estimated 3 to 15% on modeled blocks. Decision 10.

One known strictness regression: a non-recursive mutual member loses eta
(`MustReject.lean:113`, accepted by Lean and by IxVM-C today).

Experiments before any circuit-changing step, none needing a circuit build:

1. Native `verify` gate and the positive modeled fixture, on both backends.
2. Both drivers natively on every fixture store.
3. Timing with non-Nat natives on and off, Nat natives kept.
4. Host scans: pre-annotated roots containing a modeled projection; the three "is modeled"
   predicates over core and Mathlib blocks; mutual blocks split across shards; closure of
   honest `CheckEnv` roots; whether the producer ships recursor records.
5. Whether the modeller's projection types equal the type derived from the public
   constructor, binder metadata included.
6. Regression fixtures: the two eta cases and the projection-rewrite `rfl` case.

### W2. Aggregation and sharding

Target: one capstone for the aggregated accept with the executed accept as its only
hypothesis.

1. Composition lemma using the tree order the circuit enforces, without a well-foundedness
   hypothesis.
2. Refinement lemmas for the circuit's difference and discharge checks.
3. Extraction carrying the subject and assumption relation at each node.
4. Closed link theorems for the pinned aggregation program.
5. Capstone as one fold over the tree's leaves (uses W1 P1).
6. Delete about 40 superseded definitions and theorem families, including the ordering
   hypotheses that nothing executed establishes.
7. Join shapes 6 to 9: prove duplicate ownership harmless once every leaf installs a record
   the same way (after W1), and deduplicate leaf sets in the coverage check. No circuit
   change: tree-order discharge already prevents cycles (external; consistent with R15).
8. `disjoint(subjects, assumptions)` on join outputs: not added, so the aggregation keys do
   not rotate for it.
8a. Shapes 15 (cross-binding, validator 5) and 16 (catalog), and validators 10 and 11, are
   not yet covered by any planned theorem; the binding-discharge join hardcodes validator 4.
   Cover them or move them out of release (external).
8b. State the recursion step as "prove `AcceptedSound`, assume `ChildExtractionAfter`", with
   the adversary class and depth loss written out.
9. The off-circuit `ix verify --ixe --ixes` route: a theorem, or removal.
10. Meaning of a conditional root, and of mixed IxVM-A and IxVM-C aggregates: define and
    prove, or refuse.
11. Executed two-shard fixture for the owner and assumer divergence, before and after W1 S12.

### W3. EP1 standalone verifier binding (H1)

Target: the ELF takes the claim bytes, computes the expected outer claims itself, and pins the
inner aggregation key. `ix verify` calls the same verified function. The other contributor's
script checks do not change the ELF or its theorem.

**Dependency on `sb/ixcc-unify`.** The EP1 ELFs are built today through certificate Modes
0x01 and 0x02 (confirmed), which that branch exists to retire. ELFs and Route D pins built
on the old modes would be thrown away, so the ELF build (step 7) waits for the unified mode
to support what the ELFs need. Not there yet (R23): the unified path refuses `--stdin`, the
`--stdin` work is about 3.9k uncommitted lines in another worktree, the proved `-o` gates
are not wired into the CLI, and Route D is not started. The Lean-side work (steps 1 to 4
and 6) does not depend on the certificate mode and can proceed first.

Boundary gaps to close in the same work (external, being verified):

- the ELF's output format is hardcoded as `#1` or `#0`, which conflicts with the ledger
  design's "print the claim digest"; reconcile the two;
- the outer key check stays in the theorem's conclusion, and for the four-hop profiles
  nothing ever runs the fixed-root check;
- `VerifyRouteD` exits 0 on `--closures-only`; `VerifyEp1Elf` honours environment variables
  and scrapes stdout for digests; the accept script swallows stdin write failures;
- `verifyClosures` ignores its limits parameter; the shape check caps ELFs at 4,000 shape
  instances, with unknown headroom for the new claim code.

1. Shared statement function, equated to today's CLI computation.
2. Gate tying compiled-in pins to `tools/formal-aiur.keys`.
3. One-hop and four-hop entries and theorems.
4. `ix verify` on the shared function; scripts reduced to framing.
5. New ELF profiles and the CI job that builds them.
6. Extraction corollary down to the inner statement (after W2's capstone).
7. Commit CI-produced pins. **Only after the key rotation**, because the ELFs compile in the
   `ixvm-c` and `aggregation-c` pins.
8. Withdraw the old outer-key-only entries.

### W4. Circuit hardening

| Item | Key change |
|---|---|
| Keygen refuses any IxVM key the native analysis flags | no |
| Differential gate: native ROM detector implies in-circuit detector | no |
| IxVM-A child-key check in CI | no, unless it fails; then `aggregation-a` |
| Gate that constructs the aggregation program link | no |
| Canonical FRI arity schedule asserted in-circuit (M1). Hops 2 to 4 only; hop 1 is binary and unaffected | yes (four-hop keys) |
| The same in CertiFRI's Rust batching path, and the height set taken from the claim shape | CertiFRI |
| Bridge from the in-circuit multi-arity verifier to CertiFRI's schedule. Estimated 3 to 6k lines; needed only by the four-hop chain | no |
| Four-hop chain: the hop circuit takes the predecessor key from one table and its digest from another, with no in-circuit check that one hashes to the other (L9). Hash the key in-circuit, or commit hop keys 1 to 3 and wire the fixed-root checks into CI and W7 | yes, or pins |
| Retarget the wire bridge to the weak pinned profile (D3 item 5) | no |
| Strict codec in place of the lenient one (A3-3) | yes (`ixvm-c`) |
| Hop-1 key derivation script included in the rotation | pins |

The four-hop chain is the expensive part of this workstream: the bridge, L9, M1 and a
multi-hour bundle build. Section 8, decision 2 proposes shipping it under `ix dev` for 0.5.

### W5. Accept-path ledger and CLI glue

1. Ledger keyed by accept path, checker in report-only mode. The inventory grows from 36 to
   about 50 paths (W6).
2. Pure verified claim-policy admission.
3. Exit codes fail on partial checks. Environment variables that change what is trusted
   leave release verify paths: `IX_IXVM_COMPILED_*` (including the pin, pin-digest and
   key-digest variables), `IX_AGGR_*` (including `IX_AGGR_FIXED_IXVM_VK`),
   `IX_AIUR_ARTIFACT`, `IX_VERIFIER_ARTIFACT`, `IX_KEY_CHECK_CACHE`,
   `IX_TABLE_ADMISSION_CACHE`. Operational and content-addressed ones stay: `IX_STORE_DIR`,
   `IX_ROOT`, `IX_AIUR_CACHE`, `IX_MAX_PROOF_BYTES`, `IX_KERNEL_*`,
   `IX_DEFAULT_BINDING_PROOF` (digest-pinned, then verified), and `IX_TILING2_OUTER_DIR`
   with mandatory digest checks. Checked against the code (R23).
4. `CheckEnv` coverage as a verified function; address-based classification of native axioms.
   This may change claim digests, so it lands before the rotation.
5. Mode 0x03, done on top of `sb/ixcc-unify` and not by merging the older trap-freedom
   branch, which that branch already contains: fixtures for each new check; the shipped
   theorem pair extended with the closure and written-honoured conjuncts; one source for the
   policy value; the L8 check inside the verifier function. A missing role table is already
   rejected in execution, so only the theorem's extra hypothesis needs dropping (external).
6. Compiler writes the bytes the theorem is about, including the circuit metadata appended
   after validation (`CompileCmd.lean:326`); certificate source not relative to the working
   directory. The second Ixon reader belongs with W1's proofs.
7. Pure verdict layer with one theorem per release path, each with a non-vacuity witness on
   real artifacts. The witnesses need proofs generated after the rotation.
8. Statement locks, after W1 and W2 have stopped restating capstones.
9. Flip the checker to enforcing; generate CLI strings and docs from the ledger.

### W6. Release accept surface (new)

An inventory built from the command handlers (`R20-accept-surface.md`, read only) finds **84
accept paths**, against 36 in the first inventory; 27 were in no earlier note. Its proposed
disposition: 21 release, 41 `ix dev`, 16 relabel, 6 remove. R20's per-path table is the
working list; the table below is the summary by group.

Findings from that inventory that change the plan:

- **No `ix verify` path prints a theorem that covers its own verdict.** The one name printed
  is about circuit runs, and the CLI itself says the step from acceptance is not proved.
- **Every command except `ix verify` checks with the Rust verifier only**, because the
  verifier mode defaults to Rust-only. `ix aggregate`, `prove env --aggregate`,
  `aggregate --ixc` and `--skip-proven` print "verified" after Rust alone, with no
  claim-policy check.
- **The raw EP1 ELF exits 0 on reject** and prints `#0`. A caller testing the exit code
  accepts everything.
- **Other exit-0-after-failed-or-skipped paths:** `ixck --consts/--max`,
  `compile --allow-partial`, margin checks against an unverified root, `check vm`,
  replay-only `verify-exe`, `--allow-custom-literal-support` with no role-table bytes (even
  the `True`/`True.intro` check is skipped), and any path with `IX_KEY_CHECK_CACHE=1`.
- **Defaults that are not the strictest:** `verify --aggregate` without `--ixe/--ixes` (the
  README's documented form), the `fast` shrink profile accepted like `compact`, `verify-exe`
  without `--expect-target/--expect-env`, host receipts at v1 unless v2 is requested,
  `MakeEp1Frame` without `--expected-claim-digest`, and `IX_AGGR_FIXED_IXVM_VK` switching
  the aggregation key family.
- `margin export --proof` writes a proof into the table without verifying it;
  `verify-multistark` accepts any key the user supplies; `ix compile` appends circuit
  metadata after validating the artifact; `margin verify --proof` drops the user's verify
  flags.
- Corrections to earlier notes: `ix verify-host` does not exist (only `ixck verify-host`);
  fixed aggregation mode is the default, not an environment-variable option;
  `--allow-legacy` exists only on `ix legacy verify`.

Moving paths under `ix dev` breaks documented workflows in `docs/quickstart.md`,
`docs/cli.md` and `README.md:266, 281-283`; the docs change with the commands.

Producer and verifier move together: any flag that leaves release `ix verify` also leaves
release `ix prove`, `ix compress` and `ix claim`, so a release producer never emits a proof
the release verifier refuses.

Added to W5: the EP1 ELF exit code; every exit-0 path above; one verifier-mode default (the
Lean-checked verifier wherever a verdict is printed); strictest defaults; a
`--require-theorem` mode or its equivalent as the default.

Under the release rule each path gets a theorem or leaves the release commands. Proposed
default by group, to be confirmed:

| Path | Proposed |
|---|---|
| `Check` and `CheckEnv` claims, default binding, pinned keys, no assumptions, IxVM-C | release, with theorem (W1, W5) |
| Aggregated roots with no assumptions | release, with theorem (W2) |
| EP1 shrunk proofs through the certified ELF | release, with theorem (W3) |
| IxVM-A direct and aggregate | release, with theorem (owner, revision 4: IxVM-A stays, fully proved); the acceptance theorem does not exist yet (W9, D16) |
| `--allow-eval-claim`, `--allow-reveal-claim`, `--allow-contains-claim`, `--allow-binding-claim` | `ix dev` unless a theorem is written for that claim kind |
| `--allow-axioms`, `--allow-assumptions`, `--allow-assumed-binding`, `--allow-custom-binding`, `--allow-custom-literal-support` | release only with a stated conditional meaning (W2 step 10); otherwise `ix dev` |
| `--allow-dynamic-circuit`, `--allow-linked-circuit`, `--dynamic-claim` (prover-chosen keys) | `ix dev`: CertiFRI has no theorem for adversary-chosen keys |
| `--ixvm-vk`, `--aggr-vk` | **release.** They are checked against the pinned keys and run no Rust STARK verifier. Not free of Rust: Rust BLAKE3 computes the claim digest, and flags exist that escape the pin (R23) |
| `--binding-proof` | release; optional, not required for multi-shard use (R23). Distinct from `--allow-binding-claim` |
| `--allow-uncertified-ixvm`, `--dev-keys`, `--rust-verifier` | `ix dev` |
| `--qrom64` | A keyed 64-bit QROM theorem exists for direct IxVM-C (external). Remaining gap: an idealised sponge versus byte-level BLAKE3. Release with that stated, or `ix dev` |
| Zero-knowledge variants | Soundness of the outer zero-knowledge verifier is proved (123.7 bits; R21 and external). No EP1 ELF, no hiding proof for the shipped prover. **Owner, 2026-12-17:** available in 0.5 without full certification, clearly marked as in progress, with no privacy claim |
| Four-hop (tiling2) shrunk proofs | `ix dev` for 0.5 unless the bridge, L9 and M1 land before the freeze |
| ElabClaim | `ix dev` |
| `ix catalog verify`, `ix margin verify --root`, `ix check vm` verdicts | relabel as non-accept, or remove |
| `ix legacy verify`, `--allow-legacy` | remove from release, or `ix dev` |
| `ixck verify-host` | release; the host-admission theorems exist and only a thin wrapper lemma is missing (external) |
| `ixck` whole-environment check | release, with theorem; needs the BLAKE3 decision and re-proof after W1's kernel changes |
| `ixcc verify-exe` | release on the single unified mode from `sb/ixcc-unify`, with one theorem pair (W5 step 5). The three current modes are retired; no theorem work goes into Modes 0x01 and 0x02 |

### W7. Offline facts as theorems (new; reviewed in `R19-offline-facts.md`, read only)

Capstones depend on 21 groups of facts about pinned artifacts that are only evaluated by
scripts or CI. No `native_decide` is on any proof path today.

| Group | Count | Route |
|---|---|---|
| Numeric CertiFRI side conditions | 1 | Already proved by `decide`; give the one-hop capstones the same discharge |
| `hRunTrans` (the compiled program computes `verify` on every input) | 1 | Not a prover-input hypothesis, and already proved: a CI script kernel-checks a generated proof in a temporary directory. Wire that proof into the build so a capstone can cite it. It rests on one natively evaluated Boolean |
| Key-only checks (IxVM-C, aggregation, child and outer keys) | several | Run them in the verifier at verify time, on every route: seconds per key, no circuit change. On the EP1 path, inside the pinned verifier function |
| Compile chain of IxVM-C (2,436 functions, 317 circuits) and program-to-key links for IxVM-A, aggregation and recursion | most of the rest | **No feasible kernel theorem today.** Short term: one named, digest-bound assumption per artifact. Long term: per-function and per-circuit certificates checked in the kernel, the pattern the translator already uses |
| Route D | 1 | Run once per installed ELF as compiled code |
| `hDLTrace`, `hWf`/`hStep` in the catalog and aggregate extraction capstones | 2 | These are hypotheses about every run, not offline facts; they need proofs or the paths leave release |

Other findings:

- Nothing evaluates `c23 : CertifiedBindings23Cert` on the shipped link.
- The one-hop extraction capstones hide the whole chain in section variables, which
  `AGENTS.md` forbids, and leave `hDepthCap` and `hHfuel` open.
- No capstone has all its hypotheses instantiated together at the shipped artifacts.
  `NonVacuityWitnesses.lean` proves only parity facts and negative controls.

This is the point where "only named cryptographic and set-theoretic assumptions" cannot be
met in full for 0.5: the compile chain and key links need either a named artifact assumption
or a certificate-checking project of unknown size. Section 8, decision 3.

### W8. Recursion soundness (new; `R24-recursion-assumption.md`, read only)

**Finding.** For every aggregated or shrunk proof, the theorems prove the root verifier call
sound and take everything below the root from the hypothesis `ChildKnowledgeAfter`.

- 159 of the 507 claim theorems carry it. None uses the weaker `ChildExtractionAfter`.
- The core composition lemma holds for every recursive system. If the in-circuit child check
  accepted everything, the capstone proofs would go through unchanged.
- The hypothesis is satisfiable only in degenerate ways: at error 1, for an empty or unnamed
  adversary class (none is defined for the deployed system), or in toy controls whose
  premise is false for the deployed system.
- For the natural class, every query-bounded adversary, it is expected to be false: prove
  the root honestly and hard-wire a false child that the concrete hash accepts, which exists
  by counting. The tree's own docstrings give this argument; it is not formalised.
  "Efficient adversary" cannot be expressed, because the framework counts oracle queries,
  not computation.
- On the shrink paths (one-hop EP1 and four-hop) it is worse: the outer verifier never
  accepts inner nodes in the model, so even the aggregation root is assumed.
- `AcceptedSound`: the leaf half is proved at one size bound; the inner half is a
  deterministic refinement fact, estimated at 1 to 3 weeks (low confidence). Proving it
  removes vacuity only at error 1.
- The theorem at `RecursionPcdDepth.lean:229` refutes `ChildExtractionAfter` for a toy
  accept-all system only; it is a control, not a refutation of the deployed instance. (This
  corrects section 1 of the previous edit and R23.)
- Docs: `docs/security.md:116` claims "123-bit PCD"; that figure is the root term only.
  Earlier audit notes raised this several times and it was documented, never answered.

**Unaffected paths:** a direct IxVM-C proof with no recursion; `ixck`; `ixcc`.

**What a real fix looks like.** Prove a theorem in a relativised random-oracle model instead
of assuming extraction: treat the circuits' hash evaluations as oracle calls, name the
extractor, and bound the error by a union over nodes. That gives roughly
123 − log2(work) − log2(nodes) bits. One heuristic remains and must be named: the concrete
keyed hash may stand in for the in-circuit oracle. Recent work shows such heuristics can
fail. This is a multi-week project with a Lean sketch in the note; it has not been reviewed.

**Honest wording available today:** "Each verifier call is proved sound (124 bits single,
123 bits two-run). Soundness of proofs verified inside aggregation or shrink circuits is not
proved; composition is conjectural, with no stated bit level."

Confidence: high on the definitions and structure; medium on the informal argument that the
natural-class assumption is false. Three capstones were read in full; none was elaborated.

### W9. The kernel for 0.5: IxCK, IxVM-C, IxVM-A (rewritten in revision 4)

IxCK is a fork of upstream con-leche at `ae0c0c4e` (2026-09-21); upstream is 5,040 commits
ahead. The owner's direction stands: IxCK is its own kernel, with no merge and no re-base.
Upstream is a source of ideas, proofs and test inputs, each taken on its merits and rewritten
where IxCK differs.

This section replaces revision 3's W9, which was a digest of reviews R25 to R28 and designs D10
to D12. Those notes are still in this directory; where a later review corrected them, the
correction is listed at the end of this section. Nothing here is implemented. Sizes are the
reviews' estimates unless marked measured; no work rate has been measured.

#### What is taken from upstream

1. **Inductive types without prover-supplied models.** The checker checks positivity and
   universes itself and generates the recursors; one theorem says every accepted block has a
   model. The model is the least fixed point of the block's constructor operator, which
   exists because positivity bounds the recursive occurrences each element needs. A mutual
   block is a tuple of families, one per member. Nested occurrences are walked at the
   container's concrete instantiation. Source: upstream `7efab414` (2026-10-04, Lean v4.33.0).
2. **Definitional equality in Lean's order (cheap projections).** Head normalisation does not
   unfold under a projection; `a.i =?= b.i` tries `a =?= b` first. No rule changes. Source:
   upstream `8afe1815c`, contained in `7efab414`. With it: a stuck projection returns its input
   (`3ca9e2fe7`), and the loop budgets become effectively unbounded (`b0a170c96` with
   `65e74db49`).
3. **A checker with no binder annotations (conditional, K4).** Upstream changed the model so
   that every proof denotes one point and reduction and equality claims hold only away from
   it; beta then needs no certificate, and the annotation pass, the pre-annotation advice and
   the certificates go. Source: upstream series `49fee50cf..e74d32ad8` (Lean v4.35.0-rc3), as
   a reference to rewrite on v4.34.1.
4. **Lean's own inductive rules where IxCK is looser**: the uniform-occurrence check, structure
   eta decided on the raw recursive test, parameters read syntactically.
5. **Guards on the trusted statement**: the main theorem over the decoded input records, a
   specification-only module with a comparison gate, "malformed is not empty", and upstream's
   fixtures as a conformance battery pinned to Lean v4.34.1's verdicts.

Not taken: upstream's reordering of proof irrelevance (#333; it departs from the pinned
Lean's order); its removal of the `And` eta rescue (#669; it follows a Lean newer than
v4.34.1); its standalone performance changes, which the sweep found not worth taking without
items 1 or 3 (R31 §2).

#### What replaces what

| Today | 0.5 | Notes |
|---|---|---|
| Modeled route: prover-supplied models on channel 7, model generator, universe remap, auxiliary keys, projection rewrite | One checked inductive route, with gate G | D13, R30 |
| Native route for single blocks, a second positivity implementation | The same one route, unless a circuit measurement at one block shows a big overhead (decision 20) | D13 §6 |
| Full normalisation under projections in every core | One cheap flag in host, `Silent`, `CoreFast`, `CoreFinal` | D15; host port reviewed in R29 |
| Host budgets 100,000, circuit budgets 2^62 − 1 | Loop budgets aligned; overall `checkFuel` kept separate | D15 §4 |
| Binder annotations and certificates | Removed only on a measured win (K4) | D14 |
| Over-acceptances against Lean, unnamed | Closed, or named in `docs/claims.md` with a fixture | R31 §0, R30 §1 |
| `IxCK/Kernel/X86/`, `tools/ixck-x86/` | Removed: no consumer | D15 §5 |

#### Facts this section rests on

Checked in the code or the upstream history while writing this revision:

- `8afe1815c` is seven commits after `445b9cf4a`; both are ancestors of `7efab414`; all are on
  Lean v4.33.0. `8afe1815c` touches 27 lines of the inductive proof.
- The host projection port (`cheap-proj`, 42 files, based on `ed26ff03`) shares no file with
  this branch.
- `CoreFinal`'s `.proj` arm fully normalises the scrutinee (`Checker/CoreFinal.lean:1233-1241`)
  and, when stuck, returns the reduced scrutinee (`:1254`); the host returns the original
  (`Core.lean:1197-1200`).
- `CoreFinal` is proved bit-for-bit equal to `CoreFast` (`Verify/CoreFinal.lean`, header), so
  the two change together. No theorem ties either to the host core.
- Lean v4.34.1 runs proof irrelevance after the cheap head normalisation
  (`type_checker.cpp:1194-1203`).
- The Lean-to-Ixon compiler keeps Lean's member and constructor order and never merges members
  (`Ix/CompileM.lean:1415-1431`). Canonical reordering is in the Ix language frontend
  (`Ix/Frontend/CanonBlock.lean`).
- IxCK's `Rules.Red` has constructors upstream's lacks (`appArg`, `deltaThm`, `eqProof`,
  `defEqClosed`, and others; `Rules/Rel.lean:229-295`).
- Upstream's one `0 = 1` fix on the uniform route (`2ee12c467`) is in `7efab414`. Its later
  recursor comparisons (#386, #431, #645) are not.
- Host cost of the projection port, `ix check kernel` on Init+Std, two runs each on a
  saturated machine: 383 s and 376 s CPU before, 384 s and 401 s after; verdicts identical
  (117,689 of 117,689).
- The cached host kernel stops at 100,000 steps (`Core.lean` `checkFuel`, `defeqLoopFuel`,
  `whnfLoopFuel`); the circuit cores pass 2^62 − 1 (`Checker/CoreHelpers.lean:24`).

From the reviews, by their own reading or measurement:

- No upstream fix since the fork closes an accepted `False` in code IxCK carries (R31 §1.1).
- Modeled-route blocks: 3 of 871 in Init+Std and 51 of 6,133 in Mathlib; 552,670 of Mathlib's
  661,304 definition records reach one transitively. The three "is modeled" predicates agree
  on every honest block (E2, measured from `.ixe` files by a standalone reader).
- The host port matches upstream definition for definition, keeps every IxCK certificate, and
  leaves the capstone statements and their axioms unchanged (R29).
- The circuit-specific projection design in D11 §3 does not cover a projection function
  applied to an argument, which unfolds to a lambda-headed term (D15 §1).
- Upstream's installer at `7efab414` never reads the input's recursor rules, compares recursor
  types up to definitional equality, and takes the auxiliary types of a nested block from
  the input's own motives (R30 §2).

#### Stages

Each stage ends with the tree building, no `sorry`, and its gates green or red for a stated
reason (pins). K2 and K3 are independent at the proof level and can run in parallel. K4
follows K3. IxVM-A's part of each stage is in the next subsection.

**K0. Gates and measurements (no kernel change).**

1. Statement lock: a specification-only module with the capstones, a fence on its closure,
   its hash in the ledger (R31 item 7).
2. Conformance battery, report-only: upstream's 683 fixtures, each with Lean v4.34.1's
   verdict; 509 load as written (R31 item 10).
3. Name today's supersets in `docs/claims.md`, each with a fixture (R31 item 5).
4. Step counters on a counting copy of `CoreFinal`, on an Init shard: share of steps in the
   annotation pass, each certificate, the proof-irrelevance fast path and its fallbacks;
   projection normalisations; terms normalised in both projection modes (D14 §3, D15 §1).
5. The order scan (D11's C3): are honest auxiliary motives in Lean's discovery order.
6. The one-week go/no-go experiment for the inductive port (D13 §7.3).
7. `AGENTS.md` additions: malformed is not empty; every departure from Lean cites the Lean
   source line and lands with a fixture; a no-local-paths gate (R31 items 8, 11, 12).
8. The experiments E1 left unrun.

Items 2, 4, 5, 6 and 8 need a cold build of IxCK and IxCCAiur.

**K1. Host projection port, and the x86 removal.**

- Remove `IxCK/Kernel/X86.lean`, `IxCK/Kernel/X86/` and `tools/ixck-x86/` (11 files, 5,257
  lines, commit `a89e4e41`; no reference from any other tracked file).
- Land the port with R29's fixes: restore upstream's `proj_lazy_struct` text; regenerate the
  six pins and manifests by their documented commands; update `Schedule.lean`'s reference to
  `defeqLoop`; run `lake test`, kernel replay, warnings-as-errors and the hygiene gates; add
  the two missing tests.
- Add the loop-budget change with its `@[noinline]` companion.

**K2. Projections in the circuit cores.**

1. A stuck projection returns its input in `CoreFast` and `CoreFinal` (about 12 executed
   lines, 100 to 300 proof lines; R31 item 4). Prerequisite of step 2.
2. The cheap flag through head normalisation in both cores, same semantics as the host
   (about 0.5k executed lines, 1.3k to 2.3k proof lines; D15 §3).
3. Measure against K0's counters. If slower, set the flag from the memoised has-projection
   bit in every core at once (D15 §1).
4. `docs/claims.md`: host and circuit share one strategy.

**K3. One inductive route.** Conditional on K0 item 6.

1. Bottom layers taken as text from `7efab414`: `SetTheory/Derive/LfpTuple`, `SetModel`,
   `Semantics/Tower`, `Semantics/Inductives`, the `lfpTuple` basis constant.
2. `Judgements.whnf`, and the block record restated over `Judgements` with the run's own
   normal-form table carried in it (D13 §1.3, §2).
3. The installer, with gate G (R30 §1):
   - every Ixon record field pinned, the K flag included;
   - Lean's uniform-occurrence check on the declared type, before `let` is inlined;
   - Lean's syntactic list of auxiliary types, compared with the input's;
   - each recursive field calling the class Lean's encoding gives it;
   - Lean's elimination rule in both directions;
   - recursors compared syntactically with the generated ones, report-only first;
   - exactly one recursor per class;
   - structure eta gated on the raw `is_rec`; parameters of a definition-headed former read
     syntactically (R31 items 1 to 3);
   - the executed member-freeness scan (D13 §1.3).
4. The first-order twin of the installer, its equality proof and the rules-tier inversion.
5. Measure one single block in the circuit. Unless that shows a big performance overhead,
   route single blocks through the same installer and delete the native pair (about 45k
   lines; decision 20).
6. Delete the modeled route, channel 7, the model generator, the universe remap, the
   auxiliary keys and the projection rewrite.
7. Outside the kernel, first: the Ix frontend's K-flag rule (R30 G1). The frontend's blocks
   are supported and checked in their stored order (decision 21).
8. Records carrying `Named.original`, written only by the retired Rust compiler, are refused,
   and the tolerance classes kept for them (`Ix/KernelFidelity/Reader.lean:793-826`) are
   deleted (decision 21).

Size: about 101k lines imported; 26k to 48k authored or changed (D13 §7.1).

**K4. Annotation-free checker.** Conditional. It goes ahead only if both hold:

- **Performance:** K0 item 4's counters, on IxVM-C and on IxVM-A, show fewer steps with the
  certificates and the annotation pass removed than are added by inference at lambda
  congruence and eta and by the weaker proof-irrelevance fast path.
- **Soundness:** it removes prover freedom or trusted mechanism the proofs otherwise carry
  (the pre-annotation advice, the certificates, the two-regime model), and no accept path
  loses its theorem at any stage, IxVM-A's included.

No hole is known in the annotated checker today (R28; R31 §1.1), so the soundness case is
fewer mechanisms, not a fix. If either condition fails, 0.5 ships annotated and K3's proofs
are not reworked.

If it goes ahead, staged as upstream did: model and rules lanes with the annotated checker
unchanged; one switch in which the model, the lambda rule and every core copy change
together; deletions; wire and compile cleanup. Size: executed +2.5k to +5k and −6k to −11k;
proof +55k to +90k and −60k to −95k across IxCK, IxCCAiur and IxCC, of which 15k to 17k is
rework of K3's proofs (D14 §5, D13 §7.1); IxVM-A is on top.

**K5. Capstones on frozen code.** The main theorem restated over the decoded input records;
the leaf fidelity capstone (W1); the statement lock and the conformance battery switched to
enforcing; non-vacuity over the decoded input and a byte-level "a stream proving `False` is
rejected" corollary (R31 item 9).

**K6. One rotation.** `ixvm-c`, `aggregation-c`, `ixvm-a`, `aggregation-a`, the closure and
refinement manifests, the IxCC ledger. If K4 goes ahead, compiled binder data changes, every
constant with a binder gets a new content address, and existing `.ixe` files, claims and
proofs are regenerated once (decision 22: accepted).

#### IxVM-A (owner: stays, fully proved; scoped in D16)

IxVM-A proves against IxCK's rules tier, not its cores: no file of `IxVM_A` or
`IxVM_A_Refinement` references `CoreFast` or `CoreFinal`. 284 of its files (249k lines,
measured) depend on records K3 changes.

- **What it already has.** It takes models as advice today, but it also runs and proves a
  reconstruction: recursors generated over the flattened family and compared syntactically
  with the stored ones (`KernelCheck.lean:2740-2866`), auxiliary members derived, Lean's K and
  large-elimination rules. Eighteen proof files (25.8k lines) mirror that function by
  function.
- **What it lacks.** Positivity and universe checks on the auxiliary members, and gate G's
  checks for uniform occurrences, Lean's auxiliary order, two-way elimination and record
  pins.
- **A superset of Lean today.** A bad block is rejected only when no model exists
  (`MustReject.lean:181`). Every existing must-reject fixture is inconsistent, so none
  exercises a block that has a model but that Lean rejects.
- **Plan.** Move IxVM-A onto the checked route by reusing its reconstruction, add the missing
  checks, and delete its model advice. The alternative, keeping models as advice, costs 15k
  to 35k new proof lines but keeps about 22k lines of IxCK's modeled-route proofs alive for
  one consumer and still needs every gate G check.

| Part | Removed | Added or changed |
|---|---|---|
| Executed Aiur | 1.5k to 1.9k lines (1,832 measured for the advice-only functions) | 0.4k to 1.0k |
| IxVM-A proofs | 80k to 120k (134 advice-only files, 104k lines measured) | 45k to 95k |
| IxCK | none | 2k to 6k, so a native-route run counts as a block-record run and IxVM-A's 108 native-route files keep their target |

- **K2** needs no IxVM-A change.
- **K3:** IxVM-A's port starts after K3 step 2 (the restated block record), runs in parallel
  with K3 steps 3 to 6 and with K2, and must land before K3 step 6 deletes the modeled
  route.
- **K4** adds 20k to 60k proof lines and 0.3k to 0.8k executed lines for IxVM-A. K4 must be
  decided before IxVM-A's K3 port starts, or that port is done twice (10k to 25k more).
- **K0 additions:** two fixtures that have a model but that Lean rejects, pinned report-only;
  a report-only comparison of IxVM-A's auxiliary order with Lean's over Init and Std.
- **Differential gate** between IxVM-A and IxVM-C on every fixture store (W1 S0).

**Bootstrapping trust in IxCC with IxVM-A: possible after 0.5, not in it** (D16 §6). The
idea: an IxVM-A proof that the environment containing IxCCAiur's correctness theorems
type-checks, so that trust in IxVM-C's compile chain no longer rests on a developer's Lean
run. It needs IxVM-A to check an environment of roughly 0.3M to 1.5M constants. What stops
it today: IxCC's own types are nested; the cost is 100 to 1,000 times the largest measured
run; the aggregation assumption is unproved (W8); many proofs use `decide +kernel`, and
every root must be audited for `native_decide` and user axioms. It would show that
environment has a set model. It would not remove the program-to-key links (W7), statement
faithfulness, or the gap between "has a model" and "true".

#### Risks

1. IxCK's rules tier is not a model of `whnf`, so three syntactic facts upstream's inductive
   proof uses do not hold where the circuits consume it: two runs agree; reduction
   introduces no constant of the block being checked; a reduct is well scoped. The fix
   (carry the run's table in the record, one executed scan per constructor) is a design,
   not yet tried. K0 item 6 decides it.
2. The annotation-free checker may slow the circuits. K0 item 4 decides it.
3. About 32k lines of first-order-core proofs, and proofs in IxCCAiur and IxCC, have no
   upstream counterpart under K4.
4. The syntactic recursor comparison may reject honest input; hence report-only first.
5. Scale: without K4 and before IxVM-A, 28k to 51k lines authored or changed on about 101k
   imported; K4 adds 55k to 90k. `D10` put "every selected port" at 7 to 11 months at an
   unmeasured rate.

#### Corrections to earlier notes

- Revision 3's W9 and R25 §1.1: Lean v4.34.1 runs proof irrelevance after the cheap
  normalisation, not before.
- Revision 3's W9 and R28 B1: the shipped compiler keeps Lean's order. The blocker applies to
  the Ix frontend and to legacy artifacts only.
- R28: Lean's cheap path does not cover recursor majors (D15).
- R27 §2A: #349's counterexample is against an upstream prototype, not the annotated
  checker.
- Revision 3 said the Lean v4.34.1 kernel sources are in `lean-v4.34.1-kernel/`. They are not
  in the tree; the reviews read the `v4.34.1` tag of a lean4 clone.
- R25 E1 is right and `con-leche-port.md` was wrong: upstream had the beta certificate at
  `8afe1815c`. The copy in this directory is updated.
- D12's port source `445b9cf4a` is replaced by `7efab414`. Its run-lemma count (67) does not
  reproduce; D13's recorded rule gives 84.
- Decision 15's experiment is answered on the host: the port makes the failing declaration
  check (reproduction closure, 148,470 of 148,470). Its circuit cost is K2 step 3.

### Residual checklist

`R17-plan-coverage.md` section 1 is the traceability table: one row per audit finding,
reviewer finding, ledger entry and open design question. Rows it marks missing and now
assigned:

| Items | Owner |
|---|---|
| M5 (Rust BLAKE3), trust in the `ix` binaries | section 1 decision, then W5 |
| M7, QROM bound, bit level stated at release | W6, section 8 |
| M9, L19, compiled-link hypotheses | W7 |
| L12, L16, Aiur codegen items, second Ixon reader, lenient codec | W5 step 6, each needing a short design |
| L23, L24, CertiFRI Rust items | W4 |
| Usage annotations, IxCC encoders, CPUID, zero-knowledge | not reviewed; need a review pass before they can be called covered |

No row may be missing at release.

## 6. Order across workstreams

Prove first, rotate last. The proofs are parametric in the key digests and do not need
rotated keys; rotating before they build risks rotating again when a proof forces a circuit
change.

| Stage | Content | Circuit change |
|---|---|---|
| M0 | Owner decisions (section 8). Experiments. The IxVM-C design settled (D8 after R22). The `hRunTrans` proof wired into the build | none |
| M1 | Small independent changes: W6 relocations (producer and verifier together), W5 steps 1 to 3 and 6, W4 no-key items, merge with `sb/ixcc-unify` | none |
| M2 | Executed changes, with fixtures and minimal proof repair: W1 executed steps on IxVM-C and IxCK, the strict codec, W5 step 4, and the four-hop items only if four-hop ships in 0.5 | yes; pin gates fail from here |
| M3 | All proofs, on frozen code: W1 proof steps, W2 with `AcceptedSound`, W3 steps 1 to 6, W7, and the bridge only if four-hop ships | none; a proof that forces a circuit change returns to M2 |
| M4 | Rotation A1 (`ixvm-c`, `aggregation-c`, the concrete W7 checks), A2 (four-hop, only if shipped), then B (the EP1 ELFs on Mode 0x03 and Route D pins) | pins only |
| M5 | Honest proofs on the rotated keys for the non-vacuity witnesses; W5 steps 7 to 9; statement locks; ledger checker enforcing | none |

Two rotations at least are unavoidable: the ELFs embed the rotated keys.

**Kernel stages (W9) in this order.** K0 is part of M0. K1 changes the host kernel only: the
closure manifests and the IxCC ledger are regenerated, no circuit key changes. K2, K3 and K4
are M2 changes that arrive with their proofs, because they are ports of proved code; each
leaves the `ixvm-c` and `ixvm-a` pin gates red until K6. K5 is part of M3. K6 is rotation A1,
now including `ixvm-a` and `aggregation-a`.

**Approved by the owner, 2026-12-17, with this order.** The port from con-leche comes first
and is finished before anything else: W9 stages K0 to K3, and K4 if the counters decide for
it. The fidelity theorems (W1's targets and W9 K5) and the recursion assumption
`ChildKnowledgeAfter` (W2, W8) are not started until the port is complete.

## 7. Pins and rotations

Rotations are long, memory-heavy runs and were not attempted on the machine this plan was
written on. Circuit and ELF changes land with their gates failing and are never hand-edited
or bypassed.

| Pin set | Made stale by | Regenerated by |
|---|---|---|
| `ixvm-c`, `tools/ixvm-c.pin.json`, closure manifests, binder tables | C1 fix (already), copy deletion, every W1 circuit step | `Scripts/CheckFormalKeys.lean --update` on a large-memory runner |
| `aggregation-c` | Every `ixvm-c` rotation: the `ixvm-c` key is baked into its circuit and tables (external). The one-hop `compiled-trace-v1` key and the first hop pin do not rotate | same |
| IxCC trust ledger | W1 kernel steps | `check-trusted-externs --record`, reviewed |
| `ixvm-a`, `aggregation-a`, refinement manifests | W1 S8; W9 K3 and K4 (IxVM-A moves to the checked route) | same key update |
| Closure manifests (IxCK, compile-correct, `ixvm-c`, compiled-ixvm-e2e), `Audit/Roots` counts, IxCC ledger hashes | W9 K1 (host projection port), then every kernel stage | their documented regeneration commands (R29 F1); never by hand |
| Content addresses of compiled constants | W9 K4, only if compiled binder data changes | recompile every `.ixe`; regenerate claims and proofs |
| Hop keys, terminal keys, shrinker lines | M1, and `aggregation-c` if its key changes | `Scripts/BuildEp1Tiling2Bundle.sh --update-pins` (hours) |
| EP1 claim ELF digests, Route D pins | W3, after rotation A | CI job |
| Honest proofs for non-vacuity witnesses | rotation A | proving runs, heavy |

## 8. Decisions needed from the owner

Each has a recommendation. The external review's suggested answers are noted where they
differ from, or add to, this session's.

**Decided by the owner in revision 4 (2026-12-17).**

- Decision 4: IxVM-A stays in release, fully proved. This overrides the recommendation
  below and removes IxVM-A from decision 2's "everything else under `ix dev`".
- Decisions 9, 10 and 16: superseded. There is one checked inductive route and no model
  advice, in both verifiers (W9 K3).
- Decision 14: no merge, no re-base (already decided).
- Decision 15: answered for the host; the circuit cost is measured in K2.
- Decision 17: annotations are removed only on a measured win for both soundness and
  performance (W9 K4).
- The kernel is fixed once for 0.5; the x86 checker is removed.

**Decisions 20 to 23, raised by revision 4; the owner's answers (2026-12-17).**

- 20. **One inductive route. Decided: yes.** Single blocks go through the new installer and
  the native route is deleted (about 45k lines), unless the single-block circuit measurement
  shows a big performance overhead. Otherwise positivity is implemented twice.
- 21. **Other producers. Decided.** Old `.ixe` files from the retired Rust compiler (records
  carrying `Named.original`) are not supported: the 0.5 verifiers refuse them, and the
  tolerance classes kept for them go. Blocks from the Ix language frontend are supported:
  its K-flag rule is fixed, and its blocks are checked in their stored order.
- 22. **Compiled binder data, only if K4 goes ahead. Decided:** the bytes may change.
  Breaking changes are acceptable where needed, so the content address of every constant
  with a binder changes once, and existing `.ixe` files, claims and proofs are regenerated.
  No compile-side annotator is written to keep the old bytes.
- 23. **K4 itself. Waits for K0's counters.** It must be decided before IxVM-A's part of K3
  starts.

Decisions 2, 3 and 13 are decided (the whole pipeline certified end to end, aggregation
included). Decisions 1, 5 to 8, 11, 12, 18 and 19 are still open as written below.

1. **Named assumptions** (section 1). Recommended: accept the list in section 1, with
   `ChildExtractionAfter` named and `AcceptedSound` proved. Remove the Rust BLAKE3
   substitution from `ix verify`; measure pure-Lean BLAKE3 on `ixck` before choosing between
   switching and naming it.
2. **Release surface** (W6): the main lever on scope. Recommended (from the external review):
   a 0.5 core of five paths, each with a closed theorem:
   - direct IxVM-C;
   - aggregated IxVM-C;
   - one-hop EP1 (compact and balanced);
   - `ixck` (check and `verify-host`);
   - unified Mode 0x03 `ixcc`, with `ix compile`.

   Everything else under `ix dev`, including four-hop shrunk proofs and IxVM-A. This removes
   from 0.5: the multi-arity bridge (3 to 6k lines), L9, M1, the four-hop bundle rotation,
   the IxVM-A circuit changes and proofs, and Modes 0x01 and 0x02.

   **Decided by the owner (2026-12-17): not the reduced core.** The whole pipeline is
   certified end to end and stays as complete as possible: every way a command can say
   "accepted" gets a theorem, features are proved and not moved under `ix dev`, and only
   switches that exist to skip a check stop being verifiers. Order of proof: direct,
   aggregated, one-hop shrunk, then four-hop, the other claim kinds, assumptions,
   prover-chosen circuits. **Exception: zero-knowledge.** The zero-knowledge variants need
   not be certified for 0.5, provided they are clearly marked as in progress: the command
   says on every run that no theorem covers its result yet, the docs say the same, and no
   privacy claim is made.
3. **Offline facts** (W7). Recommended: wire the existing `hRunTrans` proof into the build;
   move key-only checks into the verifier; state one named, digest-bound assumption per
   pinned artifact for the compile chain and key links. The alternative, per-function
   certificates checked in the kernel, is a project of unknown size.

   **Decided by the owner (2026-12-17): nothing is trusted because a script checked it.**
   The key-to-program links are proved by certificates the kernel checks. A named artifact
   assumption is a fallback only, and only if the owner accepts it after the certificate
   work has been scoped.
4. **IxVM-A in 0.5.** Two options:
   - under `ix dev`, left untouched, used as the differential oracle (external review). This
     saves its circuit changes, proofs and rotation, and leaves its known gaps unfixed but
     outside release;
   - kept in release and fixed (this session's earlier lean). This needs an acceptance
     theorem that does not exist on either backend today.

   Recommended in revision 3: the first, given that the owner's concern was IxVM-C being
   weaker than IxVM-A, which the differential gate addresses either way.
   **Decided by the owner (2026-12-17): the second.** IxVM-A stays, fully proved (W9, D16).
5. **Native Int, BitVec, String shortcuts.** Recommended: decide from the measurement (Nat
   natives kept on). Disable if the slowdown is under about 2x and within the record
   ceiling; otherwise keep them and prove the seam.
6. **Bit level stated at release.** Recommended: publish both, with the conversion: 124 bits
   of hashing work (123.7 for the zero-knowledge outer verifier), and the query-count figures
   by shard cap (the external review gives about 122.4 at one shard, 115.7 up to 4,096
   shards, 111.6 at 2^16). Fix the stale parameter docs (L12).
7. **Old EP1 ELF profiles.** Recommended: withdraw at 0.5. The release rule does not allow
   shipping ELFs that check only the outer key.
8. **Rotations.** Recommended: last, after the proofs build; A1 on a runner with at least
   64 GB, then B.
9. **Modeled inductives stricter than or equal to Lean** (W1 rows 10, 19, 20). Rule 4 requires
   executed positivity and canonical-recursor checks, which are not yet budgeted. The
   alternative is to record "accepts some types Lean rejects, each justified by a model" as
   a named divergence. Recommended: the checks, per rule 4.
10. **How models are handled** (W1). Verifier-generated models are ruled out by the owner on
    performance grounds. Recommended (D9): the IxVM-A-style adapter. Sub-decisions:
    - accept an estimated 3 to 15% on modeled blocks for the positivity and
      canonical-recursor check, or record "accepts some types Lean rejects, each justified by
      a model" as a named divergence and pay nothing. Rule 4 and the no-slowdown constraint
      pull in opposite directions here; a native measurement would replace the estimate;
    - the check in IxCK (one copy, also slows `ixck`) or in IxVM-C only;
    - whether IxVM-A gets the two missing checks;
    - whether to fund the no-models metatheorem later.

    R26 changes this decision: the no-models route is not a research project. Upstream
    con-leche has it, proved. The choice is now between hardening the advice channel
    (smaller, adds 3 to 15% on modeled blocks, keeps prover freedom) and re-basing IxCK's
    inductive handling on upstream's uniform route (about 4.6k executed and 70k proof lines
    to port, removes the advice channel and most open W1 findings, expected cheaper in the
    circuit but unmeasured). Recommended: measure first, then decide; if the measurement
    holds, the re-base is the option that satisfies rule 2 and the no-slowdown constraint
    together.
11. **Scope of the Lean claim.** Either name "Lean to Ixon correspondence" as an assumption,
    or state every release claim about "the Ixon environment with this root" and make no
    claim about a Lean source environment.

12. **EP1 claim ELFs and `sb/ixcc-unify`.** Settled by the owner's statement of that branch's
    purpose: the ELFs are rebuilt only on the unified mode. Open: whether 0.5 waits for the
    unified mode's `--stdin` and Route D support, or ships without new claim-binding ELFs
    (the old outer-key-only ELFs cannot ship under the release rule).
13. **Recursion soundness** (W8). Owner's standing instruction: `ChildKnowledgeAfter` is
    treated as unjustified, and no step or release wording may describe aggregated or shrunk
    proofs as sound on the strength of it. R24 confirms it is vacuous as used. Options:
    - prove the relativised-oracle theorem (multi-week, unreviewed design), then state a bit
      level for aggregated and shrunk proofs with one named heuristic;
    - ship aggregation and shrinking in 0.5 with the wording "composition is conjectural, no
      stated bit level", and fix the docs that claim 123-bit PCD;
    - ship only non-recursive paths as proved (direct IxVM-C, `ixck`, `ixcc`) and put
      aggregated and shrunk verification under `ix dev`.

    Under the release rule as written, the second option is not allowed: those paths would
    have no theorem with satisfiable hypotheses. This also reduces the five-path core in
    decision 2 to three paths unless the theorem is proved.

    **Decided by the owner (2026-12-17): the first.** Aggregation is fully certified end to
    end: an accepted aggregated proof comes with a theorem that covers every proof in the
    tree. Aggregated verification does not move under `ix dev`.

14. **IxCK and upstream con-leche** (W9). Options:
    - keep IxCK as it is and harden it (W1 as designed, D8 with R22's fixes);
    - port selected upstream work: the uniform inductive route, the annotation-free checker,
      the cheap-projection fix, the main theorem over input records, the statement lock;
    - re-base IxCK on current upstream and re-apply Ix's additions (the IxVM-C cores, the
      Ixon reader, native reduction, the claim verifier's interfaces).

    **Decided by the owner (2026-12-17): no merge and no re-base.** IxCK stays its own
    kernel. Useful upstream ideas are taken one at a time and may be rewritten in IxCK's
    own code. Which ideas, in what form and order, is the subject of D11; each still needs
    the owner's go-ahead before implementation.
15. **The cheap-projection port** (W9). Run the throwaway-branch experiment (does it fix the
    failing input; what does it cost in IxVM-C), given upstream's +4.8% on `Init`?

16. **Inductive ladder** (W9, D11). Recommended by the study:
    - rung 1, with syntactic comparison and Lean's auxiliary order: yes;
    - fix the large-elimination rule and the recursor-type comparison on the native route
      too, after scans show honest input is unaffected;
    - rung 2: commit to it as the end state; decide whether it is in 0.5 after the per-block
      cost measurement and a bounded proof study of the mutual case;
    - if rung 2 is deferred: accept 3 to 15% on modeled blocks and build the adapter.
17. **Annotations** (W9, D11): keep in 0.5; revisit with the counters.
18. **Level comparison** (W9, D11). Settled by rule 4 as the owner restated it: a complete
    comparison is sound and more complete, so it is allowed, named as a divergence from
    Lean v4.34.1's incomplete one.
19. **Specification module and conformance battery as gates** (W9, D11): yes.

Settled by evidence, unless the owner objects: `CheckEnv` containment is enforced always.

## 9. Risks

- **Scale.** Revision 1 estimated 25 to 35k lines of new proof. The five-path core in
  decision 2 is what bounds it; with four-hop and IxVM-A in release the figure is much higher
  and not estimated.
- **Two branches.** `sb/e2e-soundness` and `sb/ixcc-unify` have diverged from `fe7a3d74f`.
  Each changed 44 files; four overlap. `IxCC/IxCC/Cli.lean` merges cleanly;
  `IxCC/IxCC/Exe/Cert/CellsGrounded.lean`, `IxCC/docs/release-0.5-claim.md` and
  `IxCC/docs/trusted-externs.json` conflict. The unify branch lacks the `ClaimPolicy`
  `--allow-custom-binding` fix.
- **The recursion assumption** has no satisfiable quantitative form today (section 1).
- **Completeness.** Every new executed check can reject honest proofs. Each ships with an
  honest positive fixture; the differential gate is the second line.
- **Hardest work:** executed positivity and canonical-recursor checks; builder unification
  with install determinism; projection-function proofs for mutual blocks; the aggregate
  proof when two leaves own one block.
- **Designs not yet settled:** D8 was sent back by R22; its modeled-route parts are superseded
  by W9. Nothing in W1 is implemented.
- **Kernel (W9).** Upstream's inductive proof may not transfer to IxCK's wider rules tier
  without the untried table-in-the-record design; the annotation-free checker may slow the
  circuits; IxVM-A's retarget is 45k to 95k proof lines on the same untried design. Scale,
  all estimates: K2 and K3, 28k to 51k lines authored or changed on about 101k imported;
  IxVM-A, 45k to 95k; K4 if taken, 55k to 90k plus 20k to 60k for IxVM-A.
- **Read but not executed:** the projection-rewrite divergence, the owner and assumer
  divergence, the join-shape gap, IxVM-A's `CheckEnv` behaviour, and every external-review
  claim not yet confirmed by R23.
- **Not reviewed:** the Stacking, LoopXmm and TailStack proofs; the process and seccomp
  model; the no-allocation and stack-witness proofs; constant-time claims; the x86 encoder
  file's proofs.

## 10. Reviews

| Note | Question | Status |
|---|---|---|
| `R13-review-deletion.md` | Did the copy deletion change shipped code, lose theorem coverage, or weaken a test? | done; safe to keep, three small follow-ups (section 4) |
| `R14-attack-D6.md` | Is the projection design ever more permissive than Lean; is it provable; what honest code would it reject? | done; sound, one completeness blocker, six must-fixes (W1) |
| `R15-verify-aggregation.md` | Circular assumptions; the false partition hypothesis; owner and assumer divergence | done; folded into W2 |
| `R16-review-mode03.md` | Do the other contributor's fixes close the findings in executed, verified code? | done; folded into W3, W4, W5 |
| `R17-plan-coverage.md` | What does this plan miss? | done; produced W6, W7, the two rotations |
| `R18-attack-D7.md` | Can the merged convergence plan be broken? | done; four blockers in the target theorem, eight must-fixes (W1) |
| `R22-attack-D8.md` | Can the revised design (D8) be broken: statements, new executed checks, step order, design choices? Also checks W1 rows 19 to 22 | done; needs another revision; its modeled-route findings are superseded by W9 K3 |
| `R23-verify-external-review.md` | Are the external review's code claims true; what is the conflict surface with `sb/ixcc-unify`? | done; corrections applied throughout |
| `R24-recursion-assumption.md` | Is the recursion assumption vacuous; what do aggregated and shrunk capstones really give? | done; vacuous as used (W8) |
| `D9-verifier-generated-models.md` | Who should produce models, at what circuit cost? | done; IxVM-A-style adapter recommended (W1) |
| `R25-con-leche-port.md` | Is the projection-fix port document right, and should upstream's current projection design replace D6? | done; diagnosis right, document misses the IxVM-C cores; upstream's design cannot replace D6 yet (W9) |
| `R26-con-leche-soundness.md` | Upstream soundness fixes IxCK lacks; how upstream handles nested and mutual inductives; process rules | done; upstream has no models and a proved uniform route (W9) |
| `R27-con-leche-performance.md` | Upstream performance work worth porting, judged for the circuit | done; annotation-free checker is the largest win (W9) |
| `D10-con-leche-rebase-sizing.md` | Port onto IxCK or re-base on upstream: which is cheaper and safer? | done; its merge-forward recommendation is rejected by the owner (W9) |
| `D11-ixck-native-ideas.md` | Which upstream ideas are worth taking, restated as IxCK-native changes designed for Aiur? | done; two-rung inductive ladder, keep annotations for 0.5 (W9) |
| `R28-attack-D11.md` | Does the ladder hold up? | done; needs revision: two blockers, rung 2 proof 4 to 8 months (W9) |
| `D12-rung2-proof-transfer.md` | Can upstream's model-existence proof be ported? | interim; completed by D13 |
| `D13-rung2-transfer-completion.md` | D12's open items: run lemmas, `Judgements.whnf`, source snapshot, later fixes, one route or two | done; go with conditions, port from `7efab414`, 26 to 48k lines authored or changed (W9 K3) |
| `R29-host-port-review.md` | Is the host cheap-projection port mergeable? | done; sound and faithful, six findings to fix, pins to regenerate (W9 K1) |
| `R30-uniform-installer-vs-lean.md` | What must IxCK add to upstream's installer so it never accepts more than Lean v4.34.1? | done; gate G, seven checks; corrects R28 B1 (W9 K3) |
| `R31-upstream-sweep.md` | Every other upstream change since the fork worth taking for soundness or performance | done; no accepted `False` carried; twelve items for 0.5 (W9) |
| `D14-annotation-free-scoping.md` | Size, order and staging of removing binder annotations | done; after the inductive route; conditional on counters (W9 K4) |
| `D15-projections-all-cores.md` | One projection strategy and one budget for every core | done; one cheap flag everywhere (W9 K2) |
| `D16-ixvm-a-scoping.md` | IxVM-A as a fully proved route under the kernel plan; bootstrapping IxCC | done; reuse its reconstruction, delete its advice (W9) |
| `E2-block-census.md` | How many inductive blocks fall in each class | done; 3 of 871 and 51 of 6,133 on the modeled route |
| `E1-experiments.md` | Experiments on the current code: positive fixture, mutations, both drivers, regressions, host scans, timing | stopped early; results in section 0 |
| `R19-offline-facts.md` | Which capstone hypotheses are facts about pinned artifacts, and how can each become a theorem or an executed check? | done; 21 groups, folded into W7 |
| `R20-accept-surface.md` | Exhaustive inventory of accept paths across every command and flag | done; 84 paths, folded into W6 and W5 |
| `R21-unreviewed-components.md` | Zero-knowledge variants, usage annotations, x86 encoders | done; no critical, high or medium finding; six low (below) |

**R21 findings (read only).** No way was found to obtain a false accept through the
zero-knowledge variants, the usage annotations or the x86 encoders. What the release can
honestly say about each, and the low findings:

| Area | Honest claim today | Low findings |
|---|---|---|
| Zero knowledge | 123.7-bit soundness of the one outer verifier. Hiding is proved for a Lean model prover at one preset only, not for the shipped prover or presets | The hiding theorem needs trace height at least 2^10 while the Rust rule admits 2^9; `docs/ixcc-x86.md:57` calls Mode 0x02 a "ZK envelope" though it is replay-only |
| Usage annotations | They cannot change results and are re-checked at verify time. Their performance effect on the emitted binary is not proved | The docs' "proved theorem that covers its effect" is not met as worded; no capstone consumes the checker lemmas |
| x86 | Every emitted instruction form round-trips with IxCC's own decoder and machine, all 345 rows. Agreement with real processors is tested, not proved | No CPUID gate; `lzcnt`/`tzcnt` would run silently as `bsr`/`bsf` on old CPUs (no selector emits them today); the CPU-feature assumption is missing from the trust ledger; row and case counts in the docs have drifted |

Added to W5: the doc and ledger corrections; a runtime CPU-feature check or a selector-level
ban on `lzcnt`/`tzcnt`; the zero-knowledge height rule aligned with the theorem. Added to
section 1's assumptions: the x86 model's agreement with real processors is tested, not
proved. Not covered by R21: the Stacking, LoopXmm and TailStack proofs, the process and
seccomp model, the no-allocation and stack-witness proofs, constant-time claims.

## 11. Detailed notes

All in this directory.

| File | Content |
|---|---|
| `REPORT.md` | The original audit: C1, H1, M1 to M9, L1 to L25 |
| `D1-ixvmc-fidelity.md`, `D1b-fidelity-revision.md` | Fidelity design and its revision (partly superseded by D7) |
| `D2-ep1-binding.md` | EP1 claim binding |
| `D3-circuit-hardening.md` | Circuit changes and key rotation |
| `D4-ledger-glue.md` | Accept-path inventory, ledger gate, CLI glue |
| `D5-partition-obligations.md` | Aggregation and leaf obligations (partly superseded by D7) |
| `D6-kernel-proj.md` | Kernel projections on modeled structures |
| `D7-converge-plan.md` | Merged IxVM-C step plan |
| `R10` to `R12` | Reviews: projection types, projection rewrite, IxVM-A versus IxVM-C |
| `R13` to `R18` | The review wave in section 10 |
| `I2`, `I4`, `I5` | Experiments and the deletion inventory |
| `W1-agent-rules.md` | Survey of agent rules in other Lean repositories |
| `D9` to `D12`, `R19` to `R28`, `E1` | The second review wave and the first con-leche studies (section 10) |
| `D13` to `D16`, `R29` to `R31`, `E2` | The revision 4 reviews behind W9 |
| `con-leche-port.md` | The handoff document for the host projection port (W9 K1); R25 and R29 review it |
