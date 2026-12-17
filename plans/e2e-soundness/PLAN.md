# Ix 0.5 end-to-end soundness plan

Revision 3, 2026-12-17. Branch `sb/e2e-soundness`.
Nothing is pushed. No plan step after commit `29e4825e0` is implemented. Section 0 gives the
state at handoff.

Revision 3 folds in the revised IxVM-C design (D8), reviews R13 to R23, and an external
four-agent review of revision 2. The external review's code claims were checked against the
tree (R23): most hold, several are wrong or overstated, and the corrections are applied
below. Items still marked "external" were confirmed unless a correction says otherwise.

What revision 3 changes:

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
- **Four more findings against the IxVM-C design** (W1, rows 19 to 22).
- **A proposed minimal release core of five paths** (section 8, decision 2).

## 0. State at handoff (2026-12-17)

**Read this section first.** Sections 1 to 11 are the plan as it grew; W9 is the newest
part and supersedes parts of W1 where they conflict.

**What exists.**

- Branch `sb/e2e-soundness`. The last code commit is `29e4825e0` (delete the unused
  verifier copies, test the shipped entry point). No plan step after it is implemented.
- Test and probe files added by experiments, none imported by a library root:
  `IxCCAiur/IxCCAiur/IxVM/{RouteAgree,ModeledProjFixture}.lean` and
  `IxCCAiur/tests/{ConLecheCases,FixtureImport,KernelDrivers,ParamsOfEnv,Regressions}.lean`.
  Their status is in `E1-experiments.md`.
- This plan and its supporting notes (designs `D*`, reviews `R*`, probes `I*`, the audit
  `REPORT.md`). Notes were written by review agents, mostly from reading; each says what it
  did not check.
- Nothing is pushed. Pins and keys are untouched; pin gates that were red stay red.

**Where the design stands.**

| Area | State |
|---|---|
| IxVM-C inductives (W1, W9) | No design is ready. D7 and D8 were rejected or sent back by review. The current direction is the no-models route: structural checks and checker-generated recursors (rung 1), then one model-existence theorem so no model is supplied (rung 2). D11 sketches it; R28 found two blockers in rung 1; D12 studies porting upstream con-leche's proof. The owner prefers going straight to rung 2 and porting upstream's theorems where they fit |
| Projections (D6) | Approved as a compromise, attacked by R14 (completeness blocker). Superseded if rung 2 is adopted |
| Recursion soundness (W8) | `ChildKnowledgeAfter` is vacuous as used. Aggregated and shrunk proofs have no soundness theorem with satisfiable hypotheses. A relativised-oracle theorem is proposed, unreviewed |
| Aggregation (W2) | Acyclicity is assumed, not derived; owner and assumer readings can diverge; several join shapes are uncovered |
| Accept surface (W6) | 84 accept paths inventoried; none prints a covering theorem; dispositions proposed |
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
- Annotations, by reading: the annotation pass reads a written annotation to skip computing
  it, and the proof-irrelevance fast path's "no" answer skips the full check.
- Not run: the isolation and loose-input regressions and the fixture import (code written,
  never executed); the counting copy of the core; the per-block cost split and the other
  measurements proposed in D11; anything needing an `ix` binary.

**Porting upstream's model-existence proof (`D12-rung2-proof-transfer.md`; interim, closed
early; every claim there is tagged read, measured, header-only or estimate).**

- Upstream's proof at snapshot `445b9cf4a` (2026-09-30, Lean v4.33): the carrier is the
  least pre-fixed tuple of families, one per member; existence comes from the operator
  being accessible; monotonicity is by induction on a positivity derivation obtained by
  inverting the checker's run; nested occurrences are walked at the concrete instantiation;
  recursors are graphs obtained as a least fixed point of the rules.
- **Transfers:** upstream's model at that snapshot has the same law fields as IxCK's, so the
  worry about the fourteen model laws is largely unfounded. The set-level layers (about 10k
  lines) should port as text. The lemmas R28 expected to fail are replaced, not generalised.
- **Does not transfer directly:** IxCK's operator hard-wires one family; upstream's theorem
  is about reference-checker runs and its positivity walk calls `whnf`, while IxCK's
  inductive theorems are stated over `Judgements`, which has no `whnf` (73 of the 234 route
  files use run lemmas); the cover invariant needs a recorded fixed-point block for every
  stored inductive, which IxCK's modeled-route containers cannot supply. That last point is
  the first thing likely to fail.
- **Nested:** use upstream's concrete-instantiation walk, not Lean's auxiliary translation.
  Upstream's generated recursors are Lean-shaped with auxiliary motives and follow the
  input's order, which absorbs the Ix compiler's reordering. The proof does not depend on
  upstream's wider acceptance; a stricter gate in front keeps it valid.
- **Sizes (estimates scaled from measured line counts):** port, 25 to 47k lines authored or
  changed on top of about 101k imported; re-derive, 45 to 90k. D12 recommends the port,
  conditional on a one-week experiment (its section 8.3).
- Not established: whether a later upstream task repairs a gap present at the snapshot;
  projections and eta on the uniform route; later soundness fixes were searched by commit
  subject only.

**Owner directions that bind whoever continues.**

- IxCK is its own kernel: no merge with or re-base on upstream con-leche. Specific upstream
  files and theorems may be ported or rewritten in IxCK's own code.
- Ideas may come from any released Lean version; the toolchain stays on v4.34.1.
- Rule 4 (section 2): strict means faithful to the checker's theory and rules, fully sound,
  as complete as possible, unless there is a critical performance reason.
- IxVM-C may not get slower.
- `ChildKnowledgeAfter` is treated as unjustified; nothing may be called sound on the
  strength of it.

**Next steps, in order.**

1. Finish the measurements in `E1-experiments.md` that did not run, above all the
   unconfirmed beta-redex case, the per-block cost split and the annotation counters.
2. Run the one-week port experiment in `D12-rung2-proof-transfer.md` section 8.3 and its
   nine reading steps (section 9); D12 is interim.
3. Revise the inductive design with R28's fixes (compare auxiliary motives as a
   permutation; generate in the input's order; add the omitted Lean checks; decide the
   native route's future) and have it attacked again.
4. Owner decisions in section 8, of which 2, 10, 13 and 16 set the 0.5 scope and timeline.
5. Only then: implementation, starting with the steps no later decision can undo (S0 and
   the R13 follow-ups on `29e4825e0`).

**Reference material outside the tree.** Lean v4.34.1 kernel sources were fetched for rule
comparisons with
`gh api "repos/leanprover/lean4/contents/src/kernel/<file>?ref=v4.34.1" -H "Accept: application/vnd.github.raw"`
(`inductive.cpp`, `type_checker.cpp`, `level.cpp` and headers). Upstream con-leche is the
public repository `leanprover/con-leche`; the reviews read it at `e3f386afa`.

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
| Kernel projections: block shape decides the route, one modeled checker, projection types from the public constructor, no eta on modeled structures | owner approved (D6); under review (R14) |
| Reducibility hints stay as a prover channel and are erased from statements | D1b |
| IxCK is not aligned with upstream con-leche: no merge, no re-base; useful ideas are taken singly and may be rewritten in IxCK's own code | owner |
| Ideas may come from any released Lean version; the toolchain stays on v4.34.1 | owner |
| One `AGENTS.md` | owner |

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
| IxVM-A direct and aggregate | release only if P8's acceptance theorem lands; otherwise `ix dev` |
| `--allow-eval-claim`, `--allow-reveal-claim`, `--allow-contains-claim`, `--allow-binding-claim` | `ix dev` unless a theorem is written for that claim kind |
| `--allow-axioms`, `--allow-assumptions`, `--allow-assumed-binding`, `--allow-custom-binding`, `--allow-custom-literal-support` | release only with a stated conditional meaning (W2 step 10); otherwise `ix dev` |
| `--allow-dynamic-circuit`, `--allow-linked-circuit`, `--dynamic-claim` (prover-chosen keys) | `ix dev`: CertiFRI has no theorem for adversary-chosen keys |
| `--ixvm-vk`, `--aggr-vk` | **release.** They are checked against the pinned keys and run no Rust STARK verifier. Not free of Rust: Rust BLAKE3 computes the claim digest, and flags exist that escape the pin (R23) |
| `--binding-proof` | release; optional, not required for multi-shard use (R23). Distinct from `--allow-binding-claim` |
| `--allow-uncertified-ixvm`, `--dev-keys`, `--rust-verifier` | `ix dev` |
| `--qrom64` | A keyed 64-bit QROM theorem exists for direct IxVM-C (external). Remaining gap: an idealised sponge versus byte-level BLAKE3. Release with that stated, or `ix dev` |
| Zero-knowledge variants | Soundness of the outer zero-knowledge verifier is proved (123.7 bits; R21 and external). No EP1 ELF, no hiding proof for the shipped prover. Release for soundness only, with no privacy claim, or `ix dev` |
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

### W9. con-leche (new; IxCK is a fork at `ae0c0c4e`, upstream is 5,040 commits ahead)

**Owner's direction (2026-12-17).** IxCK has diverged from upstream on purpose, for its own
semantics and for performance in Aiur. Alignment with upstream is not a goal. No merge and
no re-base. Upstream is a source of ideas, proof arguments and test inputs; each useful one
is taken on its merits and may be rewritten in IxCK's own code. The merge-forward and
re-base options sized below are therefore rejected; the sizing is kept only for its census
and its list of what each idea depends on. Design note D11 restates the useful ideas as
IxCK-native changes.

Reviews R26 (soundness) and R27 (performance) are running. From R25 (read only), on the
projection-fix port document `con-leche-port.md`:

- **The diagnosis is right** and the upstream fix (`8afe1815c`) changes no rule: it reorders
  projection handling in definitional equality to follow Lean's kernel step by step. It is
  not more permissive than Lean. Port `61f4c5ffc` with it; upstream later reverted only a
  separate change.
- **The document misses the IxVM-C kernel cores** (`CoreFinal`, `CoreFast`) and their proofs
  (about 17k lines). Ported as written, `ix check kernel` would accept the failing input
  while IxVM-C still rejected it. It also misses several proof files and host consumers.
- **Its performance gate conflicts with the no-slowdown constraint:** upstream measured +4.8%
  instructions on Init for this change. The cost in IxVM-C is unmeasured.
- Other errors: it says upstream had no beta certificate at that commit (it did, so the port
  is easier); "byte-identical `.ixe`" detects changes but shows nothing about soundness; its
  reproduction needs 332 GB and cannot run here.
- **The failing input stays rejected under D6.** It involves plain structures only, which D6
  does not touch. The port and D6 are separate work on the same files.
- **Upstream has since deleted what D6 patches:** the modeled route, the model generator, the
  projection rewrite, model-typed projection functions and eta from model theorems. It
  checks `.proj` natively on nested and mutual members with Lean's own eta rule. That is
  sound only because upstream built one canonical model per inductive block, with nothing
  prover-supplied (about +219k and −97k lines over 1,969 commits). This is the worked
  example of the long-term "no models" option in W1. It cannot replace D6 while Ix's models
  are prover-supplied, and it accepts some inductive blocks Lean rejects, which breaks
  rule 4.
- Small pieces worth taking now: the split between rejecting and declining `.proj` on a type
  with no projection table, and Lean's recursive-block rule if eta on non-recursive mutual
  members is restored.
- Combined gap: D6's projection-function applications reduce with full normalisation, so
  modeled structures would not get the cheap path.

Order proposed by R25: an experiment on a throwaway branch first (does the port fix the
input, what does it cost in IxVM-C); then the projection steps of W1; then the port, fully
proved and including the IxVM-C cores; all before the proof phase and the rotation. Not on
`sb/ixcc-unify`, which has no kernel changes.

**From R26 (upstream soundness survey, read only; the upstream clone is at `e3f386afa`).**

*The strategic finding.* Upstream deleted its model generator five days after IxCK forked
and has no models at all. Every non-basis inductive block goes through one installer:

- positivity follows Lean's own check, walking containers at their concrete instantiation;
- recursors are generated by the checker, and the input's recursors are compared with them;
- one proved theorem gives a model for every accepted block.

This is the "no models" option, and the theorem the earlier study said did not exist exists
upstream. Adopting it in IxCK would delete channel 7, the universe remap, the auxiliary
keys and the projection rewrite, and close W1 rows 8, 10 to 14, 16, 19, 20, 23 to 27, 30
and 32 and decisions 9 and 10.

| | Value |
|---|---|
| Size | about 4.6k executed lines and 70k proof lines, on a base that has diverged from IxCK: a re-base of the inductive subsystem, not a cherry-pick |
| Circuit | checking model records is replaced by positivity walks and recursor generation. Upstream's cost was flat across the switch on a stream with one nested block; the earlier study estimated 7 to 30x cheaper on modeled blocks. Must be measured on Ix |
| Strictness | upstream accepts more than Lean by design in listed cases, so Ix needs conformance checks on top |
| Pins | rotates `ixvm-c` and the IxCC ledger |
| Interim | port upstream's positivity and recursor-generation files as the admissibility check on today's modeled route |

*Candidate cases where IxCK accepts what Lean rejects, by reading; fixtures added to the
running experiments.*

- A large eliminator for a one-constructor family whose sort may be `Prop`, without Lean's
  per-field rule: `inductive Foo (α : Sort u) : Sort u | mk : α → Foo α` eliminating into
  `Sort v`. Not in any earlier finding. Upstream keeps this rule on purpose.
- A self-referential recursor rule accepted on the modeled route (a fixture for row 19).
- Recursor types compared up to definitional equality accept forged inputs Lean rejects, so
  the comparison in D8's choice O2 should be syntactic.

*Other ports proposed.*

1. The main theorem restated over the decoded input records. IxCK's still concludes that
   the checker's environment has a model, which is the gap C1 lived in.
2. A statement lock: a specification-only module with the shipped functions as holes, and a
   gate that compares the proofs against it in the kernel.
3. "Malformed is not empty": an absent or undecodable record is a reject, never a smaller
   claim (row 9).
4. A Lean-conformance battery from upstream's forged fixtures (683, about 270 on
   inductives).

*Proposed additions to `AGENTS.md`, one sentence each:* capstones are also stated in a
specification-only module checked by a comparison gate; malformed is not empty; every rule
that differs from Lean cites the Lean source line and lands with a fixture pinning Lean's
verdict; an allowlist with reasons for specification-tier declarations reachable from a
shipped entry point; committed generated data has a regenerate-and-diff gate.

Not read by R26: most of upstream's design record, the whitepaper, and the source diff of
its core.

**From R27 (upstream performance survey, read only; every Ix-side figure is an estimate).**

Upstream's own measurements against the official Lean v4.33.0 kernel, in instructions:

| Stream | Official | con-leche | Ratio | At IxCK's fork point |
|---|---|---|---|---|
| all of `Init` | 439.85 G | 253.37 G | 0.58x | 1.03x |
| all of Mathlib | 10.26 T | 5.06 T | 0.49x | 0.79x |

So upstream has cut about 44% on `Init` and 37.5% on Mathlib since IxCK forked.

| # | Port | Upstream effect | Estimated circuit effect | Also removes |
|---|---|---|---|---|
| 1 | Annotation-free checker (tasks 340 to 350) | −14.95% on `Init`, −17.55% on a Mathlib prefix | −10 to −30% of steps, up to 3x on beta-heavy terms | the pre-annotation pass and its prover advice, binder data on the wire, W1 finding 11 and D8's choices O3 and O4 |
| 2 | Level comparison as a canonical map with a cheap first stage | neutral on average; worst cases 60.19 G to 0.097 G | neutral; removes blow-ups | four duplicate copies and the fuel paths |
| 3 | Cheap projections (`8afe1815c`, the port above) | +4.8% on `Init`; fixes exponential cases | small cost, removes blow-ups | nothing |
| 4 | Proof irrelevance before reduction | small | small; removes non-terminating tails | nothing |
| 5 | One record lookup per iota step, static iota facts | −1 to −3% | each lookup is a trie walk in the circuit | nothing |

- Port 1 has a very high proof cost and rewrites the same proofs as W1's proof steps, so it
  must be decided before them.
- Upstream uses Lean's stored reducibility hints and computes no order itself, so the hint
  advice channel stays.
- Flags: port 2 is more permissive than the pinned Lean v4.34.1, whose level comparison is
  incomplete (IxCK's existing fallback already is); port 4 accepts some terms Lean fails on
  resource grounds, not logical ones; upstream reverted or dropped five other attempts.
- Experiments proposed, all native counters on an `Init` shard: the share of kernel calls
  spent in the beta certificate, the iota slot certificates, the honesty fallbacks and the
  annotation pass (bounds port 1); which stage decides each level comparison; the call trees
  under projection normalisation; record lookups per iota step.

**What W9 means for the plan.** Two upstream changes each remove a prover-advice channel
and are expected to make the circuit faster: the uniform inductive route (removes models)
and the annotation-free checker (removes pre-annotation). Both are large proof ports onto a
base that has diverged for 5,040 commits. The alternative to cherry-picking them one by one
is to re-base IxCK on current upstream and re-apply Ix's own additions. Which is cheaper is
not known and needs its own study before W1 is designed any further, because either choice
replaces most of W1's executed steps. Decision 14.

**Sizing study (`D10-con-leche-rebase-sizing.md`; read only; effort figures assume an agent
work rate that was not measured).**

Divergence, by full census:

| | Figure |
|---|---|
| Upstream since the fork | +240,233 and −182,847 lines; 17% of fork-point lines survive |
| IxCK kernel | 736 files, 391,747 lines: 187,052 Ix-only, 29,296 lines of Ix edits to inherited files, 175,399 untouched upstream |
| Inherited files upstream has since deleted | 282 of 446 (109,356 IxCK lines); 161 more rewritten |
| Textual merge conflicts | 204 of 253 files at the 2026-10-04 commit; 149 of 161 at upstream HEAD |

| Option | Estimated effort |
|---|---|
| W1 as designed (D8 with R22's fixes) | 1.5 to 3 months |
| Merge forward to upstream `7efab414` (2026-10-04) | 4 to 6 months |
| Every selected port | 7 to 11 months |
| Full re-base on upstream HEAD | 7 to 12 months, plus a toolchain move of unknown size |

- `7efab414` is the last upstream commit on Lean v4.33. It has the uniform inductive route,
  no model generator, generated recursors and cheap projections. It still has the annotated
  checker.
- **Toolchain.** Upstream HEAD needs Lean v4.37. Ix is on v4.34.1. No upstream commit after
  2026-10-04 is on v4.34 or older.
- **Rules tier.** At `7efab414` it differs from the fork by about 150 lines and one
  constructor. At HEAD 11 constructors are gone, 39 are new and binder annotations are
  removed. That tier is the target of the first-order cores' 43k proof lines and of IxVM-A's
  refinement, so a full re-base breaks both.
- **A full re-base must rebuild the first-order cores** (16.6k executed, 43k proof lines):
  upstream's checker uses closures and a monad and cannot be compiled into the circuit.
- The merge-forward already deletes 171 of the 282 files (70k lines) plus the 42
  modeled-route files (20k).
- Risks of the merge-forward: the 2026-10-04 route is an early version that upstream changed
  in 125 later commits; the recursor-rule comparison fix must be forward-ported by hand; the
  new proofs may not supply the fourteen model laws IxCK's other proofs use.
- The annotation-free checker is not in the merge-forward. It comes only with the later
  ports or the full re-base.
- `IxCK/Kernel/NOTICE` has stale file counts.

Study's recommendation: merge forward to `7efab414`, then decide again. Its first step is
an experiment that implements nothing: build unmodified upstream at `7efab414` and at HEAD
in scratch and run both on v4.34.1 exports of `Init`, `Std` and the nested corpus, recording
verdicts against `ixck` and Lean, cost per block, build time and memory. Those are two cold
builds and need the owner's agreement.

What would change that recommendation: Ix moving to v4.37 anyway; IxVM-A leaving the tree;
the counter experiment showing annotations are over a quarter of circuit steps; the
2026-10-04 route declining honest blocks.

**IxCK-native designs (`D11-ixck-native-ideas.md`; read only; every size an estimate;
proof bodies, the verifier sources and the other cores were not read).**

*Inductives: a two-rung ladder in IxCK's own code.*

| | Rung 1 | Rung 2 |
|---|---|---|
| What the checker does | on the modeled route: compute Lean's auxiliary list in Lean's order, check positivity and universes on the flattened family, generate the recursor family, compare the input's syntactically | the same, plus projection tables; no model is read |
| Model advice | still supplied, but can only cause a reject | gone: channel 7, the model generator and `Modeled.lean` are deleted |
| Executed lines | about 1.0 to 1.7k | none beyond rung 1 |
| Proof | 0.3 to 0.6k lines | extends IxCK's own native fixpoint theory: mutual blocks as one family over a tagged index (8 to 15k), a new cover invariant (2 to 4k), nested blocks by Lean's auxiliary translation (10 to 20k); deletes about 30k lines of modeled proof |
| Circuit | modeled blocks an estimated 3 to 15% slower | expected cheaper than today: the advice already contains a native check of an equivalent family |
| Effort | 3 to 5 weeks | months |
| Replaces in W1 | S3 | D6, the dual reading, the adapter, and several of P1, P2, P5 |

- With one rotation at the end, rung 1's slowdown never ships if rung 2 lands first.
- Rung 2 must be decided before S5, S6, S7 and before any W1 proof step.
- The definitional-equality comparison of recursor types is on the native route too
  (`NativeInstall.lean:498`), so that candidate over-acceptance is not confined to modeled
  blocks.
- The local lean4 clone is at master, not v4.34.1, and its large-elimination rule already
  differs. Every Lean rule cited in this plan must be re-read at the pinned tag.

*Annotations.* One use does skip work: the annotation is read as a checked sort summary
that decides proof irrelevance without inference (`Env/FinalEnv.lean:395-467`, used at
`CoreFinal.lean:1033-1036`). Everything else (beta, iota and infer-only certificates, lambda
honesty fallbacks, the annotation pass) is cost that only IxCK's two-regime model needs.
Recommended: keep in 0.5; let the counters choose between dropping only the certificates
and full removal; do not add a new unverified hint.

*Other ideas.*

- Cheap projections: only projection-headed terms take the new path, so the common case
  runs the same calls as today; one view covers `.proj` and D6's projection functions.
- Levels: one total function can replace six copies. IxCK is already wider than Lean
  v4.34.1 here, and a strictly Lean-faithful comparison is not well defined on Ixon,
  because compilation canonicalises levels.
- Conformance battery: `Ix.LeanExport` already reads upstream's 683 fixtures. It needs a
  driver and Lean v4.34.1's verdict for each.

*Order proposed.* Measurements and the battery in report-only mode; rung 1 as the new S3,
with the two native-route fixes; decide rung 2; step savers, levels and cheap projections;
the specification module at the start of the proof phase; annotations after 0.5.

**Attack on D11 (`R28-attack-D11.md`; read only). Verdict: needs revision.**

Blockers:

- **Lean's order is not the order of honest Ixon blocks.** The Ix compiler reorders
  constructors and mutual members canonically, merges identical mutual members and rewrites
  the recursors to match (`Ix/Frontend/CanonBlock.lean:1-14`,
  `Ix/KernelFidelity/Reader.lean:822-826`). IxCK's own frontend records that honest
  auxiliary motives arrive out of discovery order, which is why it compares them as a set
  today. Rung 1 as written rejects honest input. Fix: compare the auxiliary motives as a
  permutation of the set Lean's rule derives, then generate in the input's motive order and
  stored constructor order, and compare syntactically.
- **Rung 1 alone does not close the C1 class.** C1 worked through the reference renaming and
  universe remap in the wire reader, which rung 1 leaves unchanged. The original input is
  stopped today only by the level guard already on the branch. Rung 1 is reject-only only
  together with the dual reading (S6), or with a lemma that an auxiliary-key copy of a
  record means the same as its plain reading.

Must-fix:

1. Rung 1 omits most of Lean's inductive checks: matching parameter telescopes and result
   levels across members, constructor parameters and return types, and pins on record
   fields the kernel ignores today (the K flag, motive and minor counts, constructor index).
2. Syntactic comparison works only if the generator applies Ixon's level normalisation to
   every level it produces and its normal forms match the compiler's.
3. The native route already accepts more than Lean: on
   `T | mk : (fun _ => T) (Option T) → T` it accepts a forged one-recursor family where Lean
   builds two. By reading; needs a fixture.
4. Keeping the native route beside a general installer is two copies of one decision.
5. Rung 2 does not close rows 12, 16 or 22, nor R22's B1 and B3.
6. Shipping rung 1's slowdown needs the owner to override the no-slowdown constraint.

Other results:

- **Annotation fast path: sound today as far as reading shows.** Every owned declaration is
  fully inferred after annotation, and that inference validates every binder datum; binder
  data is part of the hashed record. Two residuals: assumed unannotated roots are sound only
  relative to the base, and "both are proofs" is answered without a common-type check where
  Lean returns false (no reachable verdict change found).
- **Levels:** semantically harmless; one concrete divergence, `Sort (imax 1 0)` used as a
  proposition.
- **Rung 2 is cheaper in the circuit:** well supported. Today's modeled block already
  type-checks its recursors and also checks every model.
- **Rung 2's proof is larger than D11 said:** 35 to 65k lines, 4 to 8 months. The native
  theory has one family variable and one index telescope throughout; the cover invariant
  must be proved for every install route and the basis types.

**Pinned Lean sources.** The local lean4 clone has no v4.34.1 tag. The kernel sources at
the tag are now in `lean-v4.34.1-kernel/` (`inductive.cpp`, `type_checker.cpp`, `level.cpp`
and headers). Checked there: `check_uniform_ind_occs` exists at the tag, and the
one-constructor large-elimination rule is the per-field rule (`inductive.cpp:522-580`), so
the `Foo (α : Sort u) : Sort u` candidate stands against the pinned version. The tag's
`inductive.cpp` differs from master in about 200 lines.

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

## 7. Pins and rotations

Rotations are long, memory-heavy runs and were not attempted on the machine this plan was
written on. Circuit and ELF changes land with their gates failing and are never hand-edited
or bypassed.

| Pin set | Made stale by | Regenerated by |
|---|---|---|
| `ixvm-c`, `tools/ixvm-c.pin.json`, closure manifests, binder tables | C1 fix (already), copy deletion, every W1 circuit step | `Scripts/CheckFormalKeys.lean --update` on a large-memory runner |
| `aggregation-c` | Every `ixvm-c` rotation: the `ixvm-c` key is baked into its circuit and tables (external). The one-hop `compiled-trace-v1` key and the first hop pin do not rotate | same |
| IxCC trust ledger | W1 kernel steps | `check-trusted-externs --record`, reviewed |
| `ixvm-a`, `aggregation-a`, refinement manifests | W1 S8 | same key update |
| Hop keys, terminal keys, shrinker lines | M1, and `aggregation-c` if its key changes | `Scripts/BuildEp1Tiling2Bundle.sh --update-pins` (hours) |
| EP1 claim ELF digests, Route D pins | W3, after rotation A | CI job |
| Honest proofs for non-vacuity witnesses | rotation A | proving runs, heavy |

## 8. Decisions needed from the owner

Each has a recommendation. The external review's suggested answers are noted where they
differ from, or add to, this session's. None of these is decided.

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
3. **Offline facts** (W7). Recommended: wire the existing `hRunTrans` proof into the build;
   move key-only checks into the verifier; state one named, digest-bound assumption per
   pinned artifact for the compile chain and key links. The alternative, per-function
   certificates checked in the kernel, is a project of unknown size.
4. **IxVM-A in 0.5.** Two options:
   - under `ix dev`, left untouched, used as the differential oracle (external review). This
     saves its circuit changes, proofs and rotation, and leaves its known gaps unfixed but
     outside release;
   - kept in release and fixed (this session's earlier lean). This needs an acceptance
     theorem that does not exist on either backend today.

   Recommended: the first, given that the owner's concern was IxVM-C being weaker than
   IxVM-A, which the differential gate addresses either way.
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
- **Designs not yet settled:** D8 is under attack (R22). Nothing in W1 is implemented.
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
| `R22-attack-D8.md` | Can the revised design (D8) be broken: statements, new executed checks, step order, design choices? Also checks W1 rows 19 to 22 | running |
| `R23-verify-external-review.md` | Are the external review's code claims true; what is the conflict surface with `sb/ixcc-unify`? | done; corrections applied throughout |
| `R24-recursion-assumption.md` | Is the recursion assumption vacuous; what do aggregated and shrunk capstones really give? | done; vacuous as used (W8) |
| `D9-verifier-generated-models.md` | Who should produce models, at what circuit cost? | done; IxVM-A-style adapter recommended (W1) |
| `R25-con-leche-port.md` | Is the projection-fix port document right, and should upstream's current projection design replace D6? | done; diagnosis right, document misses the IxVM-C cores; upstream's design cannot replace D6 yet (W9) |
| `R26-con-leche-soundness.md` | Upstream soundness fixes IxCK lacks; how upstream handles nested and mutual inductives; process rules | done; upstream has no models and a proved uniform route (W9) |
| `R27-con-leche-performance.md` | Upstream performance work worth porting, judged for the circuit | done; annotation-free checker is the largest win (W9) |
| `D10-con-leche-rebase-sizing.md` | Port onto IxCK or re-base on upstream: which is cheaper and safer? | done; its merge-forward recommendation is rejected by the owner (W9) |
| `D11-ixck-native-ideas.md` | Which upstream ideas are worth taking, restated as IxCK-native changes designed for Aiur? | done; two-rung inductive ladder, keep annotations for 0.5 (W9) |
| `R28-attack-D11.md` | Does the ladder hold up? | done; needs revision: two blockers, rung 2 proof 4 to 8 months (W9) |
| `D12-rung2-proof-transfer.md` | Can upstream's model-existence proof be ported? | interim; port recommended, 25 to 47k lines changed on about 101k imported (section 0) |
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
