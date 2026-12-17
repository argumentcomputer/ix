# R26: what upstream con-leche has done since the fork, for soundness

Read-only. Upstream clone `/home/sam/repos/clones/lean/con-leche` at `e3f386afa` (2026-12-16);
fork point `ae0c0c4e` (2026-09-21); 5,040 commits, 437 on the first-parent line. IxCK tree
`/home/sam/repos/ix.e2e-soundness`. The clone was not fetched (task forbids git writes), so
"upstream today" means `e3f386afa`. Nothing was built or run; every IxCK claim below is by reading.

## 0. Bottom line

- **Upstream deleted the modeled route five days after the fork.** Every inductive block except
  the pinned basis (`Eq`, `Nat`, `PUnit`, `Empty`, `False`, `Quot`) goes through one uniform
  installer: positivity through containers at their concrete instantiation, recursors generated
  by the checker and compared with the stream's, and one proved metatheorem that every block
  passing the check has a model. No per-block model, no auxiliary keys, no projection rewrite.
  This is option C of D9, which D9 says "needs a metatheorem that does not exist". It exists
  upstream, proved, with the standard axioms only.
- **No post-fork upstream fix of an accepted proof of `False` in the proved core was found.**
  None should exist: model existence was already proved at the fork. The post-fork fixes that
  matter to Ix are (a) to the **statement** (fidelity and vacuity), (b) to the trusted frontend,
  and (c) to **acceptance beyond Lean's kernel**. Section 4 checks each against IxCK.
- **One inherited "more permissive than Lean" rule that PLAN does not list:** IxCK's native route
  grants a large eliminator to a one-constructor family whose sort can be `Prop` but is not
  definitely `Prop`, without Lean's per-field rule (section 4, item F). Upstream keeps it on
  purpose, because the old `_model` encodings needed it.
- **Upstream does not aim at "never more permissive than Lean".** Its criterion is consistency,
  and it records accepted supersets. Porting the uniform route therefore needs Ix's own
  conformance checks on top. Upstream's fixtures already list the inputs (section 2.4).

## 1. Map of upstream changes since the fork

Upstream's first-parent titles are one entry per task ("Merge task #N" or "Task #N").
Sampled: all 437 titles; full messages of about 25; `DESIGN.md` standing sections (lines
1-450), the uniform-inductives charter (79365-79800), and the #617, #627, #644, #650 records;
`OVERVIEW.md` §1, §3-§9, §11-§14; `README.md`, `CLAUDE.md`, `WRITING.md`, `formalization.yaml`,
`comparator.json`, `pins/README.md`, `pinners/README.md`; the heads of `OleanCompare.lean` and
`PinDump.lean`; `bridge/.../Carneiro.lean:190-205`.

| Theme | Upstream since fork (key commits) | IxCK |
|---|---|---|
| Inductives: one uniform route | charter 2026-09-21; FLIP `e2721878b` (09-23, every non-nested block); nested arm, then DELMOD `4b5310049` (09-26); GENREC M3 (09-29, recursors generated); #480 `701d72aef`, #431 `5fe70746d`; basis blocks through the same installer #493 `8795848ee` | **Lacks.** Has native k=1 route (`Inductives/Native*`, `Sum*`, `Struct*`) plus modeled route (`Modeled.lean`, `Frontend/InModel/*`) |
| **Removed:** the modeller | DELMOD `4b5310049`: `Kernel/Inductives/Modeled{,F}.lean`, `Cached/ModeledC.lean`, `Frontend/InModel/*` (1.3k+556 lines), `Frontend/ProjRec.lean` (projection rewrite), `Model/Ind*.lean` (about 36k lines). Reason (DESIGN.md:79727-79745, 56498): one installer and one proof; "no certification tax (a generated `_model` family would be checked declaration by declaration)"; reading minted aux copies back "killed three long sessions" | **Still carries all of it**, plus channel 7 advice in IxVM-C |
| **Removed:** conformance generator | `ConLeche/Conformance/` retired at GENREC M3 (DESIGN.md:79452) | n/a |
| **Removed:** `Term` layer, fuel in pure tier | NOTERM `ac7b9899d`, fuel-free `5971f6e66` | Still has `Kernel/Term/`, fuel |
| **Removed:** reference copies | #332 `87fd5baad` "the proofs read the code that runs" | Ix did the same at `29e4825e0` |
| **Removed:** reserved projection names, projection tables as constants | #362 `4bc72a5e8`, #363 `8e166ca53` | Still stores projection functions at `projFnName T j` (`Denotes.lean:564-579`) |
| Statement restated over the **input** | #617 `1ffa3ea27` (`IsModel.lean`, `Expr.eval` total), #624, #627 | **Lacks.** `model_exists` is about the checker's `env` (`IxCK/Kernel/MainTheorem.lean:57-75`) |
| ι law as set equality | #644 `262a03730` (was "the `Eq` term is inhabited", vacuous at `⟦Eq⟧ := pt`) | Not affected: `IotaRule` is set equality (`Denotes.lean:349-369`) |
| Malformed is not empty | #650 `03d986189`, #651 `1dd13d8cb` | Analogue open (PLAN W1 row 9, S1) |
| Theorems about the binary's `runArgs` in an IO model | #450 `344477dac`, #467, #470; `Frontend/CheckerIO.lean` | Lacks (PLAN W5) |
| Statement lock: challenge with holes | #627 `0d2ca8012`, #628; `comparator.json`; `tests/challenge.sh`, `tests/quote-gate.sh` | Lacks (has a regenerable binder inventory, `Scripts/CheckClaimTheorems.lean`) |
| Frontend strictness | surrogates #639 `ac08fb47e`; `all` lists #640 `b39985264`; JSON spec #641, #661; byte-array hex #667; scanner rejects #673, #674 | Mostly n/a (Ixon); UTF-8 already rejected (`Ixon/Reader.lean:994`) |
| Recursor rules compared at rule-less recursors | #645 `45f6fadd0` | Native route n/a (rules generated, `NativeInstall.lean:606-609`); modeled route affected (row 19) |
| Stricter reduction (follows lean4 master) | #334 `daed544aa` (K major never whnf'd), #658 `8db354842` (proof major never whnf'd) | Lacks; non-termination only, not soundness |
| **Widenings** to lean4 master (do not port) | #515 `49d2fa3fd` (wider unit-like η), #630/#632 `e93680820` (feature flags, recursor η, lifted `Quot`), #669 `1982aee70` (structure η at `Prop` instances) | Lacks; good under rule 4 unless Ix's Lean has them |
| Levels | #677, #678 (complete comparison) | Ix has its own (Géran budget); completeness only |
| Nat bounds | #519 `2db5b8afd` (official max Nat size, `pow` at any exponent) | Not checked |
| Docs and gates | `WRITING.md`, OVERVIEW §14 departures index (#593 `600d3b583`), `formalization.yaml`, plain-reach, binary-link, overview-links, pindump gates | Partial (see section 5) |

## 2. Nested and mutual inductives upstream today

### 2.1 Models: none

`DESIGN.md:183-239` (standing) and `README.md:17`: two routes only, the pinned basis and the
uniform route (`blockParts?` then `checkBlock`, `ConLeche/Kernel/Inductives/BlockTail.lean:169`).
A block no route takes declines. The modeller and `lean-inductive-models` are history.

### 2.2 What the uniform route checks (`OVERVIEW.md` §5, §14)

- **Positivity**: one function, `Kernel/Inductives/Positivity.lean` (1,143 lines): official's
  walk, whnf before classifying and under each Π; the member block is the root frame; a nested
  container is walked at its **concrete instantiation**, its whole recorded group included, with
  no auxiliary mutual block (`checkBlockPositivity`, `BlockInstall.lean:284`). Official's
  `check_uniform_ind_occs` is `nestUniform` (DESIGN.md:79579). The flags official's auxiliary
  types would get are checked (`nestFrameSorts`, `Positivity.lean:793`). Mixed-sort nesting is
  rejected (`corner_nestpos_sort_bad`, `_sortprop_bad`; PLAN row 30's case).
- **Recursors**: generated from the checked constructors (`genRecCheck`, `GenRec.lean:552`).
  The stream's recursor types must be defeq to the generated ones; the stream's rules are
  compared with the generated ones at the rule-less recursors (`streamRecsCheck`,
  `StreamRecs.lean:192`, after #645). Recursor records are required.
- **Feature flags** when present (`blockFlagsCheck`, `StreamRecs.lean:263`).
- **Verified-mode extras** (§14 "Checks used by the proof"): field sorts of the positivity
  normal form bounded; constructor types with members replaced by variables type-check;
  recursive fields agree with the reference form.
- **Projections**: every structure-like member, mutual or recursive included, gets a projection
  table from its constructor (`blockTables`, `Install.lean:60-69`); `.proj` is native. η only in
  a non-recursive block.

### 2.3 The metatheorem

`blockInstall` (`ConLeche/Model/Inductives/BlockStep.lean:353`): from an environment model, an
accepted block run gives a model of the extended environment. Its premise `GenOpen V` is
discharged (`genOpenS_of`, `GenOpenRun.lean:136`; `genNodeListOpen`,
`GenWalkDerRun.lean:1513`). The model is the least fixed tuple of the block's operator, in the
universe by accessibility (`closed_of_acc`, `SetModel/Access.lean:243`); recursors by their
graph (`SetModel/GraphRec.lean`). Nesting uses the container's own fixed point at the
instantiation, so D9's "hardest lemma" (`⟦I⟧` at the fixpoint equals the auxiliary member) is
never needed: there is no auxiliary member.

Proof size: `Model/Inductives` 50.5k, `Verify/Inductives` 18.5k, `Semantics/Inductives` 1.3k,
`SetModel` 6.0k lines. Executed inductive code: `Kernel/Inductives` 4.6k lines.

### 2.4 Is the acceptance set within Lean's? No, by design

Charter item 8 (DESIGN.md:79459-79542): "Accepting more than official is fine." Current verdicts
in `tests/e2e-expected.txt` where official rejects and upstream accepts (all forged streams):
`corner_checkdel_d_anc_bad` (D3: nested occurrences equal only up to reduction),
`corner_recpos_perm_names` (auxiliary recursors renamed into each other),
`corner_recpos_split_copy` (extra recursor at an existing class),
`corner_recpos_merge_defeq` and `corner_nestind_k53_callee_bad` (a call landing at a defeq
class), `corner_recpos_mutual_missing_unreached` (omitted auxiliary recursor), and
`mutual_rec_motive_redex` (#644 commit message: recursor types compared up to defeq). Plus the
§14 list: large eliminator on a one-constructor `Sort u` family without flags; proof
irrelevance continuing after failure; semantic level comparison; wider unit-likeness.

Classification of nested blocks: one recognizer (`readBlock`/`blockParts?`). Containers reached
only after whnf are accepted only where the stream carries the auxiliary recursor (charter D1).
Classes are read off the stream's recursor motives by an unverified pre-pass
(`ClassRead.lean`), each then checked as a major, and they seed positivity.

### 2.5 Comparison with IxCK, and what Ix could adopt

| Point | IxCK | Upstream |
|---|---|---|
| Source of models | Generated by `InModel.generate` (`ixck`, IxCC) or prover advice (IxVM-C channel 7) | None |
| Positivity on mutual/nested | None (`checkModeled`, `Modeled.lean:796`; PLAN rows 10, 20) | Official's walk through containers |
| Canonical recursors | Not checked on the modeled route (rows 8, 19) | Generated; stream compared |
| "Is modeled" predicates | Three, disagreeing (row 16) | One recognizer |
| Projections on nested/mutual structures | Rewrite to projection functions (D6, R11, R14) | Native tables |
| η on non-recursive mutual member | Lost under D6 (O6, `MustReject.lean:113`) | Kept (η per member, non-recursive block) |
| Two leaves owning one block with different models | Open (row 24, O5) | Cannot arise |

**Adopting it deletes channel 7**, the universe remap (C1's mechanism), the auxiliary keys,
`EtaFnLaw`, and the projection rewrite, and closes PLAN W1 rows 8, 10, 11-14, 16, 19, 20,
23-27, 30, 32, and decisions 9 and 10 (O1, O5, O6, O8).

**Circuit cost.** Work moves from checking model records (each `_model` definition, recursor
model and `iota_j` theorem type-checked as a declaration, plus the renaming and iota statement
walks; D9 §7 estimates about `15 × n × |recursor type|` operations per block) to: whnf of each
constructor field, a walk of each container's constructors at the instantiation, recursor
generation, one defeq per recursor type and one comparison per rule. No model record is hashed,
parsed or checked. Upstream's init-full count was flat across FLIP and DELMOD (420.35 G vs
420.32 G instructions, DESIGN.md:91785-91788), but that stream has one nested block, so this is
weak evidence. D9 already says only option C makes modeled blocks faster. To measure on Ix: the
step cost of `Lean.Syntax` and `Lean.Elab.InfoTree` on both routes. The kernel change rotates
every IxVM-C and IxCC pin, and the wire format loses channel 7.

**Port cost.** IxCK has diverged (moded keys, Ixon roles, 14-law `Model` over `env`, `Term`,
fuel), and upstream has since removed `Term` and restated over the input. A port is a re-base
of IxCK's inductive tier onto upstream's, not a cherry-pick: months of work, high risk, and it
interacts with port 2 below. Intermediate step that fits S3: port only `Positivity.lean` and
`GenRec.lean` as executed admissibility checks on the modeled route (positivity, canonical
recursors, mixed-sort rejection), keeping models. That is D9's A′ with upstream's functions
instead of new ones.

## 3. Top-level theorem and trust story upstream

- **Statements** (`ConLeche/MainTheorem.lean:47-224`): ten theorems about
  `ModelIO.CanGive (Driver.runArgs args) fs 0`, one per command form, for example
  `main_json_model`: exit 0 is possible implies the file exists, parses, and
  `∃ model, IsModel V model (· ∈ constantsOf r.decls.toList)`. `IsModel`
  (`ConLeche/IsModel.lean:237`) refers only to the input records, never to the checker's
  environment: each constant is in its type's denotation, each definition equals its value,
  each recursor rule's ι equation holds as set equality (`RuleHolds`, `:212`). `False` and `Eq`
  get their meaning from the input's own declarations (`Semantics/IsModelBasis.lean`).
  Pure-checker form: `model_exists` (`Model/PureChecker.lean:31-35`).
- **Hypotheses**: `[SetTheory V]` (ZF without infinity and choice plus an ω-chain of
  Grothendieck universes); the IO model's correspondence to real runs is assumed and written
  down (`OVERVIEW.md` §9); the Lean runtime's `Nat` hash is assumed a function. Axioms:
  `propext`, `Classical.choice`, `Quot.sound`, pinned by `tests/ConLecheTests/Axioms.lean`.
- **Non-vacuity**: `bridge/lean4lean-model` proves `carneiro_implies_conleche` (ω
  inaccessibles give a `SetTheory` instance; Ix has the analogue in
  `Models/SetTheory/IxSetTheoryModel/Carneiro.lean`). `tests/ConLecheTests/IsModelTests.lean`
  shows the statement constrains: `T_a_ne_T_b` (`:77`) and `no_model` (`:113`), a stream
  `def f := T.a` with hole `t : f = T.b` has no model. `main_no_False` is stated over the raw
  bytes (`jsonWithTheoremFalse`, `Accepts.lean:53`), so it does not depend on the parser.
- **Fidelity Lean to checker**: the JSON scanner is proved against a grammar and schema (#641,
  #661); the `.olean` reader is proved against a naive decoder `decodeModuleSpec`, and that
  decoder is only tested against Lean's loader on `Init` (`OleanCompare.lean`,
  `tests/olean-compare.sh`). §9 says this in plain words. The rule correspondence to Lean's
  kernel is not proved; departures are indexed in `OVERVIEW.md` §14.
- **`Challenge.lean` and `comparator.json`**: the ten statements in a module that imports only
  specification, with the five functions they name (`runArgs`, `parseChunks`, ...) as
  `def ... := sorry` holes. `tests/challenge.sh` runs con-leche's own
  `--olean --compare -- ConLeche.Challenge ConLeche.MainTheorem` and requires the justified
  names to be exactly `comparator.json`'s (`lake comparator` reads the same file). This is the
  **statement lock**: changing what a theorem says requires changing a spec-only file.
- **`formalization.yaml`**: registry metadata (scope, axioms, main results, comparator
  config, "self-assessed"). Documentation, not a gate.
- **`pins/`, `pinners/`, `PinDump.lean`**: generated `Nat`-operation pins and the built-in
  prelude, one Lake project per toolchain, and `tests/pindump.sh` regenerates and diffs. A
  freshness gate for generated data, not a fidelity gate. Ix replaced pins by role
  specifications (`NOTICE`).

Ix items these would close: statement locks (Challenge); non-vacuity (IsModelTests pattern
plus a bytes-level corollary); W1 rows 1-3 and 25, "accept means fidelity" (IsModel over the
decoded Ixon records, with upstream's `RecordsStored` lemma, `Verify/IsModelRecords.lean`);
W5 CLI glue (the `CheckerIO` pattern); decision 11 (name "Lean to Ixon correspondence" as
upstream names the `.olean` decoder: tested by a differential gate, not proved).

## 4. Rule differences and candidate bugs, checked against IxCK

| # | Upstream | Kind | In IxCK? |
|---|---|---|---|
| A | #617 `1ffa3ea27`: the theorem described the checker's `env`, so a run whose `env` differs from the input (renaming, auxiliary keys) was not excluded | statement fidelity | **Present.** `MainTheorem.lean:57-75` concludes `Nonempty (Model V env)`; C1 is exactly this gap. Fix: port 2 |
| B | #644 `262a03730`: `RuleHolds` vacuous at `⟦Eq⟧ := pt` | statement vacuity | **Absent.** `IotaRule` is set equality (`Denotes.lean:366-369`); `eq_equality` is a model field (`:675`) |
| C | #650/#651: undecodable input counted as empty | statement | **Analogue present** in IxVM-C fallbacks (PLAN row 9); `ixck` not checked |
| D | #645 `45f6fadd0`: self-referential rule accepted; minimal input `corner_rule_selfref` (`fun motive r b => Color.rec motive r b Color.r`) | accepts more than Lean; loops | **Native route absent** (rules must equal generated ones, `NativeInstall.lean:606-609`). **Modeled route present** by reading: such a rule's `iota_j` statement is provable by `rfl`, and `checkIotaThm` (`Modeled.lean:68-152`) checks statement shape, not canonicity. This is a concrete fixture for row 19 |
| E | #639 `ac08fb47e`: lone surrogate decoded to U+FFFD, `"\ud800" = "\ud801"` by `rfl` | frontend | **Absent**: invalid UTF-8 is malformed (`Ixon/Reader.lean:994`); Ixon carries bytes, not escapes |
| F | Upstream keeps, on purpose (§14; charter item 8, 2026-09-29): large eliminator on a one-constructor family whose sort may be `Prop`, checked only by field universes. Minimal input: `inductive Foo (α : Sort u) : Sort u \| mk : α → Foo α` with a recursor whose motive is `Foo α → Sort v` | **accepts more than Lean** (Lean: elimination only into `Prop`) | **Present** by reading. `isProp := Level.isZero s` (`NativeParts.lean:594`, `StructParts.lean:302`, `SumParts.lean:119`), so for `Sort u` the per-field rule (`SumInstall.lean:133-136`) is skipped; the only guard is two or more constructors (`NativeInstall.lean:589`). `p.large` is read off the stream's recursor. Not in PLAN. Removing it may break the generated `_model` families (upstream: it "carries the models of mutual and nested blocks"); after port 1 it can be Lean's rule |
| G | Recursor types compared up to defeq (`mutual_rec_motive_redex`, #644 message: official 1, upstream 0) | accepts more | Bears on PLAN O2: **defeq comparison is more permissive than Lean's replay**, which compares structurally. Recommend syntactic comparison modulo binder metadata |
| H | Proof irrelevance continues after failure; proofs compared before reduction (§14) | algorithmic completeness | Present (`Core.lean:463-484`, no common-type check, justified at `:455-462`). Not a type-theory difference; record it |
| I | #334, #658: a K-like or proof major is never head-normalized (lean4 master) | stricter; stops loops (`k_rescue_stuck`, `proof_major_stuck`) | Absent: IxCK's K rescue may whnf the major (`Core.lean:780-890`). DoS only; port only if Ix's target Lean agrees |
| J | #515, #669, #630: η widenings from the lean4 kernel renovation | accepts more than released Lean | Absent. **Do not port** under rule 4 |
| K | #519 `2db5b8afd`: official max Nat size; `1 ^ 4000000000` used to unfold forever | resource | Not checked in IxCK |

No upstream commit since the fork records an accepted proof of `False` in the proved checker.
Searched titles for unsound, soundness, counterexample, False, reject, accepts, bug, hole,
forge, bypass; read the hits.

## 5. Process and tooling

Upstream gates (`CLAUDE.md:10-46`): `tests/layering.sh` (import fences), `trust-surface.sh`,
`plain-reach.sh` (every specification-tier declaration the shipped binary reaches is
allowlisted with its reason), `binary-link.sh`, `quote-gate.sh` (doc quotes equal source
text, no `--update`), `overview-links.sh`, `pindump.sh` (regenerate and diff),
`challenge.sh` (statement lock), axiom pins under `lake test`, e2e verdicts pinned with
comments naming official's verdict. Design rules: charter items 7 and 9 (DESIGN.md:79455,
79543): a case split is over syntax, never a corpus; every restriction is justified against
`inductive.cpp`; "verdict-neutral on the corpus" is not evidence; try to build the fixture
official accepts and the check refuses. House practices (DESIGN.md:483-650): mechanize a
consumer; a check whose input comes from a cache measures the cache.

What Ix's audit holes map to: C1 (statement about the built environment, not the input:
challenge plus IsModel-over-input); PLAN §4 stale generated data and regenerable
`CheckClaimTheorems` inventory (freshness gate); rows 10, 19, 20 (restrictions justified
against Lean's source with fixtures).

**Proposed `AGENTS.md` additions (one sentence each):**

1. Every capstone is also stated in a specification-only challenge module with the shipped
   functions as `sorry` holes, and a gate checks the proved theorem against it by kernel
   comparison; editing the challenge is a statement change.
2. Malformed is not empty: a capstone concludes that its input decoded and speaks of the
   decoded records, and an absent, undecodable or omitted record is a reject, never a smaller
   claim.
3. Every rule on inductives, recursors or conversion that differs from Lean's kernel cites
   the Lean source line it matches or departs from and lands with a fixture pinning Lean's
   verdict next to ours; a corpus run is never evidence that Lean imposes or omits a check.
4. A gate lists every specification-tier declaration reachable from a shipped entry point,
   each with its reason, and a new reach fails until it is allowlisted.
5. Committed generated data (pins, keys, role data, binder inventories) has a gate that
   regenerates into scratch and diffs, and the regeneration path is never the check.

## 6. Ranked port list

| # | Port | Closes in PLAN | Upstream | Size | Risk | Circuits |
|---|---|---|---|---|---|---|
| 1 | Uniform inductive route, deleting models and channel 7 | W1 rows 8, 10-14, 16, 19, 20, 23-27, 30, 32; decisions 9, 10; O1, O5, O6, O8; D6/R11/R14; C1's class | §2; DELMOD `4b5310049`; `Kernel/Inductives/*`, `Model/Inductives/*` | 4.6k executed, about 70k proof, on a diverged base | High | Yes; deletes channel 7; rotation |
| 2 | Statement over the decoded input (`IsModel`, `RecordsStored`) | W1 rows 1-3, 25; "accept means fidelity"; C1 detection | #617 `1ffa3ea27`; `IsModel.lean`, `Verify/IsModelRecords.lean`, `Model/IsModelBridge.lean` (about 1.4k) | about 2-4k with Ix's keys | Medium | No (proof only) |
| 3 | Interim: upstream `Positivity.lean` and `GenRec.lean` as S3's admissibility check on the modeled route | rows 10, 19, 20, 30; decision 9 | `Positivity.lean`, `GenRec.lean`, `StreamRecs.lean` | about 2k executed, proofs only as needed for "rejects" | Medium | Yes (per-block work) |
| 4 | Challenge module plus comparator gate | statement locks; W5 ledger | #627 `0d2ca8012`, `comparator.json`, `tests/challenge.sh` | small | Low | No |
| 5 | Malformed-is-not-empty audit | row 9, S1 | #650 `03d986189`, #651 | small to medium | Low | Possibly (rejects) |
| 6 | Non-vacuity of the statement: `IsModelTests` pattern and a bytes-level no-`False` corollary | §1 non-vacuity | #617, `IsModelTests.lean`, `Accepts.lean` | small | Low | No |
| 7 | Rule-4 conformance battery: upstream's forged `corner_*`, `restrict_*`, `uh_*` fixtures with official verdicts, recompiled to Ixon; syntactic recursor comparison (O2); Lean's large-elimination rule (item F) | rows 10, 19, 20, 30; O2; item F | `tests/e2e-expected.txt` (683 fixtures, about 270 inductive), `scripts/mk_*_bad.py` (62 forgers) | medium | Low; item F needs care with models | Item F and O2: yes |
| 8 | Departures index as pinned fixtures (`docs/claims.md` like OVERVIEW §14) | S12 | #593 `600d3b583` | small | Low | No |
| 9 | Driver theorem about the CLI in an IO model | §1 bullet 4; W5 | #450 `344477dac`, `Frontend/CheckerIO.lean` | medium | Medium | No |
| 10 | Plain-reach, binary-link and freshness gates | rule 1, rule 3; PLAN §4 stale data | `tests/plain-reach.sh`, `binary-link.sh`, `pindump.sh` | small | Low | No |

## Not read

Most of `DESIGN.md` (130k lines), the whitepaper (titles only), `REFERENCES.md`, `PERF.md`,
`bridge/` beyond the Carneiro theorem, `scripts/` beyond names, upstream issues. No
source-level diff of `Core.lean` between fork and HEAD; core-rule changes were judged from
commit messages. IxCK behaviour in section 4 is by reading; items D and F need fixtures run
through `ixck` and IxVM-C `verify` to confirm. Ixon's recursor and block layout was only
skimmed (`IxCK/Ixon/Types.lean:101-154`), so #640's applicability is not settled.
