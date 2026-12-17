# D11: upstream ideas restated as IxCK-native changes

Read-only design note. Nothing was built, run, fetched or edited. Every size, cost and effort
figure is an estimate unless it is quoted from a file; effort classes are D10's (days: under a
week; weeks: one to six; months: more), at D10's unmeasured work rate.

Trees: Ix `/home/sam/repos/ix.e2e-soundness` at `29e4825e0`; upstream
`/home/sam/repos/clones/lean/con-leche` at `e3f386afa`; Lean
`/home/sam/repos/clones/lean/lean4` at `bf4206a44f`, which is master of 2026-12-02 and **not**
v4.34.1 (see section 11).

Abbreviations: CF = `IxCK/Kernel/Checker/CoreFinal.lean`; NF = `Checker/NativeFast.lean`;
FC = `Checker/FinalCheck.lean`; MOD = `Inductives/Modeled.lean`; NP = `Inductives/NativeParts.lean`;
NI = `Inductives/NativeInstall.lean`; FE = `Env/FinalEnv.lean`; all under `IxCK/Kernel/`.

Frame, from the owner: no merge, no re-base, no "port the commit". Each item below is a change
to IxCK's and IxVM-C's own code, judged by cost in the circuit (executed kernel steps and
memory operations, memoised calls, `ptr_eq` with false negatives) and by the rules in PLAN
section 2.

## 0. Bottom line

- **Inductives.** The ladder has three rungs and the first two share their executed code.
  - Rung 1 (weeks): on today's modeled route, the checker computes Lean's auxiliary list,
    checks positivity and universes on the flattened family, generates the recursor family and
    compares it syntactically with the input's. After it, the model advice cannot widen
    acceptance relative to Lean; it can only cause a reject. It is new per-block work
    (estimated 3 to 15% of a modeled block, D9's figure), so by itself it makes modeled blocks
    slower.
  - Rung 2 (months): delete the model from the executed path. No new executed code beyond
    rung 1 plus projection tables. The proof is best built by **extending IxCK's own native
    fixpoint theory** (mutual blocks as one family over a tagged index, then nested blocks by
    Lean's auxiliary translation), not by importing upstream's. Estimated 20 to 39k proof
    lines; deletes channel 7, the modeller, the modeled checker and about 30k lines of
    modeled-route proof. Expected cheaper in the circuit than today with high confidence in
    the direction, because today's modeled step already contains a native check of an
    equivalent joint family.
  - Because the plan rotates keys once, at the end, a rung 1 that is followed by rung 2 before
    the rotation never ships its slowdown.
- **Annotations.** They are not a way to skip work Lean does, with one exception this note
  found: the binder datum is read as a checked sort summary that decides the proof-irrelevance
  fast path without inference (FE:395-467, CF:1033-1036, CF:1802-1808). Everything else they
  do is extra work that only IxCK's two-regime model needs. Recommended: keep them for 0.5;
  let the queued counters choose between "drop the certificates, keep the checked datum" and
  full removal; do neither before the inductive decision.
- **Cheap projections.** An Aiur-shaped version exists that adds no call on a term whose head
  is not a projection, so the common case is unchanged by construction. It needs a
  measurement, not a design change, before it is scheduled.
- **Levels.** IxCK already compares levels more completely than Lean v4.34.1. A single total
  function can replace the six copies. Whether "complete" is allowed under rule 4 is the
  owner's call; a strictly Lean-faithful comparison is not well defined on Ixon because
  compilation canonicalises levels.
- **Order.** Measurements and the conformance battery first; then rung 1 as the new S3;
  decide rung 2 before S5, S6, S7 and before any W1 proof step, because it deletes what those
  steps build.

## 1. Inductives without prover-chosen models

### 1.0 What the code does today

| Fact | Where |
|---|---|
| The kernel routes a block to the native installer when `nativeParts?FO` recognises it and no model key is present; everything else goes to the modeled checker | FC:502-516 |
| The native route takes one type former and one recursor, any number of constructors and indices, finitary and reflexive recursive fields | NP:11-43, NP:631-652 |
| Native positivity is Lean's walk: field domains are normalised by `whnf` under each binder, then classified syntactically | `SumInstall.lean:141-175` (`normPosDom`), NP:89-111 (`recPositivity`), NI:548-556 |
| The native recursor is **generated**: the type by `structRecTyR`, the rules by `structRecRhsR` | NP:349-386 |
| The generated type is compared with the input's by **definitional equality** | NI:498 |
| The input's rule bodies are compared **syntactically** with the generated bodies, and each rule's binder types with the input's own recursor type | NP:460-475 (`nativeRulesOk`), NP:428-445 |
| Large elimination is read off the input recursor's level parameters; the guard rejects it only for a possibly-`Prop` sort with two or more constructors; the per-field rule runs only when the sort simplifies to zero | NP:594, NP:604-611, NI:589-591, `SumInstall.lean:123-140` |
| The native model is a least pre-fixed family over an index-tuple set, generic in the index set, with the recursor as the fixed point of its one-step unfolding | `SetTheory/Derive/LfpFam.lean:35-140` (162 lines), `Semantics/Tower/Fix*I.lean` (7.9k lines) |
| The native install's theorem: from the fold's carrier `EnvModelM V μ env` and a run of the installer, a carrier of the extended environment that extends the old one | `Model/Inductives/DeclNative.lean:1393-1406` (`declNativeJ`); the directory is 31.3k lines, `Fix*` 16.4k |
| The fourteen model laws are the fields of `Model` | `Denotes.lean:658-727`: `mem`, `false_empty`, `eq_equality`, `punit_unit`, `defn_value`, `iota_rule`, `unit_like`, `proj_law`, `proj_type`, `eta_fn`, `lit_ops`, `nat_add`, `graded`, `cval_params` |
| The main theorem concludes a model of the checker's environment | `MainTheorem.lean:57-73` |
| The modeled checker has no positivity check and no canonical-recursor check: members are compared with their models by renaming, rules with `iota_j` theorems by shape and definitional equality | MOD:385-404, MOD:68-152, MOD:211-321, MOD:796-836 |
| Eta and unit-likeness on a modeled single-constructor block come from model theorems; projection functions are installed only where the model supplies them | MOD:727-737, MOD:720-724 |
| Lean's auxiliary-member derivation already exists as a pure function, with a worklist in discovery order, compared with the recursor family's motives **as a set** | `Frontend/InModel/Nested.lean:681-800` (`nestedOcc?`, `nestedScan`, `nestedWalk`, `nestedAuxOk`) |
| The first-order modeled checker is about 450 lines; the first-order native installer about 1,570 | NF:1610-2063, NF:39-1608 |

Two consequences that earlier notes did not draw:

1. **Item G is in the native route too.** NI:498 compares the recursor type up to definitional
   equality, so a forged recursor type that is definitionally but not syntactically the
   generated one is accepted for a plain single inductive, not only on the modeled route. The
   running experiment `IxCCAiur/tests/ConLecheCases.lean` has this case (`N`, motive
   `N → (fun x : Sort (u+1) => x) (Sort u)`); its result was not available to me.
2. **Today's modeled step already pays for a native check of an equivalent family.** By D9
   section 2, the advice for a mutual or nested block contains a tag enumeration and one
   auxiliary indexed family, both native inductives that the verifier checks as ordinary
   owned declarations, including their positivity walk and their generated recursor. That is
   the same kind of work rung 2 does on the public block directly. I read this in D9, not in
   the generator.

### 1.1 Rung 1: Lean's checks on the modeled route, comparison syntactic

**What it is.** D8's step S3 (`modeledAdmissibleFO`), tightened in four places so that the
acceptance set is inside Lean's whatever the model says: (i) the auxiliary list is compared as
a **list in Lean's discovery order**, not as a set; (ii) positivity and field universes run on
the **flattened** family, auxiliary constructors included (closes D9 section 3.2 and row 30);
(iii) the recursor family is **generated and compared syntactically** modulo binder metadata,
types and rules (decides D8's O2 as "syntactic", closes rows 8 and 19 and item D); (iv) the
large-elimination flag is **computed** by Lean's rule and required to equal what the input's
recursors claim (item F). Everything installed at a public key becomes a function of the block
bytes.

**Executed code, in IxCK's terms.** One new first-order file, for example
`Checker/BlockAdmit.lean`, called first in `checkModeledFO` (NF:2052) and in the reference
`checkModeled` (MOD:796), with an equality theorem between the two as for every other pair.

| Function | From | Lines (est.) |
|---|---|---|
| `blockAuxFO`: the worklist, on `FinalEnv` | re-target `nestedScan`/`nestedWalk` (`Nested.lean:707-779`) from the generator's `Ctx`; change the final test at `:786-800` to list equality with the family's motives | 150 to 250 |
| `blockPosFO`: per field of each public and auxiliary constructor, `whnf`, then Lean's classification against the member list | generalise `normPosDomFast` (NF:1339) and `recPositivityFO` (NF:440) from one type `T` to a member list; add "one universe across the flat family" | 250 to 400 |
| `blockElimFO`: Lean's `elim_only_at_universe_zero` | new, 40 lines; replaces the reading at NP:604-611 on this route | 40 |
| `blockRecTyFO`, `blockRuleFO`: the recursor family with `M` motives and one inductive hypothesis per recursive field at the motive of the member the field lands at | generalise `structRecTyRFast` (NF:1017), `structRecRhsRFast` (NF:1041), `structIhPisFast` (NF:964) from one motive to a motive list | 500 to 900 |
| `blockRecsEqFO`: count, order, level parameters, types and rules against the loaded family, by `Expr.resetMeta` equality | `binderDomsResetEqAt` (NF:1069) is the existing shape | 80 to 150 |

Total 1.0 to 1.7k executed lines (estimate; D8 gave 1.2 to 2k for the same step). The
generator must follow Lean's `mk_rec_infos` on the **declared** constructor types with type
annotations consumed (`optParam`, `outParam`, `autoParam`: `inductive.cpp:209-216` at the
clone's commit), not on the normalised ones: NP:410-427 records that generating from
normalised constructors makes a syntactic comparison reject 45 honest fixtures. Recognising
the three annotation constants needs three more pinned addresses in the role table.

Aiur shape. All of it is structural recursion over the block; the only kernel calls are one
`whnf` per field that mentions a member and one sort inference per field, which the modeled
route does not do today. No hash maps: the worklist is a list with a linear membership test,
and auxiliary lists are short. The syntactic comparison is a structural walk of two separately
built terms, so `ptr_eq` does not help; its cost is the size of the recursor family once.

**Circuit cost.** Added work on a modeled block: `M` recursor types and `n` rule bodies built
and walked, one `whnf` and one inference per member-mentioning field, the occurrence scan.
D9 section 7 puts the structural half at 3 to 15% of the modeled step, low end with syntactic
comparison; confidence medium in "small against the model check", low in the number. Native
blocks pay nothing. **Rung 1 alone is therefore slower than today on modeled blocks.** The one
native measurement that settles the size: counters over the existing code on E1's modeled
fixtures and `Lean.Syntax`, splitting a modeled block into (a) advice records loaded and
hashed, (b) the native check of the advice's own tag and auxiliary inductives, (c) the
declaration checks of the model definitions and `iota_j` theorems, (d) `checkModeledFO`'s own
walks. Rung 1's added work is of the order of the recursor-generation part of (b).

**Can generation replace part of the model checking?** Yes, at a price. With canonical rules,
each `iota_j` statement is a function of the block, so the checker could generate the
statement and compare it syntactically with the advice theorem's type, replacing the six
telescope walks with definitional comparisons in `checkIotaThm` and `checkIotaThmN`
(MOD:68-321; D9 counts them as most of `15 × n × |recursor type|`). One function would then
produce the statement for both the host generator and the checker (one copy). But the proofs
that invert those walks (`Verify/Extend/*`, 4.0k lines, and the modeled soundness in
`Model/Ind*.lean`, `Iota*.lean`, 21.6k) would have to be rewritten for code that rung 2
deletes, which is finding 17's mistake. I recommend **not** doing this unless rung 2 is
refused. Two things I did not verify: that the nested variant's statement is canonical in the
same way, and that the producer's compaction (`Ix/IxVM/Model.lean:730-1090`) leaves theorem
types alone.

**Is the model advice then harmless relative to Lean?** Yes, under three conditions, all part
of this rung or of D6:

1. every public install is computed from the block: types and constructors as read, recursors
   equal to the generated family, the K flag from shape (already so, MOD:736);
2. capabilities do not come from model theorems: either `{}` as D6 has it (stricter than
   Lean), or Lean's shape rule; `indBlockCaps`' eta and unit-like reading of model theorems
   (MOD:727-737) goes;
3. an eligible member's projection functions are typed from the public constructor and a
   missing projection model rejects (D6 section 2.2 item 3), so the installed set does not
   depend on which advice is present.

The model is then consulted only in yes-or-no checks. Its remaining job is IxCK's own
consistency theorem, not conformance with Lean.

**What remains of rows 23 to 27.**

| Row | After rung 1 |
|---|---|
| 23 (assumed versus owned equality fails on theorem bodies and hints) | unchanged; not about models |
| 24 (two leaves, two models) | the public installs of both leaves are the same function of the bytes, so the leaf theorem can speak of public keys only (as IxVM-A's `claimedEnv`); the lemma is "public installs are a function of block and family bytes", true by construction |
| 25 (recursor record never enters the witness list) | unchanged; the family record is still loaded to be compared, so the witness must range over every loaded record |
| 26, 27 (advice disjointness and isolation) | unchanged: they come from installing models by name in one environment, which rung 1 keeps |

So **D9's adapter still matters while models are installed**: the call-local slot map removes
rows 26 and 27 in code. Its weight drops, because conformance no longer rests on it. Under
rung 2 it is not built at all.

**Proof.** Rung 1 only adds rejects. The proof work is the equality between the first-order
functions and their reference forms (the existing pattern, `Verify/NativeFast.lean`, 2,687
lines for today's pair) and one more guard in `checkDeclTrieFinal_step`'s modeled case
(`Verify/FinalCheck.lean:1910-1931`): 300 to 600 lines (estimate). Nothing about Lean is
proved, because there is no formal Lean to prove it against; "inside Lean's acceptance set"
rests on the generator equalling Lean's, and a syntactic comparison makes that fail-safe: a
generator that differs from Lean's rejects honest input on the first corpus run instead of
accepting a forged one.

**Strictness.** Stricter than or equal to Lean, given a generator equal to Lean's. Known
stricter cases: no eta on a non-recursive mutual member (D6's O6), a container whose own block
is modeled (O8). Dependencies: none on the other ideas; the conformance battery (section 6)
supplies its reject fixtures. Effort: **weeks (3 to 5)**, the recursor generator being the
bulk and the corpus run (D8's E4) the risk.

### 1.2 Rung 2: no model on the executed path

**Theorem needed, in IxCK's own theory.** A sibling of `declNativeJ`
(`Model/Inductives/DeclNative.lean:1393`), for the general installer:

> For a fold carrier `mp : EnvModelM V μ env` with the new invariant `Cover mp`, a block the
> general recogniser accepts, and a run of the general installer from `env` to `env₂`: there
> is `mp₂ : EnvModelM V μ env₂` that extends `mp` (`ModelExt`) and satisfies `Cover mp₂`.

`model_exists` (`MainTheorem.lean:69`) then follows as today through `checkDecls_sound_cfg`
and `Model.ofEnvModelM`; its statement does not change (section 6 changes it for other
reasons). The fourteen laws are discharged by the carrier as they are for a native block: the
new step owes `mem` for the formers, constructors and recursors, `iota_rule` for every
recursor of the family, `proj_law` and `proj_type` for the tables of structure-like members,
`unit_like` and eta for the capabilities it grants, `graded` and `cval_params`. `eta_fn`
becomes vacuous and can be deleted with the projection functions. D10's risk that "the new
proofs may not supply the fourteen model laws" belongs to importing upstream's proofs; it does
not arise when the step is built on the theory that already supplies them.

`Cover` is the one new invariant: for every installed inductive family, the carrier's value
is the least fixed family of that family's own constructor functor, at **every** parameter
value, and each constructor is the tagged-tuple injection. The native install proves this and
then forgets it (the statement at `:1401` is existential in the model). Carrying it is a new
field or a parallel predicate preserved by every install; preservation by later steps follows
from `ModelExt`'s agreement on old keys.

**How upstream's `blockInstall` argument transfers** (`ConLeche/Model/Inductives/BlockStep.lean:353`).

| Upstream | IxCK-native counterpart | Transfers? |
|---|---|---|
| the model is the least fixed tuple of the block's operator, in the universe by accessibility (`closed_of_acc`) | `lfpFamSet` over an index set, with IxCK's closed-family witness (`FixFamI.lean` header) | the idea, yes; the proof is IxCK's own and already exists for one family |
| recursors by their graph (`SetModel/GraphRec.lean`) | recursor as the fixed point of its unfolding (`Semantics/Tower/FixRecI.lean`) | not needed; keep IxCK's |
| nesting through the container's own fixed point at the concrete instantiation; no auxiliary member | auxiliary members as extra tags of one joint family, identified with the container's value by uniqueness of least fixed points | a design choice; see below |
| `LfpCover` carried through the fold | `Cover` | yes, the same idea; new in IxCK |
| projection tables sound because carriers store their fields (`TowerTableLaw`) | the native table argument (`FixStageTable`, `Struct*`), which D6 section 0 already relies on | yes |
| the proof files themselves (50.5k `Model/Inductives`, 18.5k `Verify/Inductives`) | none | **no**: they read a model without binder annotations, without the `Term` layer and with `Name` keys (D10 section 4); only their lemma inventory is a guide |

**Smallest versions, in order.**

- *2a, mutual blocks without nesting.* One joint family over the index set
  `Σ tag, (index tuples of member tag)`. `LfpFam.lean` is already generic in the index set.
  A recursive field into member `j` reads the family at `⟨j, e⃗⟩` where the native reading
  has `⟨e⃗⟩`; the `M` motives are one motive over the joint index by cases on the tag; each
  public recursor is the joint recursor at its tag. The work is generalising the run-to-data
  bridge (`FixStageFormer`, `FixCtorsLoop`, `FixStageRec`, `FixRuleOk`, `FixRecLaw`) from one
  member to a member list with different index telescopes. Estimate 8 to 15k proof lines,
  **weeks to months (4 to 8 weeks)**. Value alone is modest: mutual-only blocks are rarer
  than nested ones in Lean's core (my expectation, not a count; measurement C3).
- *2b, `Cover`.* Estimate 2 to 4k lines, **weeks (1 to 2)**.
- *2c, nested blocks by Lean's auxiliary translation, in the proof only.* The executed check
  already walks the container's constructors at the instantiation (the worklist). In the
  model, each auxiliary member is one more tag of the joint family, with the container's
  functor at the block's own carriers. Since the container's value is, by `Cover`, the least
  fixed family of that same functor at any parameter value, the auxiliary component equals
  the container at the fixed point (Bekić's rule). Public constructors that mention
  `List T` then read the joint family's auxiliary component, and the auxiliary recursors are
  the joint recursor at auxiliary tags. Monotonicity of the container's functor in the
  nested parameter is exactly what the positivity walk on the auxiliary constructors
  establishes. Estimate 10 to 20k lines, **months (1.5 to 3)**; this is D9's "hardest lemma",
  made tractable by `Cover`. Confidence low.

  Upstream's alternative (no auxiliary member at all, the container's fixed point used
  directly) avoids the identification lemma but needs its own recursor theory for
  containers (`NestRec`, `NestRecCls`, `GraphRec`). Building on 2a is the cheaper route for
  IxCK because 2a is needed anyway and the auxiliary members reuse it unchanged.

Total 20 to 39k new proof lines (estimate, low confidence), against upstream's roughly 70k.

**Executed code.** Rung 1's functions become the installer: the modeled half of
`checkModeledFO` is deleted and replaced by a projection-table step for structure-like
members (the native `checkNativeTableFast`, NF:1509, per member) and Lean's capability rule
(eta only for a non-recursive member, as NI:88-99 does for one type). About +200 lines over
rung 1. The native route for one former stays as the fast path; unifying it with the general
installer is optional and later.

**Circuit.** Removed per modeled block: hashing and parsing about 20 advice records, the
witness walks, the native checks of the advice's tag and auxiliary inductives, the declaration
checks of every model definition and `iota_j` theorem, and `checkModeledFO`'s walks. Kept:
rung 1's work plus one type check per generated recursor type. D9 estimated 7 to 30 times
cheaper; upstream measured −33% on a nested-heavy fixture and no change on `Init` (R27 D). My
confidence is high that it is cheaper than today (section 1.0, consequence 2), low on the
factor. The measurement of section 1.1 gives it: rung 2 is roughly (b) plus the comparison.

**What it removes.** Channel 7 and its 1.5 to 2.5k executed lines (D9 section 4.2), the
universe remap, auxiliary keys (541 uses in 98 files), the promotion loop, MOD (839 lines),
the generators and their proofs (3.6k and 7.0k), the modeled soundness (21.6k), the
projection rewrite, D6's projection functions, `EtaFnLaw`. Prover freedom removed: which
records are models, the model witnesses, the slot map. Left: which record is the recursor
family (confined by syntactic equality with the generated one), hints, omission of assumed
records. Findings closed in code: rows 8, 10 to 14, 16, 19, 20, 24, 26, 27, 30, 32; decisions
O1, O5, O6, O8; D6's elaboration, and with it finding 11 and O3, O4 (no `.proj` needs
elaborating).

**Strictness.** Equal to rung 1 on admission. Wider than D6 on conversion in one place only:
eta returns for a non-recursive structure-like mutual member, which is Lean's rule. The
upstream supersets (a container reached only after `whnf`, renamed or duplicated auxiliary
recursors, a call landing at a definitionally equal class) are **not** taken: the list
comparison in Lean's order and the syntactic recursor comparison exclude them.

### 1.3 (c) What extending the native route buys

The native route already proves, for one type former: Lean's positivity by normalisation,
field universes, generated recursor with syntactic rule comparison, projection table and
capabilities by Lean's shape rule including `!is_rec`, and a model with all fourteen laws.
What it lacks for the general case is: more than one member (2a), `Cover` (2b), auxiliary
members (2c), and the two strictness fixes of section 1.4. Extending it reaches mutual and
nested blocks without importing upstream's model, without a second fixpoint theory, and
without touching the rules tier, the first-order cores' 43k proof lines or IxVM-A's
refinement rules (its modeled-family modules do break, as under any option that removes
models). I judge it cheaper than adapting upstream's files by a factor of two or more, with
low confidence in the factor and high confidence in the direction: D10 section 4 shows
upstream's proofs cannot be lifted, only its executed files.

### 1.4 The three candidate over-acceptances

| Item | Where | Fix, in this design | Direction |
|---|---|---|---|
| F: large elimination for a one-constructor family whose sort may be `Prop` (`Foo (α : Sort u) : Sort u \| mk : α → Foo α`) | NP:594 sets `isProp` only when the sort simplifies to zero; `SumInstall.lean:129-136` runs the per-field rule only under `isProp`; NI:589 guards only two or more constructors | compute Lean's `elim_only_at_universe_zero` (`blockElimFO`) on both routes and require the input's flag to equal it; the per-field rule keys on "may be zero", the universe bound stays keyed on "is zero" | stricter; may reject generated model families that rely on it (R26 F), so measure first (C4) |
| D: self-referential recursor rule | native: already excluded (NP:460-475); modeled: accepted by reading (R26 D) | rung 1's syntactic rule comparison | stricter |
| G: recursor type compared up to definitional equality | NI:498 (native) and D8's O2 (modeled) | generate Lean's form from the declared types and compare syntactically; keep the normalised form the model proof reads and tie the two by the one definitional check that exists today | stricter; honest inputs pass only if the generator is Lean's (C2) |

Aiur note on G: when the positivity normalisation leaves the constructors unchanged, the
declared and the normalised generation are the same call on the same arguments, so the
memoised call returns the same term and the second generation and the definitional check cost
nothing. Extra work arises only for blocks with a field that needed `whnf`.

One caution: the clone's `elim_only_at_universe_zero` has a recursive-predicate clause
(`inductive.cpp:547-553`) that I do not believe is in v4.34.1 (it would forbid `Acc`'s large
eliminator). Every rule in this section must be read from the v4.34.1 source, not the clone.

### 1.5 The ladder

| | Rung 1 | Rung 2a + 2b | Rung 2c |
|---|---|---|---|
| Executed | +1.0 to 1.7k | +0.2k; mutual blocks stop loading models | deletes channel 7, MOD, modeller |
| Proof | 0.3 to 0.6k | 10 to 19k | 10 to 20k, then −30k of modeled proof |
| Modeled block cost versus today | +3 to 15% | cheaper for mutual blocks | cheaper for all |
| Prover freedom | models cannot widen acceptance | no model for mutual blocks | no model |
| Shippable alone | yes | yes (nested blocks stay on rung 1) | yes |
| Effort | weeks (3 to 5) | weeks to months (5 to 10 weeks) | months (1.5 to 3) |

## 2. Annotations

**What the datum does today.** Four roles, the first of which earlier reading missed.

1. *A checked sort summary.* `typeSortPWFinal` reads the result sort's zero-ness of a Π type
   off its outermost binder, `proofPWFinal` reads whether a λ is a proof off its own datum
   (FE:395-438). `proofFastPairFinal` (FE:457-467) then answers "both are proofs" (accept,
   CF:1034-1036 and CF:1802-1805) or "not a proof" (skip the proof-irrelevance attempt,
   CF:1807) with no inference. Lean's kernel infers both types here. This is the "verified
   once, reused later" flag the brief asks about, and it already exists. The "both proofs"
   answer has no common-type check; R26 item H records that.
2. *A gate on certificates Lean does not have.* At a binder whose codomain may be `Prop`, β
   runs an inference and a definitional comparison per argument (CF:1866-1881), ι does the
   same per slot (CF:1685-1711, CF:1271-1279), and "infer only" inference checks the argument
   (CF:1898-1929). At a `.never` binder all three are skipped. The certificates exist because
   the model reads a proof-valued λ as the point and cannot recover its domain.
3. *Honesty checks.* Every λ and ∀ met by inference compares the datum with the computed
   zero-ness (CF:1339, 1356-1373, 2130, 2156-2173 and the telescope variants). For ∀ the
   level is computed anyway. For λ the fallback costs an inference and a `whnf` of the body's
   type (CF:1362-1373) that Lean does not do.
4. *The annotation pass and the wire.* `annotateFinal` (CF:2348-2519) on every value, the
   `preAnnotated` advice path (CF:2364), binder-data sections hashed per record.

**The three options, Aiur-shaped.**

| | (i) remove | (ii) drop certificates, keep the checked datum | (iii) keep |
|---|---|---|---|
| Executed change | delete roles 2, 3, 4; role 1 is replaced by inference, memoised; the core must take `let` and `.proj` elaboration moves to inference | delete role 2 only: the non-`.never` branches at CF:1866-1881, 1696-1711, 1898-1929 | none |
| Model change | the reading of λ and Π takes the regime from the values (upstream's `lamV`/`piV`, DESIGN.md:102122-102180); `BinderMeta` loses `pw` | none to `Denotes`; the soundness of β and ι is re-proved with claims that are conditional on the subject not being the proof point (upstream's stage S3, DESIGN.md:101528-101580, which was done **while the model still read annotations**) | none |
| Proof | very high: D10 gives 2 to 4 months for IxCK alone; `BinderMeta` is in 248 IxCK files and 168 refinement files | high, unsized: upstream's S3 stood on earlier lanes (typed grading, universe changes) whose necessity for IxCK I did not establish; my guess is a third to a half of (i) | none |
| Circuit | upstream −15% CPU on `Init`; R27 guesses −10 to −30% of steps; loses role 1's free answers | the certificate share of (i)'s gain; keeps role 1 | 0 |
| Prover freedom | pre-annotation advice gone | unchanged: wire binder data stays, confined by role 3 and the existing theorem | unchanged |
| IxVM-A | its circuit implements the annotated design (`peel_beta_cert`, `lam_datum_ok`); must change or freeze | same rules-tier change, smaller | none |

A fourth variant, the checker always computing the datum itself and the wire carrying none,
removes the advice but runs the annotation pass on every root that `preAnnotated` skips
today. It is slower and so excluded.

A new reject-only hint (a flag to skip proof irrelevance or unit-eta) is not worth adding:
role 1 already provides the skip from data the checker verifies, and a new unverified hint
would add a prover channel for no step the datum does not already save.

**What the counter experiment should show.** Count, as shares of all CF calls on an `Init`
shard and a Mathlib slice: (a) calls under the certificate branches of role 2; (b) calls under
role 3's λ fallback; (c) calls under `annotateFinal`; (d) the outcomes of
`proofFastPairFinal` and, in a scratch copy with the fast path disabled, the calls
`propIrrelFinal` then makes.

- (a) + (b) + (c) under about 5%: option (iii).
- (a) dominant and (d) shows the fast path saving real inference: option (ii).
- (b) + (c) large on their own (over about 10%), or (d) shows the fast path saving little
  because the inferences are memo hits: option (i).

**Recommendation.** Keep for 0.5. The decision is a performance one once rung 2 is taken,
because rung 2 removes the soundness items that pointed at annotations (finding 11, O3, O4).
Whichever option is chosen rewrites `Verify/CoreFinal.lean` and `Verify/CoreFast.lean`
(14.8k lines) and the rules soundness, so it must be decided before those are touched by
anything else, and it must not run concurrently with section 3.

## 3. Cheap projections

**Where upstream's cost comes from.** R25 E6: the +4.8% on `Init` is "mostly from the separate
cheap memo". Upstream gave `whnfCore` a mode flag, so every head normalisation done on entry
to definitional equality is a second memo entry beside the full-mode one, for every term.

**Aiur-shaped version.** No mode flag on `whnfCoreFinal`. The memoised function stays one
function with one key space.

1. *Entry* (CF:1836-1845). Today each side runs `whnfCoreFinal` if `exprNeedsWhnfCoreFO`.
   Replace that test by a three-way head classification computed from the same spine walk:
   no work needed; projection-like head; anything else. Only a projection-like head takes the
   new path; anything else calls `whnfCoreFinal` exactly as today, same arguments, same memo
   entry. **A term whose head is not a projection executes the same calls as today.**
2. *`whnfCoreProjCheapFinal`* (new, about 80 lines): for `.proj sn i pe` applied to a spine,
   normalise `pe` with the cheap function itself (no δ), fire if it is a constructor
   application (the existing firing code at CF:1253-1289, factored out so there is one copy),
   otherwise return the term unchanged.
3. *`tryUnfoldProjAppFinal`* (new, about 40 lines) in the lazy-δ step (CF:1098-1144): when one
   side is δ-reducible and the other is a stuck projection-like application, try the full
   projection on that side before unfolding the other.
4. *`defeqProjPairFinal`* (new, about 40 lines) at the stuck point: equal structure and index,
   compare the scrutinees; on failure fall through, never return `false` (R25 section 1.2).
5. *Full normalisation and restart*: if a side is still projection-like, run today's
   `whnfCoreFinal` on it and re-enter if it changed.
6. *Proof irrelevance before head normalisation*: already half there (CF:1802-1808 runs the
   fast classification first); move `propIrrelFinal` (CF:1037-1041) ahead of the entry
   normalisation for pairs the fast path could not classify.

The same in `CoreFast.lean` (`:1612-1617`, `:1061`), `Core.lean`, `Cached/CoreC.lean` and
`Checker/Silent.lean`, or the verdicts of `ixck` and IxVM-C split (R25 E2). About 250 to 400
executed lines per core.

**Consistency with D6.** D6 turns `.proj` on a modeled structure into an application of a
projection function, a one-rule recursor whose major goes through full `whnf`. Define one
view, `projLike? : Expr → Option (structure, index, parameters, scrutinee)`, that recognises
both `.proj` and an application headed by a key of the reserved projection-function shape
(a key-shape test, no lookup). Steps 1 to 5 are written against the view, so a modeled
structure gets the same cheap path and there is one copy of each decision. Under rung 2 the
second arm of the view is deleted.

**Circuit.** Common case: zero by construction, if the head classification replaces the
existing test instead of preceding it. Projection-headed pairs: fewer steps when the cheap
comparison succeeds, a few more when it fails and the full path runs anyway. Exponential
cases become linear. Confidence medium. The measurement: count `whnfFinal` calls made from
CF:1240 with their nested totals, and the share of definitional-equality pairs with a
projection-like head, on `Init` and on upstream's `proj_cheap_struct` shape.

**Proof.** No rule changes (R25 section 1.2): each new step is a chain of existing `Red` and
`DefEq` rules, so `Verify/CoreFinal.lean` and `Verify/CoreFast.lean` get new clauses, not new
theory. Estimate 2 to 4k lines across the cores. Not wider than Lean: the relation is
unchanged, only the search order moves toward Lean's. Item 6 can accept a term on which Lean
exhausts its stack (R27 E); that is a resource difference. Effort: **weeks (2 to 4)**.
Dependencies: after D6's S5 if S5 is built; never in parallel with an annotation change.

## 4. Level comparison

**Today.** `isEquivPure` (`Checker/LevelFast.lean:276-286`) is: structural equality; equality
after `levelSimplifyFO`; then `leqCorePure` both ways (`:199-260`), nanoda's cascade with
fuel and an `Option` result, which falls back on Géran's complete procedure inside a budget
and answers `false` beyond it (`:244`). The same cascade exists as `leqCore`, `leqCoreGo`,
`leqCoreBGo`, `leqCorePlain`, `leqCoreFast` (`Level.lean:415-1228`) and `simplify` as four
copies (`:277-402`). `Verify/LevelGeran.lean` (391 lines) proves Géran's procedure sound and
complete.

**Design.** One total function `Level.leqFO : Level → Level → Int → Bool`, three stages:

1. structural equality (the compiler already wraps it in `ptr_eq`);
2. a flat stage for the imax-free case: each side as a short sorted list of (base, offset)
   and a pointwise domination test; sound and complete on that fragment and decides most
   honest comparisons (to be measured, C7);
3. Géran's decomposition (`geranLeqFO`, `LevelFast.lean:124`), with upstream's rewrite of
   `imax u (imax v w)` to `imax (max u v) w` to keep the decomposition linear (R27 C), and no
   budget.

The cached tier memoises a wrapper proved equal to it. Deleted: the nanoda cascade in all six
forms, the four `simplify` copies if stage 2 subsumes their use, the fuel, the `none` path at
CF:1114. Skip upstream's hash-map normal form: memoised calls give the sharing.

**Circuit.** Neutral on average (upstream: `Init` −0.03%, Mathlib +0.01%); removes the
blow-ups. A hostile input with no budget costs its own prover, not the verifier. Proof:
stage 2's soundness and the budget's removal on top of the existing completeness theorem,
0.5 to 1.5k lines; the twins' equality proofs (`Verify/Level*.lean`, 1.4k lines) shrink.
Effort: **weeks (1 to 2)**.

**Wider than Lean?** Yes on levels, and it is already so today: the Géran fallback accepts
level inequalities that v4.34.1's `is_equivalent` and `is_geq` do not derive. Three points for
the owner:

- A strictly Lean-faithful comparison (Lean's `normalize` and `is_geq_core`, verbatim) is the
  strict alternative. It is **not well defined on Ixon**: compilation canonicalises levels, so
  the kernel compares different level terms from Lean's, and `LevelGeran.lean`'s header
  records an honest Mathlib level (`RatFunc.liftOn_def`) on which the Lean-style cascade fails
  after canonicalisation. Strict would reject honest input unless the compiler stopped
  canonicalising levels, which changes addresses.
- Semantic level equality is the relation Lean's rules are stated over; Lean's own procedure
  approximates it and, per R27, is complete from v4.38. Nothing accepted this way depends on
  a rule Lean lacks.
- So the options are: record "levels are compared semantically" as a named, justified
  exemption from rule 4; or keep a budget and call the remainder a divergence, as now.

## 5. Small step savers

Each is executed-only, with a proof that an existing invariant already nearly states.

| Saver | Today | Change | Proof hangs off | Effect (est.) |
|---|---|---|---|---|
| One recursor lookup per ι step | `recArityFinal` (CF:51-62) and `iotaRecHeadFinal` (CF:93-108) each walk the trie for the same key; a memo hit still costs a lookup row | the dispatch returns the head record once and passes it on | definitional refactor; equality with the old pair | 1 lookup per ι |
| No constructor lookup per ι step | `iotaMajorRuleFinal` (CF:111-125) looks up the major's constructor, up to three times for three candidate majors (CF:711-757) | store the constructor's level-parameter count and parameter count in the rule's firing data at install; match the major's head key against `rule.ctor` | `addedRecCtorsOkIdx` (FC:528), which already ties stored rules to stored constructors at install | 1 to 3 lookups per ι |
| Rescue plan from stored facts | `rescuePlanFinal` (CF:65-90) looks up the constructor and its inductive | the rule's K and eta bits are already stored (`rl.k`, `rl.eta`); store the family key too | same | 2 lookups per rescue |
| Projection table entry carries the constructor's slot data | the projection arm looks up the table and then the constructor (CF:1253, CF:1264) | put `slotsNever` and the constructor's level parameters in the table entry | the table install (NF:1215) | 1 lookup per projection |
| Induction hypotheses reuse the redex's prefix (upstream #670) | each hypothesis rebuilds the recursor's prefix spine | build the prefix once per ι step | none beyond equality | small |
| Lazy ζ | `let` is expanded by substitution in the annotation pass (CF:2457-2488) and `whnfCoreFinal` rejects `letE` (CF:1161) | separable from annotation removal, but it changes the stored-term invariant "no `let`" that `Denotes` relies on | **new theory** (a `let` rule in `Denotes`); not a small saver | excluded here |

R27 estimates −1 to −3% of steps for the first two together. Measurement: `finalFind?` calls
per `iotaRecFinal` on `Init`. Effort: **days** each, **weeks (1 to 2)** together with proofs.
Not wider than Lean: no rule changes. `eagerReduce` (R27 F) has unknown sign and is left out.

## 6. Statement and process ideas

**The main theorem over the decoded input.** IxCK concludes `Nonempty (Model V env)` for the
checker's own `env` (`MainTheorem.lean:57-73`); nothing ties `env` to the input. The planned
`verify_leaf_fidelity` (D8 section 1.2, with R18's fix 1) already has the two halves that
give the input-level statement: (T) typing meaning of `r.env`, and (F) every public key of
`r.env` holds the plain reading of its address. The Ix restatement is therefore a corollary,
not a new development: define, in a specification-only module, `RecordsModel V records`
(each decoded constant is a member of its type's denotation; each definition denotes its
value; each recursor rule's equation holds) over the advice-free decoder's output, and prove
`accept → RecordsModel V (plainRecordsOf params)` from (T) and (F). The same for `ixck` on
`checkBytes`. Three things IxCK's model needs that upstream's did not:

- stored terms are not the input terms (ζ-expanded, annotated, and under D6 elaborated), so
  either `Denotes` reads raw terms (it reads no `let` today) or the statement is over the
  annotated decoding with binder metadata erased, the annotator named as an executed function;
- with models installed, the model must be restricted to public keys, as IxVM-A's `claimedEnv`
  does; under rung 2 there is nothing to restrict;
- non-vacuity tests in upstream's style (a pair of records with no model) belong with it.

Estimate 1 to 3k lines after P4, **weeks (1 to 2)**; cleaner after rung 2.

**A statement lock.** Upstream compares proofs against a module of `sorry` holes with its own
binary. Ix can get the same guarantee from Lean's kernel with no comparator: write each
capstone as a definition `Spec.LeafFidelity (verify : …) (decode : …) : Prop` in a module
whose import closure holds no executed-kernel or verifier module (a layering gate checks the
closure), and state the theorem as `Spec.LeafFidelity IxCCAiur.IxVM.verify plainDecode`. The
shipped functions are the holes, by λ-abstraction. Ix's existing locks, the `*Audit.lean`
files that pin full statements with deep-term `#check` and axiom pins (for example
`IxCCAiur/IxCCAiur/Compression/PipelineAudit.lean:81`), then pin the specification module's
text, and the ledger records its hash: editing the specification is the statement change, and
it is reviewed as one. This should move from W5 step 8 (after the capstones) to the start of
the proof phase: write the statement in the specification module first, then prove it.
**Days.**

**Malformed is not empty.** For IxVM-C this is S1 (both fall-backs reject) plus one conjunct
in the leaf statement: the claim, the block and every record the verdict used decoded. For
`ixck` it is an audit of `Ixon/Reader.lean` for any path that yields fewer declarations on an
undecodable record. **Days.**

**A Lean-conformance battery.** No format conversion is needed: upstream's fixtures are
`lean4export` 3.1.0 streams (683 `.ndjson` under `tests/e2e`; expected verdicts 393 accept,
280 reject, 40 decline, 4 error by my count of `tests/e2e-expected.txt`), and Ix already
reads that format (`Ix/LeanExport.lean`), compiles it with the shipped producer and runs
native `verify`; `IxCCAiur/tests/ConLecheCases.lean` does this for six fixtures. What is
missing is a driver over all of them and, per fixture, **Lean v4.34.1's own verdict**
obtained by replaying the stream through Lean's kernel, since upstream records official's
verdict for other versions and partly in comments. Not every fixture applies: scanner and
metadata cases (`meta`, `json`, `name`, `render`, `byte`: about 20 by prefix), feature-flag
and byte-literal cases from Lean master, and cases whose forgery is in names only (Ixon
erases names; `corner_recpos_perm_names` may compile to a permuted family or to the honest
one). Fixtures bring their own `Nat`, `Eq`, `List`, which collide with the environment and
with the role binding. My estimate is that 500 to 600 run and about 250 of the rejects are
meaningful; the applicability scan (C9) replaces the estimate. **Weeks (1 to 2)**, and it
should exist before rung 1 lands, in report-only mode.

## 7. (A) Order

| # | Item | Relative to the plan | Replaces, shrinks or leaves |
|---|---|---|---|
| 1 | Measurements C1 to C9 | with E1 to E11, now | leaves |
| 2 | Conformance battery, report-only | with S0 | extends S0's gates; supplies S3's reject fixtures |
| 3 | Malformed-is-not-empty conjunct and audit | with S1 | extends S1 |
| 4 | **Rung 1** | in place of S3 | replaces S3; decides O2 (syntactic); folds in items F and G on the native route; S4 unchanged after it |
| 5 | **Decide rung 2** | before S5, S6, S7 and before P1 | see below |
| 6 | Small step savers, single level function | M2, any time after S0; independent of W1 | leaves W1; touch `CoreFinal`, `LevelFast` and their proofs only |
| 7 | Cheap projections | M2, after S5 if S5 is built, else after rung 2's tables | leaves W1; the D6 arm of the view is temporary |
| 8 | Specification module for the capstones | first act of M3 | replaces W5 step 8's timing |
| 9 | Input-level corollary | after P4 | extends P4 |
| 10 | Annotations | decided from C5 before any proof on `Verify/CoreFinal`; executed, if at all, after 0.5 | none in 0.5 |

Decisions that must precede W1's proof phase because they rewrite the same proofs:

- **Rung 2.** If taken for 0.5, these are not built: S2's advice half and D9's adapter, S5
  (D6) with its 2.8 to 4k proof lines, S6 (the dual reading), the model parts of S7; and these
  proof items disappear or shrink: P1's annotation congruence for modeled roots and the
  pre-flag rule (O3, O4), P2's "installs exact for inductive members" and route agreement,
  P5's redundancy of a re-owned block. If it is deferred, all of them are built and later
  deleted.
- **Annotations**, options (i) and (ii): `Verify/CoreFinal.lean`, `Verify/CoreFast.lean`, the
  rules soundness, and P1.
- **Cheap projections, levels, step savers**: `Verify/CoreFinal.lean` and
  `Verify/CoreFast.lean` clauses; they do not overlap W1's proofs but must be finished before
  the code freeze of M3.

## 8. (B) The shape of W1

**With rung 1** (models kept). What the executed verifier does with an owned nested block:

1. Read the block record at its address and the recursor-family record, both hash-checked.
   The advice still says which record is the family; it no longer decides what the family is.
2. Route by shape: more than one type former or more than one recursor is the general route.
3. Check the type formers and the public constructors as declarations.
4. Compute the auxiliary list by Lean's occurrence walk over the constructors; reject an
   occurrence whose parameters mention a constructor binder.
5. Require the family's motives to be the block's types followed by that list, in order.
6. For every constructor of the flattened family: `whnf` each field that mentions a member,
   then Lean's positivity and valid-application tests; one universe across the family; field
   universes bounded.
7. Compute the large-elimination flag by Lean's rule.
8. Generate the recursor family; require the loaded family to equal it syntactically.
9. Model half, as today in kind: read the payload's slots at auxiliary keys through a
   call-local map (D9's adapter), compare member types with model types under the renaming,
   check each rule against its `iota_j` theorem, kernel-check the advice declarations.
10. Install the public constants with the generated rules, capabilities `{}`, and projection
    functions typed from the public constructor (D6).

The plan's steps become: S3 is rung 1; S2 is the adapter's local rules instead of global
disjointness; O2 is settled; rows 8, 10, 16, 19, 20, 30 close in code; S5, S6, S7 stand; the
leaf theorem speaks of public keys.

**With rung 2.** Steps 1 to 8 as above. Step 9 is deleted with channel 7. Step 10 installs
projection tables for structure-like members and Lean's capabilities. An assuming leaf reads
the block and family from bytes and installs the same constants; there is no model to agree
on. The plan loses S2's advice half, S5, S6, the model parts of S7 and the promotion loop;
keeps S0, S1, S4 (now trivial), S7's single builder, S8 to S13; and gains the general
installer's theorem (section 1.2) as the first item of the proof phase.

## 9. (C) Measurements before any decision

All native, none implementing a plan step. C1, C5, C6, C7, C8 are counters in a scratch copy
of existing functions.

| # | Measurement | Decides |
|---|---|---|
| C1 | Per modeled block (E1's fixtures and `Lean.Syntax`): steps split into advice loading, native checks of the advice's own inductives, model declaration checks, `checkModeledFO`'s walks | rung 1's added cost; rung 2's saving |
| C2 | Native route, every single-former block of `Init`, `Std`, `Lean`: is `structRecTyR`'s output syntactically the exported recursor type modulo binder metadata; classify each mismatch | whether syntactic comparison (item G, O2) is honest-clean, and what the generator must do to match Lean |
| C3 | Host scan: counts of mutual-only, nested and nested-in-modeled blocks; does `nestedWalk`'s order equal the family's motive order on every honest nested block | value of rung 2a alone; whether list comparison rejects honest input |
| C4 | Host scan: blocks, public and generated, with a large eliminator, a possibly-`Prop` non-zero sort and one constructor, and how many fail Lean's per-field rule | whether fixing item F breaks the model generator |
| C5 | Annotation counters (queued), plus the proof fast path's outcomes and the cost of disabling it | section 2 |
| C6 | Projection counters: full normalisations from CF:1240 with nested totals; share of pairs with a projection-like head | section 3 |
| C7 | Level stage histogram on `Init` and `Std`; how many honest comparisons only Géran decides; upstream's `level_dup_chain` shape | section 4, and whether the strict alternative rejects honest input |
| C8 | Trie lookups per ι step | section 5 |
| C9 | Import all 683 upstream fixtures with `Ix.LeanExport` (parse and classify only) | the battery's true size |
| C10 | The running `ConLecheCases.lean` results for `Foo`, `Color`, `MColor`, `N` and the four upstream fixtures | confirms items F, D, G by execution |

C2 and C3 use existing functions only; a scan of the modeled route's recursors against a
generator cannot be run before the generator of rung 1 exists.

## 10. (D) Decisions for the owner

1. **Rung 1 as the form of S3, with syntactic comparison and Lean's auxiliary order.**
   Recommended: yes. It is the cheapest change that makes "never more permissive than Lean"
   true on inductives, and it is rung 2's executed half.
2. **Fix items F and G on the native route as well.** Recommended: yes, after C2 and C4. Both
   are stricter; G's circuit cost is zero on blocks whose fields needed no normalisation.
3. **Rung 2: in 0.5, or after.** Recommended: commit to it as the end state now, and decide
   the timing after C1 and a bounded proof study of 2a (the mutual generalisation of the
   `Fix*` files). In favour of 0.5: rule 2 and rule 5; a single rotation means rung 1's
   slowdown never ships; S5, S6 and the adapter are not built to be deleted. Against: 20 to
   39k estimated proof lines with low confidence, against W1's 1.5 to 3 months as designed.
4. **If rung 2 is deferred: accept an estimated 3 to 15% on modeled blocks in 0.5**, or fund
   the statement-generation replacement of section 1.1, whose proofs rung 2 deletes.
   Recommended: accept, on modeled blocks only, with C1's number in place of the estimate.
5. **D9's adapter.** Recommended: only if rung 2 is deferred.
6. **Auxiliary recursor order: Lean's list or any permutation.** Recommended: Lean's list. It
   is cheaper to check than a set and excludes upstream's renamed-recursor supersets.
7. **Annotations.** Recommended: keep in 0.5; choose between (ii) and (i) from C5; nothing
   before the inductive decision.
8. **Levels under rule 4.** Recommended: rule that levels are compared semantically, as a
   named exemption with the argument of section 4, and adopt the single total function. The
   strict alternative needs the compiler to stop canonicalising levels.
9. **Cheap projections.** Recommended: schedule only if C6 shows the common case unchanged;
   then land in every core in one step.
10. **The specification module and the battery as gates.** Recommended: both; the
    specification module at the start of the proof phase, the battery with Lean v4.34.1's
    verdicts as a release gate, each divergence registered.

## 11. What I did not read, and limits

- No proof file was read beyond headers and a few statements: `Model/Inductives/DeclNative.lean`
  (statements at `:96-124`, `:1393-1442`), `Semantics/Tower/FixFamI.lean` (header),
  `SetTheory/Derive/LfpFam.lean` (signatures). The claim that the native theory generalises to
  a tagged index set rests on `LfpFam` being generic in the index set and on the file headers,
  not on the proofs. The 2a, 2b, 2c sizes are extrapolations from the 16.4k lines of `Fix*`.
- `IxCCAiur/IxCCAiur/IxVM/{PureVerify,ClaimVerify}.lean` and `IxVM_A/.../KernelModeled.lean`
  were not opened; every statement about them is D8's or D9's, cited there.
- `Checker/CoreFast.lean`, `Core.lean`, `Cached/CoreC.lean`, `Checker/Silent.lean` were not
  read; section 3 assumes they mirror CF as R25 says.
- Upstream: I read `Positivity.lean:1-140, 560-830`, the head of `GenRec.lean`,
  `StreamRecs.lean:150-295`, `BlockStep.lean:1-90, 330-380`, and the DESIGN.md records for
  task #342's lanes L5, L9, L10, L14A and L-CK. I did not read upstream's proofs, `ClassRead`,
  `BlockInstall.lean`, or which earlier lanes stage S3 depends on.
- Lean: the local clone is master, not v4.34.1, and I was not allowed to fetch. The rules
  quoted from `inductive.cpp` (`consume_type_annotations` at `:209-216`,
  `elim_only_at_universe_zero` at `:523-575`) must be re-read at the v4.34.1 tag; the clone
  already differs from it in at least the recursive-predicate clause.
- The producer's compaction, the nested `iota_j` statement shape and the generators were not
  read; section 1.1's optional replacement depends on them.
- Results of the running experiments (the `ConLecheCases` cases, the annotation counters) were
  not available.
- I did not check R26 item H (proof irrelevance without a common-type check) beyond noting
  that the annotation is what makes it free.
