# R28: attack on D11 (IxCK-native ideas)

Read-only. Trees: Ix `/home/sam/repos/ix.e2e-soundness` at `29e4825e0`; Lean clone
`/home/sam/repos/clones/lean/lean4` at `bf4206a44f`. Nothing was built or run.
Abbreviations as in D11 (CF, NF, FC, MOD, NP, NI, FE), plus IW = `IxCCAiur/IxCCAiur/IxVM/IxonWire.lean`,
CV = `.../IxVM/ClaimVerify.lean`, NEST = `IxCK/Kernel/Frontend/InModel/Nested.lean`,
LK = Lean `src/kernel/inductive.cpp`, TC = Lean `src/kernel/type_checker.cpp`.

**Lean version.** The clone holds one commit with no history and no tags: `git tag -l v4.34.1`
is empty and no v4.34.1 object is present. Every Lean comparison below is against **master
of 2026-12-02**. The repository pins `leanprover/lean4:v4.34.1` (`lean-toolchain`). Master
has rules I expect to be newer than v4.34.1. Each must be re-read at the tag:

- the `is_rec()` clause in `elim_only_at_universe_zero` (LK:547-553). It would deny `Acc.rec`
  its large eliminator, so honest `Init` depends on it being absent;
- `check_uniform_ind_occs` (LK:122-152) and `check_no_nested_aux` (LK:1231-1242);
- the post-restore re-check block (LK:1340-1362);
- the axioms-only environment for constructor checking (LK:455, issue #16649);
- `is_prop` by `normalizes_to_zero` (TC:371-376; the comment calls the syntactic version
  unsound for `infer_proj`);
- eta for partially applied constructors (TC:886-912).

**Verdict: needs revision, close to wrong on rung 1's ordering premise.** D11 assumes that
honest Ixon recursor families are Lean's (Lean's discovery order, Lean's `mk_rec_infos`). They
are not. The Ix compiler canonically reorders mutual members and constructors and rewrites
the recursors to match. As written, rung 1 rejects honest input (B1). Rung 1 alone also does
not close the C1 class (B2).

## Blockers

**B1. "Lean's auxiliary list in Lean's discovery order" is not the order of honest Ixon blocks.**
- `Ix/Frontend/CanonBlock.lean:1-14`: constructors are sorted by a nameless skeleton, and
  mutual inductive blocks are ordered by partition refinement.
- `Ix/KernelFidelity/Reader.lean:822-826`: "the compiler's canonical member order permutes
  motives, minors and rules". `Ix/Ixon.lean:326` records aux_gen-rewritten constants.
- `Reader.lean:793-813` (`flatCollapseOrder`): α-equivalent mutual members collapse
  many-to-one.
- NEST:892-903, written by IxCK's own frontend: "An input need not follow that order: with
  the auxiliary motives in another order, `Array (PersistentArrayNode InfoTree)` can come
  before `PersistentArrayNode InfoTree`". This is why `nestedAuxOk` compares **as a set**
  (NEST:782-800).
- Consequence:
  - D11's step (i) and decision 6 reject `Lean.Elab.InfoTree` and any honest nested block
    whose auxiliary motives were permuted.
  - "Generate as Lean's `mk_rec_infos`" has the wrong target. The exported recursor is the
    compiler's rewrite in Ixon order. The native route is consistent only because it
    generates from the stored, Ixon-ordered constructors (NI:489-503).
  - Lean's discovery order cannot be recomputed from Ixon bytes at all, because it depends
    on Lean's constructor order, which canonicalisation discards.
- Scenario: a CheckEnv over `Lean`. `InfoTree`'s family reaches rung 1 with its auxiliary
  motives in compiler order, the list test fails, and the run rejects.
- Fix:
  - derive the auxiliary set syntactically (Lean's rule);
  - require the family's auxiliary motives to be a duplicate-free permutation of that set;
  - generate the family in **the input's** motive order and in the stored constructor
    order, then compare syntactically.

  A permutation of auxiliary motives is semantically inert: the installed family is
  generated either way, and Ixon has no names to forge. The "renamed-recursor supersets" are
  excluded by generation, not by order.

**B2. Rung 1 alone does not make model advice reject-only. The C1 class survives it.**
- C1's mechanism was never the block check. It was the reference renaming:
  - `buildRefKeysTreeWith roleTable modelKeys c.refs` (IW:5386; also CV/IW 5438, 5460, 5471)
    sends every record's reference to a slot address to the auxiliary key;
  - the universe remap (IW:5388-5399) applies to that installed copy.
- Rung 1 adds checks inside `checkModeledFO`. It leaves the renaming, the remap, slot
  freedom, and the native-route fallback when `auxKey T .model` is absent (FC:509-516)
  unchanged.
- What blocks the original C1 input today is the exact-level guard at IW:5394
  (`1f109ec44`), not rung 1. D11 never cites it.
- With the guard, the aux-key copy is a level permutation of the same record, and I believe
  it is meaning-preserving (`lps = indLvls :: range indLvls` inverts the univ map). No
  lemma states this, and D11 relies on it implicitly.
- R22 B2 (model-key disagreement falsifies (T)) also survives: public constants do read aux
  keys through the renaming.
- Fix: state that rung 1 is reject-only **only together with** S6 (the dual reading) and the
  IW:5394 guard. Alternatively add the lemma "an aux-key install of a slot record is the
  plain install under a level permutation and a key renaming". Drop the "after rung 1 alone"
  wording from section 0 and section 10, decision 1.

## Must-fix

**M1. The rung 1 check list is incomplete against Lean's `add_inductive`.** Today the
modeled route checks members only against models (MOD:385-404). Rung 1 lists positivity,
universes, recursor generation and the elimination flag, but not:
- `check_inductive_types`: parameter telescopes defeq across members (LK:261), `whnf`
  between binders (LK:253, 271), equivalent result levels (LK:281);
- `check_constructors`:
  - parameter domains defeq (LK:474);
  - `is_valid_ind_app`: parameters exactly the locals, no block occurrence in indices,
    issue #2125 (LK:369-388, 494);
  - duplicate constructor names (LK:463);
- the occurrence rule for nested parameters with loose bvars (LK:1061);
- `check_uniform_ind_occs`, if it is in v4.34.1.

Also missing:
- the record fields that rung 1 should pin, because nothing reads them today: `WRec.k`,
  `motives`, `minors`, `indices`; `WCtor.cidx`, `fields`; `WInd.indices` (IW:101-147).
  Unchecked bytes are a fidelity gap;
- an explicit statement that the **generated** family is installed. The native route does
  this (NI:500, 502). D11 section 8 step 10 implies it but section 1.1 does not say it.

Fix: rung 1 = Lean's `check_inductive_types` + `check_constructors` + positivity +
elimination flag on the flattened family, plus record-field pins, installing generated
terms.

**M2. Syntactic comparison needs Ixon's own normal forms.**
- Generated levels: the container's constructors at the occurrence's levels, with
  `instantiate_lparams` at `I_lvls`, LK:1130. Ixon stores these levels after `reduceUniv`
  (`CanonBlock.lean:73-77`).
- The generator must pass every level it produces through the same canonicaliser before
  comparing. Otherwise nested blocks through universe-polymorphic containers at compound
  levels are falsely rejected. D11 makes this point for section 4 but not for rung 1.
- Same for whnf output in inductive-hypothesis binders of reflexive or behind-a-definition
  fields: native Nat folding can make IxCK's whnf differ syntactically from Lean's.
- Level canonicalisation can also merge two auxiliary occurrences that Lean keeps distinct
  (`List.{max u v} T` and `List.{max v u} T`). This is one more motive in Lean than in IxCK:
  a reject. Record it in the divergence register.

**M3. The native route is more permissive than Lean on syntactic nested occurrences that
whnf removes.**
- Input: `T | mk : (fun _ => T) (Option T) → T`.
- Lean replaces `Option T` before any whnf (`replace_all_nested`, LK:1143, 1179), so its
  family has two motives and `T.rec_1`.
- IxCK's native route normalises first (`normCtorVal`, NI:548-556) and accepts a forged
  one-recursor export.
- D11 keeps the native route as the fast path and charges it nothing.
- Fix: the native recogniser runs the same syntactic scan and refuses any block with a
  syntactic nested occurrence.

**M4. Rung 2 keeps two copies of one decision.** The native single-former route stays beside
the general installer ("unifying ... optional and later", section 1.2). That duplicates
recognition, positivity, generation and tables (rule 3). The two routes need an agreement
theorem. Alternatively the general installer should replace the native one, or the routing
predicate should be proved to send each shape to exactly one installer. This is also where
row 16 lives, so rung 2 does not close row 16 by itself.

**M5. The claims that rung 2 closes rows 12 and 22 are unsupported.**
- Assumed blocks are installed by a separate path (`normAssumedIndType`, CV:4382;
  `advanceAssumedListFinal`) from record bytes.
- Under rung 2 the owner installs **generated, annotated** terms. The assumer installs
  finalized record terms, plus whatever tables and caps that path builds.
- "An assuming leaf ... installs the same constants" (section 8) needs the assumer to run
  the general installer's install half. That is either a cost or a determinism theorem.
- R22 B1 and B3 are untouched by either rung.

**M6. Rung 1 contradicts the owner's constraint.** "IxVM-C may not get slower" (PLAN section 3).
Decision 4's "accept 3-15%" needs the owner to override that constraint explicitly. It is not
a recommendation D11 can make on its own.

## Item-by-item

**1(b) What reduces after rung 1.**
- Rules: today the modeled route installs `rhsA` = annotate(input) (MOD:340-364), inferred
  but defined only up to a propositional iota theorem (R22 claim 1). Rung 1's syntactic
  check makes them canonical.
- Firing still depends on advice: `nestedRuleShape` fires a rule only if
  `auxKey (auxKey rec .model) (.iota j)` exists (MOD:173). Absent advice makes the rule
  "decline", which is reject-only. Fine.
- `recRuleBits` reads caps, and caps today come from model theorems (MOD:727-737), so
  condition 2 is necessary.
- Projection function types come from the model (`checkProjTy`, MOD:502-514) and are not
  re-inferred. D6 (condition 3) is necessary.

**1(c) Not generated.** See M1. Universe parameters are positional, so names are moot.
- Eta from model theorems today grants eta to recursive nested single-constructor types,
  which Lean refuses (`is_non_rec_structure`, TC:894). This is a live over-acceptance.
  D11's condition 2 fixes it; record it as a current divergence.
- `isRec` and `isReflexive`: no Ixon field, so nothing to forge.

**1(d) R22 status under rung 1.**
- Unchanged: B1, B3, B4, M1, M2, M3, M4, M6, M7, M8.
- B2 changes only with S6.
- M5's flattened universe is handled. M5's whnf environment (block types as axioms, no
  models) is not specified in D11.

**1(e) Two leaves, two models.** The public installs agree only once B2's renaming lemma or
S6 exists.

**2. Honest shapes most at risk of false rejects.**
- `InfoTree` and nested-in-nested blocks (B1);
- mutual containers (B1);
- universe-polymorphic containers at compound levels (M2);
- reflexive fields behind definitions (M2);
- `optParam` inside non-head positions, since `consume_type_annotations` strips only the head;
- α-collapsed mutual blocks: the input recursor is for the collapsed block, so generation
  must be from Ixon's block, not Lean's.

The dedup and traversal order of `nestedScan` otherwise match LK: function before argument
(Lean's `replace_fn.cpp:60-63`), no descent past a replaced occurrence, all of the
container's `all` copied (NEST:699-704, 711-718).

**3. Rung 2 feasibility (proof bodies read in part).**
- `LfpFam.lean` is generic in `I`.
- The executed-to-model bridge is single-family by construction:
  - the X-frame `(ρp, X, t, f⃗)` has one family variable (`Xframe_X`, FixFamI:43-48);
  - recursive slots read `X ⟨e⃗⟩` through one `tuplerAV u Ids` over **one** index
    telescope (`tuplerApp_facts`, FixFamI:118);
  - the terminator reads one index equation (`EqAll_eqsXI`, header).
- A Σ-tagged index needs a tagged tupler over heterogeneous `Ids_j` and a tag-checking
  terminator. Every frame lemma in `Fix*` (16.4k) and `Semantics/Tower/Fix*I` (7.7k) is
  touched, not just the five D11 names.
- First lemma I expect to fail: `tuplerApp_facts` / `recSlot_facts` for a field landing in
  member `j ≠` self.
- `Cover` must be proved for every install route (DeclNative, DeclStruct, DeclSum,
  DeclRecTwin, WrapModel) and for the basis types (Eq, Nat, PUnit, Empty, False, Quot). Eq
  is a possible container.
- Nested by translation:
  - Bekić plus `Cover` is sound in a set model, and it is the right argument.
  - Upstream avoided the identification because walking containers at the instance needs no
    isomorphism.
  - For IxCK the cost is iterated Bekić for containers that are themselves nested
    (`PersistentArrayNode` through `Array`), with monotonicity of composite functors.
- Structure-like recursive members need tables: Lean allows `.proj` there, though not eta.
- D11 also omits the first-order/reference twin proofs for the general installer
  (today's pair is 2.7k) and IxVM-A's refinement.
- My estimate: 2a 15-25k, 2b 3-6k, 2c 15-30k, twins 3-6k. **Total 35-65k, months (4 to 8).**

**4. Circuit.** Today a modeled block type-checks its input recursors anyway
(`checkMemberVal` → `checkConstantVal`, MOD:389). Rung 2 replaces that with generation,
comparison and one type-check of the same size, and drops every model and `iota_j` proof
(`pack`/`unpack`/`Eq.rec` chains, NEST:16-43). So the direction "cheaper" is well supported.
"Equivalent family" is loose: the advice's auxiliary family has one recursor, while Lean's
family has `M` recursors with `n` minors each, so generation is `O(M·n)`. It is still small
against model checking. Unmeasured.

**5. Annotation fast path: no unsound path found.**
- Owned declarations: `annotateFinal` (pre or not) is always followed by full `inferFinal`
  on type and value (FC:178-190, 202-213, 241-251, 273-283). `inferFinal` validates every
  λ and ∀ datum (CF:2130, 2156-2175, 2275, 2313-2340), arguments included (CF:2225).
- Infer-only skips `.never` arguments (CF:1898) but runs only on already-validated terms.
- Level instantiation substitutes `pw`, and the short-circuit counts `pw` parameters
  (`EqFast.lean:597-602`, `SubstFast.lean:212-217`).
- β-substitution preserves the datum by typing. A stale datum could only err toward
  "not known proof".
- Native rules and recursor types are generated with computed `pw` (NP:349-386; type
  inferred at NI:495). Modeled rules are annotated and inferred (MOD:340, 351).
- Binder sections are part of the hashed record (IW:3099-3128).
- Residuals:
  - assumed `.okUnannot` roots get `pw` from infer-only on unchecked terms (CF:2436-2453),
    sound only relative to the base and P1's annotation congruence;
  - R26 H: `.yes` without the common-type check, where Lean returns false for proofs of
    non-defeq types (TC:948-955). I found no well-typed position where this changes a
    verdict.
- Experiment to settle the R26 H question: a fixture comparing two proofs of different
  propositions under a dependent head, run through `verify`.

**6. Levels.** Harmless semantically: comparison only gates acceptance and the zero-ness
classification, both semantic. Concrete divergence: `def T : Sort (imax 1 0) := True` with
`a b : T ⊢ a = b := rfl`. If v4.34.1's `is_prop` is syntactic, Lean rejects and IxCK
accepts. Ixon's `reduceUniv` probably erases it upstream of the kernel. Grant the exemption,
naming both cases.

**7. Projections and savers.**
- Step 6 is Lean's order (TC:1236 before `whnf_core`), not extra work, provided it is
  moved and not duplicated.
- The D6 arm of `projLike?` is a key-shape test on every constant-headed pair. It is cheap
  but not "zero by construction".
- Lean's cheap path also covers projections inside recursor majors. D11's head-only
  classification differs in cost, not in verdict.

**8. Order and replacement.** Rung 2 does delete S5, S6, the adapter, B2, B4 and rows 24, 26,
27, 32, plus finding 11. It does not close rows 12, 16 or 22 (M4, M5), nor R22 B1, B3, M1, M3,
M4.

## Not settled by reading, and the experiment for each

- Whether Ixon's auxiliary motive order ever equals Lean's discovery order: D11's C3, run
  **before** deciding decision 6. Prediction: it fails on `InfoTree`.
- Whether aux_gen regenerates recursors or permutes Lean's: read the aux_gen source (not
  found under these names in `crates/`), or diff `Named.original` against the rewritten
  record on one mutual block.
- The v4.34.1 text of every rule listed at the top: `gh api` on `src/kernel/inductive.cpp`
  and `type_checker.cpp` at the tag.
