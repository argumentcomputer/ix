# R30: upstream's uniform inductive installer (S1) against Lean v4.34.1, and the gate `G`

Read-only review. Nothing was built, run, edited or committed in any repository.

**Sources.**
- **Lean v4.34.1.** `plans/e2e-soundness/lean-v4.34.1-kernel/` does not exist in this tree
  [measured: `ls` fails], even though PLAN.md:1012-1017 says it does. I read the tag from the
  local clone instead: `git -C ~/repos/clones/lean/lean4 show v4.34.1:src/kernel/<f>`. The tag
  is now present in that clone, though R28 found none. Copies are in the scratchpad `r30/lean/`.
  - Citations: `IC:n` is `v4.34.1:src/kernel/inductive.cpp` line n, `TC:n` is
    `type_checker.cpp`, `LV:n` is `level.cpp`.
- **Upstream con-leche.** `~/repos/clones/lean/con-leche`, HEAD `e3f386afa`, read with
  `git show`.
  - `S1:` is `445b9cf4a:ConLeche/Kernel/Inductives/`, and `S1:CheckDecl` is
    `445b9cf4a:ConLeche/Kernel/CheckDecl.lean`.
  - Between S1 and `7efab414`, the installer files and CheckDecl differ in comments only
    [measured: `git diff 445b9cf4a 7efab414 -- ConLeche/Kernel/Inductives
    ConLeche/Kernel/CheckDecl.lean`, comment lines only]. Every S1 citation therefore holds
    at `7efab414` too. The Core change between the two snapshots (`8afe1815c`, cheap
    projections) changes no inductive verdict (§3).
- **IxCK.** `/home/sam/repos/forks/ix-e2e-soundness` at `f92ec802`.
  - The native route is in `IxCK/Kernel/Inductives/`, not in `Checker/` as the brief says:
    `NI` = `NativeInstall.lean`, `NP` = `NativeParts.lean`, `SI` = `SumInstall.lean`,
    `SP` = `SumParts.lean`, `StI` = `StructInstall.lean`, `StP` = `StructParts.lean`,
    `MO` = `Modeled.lean`.
  - Every IxCK line marked **[read†]** was read by a sub-agent I briefed, not re-read by me.
    The sub-agent's notes are in the scratchpad (`r30/ixck-native.md`, `r30/canon-order.md`,
    `r30/upstream-later.md`).
  - I re-read myself: `IxCK/Ixon/Types.lean:101-154`, `Ix/CompileM.lean:1393-1432, 440-461,
    2708-2716` and `Ix/CompileDriver.lean:94-99`.

Tags: **[read]** with file:line, **[measured]** with the command, **[estimate]** for
inference. Line counts of executed code are by an awk pass that drops comments, blank lines
and theorem blocks [measured; the script is in this session's log].

---

## 0. Correction to R28 B1, which changes Q4

The Lean-to-Ixon compiler that ships keeps Lean's order.
- **Members.** `sourceMembers` orders a block by Lean's `all`: "the order of a block is the
  source's, as the order of an inductive's constructors is, and α-equal members are never
  merged" [read `Ix/CompileM.lean:1415-1431`]. `CompileDriver` compiles in that order
  [read `Ix/CompileDriver.lean:96-98`].
- **Rewritten blocks.** The compiler's list of rewritten blocks "is always empty: the
  compiler compiles every block as given" [read `Ix/CompileM.lean:2713-2714`].
- **Recursors.** Recursors are compiled verbatim from Lean's `RecursorVal`, laid out by
  `recursorFamilyPosition`: `T_i.rec` at position i, and `T_0.rec_N` at `all.size+N-1`
  [read `Ix/CompileM.lean:1395-1413`].
- **Where R28's citations come from.** They are the Ix *frontend* for Ix source
  (`Ix/Frontend/CanonBlock.lean`), and the legacy-artifact tolerance classes in
  `Ix/KernelFidelity/Reader.lean:793-826`, which apply only to records carrying
  `Named.original`. No code in `Ix/` sets that field [read†].

So for Lean-derived input (P1), the order of members, constructors, motives, minors, rules
and auxiliary recursors is Lean's own. The one thing the compiler rewrites is levels: every
stored level goes through `canonUniv` [read `Ix/CompileM.lean:440-461`]. Two other producers
exist:
- **P2, the Ix frontend.** Canonical order, its own recursors, no nesting.
- **P3, legacy Rust/aux_gen artifacts.**

§4 treats all three.

---

## 1. What `G` must contain

`G` is the set of executed checks that make "ported S1 installer + `G`" never more
permissive than Lean v4.34.1, apart from the named divergences in §1.2. Each entry gives
what it checks, where it runs, rough executed size [estimate], and whether it can reject
honest input.

### 1.1 Checks

**G1. Record-field pins.**
- **What.** Pin every content field of the Ixon records, since S1 reads none of them:
  - Inductive: `params`, `indices`, `isUnsafe = false`.
  - Constructor: `cidx` equals its position; `params = nP`; `fields` equals the syntactic Π
    count minus nP; `isUnsafe = false`.
  - Recursor: `params`; `indices` of its class; `motives = k + |A_L|`; `minors` equals the
    number of constructors over members and auxiliaries; `lvls ∈ {n, n+1}`, matching the
    elimination level of G5; `k` equals Lean's K rule (IC:594-616: one type *counting
    auxiliaries*, result level normalizes to zero, one constructor, zero fields);
    `isUnsafe = false`; one rule per constructor of its class, each with `fields` equal to
    that constructor's field count.
  - The Ixon field list is [read `IxCK/Ixon/Types.lean:101-154`].
  - Upstream does these pins in its frontend (`445b9cf4a:ConLeche/Frontend/ExportC.lean:
    310-360`), skips them at nested blocks, and its kernel installer reads none of them.
  - The k bit on the stored rules of an auxiliary recursor over a K container (`Eq`) must be
    false. S1 derives it from the container (`S1/../CoreDefs.lean:778`, `RecCheck.lean:
    592-597`) [read†]; Lean's is false.
- **Where.** Syntactic, before the installer, except that `motives`/`minors` need `A_L` (G3)
  and `lvls`/`k` need G5's verdict, so the last part runs after the constructor stage.
- **Size.** About 60-90 lines.
- **Honest rejects.** None for P1. P2 rejects: the frontend's K rule adds `numIndices > 0`
  (`Ix/Frontend/AuxDecls.lean:518-520`) [read†], so a `True`-like Ix-source predicate carries
  `k = false` where Lean's rule says true. Fix P2 before shipping G1.

**G2. Lean's uniform-occurrence check, on the raw stored constructor type.**
- **What.** IC:134-164 (called at IC:1248): every occurrence of a member is `T.{lps} p⃗`,
  syntactically, before any whnf. Over-application is allowed.
- **Why upstream's own check is not enough.** S1 runs it (`nestUniform`,
  `S1/Positivity.lean:1555-1569`), but on the *stored* constructor, the ζ-reduct with lets
  inlined (`S1/Positivity.lean:1537-1541`). That accepts `uh_let_erase_type` and
  `uh_let_erase_value` (official 1, S1 0) [read `445b9cf4a:tests/e2e-expected.txt:2729-
  2733`]. IxCK's native route has no such check at all (§2, row 2.10).
- **Where.** Before the installer, on the record bytes with lets intact.
- **Size.** About 40 lines.
- **Honest rejects.** None.

**G3. Lean's auxiliary list `A_L`, compared with the input's classes.**
- **What.** Run Lean's `elim_nested_inductive_fn` (IC:1023-1178) over the stored members and
  constructors in stored order:
  - pre-order `replace` (no descent into a replaced occurrence);
  - throw when a container's parameter arguments have loose bound variables and mention the
    block (IC:1052-1053);
  - copy every member of the container's `all`, in the container's order (IC:1100-1127);
  - deduplicate keys `I.{us} Ds` by structural equality after `replace_params`
    (IC:1081-1091).
- **Then** require the input recursor family's classes, the motive keys after the k
  members, to be **equal as a list** to `A_L` (P1). The fallback "a duplicate-free
  permutation of `A_L`" is discussed in §4.
- **What this replaces in S1.** S1 takes its classes from the stream's motives (`classRead`,
  `S1/ClassRead.lean:130-140`). Its only test on them is that an outside class is a valid
  auxiliary type ("some parameter names a member", syntactically: `S1/RecCheck.lean:423-426`)
  in the block's universe (`:433-435`). So S1 accepts a class set that is a strict subset or
  superset of Lean's (§2, cases C4-C7).
- **Reuse.** IxCK already has the worklist (`nestedScan`/`nestedWalk`/`addAuxMembers`,
  `IxCK/Kernel/Frontend/InModel/Nested.lean:699-780`). It mirrors Lean's traversal order
  [read†]. Today it compares only as a set (`nestedAuxOk`, `:785-800`) [read†].
- **Where.** Before the installer, but after the members' formers are installed, because the
  container's `all` and constructors are read from the environment.
- **Size.** About 150-250 lines, most of it existing.
- **Honest rejects.** Two hazards, both by reading:
  1. Levels the walk builds by substitution must be put through `canonUniv` (or compared by
     Géran equivalence) before deduplicating and comparing. IxCK's `instantiateLevelParams`
     does not simplify (`IxCK/Kernel/Level.lean:95-104`) [read†].
  2. Two keys Lean keeps distinct (`C.{max u v} T` and `C.{max v u} T`) become identical
     after `canonUniv`. The input then has two equal motive carriers where the Ixon walk
     derives one. **Decline** there, and name the divergence; do not reject.

**G4. Every recursive field calls the class Lean's encoding gives it.**
- **What.** For each field whose walked type lands at a member or an auxiliary, the target
  class is the one Lean's `is_rec_argument` finds on the *auxiliary-rewritten* constructor
  (IC:426-433 after IC:1170). It is not the class the stream's inductive hypothesis names.
- **Why.** S1 reads the target off the stream's minor-premise types (`classReadMinor`,
  `S1/ClassRead.lean:83-105`). It accepts any class that matches the field "per component
  up to defeq" (`targetK53` → `targetClassMatch`, `S1/RecCheck.lean:335-340, 538-556`). That
  is the `corner_recpos_merge_defeq` / `corner_nestind_k53_callee_bad` superset.
- **Recommended form.** Give the generator Lean's targets from G3's rewritten constructors,
  rather than the stream's. G6 then catches every mismatch, and G4 needs no comparison of its
  own.
- **Where.** Inside the installer, replacing the target read in `classFieldsOf`
  (`S1/GenRec.lean:242-254`).
- **Size.** About 50 lines.
- **Honest rejects.** None.

**G5. The elimination level is Lean's, in both directions.**
- **What.** Compute `elim_only_at_universe_zero` exactly (IC:522-577), with k counted as
  `members + |A_L|`:
  - if the syntactic `is_not_zero(resSort)` holds (LV:160-171), the eliminator is large;
  - otherwise, with more than one type including auxiliaries, or two or more constructors,
    it is small;
  - otherwise, with one constructor, it is large iff every field is a proposition or occurs
    in the result's arguments. This applies **whenever the sort may be zero**, not only when
    it is definitely zero.
- **Then** require the stream's choice (a fresh level parameter in front) to equal the
  computed one.
- **Why S1 misses it.** S1 applies the per-field rule only when `isProp` holds
  (`S1/SumInstall.lean:92-98`). Its guard `blockLargeElimAllowed` (`S1/BlockRec.lean:82-84`)
  lets one constructor through at any possibly-zero sort, so the `Foo (α : Sort u) : Sort u`
  large eliminator is accepted. That superset is intended upstream
  (`445b9cf4a:DESIGN.md:79434-79440`).
- **Why the reverse direction is needed.** S1 and IxCK never check that a *small* recursor
  should have been large (`inductive B | t | f` with `motive : B → Prop`) [read† NP:604-611].
  It is sound, but it diverges.
- **Where.** Inside the installer, after the constructor stage, which already infers every
  field's sort (`checkStructFieldSortsI`, `S1/SumInstall.lean:85-100`).
- **Size.** About 40 lines.
- **Honest rejects.** None for P1. P2 uses its own unverified `elimIntoAnySort`
  (`Ix/Frontend/AuxDecls.lean:455-468`) [read†]: check it against Lean's rule.

**G6. Generated recursors equal the input's syntactically; the generated ones are installed.**
- **What.** Replace the `isDefEq` comparison of recursor types (`S1/GenRec.lean:404`) by
  syntactic equality, modulo binder modes (`Expr.resetMeta`). Add the rule comparison S1 does
  not have: S1 never reads the stream's rules (`S1/GenRec.lean:13-16`, `BlockTail.lean:
  134-136`).
  - Level positions are compared after `canonUniv`, or by IxCK's Géran equivalence (§4.5).
  - Keep installing the generated records, as S1 does.
  - Any comparison by defeq would have to run at the rule-less environment (the upstream
    #645 lesson, §3); syntactic comparison avoids the question.
- **Generator requirements.** The generator must reproduce Lean's binder domains exactly
  (IC:225-227, 264-283, 637-648, 667-717):
  - `consume_type_annotations` on parameters, indices and fields. That means recognising
    `optParam`, `autoParam`, `outParam` and `semiOutParam` by pinned address.
  - whnf between the former's binders, none between a constructor's fields, and
    `whnf(infer_type)` with whnf between binders for each inductive hypothesis's telescope.
  - S1 builds the hypotheses' telescopes from its positivity walk's normal form
    (`ClassCtor.tyN`, `S1/GenRec.lean:68-81, 135-141`). That is whnf at every Π, which Lean
    does too (IC:693-699). Its minor-premise fields, however, come from the declared type
    `tyD` without stripping the four annotation gadgets.
- **Where.** Inside the installer, after `genRecCheck`.
- **Size.** About 80 lines of comparison, plus 50-100 lines of generator changes.
- **Honest rejects.** **This is the highest risk in G.** Any difference between the
  generator and Lean's `mk_rec_infos` (annotations, whnf placement, level spelling) rejects
  honest input. The native route side-steps this today by comparing types by `isDefEq` and
  rule prefixes against the stream's own type (`NP:410-445`) [read†]. Run G6 in report-only
  mode on Init, Std and the nested corpus before enforcing it.

**G7. Exactly one recursor per class, in motive order.**
- **What.** The input family has `k + |A_L|` recursors, recursor j at class j, which is the
  `recursorFamilyPosition` layout.
- **Why.** It closes `corner_recpos_split_copy` (an extra copy) and
  `corner_recpos_mutual_missing_unreached` / `corner_recpos_missing_unreached` (an omitted
  auxiliary recursor nothing calls), which S1 accepts. Renaming (`corner_recpos_perm_names`)
  is moot in Ixon: names are metadata [read†].
- **Note.** Lean's *replay* accepts omitted auxiliary recursors (official 0,
  `445b9cf4a:tests/e2e-expected.txt:2601-2603`), so G7 is stricter than replay. That is
  allowed.
- **Where.** In the pass, with G3.
- **Size.** About 20 lines.
- **Honest rejects.** None for P1, which compiles every `rec_N` Lean declared [estimate: Lean
  always declares all of them].

**G8. Containers reached only by reduction, and erased syntactic containers.**
- G3 and G7 together close both:
  - A container that appears only after whnf (`FL T`, `FL α := List α`; D1,
    `corner_nestpos_redex_free`) is not in `A_L`. Its class is then an extra class, rejected
    by G3. Without the class, S1 already rejects it (GENREC, `corner_nestpos_redex_bad`).
  - A syntactic container that whnf erases (`(fun _ => T) (Option T)`, R28 M3) is in `A_L`.
    A one-motive family is then rejected by G3.
- Listed separately only because the *IxCK native route* also needs it (§2.11). No extra
  code beyond G3 and G7, provided the native route is deleted or routed through G3.

### 1.2 Named divergences: no check proposed (list them in `docs/claims.md`)

- **N1. Level comparison.** Field universe bounds and result-sort agreement use a complete
  `Level.leq` / `isEquiv` (S1; IxCK's `Level.lean:1251`, Géran). Lean's `is_geq` (LV:523-544)
  and `is_equivalent` are incomplete, so the composite is wider. This is already a recorded
  IxCK divergence (PLAN.md:856-857, R28 §6).
- **N2. D3, the typing of Lean's auxiliary declaration.** Lean keys auxiliary types
  structurally and *type-checks the auxiliary constructors* (IC:456-497 run on the auxiliary
  declaration, IC:1252). Two defeq but syntactically different spellings
  (`List R` / `List ((fun x => x) R)`) can make an auxiliary constructor ill-typed, so Lean
  rejects (`corner_checkdel_d_anc{,_nocall}_bad`, official 1, S1 0;
  `445b9cf4a:DESIGN.md:79463-79471`).
  - With G3, the input must then carry both classes, and S1 accepts that.
  - To close it exactly, G must build Lean's auxiliary declaration and type-check its
    constructors [estimate: 200-300 more lines].
  - No honest producer emits such a block, because Lean rejected it.
  - Recommend naming it.
- **N3. `_nested` names.** Lean rejects declarations using the `_nested` prefix (IC:1222-1233),
  and auxiliary-name clashes (`nested_aux_clash`). Ixon content has no names [read
  `IxCK/Ixon/Types.lean:101-154`], so this is not applicable.
- **N4. Levels collapsed by `canonUniv`** (G3 hazard 2): decline.
- **N5. Lean's defensive `check_recursors`** (IC:829-866, re-check IC:1325-1347). Not needed
  when generated terms are installed and G6 is syntactic [estimate].
- **N6. Stricter, fail-closed.** These are listed for completeness: they are allowed, not
  divergences to name.
  - Constructor parameter-domain mismatch declines instead of rejecting (S1:
    `StructInstall.lean:48-49`; IxCK: `StI:52-53` [read†]).
  - `.proj` on an indexed one-constructor family declines (§5).
  - η is withheld from `Prop` structures; this is verdict-neutral (§5).

---

## 2. Q1: Lean's checks, S1, IxCK native, and `G`

"Wider" means it accepts what Lean rejects. "Stricter" means it rejects or declines what Lean
accepts.

| # | Lean v4.34.1 check | S1 (upstream) | IxCK native today | `G` adds |
|---|---|---|---|---|
| 2.1 | Former well-typed, no fvar/mvar, name checks (IC:259-262) | `checkConstantVal` (`S1/BlockInstall.lean:111`) — same | `SI:104` [read†] — same | — |
| 2.2 | Telescope with whnf before each binder and at the end; nparams match; result is a sort (IC:264-288) | `checkSumTele`/`whnfTelescope` (`S1/SumInstall.lean:42-73`); declared nP pinned (`S1/CheckDecl:191`) — same | `SI:52-67, 86-93, 108`; `NP:517-523` [read†] — same | — |
| 2.3 | Parameter domains defeq across members (IC:273) | `checkBlockAgree`/`checkBlockDomsAt` reject (`S1/BlockInstall.lean:134-164`) — same | one former only (`NP:570-574`) [read†] | — |
| 2.4 | Result levels equivalent across members (IC:293) | `Level.isEquiv` (`S1/BlockInstall.lean:162`) — wider on levels only (N1) | n/a | N1 |
| 2.5 | Duplicate constructor names (IC:462) | `S1/BlockTail.lean:145-146` — same | `NI:625` [read†] — same | — |
| 2.6 | Constructor well-typed with the formers in env (IC:469) | `checkSumCtor` at env₁ (`S1/SumInstall.lean:117`, `BlockTail.lean:66`) — same | `SI:221` [read†] — same | — |
| 2.7 | Constructor parameter domains defeq to the block's (IC:473) | `checkStructDomsAt` (`S1/SumInstall.lean:131`); mismatch **declines** — stricter | `SI:236` → `StI:52-53` declines [read†] — stricter | — |
| 2.8 | `is_valid_ind_app` on the result: head member at the block's levels, parameters exact, no member in indices (IC:381-400, 493) | `structCtorResidOk` + residual + index checks (`S1/SumInstall.lean:125-144`); result indices hole-free (`S1/Positivity.lean:1254-1257`) — same | `SI:230-249` [read†] — same | — |
| 2.9 | Field universe ≤ result level unless the result normalizes to zero (IC:478-485) | `Level.leq` unless `isProp` (`S1/SumInstall.lean:92-94`), plus the same bound on the positivity normal form (`S1/BlockInstall.lean:239-250`) — wider by N1 only | `SI:128-132`, semantic `leq` [read†] — wider by N1 | N1 |
| 2.10 | `check_uniform_ind_occs`, syntactic, before everything (IC:134-164, 1248) | `nestUniform` on the **ζ-reduced** stored type (`S1/Positivity.lean:1537-1569`) — wider on `let`s | **absent** [read†]: `(fun _ => Nat) (T Nat)` in `T α` accepted — wider | **G2** |
| 2.11 | Nested occurrences found **syntactically before whnf** (`replace_all_nested`, IC:1134-1136, 1170); loose-bvar parameters throw (IC:1052) | containers found **after whnf** (`nestPos`/`nestCont`, `S1/Positivity.lean:1415-1496`); classes from the stream (`S1/GenRec.lean:524-536`) — wider (D1; erased containers) | no nested scan; whnf first (`SI:165-174, 194-204`; `NI:548-556`) [read†]; accepts R28 M3 with one motive — wider | **G3, G7** |
| 2.12 | Auxiliary types: the whole container group copied; each auxiliary checked as a member (positivity, universes, same sort) (IC:1100-1127, then IC:456-497 on the auxiliary declaration) | frame walks the whole `IndCaps.all` (N2-eager, `S1/Positivity.lean:1290-1351`); N2/N3 index and sort checks (`:1124-1158`); outside class in another universe rejected (`S1/RecCheck.lean:433-435`) — same, except D3 (N2) | n/a (declines nested, `NI:554`) [read†] | N2 |
| 2.13 | Auxiliary keys deduplicated **structurally** (IC:1087) | classes matched per component **up to defeq**, levels up to equivalence (`S1/RecCheck.lean:315-340`) — wider (D3, merge_defeq) | n/a | **G3, G4** |
| 2.14 | Positivity: whnf; Π domain free of the block; valid application, else "non valid" (IC:436-452) | `nestPos` (`S1/Positivity.lean:1453-1496`) — same on the rewritten form, except D1 (row 2.11) | `normPosDom` + classification (`SI:161-174`, `NP:83-116`); a recursive field used later declines (`NP:140`) [read†] — same / stricter | via G3 |
| 2.15 | `is_rec`: syntactic over binder domains of the auxiliary-rewritten constructors (IC:308-329, 361) | `blockRawRec`, syntactic over the declared domains (`S1/BlockInstall.lean:101-102`) — same [estimate: a nested occurrence mentions the member syntactically either way] | **from whnf'd kinds** (`NI:103-104, 641-647`) [read†]: `mk : (fun _ : Type => Nat) S → S` gets η — wider | port S1's rule |
| 2.16 | Large elimination: `elim_only_at_universe_zero` (IC:522-577) with k counting auxiliaries | `blockLargeElimAllowed` (`S1/BlockRec.lean:82-84`) + per-field rule only if `isProp` (`S1/SumInstall.lean:95-98`); `large` read off the stream (`S1/BlockParts.lean:433-439`); nested bit from walked kinds or auxiliary recursors (`S1/RecCheck.lean:604-605`) — wider (`Foo`; erased nesting at `Prop`) | `isProp := isZero` (`NP:594`); guard 2+ constructors (`NI:589`); per-field rule only if `isProp` (`SI:133-136`) [read†] — wider (`Foo`, E1 item 9 confirmed); small-for-large unchecked | **G5** |
| 2.17 | K flag (IC:594-616), stored on the recursor | `ruleK` on caps (`S1/BlockInstall.lean:76`); the stream's k is checked only by upstream's frontend, and not at nested blocks (`ExportC.lean:310-360`); auxiliary rules over `Eq` get K (`S1/../CoreDefs.lean:778`) [read†] — wider | computed (`NI:97`); `Recursor.k` in Ixon is not compared [read† + `Types.lean:107`] — fidelity gap | **G1** |
| 2.18 | Motive/minor/parameter/index counts; level parameters `u :: lps` (IC:720-732, 816) | rule prefix and major index pinned (`S1/GenRec.lean:399-401`); level parameters (`S1/BlockParts.lean:330-333`); counts in the frontend only | rule prefix, major index, rule constructor/field counts (`NP:537-549`), level parameters (`NP:558-560`) [read†]; Ixon `motives`/`minors`/`indices` unread | **G1** |
| 2.19 | Recursor **types** generated (IC:795-819); replay compares structurally | generated, compared by **`isDefEq`** (`S1/GenRec.lean:404`), generated installed — wider (`mutual_rec_motive_redex`) | generated (`NI:490`), compared by `isDefEq` (`NI:498`), generated installed (`NI:500`) [read†] — wider | **G6** |
| 2.20 | Recursor **rules** generated (IC:748-792) | generated and installed; **the stream's never read** (`S1/GenRec.lean:13-16`) — wider (`genrec_rules_garbage*`, `mutual_rec_*`, `corner_rec_*`, `ind_rule_binder_bad`: official 1, S1 0) | generated; stream bodies compared syntactically (`NP:469-474`), generated installed (`NI:616-618`) [read†] — same | **G6** |
| 2.21 | Recursors: one per member plus one per auxiliary (IC:1190-1216, 1290-1314) | name sets as sets (`S1/RecCheck.lean:488-518`); classes from motives; extra or omitted unreached auxiliary accepted — wider | n/a (one recursor) | **G7** |
| 2.22 | Ill-typed auxiliary constructor rejected (IC:469 on the auxiliary declaration; IC:1319-1324 types `I Ds`) | `I Ds` typed (`S1/Positivity.lean:1345`; `RecCheck.lean:471-476`); auxiliary constructors typed per frame at the holes (`:1236-1237`) — same except D3 | n/a | N2 |
| 2.23 | Structure-like / projection: `infer_proj` (TC:247-292: one constructor, indices allowed, Prop guard) | table at one constructor and nIdx = 0 (`S1/BlockTail.lean:111-123`) — stricter on indexed | table at one constructor and nIdx = 0 (`NI:513-521`) [read†] — stricter | — (§5) |
| 2.24 | η and unit-like via `is_non_rec_structure` (IC:28-33; TC:889-905, 1159-1170) | `blockCapsAt` (`S1/BlockInstall.lean:67-81`): η adds `!isProp`, neutral | same rule but with the whnf'd `is_rec` (row 2.15) — wider | — |

---

## 3. Q2: everything S1 or IxCK accepts beyond Lean, case by case

"Sound" means the installed environment still has a model (by upstream's theorem, or by the
argument cited). Every case here is a fidelity break under PLAN rule 4. "Problem" marks a case
that is also more than wider: liveness, or the accepted record says something false.

| Case | Who accepts | Verdict | Executed check that rejects it |
|---|---|---|---|
| **C1** `Foo (α : Sort u) : Sort u \| mk : α → Foo α`, large `Foo.rec` | S1 (`DESIGN.md:79434-79440`, intended); IxCK native (E1 item 9, confirmed by running; `NP:594`, `SI:133-136`) | sound-but-wider. At u = 0 the field bound forces every field into `Prop`, so the eliminator is Lean's subsingleton case (E1-experiments.md:316-325) | **G5**: when `!is_not_zero(resSort)` and there is one constructor, require every field's sort to normalize to zero or the field to be in the result's arguments (IC:552-575); otherwise the stream's recursor must have no fresh level parameter |
| **C2** Self-referential rules (`fun m r b o => MColor.rec m r b o MColor.r`) | IxCK **modeled** route (E1 item 10, confirmed: accepts, then `verify` loops); not S1 (it installs generated rules); upstream between #431 and #645 | **problem**: ι never terminates on a use (6.5 min, no answer), and the accepted record's ι equation is a tautology. Sound in the model, since nothing proves `False` | **G6**: each stream rule `==` the generated rule (modulo `pw`), with the generated rule installed. Upstream's eventual fix compares at the rule-less environment (#645, §3) |
| **C3** Recursor type equal only up to defeq (`mutual_rec_motive_redex`; IxCK `NI:498`) | S1 (`GenRec.lean:404`); IxCK native and modeled (E1 item 11; the modeled run is unconfirmed) | sound-but-wider for the kernel, since the generated type is installed. A fidelity problem for "accept means fidelity": the hashed record differs from what is installed | **G6**: syntactic type equality, replacing `isDefEq` at `S1/GenRec.lean:404` and `NI:498` |
| **C4** R28 M3: `T \| mk : (fun _ => T) (Option T) → T` with a one-motive family | IxCK native (`SI:165-174`, `NI:548-556`) [read†]; S1 too (no field reaches the erased class, so nothing asks for it; the analogue `corner_recpos_mutual_missing_unreached` is 0) | sound-but-wider | **G3**: `A_L = [Option T]` from the syntactic scan, so the input's classes must be `[T, Option T]`; plus **G7**. On the native route the same scan must decline or reject |
| **C5** D1: container only after reduction (`FL T`, `FL α := List α`) with the class carried | S1 (`corner_nestpos_redex_free`; `DESIGN.md:79443-79456`) | sound-but-wider | **G3**: `List T ∉ A_L = []`, so the extra class is rejected |
| **C6** Stream's recursor family: renamed (`perm_names`), extra copy (`split_copy`), omitted unreached auxiliary (`*_missing_unreached`) | S1 (`e2e-expected.txt:2597-2618`) | sound-but-wider; renaming is moot in Ixon | **G7** (count and position), **G3** (classes = `A_L`) |
| **C7** Coarser identification: a call redirected to a defeq class (`corner_recpos_merge_defeq`, `k53_callee_bad`) | S1 (`RecCheck.lean:315-340`) | sound-but-wider | **G4** (Lean's targets from the rewritten constructor), then **G6** |
| **C8** D3: occurrences equal only up to reduction, with both classes carried | S1 (`corner_checkdel_d_anc{,_nocall}_bad`) | sound-but-wider; no honest producer | named divergence **N2**, or G builds and types Lean's auxiliary declaration |
| **C9** Non-uniform occurrence under a redex: `T (α) \| mk : (fun _ => Nat) (T Nat) → T α` | IxCK native [read†] | sound-but-wider [estimate: the whnf'd type is uniform] | **G2** |
| **C10** Non-uniform occurrence only inside a `let` (`uh_let_erase_type/_value`) | S1 (`Positivity.lean:1537-1541`) | sound (the model reads the stored type) | **G2** on the raw record |
| **C11** η where Lean's `is_rec` is true: `S \| mk : (fun _ : Type => Nat) S → S` | IxCK native (`NI:103-104`) [read†] | sound-but-wider [estimate]; `s = S.mk s.1 := rfl` accepted | take `is_rec` syntactically from the raw domains, as `S1/BlockInstall.lean:101-102` does |
| **C12** Small eliminator where Lean's is large (`inductive B \| t \| f`, `motive : B → Prop`) | S1 and IxCK (stream chooses) | sound (weaker) | **G5**, reverse direction |
| **C13** Erased nesting at `Prop`: `P : Prop \| mk : (fun _ => True) (And P P) → P` with a large recursor | S1 (nested bit from walked kinds, `RecCheck.lean:604-605`) [estimate: by reading, not a fixture] | sound (one proof field, so P is a subsingleton) | **G5** with k = 1 + \|A_L\| = 2, which makes it small (IC:529-531) |
| **C14** K bit on an auxiliary recursor over `Eq` | S1 (`CoreDefs.lean:778`) [read†] | sound-but-wider | **G1** (aux k = false); install-side one-liner |
| **C15** Stream `k`/counts wrong (`ind_rec_k_bad`-like) at a nested block | S1 kernel (counts only in its frontend, skipped at nested) | Ixon: an unread content field is a fidelity gap | **G1** |
| **C16** Field universe or result sort accepted by complete level comparison | S1, IxCK | sound | named **N1** |
| **C17** `And` name-keyed η rescue (`and_rec_opaque`: official 1, S1 0) | S1 Core, not the installer [read†] | sound | not installer scope; exclude it from any Core port |

The already-confirmed IxCK cases asked for: C1 (G5), C2 (G6), C3 (G6), C4 (G3 + G7).

---

## 4. Q3: upstream changes after S1

The full per-commit triage (121 path-filtered non-merge commits, 107 of which change code) is
in `r30/upstream-later.md`. Summary [read† diffs; spot-checked by me against the S1 bodies
above]:

| Change | Executed effect | Class | Port from S1 needs it? |
|---|---|---|---|
| #443 `d260c8fbe` | `Positivity.lean` only, 8 lines: `familyKeyChecks` types the key against **every** group mate, not just the head. 16 other files are proofs and docs | **proof fix**: a vacuity route over post-S1 `familyTelescope`/`FormerRuns` failed. S1 accepts nothing extra: formers are stored syntactically (`S1/SumInstall.lean:71`), the head key is typed (`S1/Positivity.lean:1345`), and mates' parameters are defeq (`S1/BlockInstall.lean:150-161`). Commit says "verdicts unchanged" | no; optional defence in depth |
| #630 `d8e260a69`, `cbb835281`, `3617f0530`, `37f20a405` | feature flags (lean4#16595). One verdict change, `ind_flags_nest_impred_proj_bad` (arena 091): an impredicative block nested through a container with projections, flagged | fidelity-wider, **flag regime only**; v4.34.1 has no flags | no. G must treat any flag field as malformed (Ixon has none: `Types.lean:146-152`) |
| #645 `7ffb11189` (merge `45f6fadd0`) | stream rules compared at the **rule-less** environment instead of the one holding the generated rules, where ι made `Color.rec … Color.r` defeq to `r` | fidelity-stricter plus liveness, of a bug introduced **after** S1 (#431 `a2c1c2365`, when stream rules began to be installed) | not the code; the principle is G6's |
| #386 `09eedfe83` | stream rules compared with generated ones post-install; 13 fixtures 0→1 (`genrec_rules_garbage*`, `mutual_rec_*`, `corner_rec_*`) | fidelity-stricter | yes, as **G6** |
| #431 `8b78b0be1` | stored rule compared whole (`ind_rule_binder_bad` 0→1) | fidelity-stricter | yes, as **G6** |
| `b863c500f` (#342, annotation pass deleted) | uniformity read on the declared type (`uh_let_erase_*` 0→1) | fidelity-stricter | yes, as **G2** |
| #640 | `all` lists checked (`ind_rec_all_bad` etc.) | frontend fidelity | n/a in Ixon (no `all` in content); pin the Muts layout instead (G1, G7) |
| `3918af592` | auxiliary recursor K bit false | fidelity-stricter | yes (C14, G1) |
| #669 `f04a8a52e`, #658, #656/#657/#662, #515 | widenings toward lean4 **master** | wider than v4.34.1 | **do not port** |
| `8afe1815c` (in `7efab414`) | `cheap_proj`, `is_def_eq_core` order; only `proj_cheap_struct`/`proj_lazy_struct` 3→0 | termination fidelity | optional (the R25 port) |

No later commit records an unsound acceptance by S1's route. Searches of messages and
DESIGN.md for unsound/vacuous/False/counterexample found only proof and model items and
non-inductive issues [read†; consistent with D12 §5(e) and R26 §4].

---

## 5. Q4: canonical order, merged members, auxiliary motives, levels

**4.1 Member order.**
- Generate in the stored Muts order. Motive i < k is member i, and minors are the members'
  constructors concatenated in member order (IC:662-716).
- Recursor j of the recursor block is the recursor of motive j. That is the P1 layout of
  `recursorFamilyPosition` [read `Ix/CompileM.lean:1395-1413`].
- Do not recompute Lean's source order. It is not in content, since names are metadata
  [read†], and every permutation of a mutual block is a declaration Lean accepts with a
  different address. S1 already works this way: members are taken in block order, and
  constructors must be grouped by member in member order (`S1/RecCheck.lean:512-517`).

**4.2 Constructor order.**
- Stored order. Rule j is constructor j of its class by position; an Ixon rule has no
  constructor reference (`IxCK/Ixon/Types.lean:101-104`).
- P2's skeleton sort (`CanonBlock.lean:351-361`) needs nothing extra.

**4.3 Merged or identical members.**
- P1 never merges [read `CompileM.lean:1420`]. Alias fibers share whole blocks and need
  nothing.
- A P3 α-collapsed block is checked as the smaller block it is, with one motive per stored
  member.
- Treat every stored member as distinct. Lean's "k > 1" rules (Prop-only elimination, no K)
  use the **stored** k plus `|A_L|`. Ixon cannot tell that a single member was once two.

**4.4 Auxiliary motives.**
- Derive `A_L` by Lean's worklist over stored members and constructors in stored order (G3;
  IxCK `nestedWalk`). For P1, compare **as a list**: the input's motives k.. equal `A_L` in
  order, and `T_0.rec_N` is auxiliary N.
- R28's "out of order" observation (`Nested.lean:878-899`) cannot come from P1, which copies
  Lean's recursor [estimate, from `canon-order.md` §3]. It is most likely P3 aux_gen output.
- Before enforcing list equality, run D11's queued C3 scan (worklist order against motive
  order) on Init, Std and Mathlib.
- If P3 artifacts must stay accepted, use the fallback: accept a duplicate-free permutation
  of `A_L`, then generate in the input's motive order. That is sound, the comparison stays
  syntactic, and it is not more permissive than Lean, because a permuted family describes
  the same declaration.
- On G3 hazard 2 (duplicate carriers after `canonUniv`), decline.

**4.5 Levels (R28 must-fix 2).**
- The compiler stores `Ixon.canonUniv` (`CanonUniv.linearize ∘ CanonUniv.normalize`,
  `Ix/IxonUniv.lean:392`) of every level, via `compileAndInternUnivCanon` [read
  `Ix/CompileM.lean:444-461`]. **Not `reduceUniv`**: that is only CanonBlock's comparison
  oracle [read†].
- IxCK has no copy of `canonUniv`. Its `Level.simplify` is a different normal form [read†].
- Levels copied from stored records come out equal by construction: constructor field
  types, `T.{lps}`, the motive's `Sort u`. In kernel coordinates, the motive universe is
  var 0 in Ixon and kernel parameter `n` in IxCK (`Reader.lean:561-562`) [read†].
- Levels the generator builds **by substitution** must be canonicalised before comparison:
  container types and constructors at `C.{us}` in auxiliary motives, minors and rules, and
  `instantiate_lparams` at IC:1106, 1121. Lean's own `instantiate_lparams` simplifies with
  `mk_max`/`mk_imax` (LV, per `canon-order.md` §3), and the compiler then applies
  `canonUniv`. S1 already hit the analogue (`corner_keynamed_*`: "`Level.subst` does not
  [simplify]") and fixed it with equivalence, not equality
  (`445b9cf4a:tests/e2e-expected.txt:2577-2592`).
- Two options:
  - **(a)** Move one copy of `canonUniv` into IxCK. `Ix.CompileM` then imports it (one copy,
    one decision). It joins the TCB and IxCC's pinned closure. It is also slightly incomplete
    (`IxonUniv.lean:30-33`: 3 of 3.25 M Mathlib entries).
  - **(b)** Compare expression structure syntactically and level *leaves* by IxCK's Géran
    equivalence (`LevelGeran.lean:137`).
  - **Recommendation: (b).** It needs no new TCB function, survives `canonUniv`'s
    incompleteness, and the semantic level comparison is already divergence N1.
- **Compiler functions involved:** `sourceMembers`, `recursorFamilyPosition`,
  `compileAndInternUnivCanon` / `canonUnivCached` (`Ix/CompileM.lean`), `Ixon.canonUniv`
  (`Ix/IxonUniv.lean:392`); and, for P2 only, `canonicalizeInductiveBlock`,
  `sortInductiveCtors`, `generateBlockRecursor` (`Ix/Frontend/CanonBlock.lean`,
  `AuxDecls.lean`) [read† except the first three].

**4.6 Binder data.**
- Names and binder info are not in content (`IxCK/Ixon/Types.lean:40-56`) [read†]. Binder
  modes (`pw`) are, so compare modulo `resetMeta`, as `nativeRulesOk` does.
- mdata is metadata. Edge case: `mdata (optParam …)` blocks Lean's
  `consume_type_annotations` but compiles to a bare `optParam` [estimate; rare].

---

## 6. Q5: projections and η on the uniform route

**S1 [read].**
- **Projection tables.** `checkBlockTables` installs one at **every member with one
  constructor and no index**: mutual, recursive and nested members included, and `isRec` is
  not consulted (`S1/BlockTail.lean:108-123`). The table stores the field bodies off the
  annotated constructor and per-field guard levels (`S1/StructInstall.lean:64-85`).
  - Guard level = the field's sort joined with the sorts of earlier fields a later field
    depends on (`structProjGuards`, `S1/StructParts.lean:404-411`).
  - The `T.proj.<n>` / table names must be free (`:81-84`).
- **`.proj` typing.** `.proj` is typed by the table entry. When the entry's structure sort is
  definitely `Prop`, the guard level must instantiate to `Prop`; otherwise the projection is
  rejected (`445b9cf4a:ConLeche/Kernel/Core.lean:1249-1279`). With no table, the projection
  **declines** (`:1280-1282`).
- **Capabilities.** `blockCapsAt` (`S1/BlockInstall.lean:67-81`):
  - η := `nIdx == 0 && !isProp && !isRec`;
  - unit-like := `nIdx == 0 && nF == 0 && !isRec`;
  - K := `k == 1 && nF == 0 && isProp`;
  - with `isRec` = Lean's syntactic `is_rec` over the declared domains of the whole block
    (`blockRawRec`, `:101-102`).
  - Core's η certificate keys on `caps.eta` (`445b9cf4a:Core.lean:416-475`).

**Lean v4.34.1 [read].**
- `infer_proj` (TC:247-292) needs only one constructor and the structure applied to
  `nparams + nindices` arguments, so indices are allowed and recursion is irrelevant.
- The Prop guard is evaluated at the **instance**: if the structure type is a proposition,
  every earlier field a later one depends on, and the projected field, must be propositions
  (TC:274-290, `is_prop` via `normalizes_to_zero`, TC:383-388).
- η and unit-like are gated on `is_non_rec_structure` = one constructor, no index, `!is_rec`
  (IC:28-33; TC:896, 1162), with no `Prop` exclusion.
- There is no `is_structure_like` in the v4.34.1 kernel [measured: `git grep
  is_structure_like v4.34.1 -- src/kernel` is empty]. That name belongs to the elaborator.

**Differences.**
- **Indexed one-constructor families.** Lean allows `.proj` there; S1 (and IxCK native,
  `NI:513-521` [read†]) declines. This is stricter, and rare on honest input, since the
  elaborator emits `.proj` only for structure-like types [estimate].
- **η at `Prop` structures.** S1 withholds it. Verdict-neutral: Lean's
  `is_def_eq_proof_irrel` (TC:930-938) decides any pair of proofs, and η's own premise
  (types defeq) is the same test [estimate].
- **Prop guard only when the declared sort is definitely `Prop`.** A `Sort u` structure
  passes unguarded at u = 0. Neutral [estimate]: every field's sort is ≤ u by the
  constructor check, so at u = 0 every field is already a proposition.

**What IxCK gains by adopting S1's rules.**
1. Native `.proj` on nested and mutual structure-like members. Today `.proj` on a modeled
   member declines (no table, `Core.lean:2056-2063` [read†]), and elaborated projection
   functions are rewritten to recursors (`Frontend/ProjRec.lean:9-40` [read†]). D6's whole
   design becomes unnecessary (PLAN.md:762-768).
2. η and unit-like on **non-recursive mutual members**, as Lean grants. Today the IxCK
   reference already gives mutual modeled members caps `{}` (`MO:834-836` [read†]). So the
   "regression" PLAN O6 accepts (PLAN.md:320, 471) is already present in the reference.
   - PLAN.md:471 says IxVM-C still grants it; D6:156-161 says IxVM-C installs `{}`. Someone
     must read IxVM-C to settle which is true.
   - S1's rule closes it either way.
3. The native route's `is_rec` over-acceptance (C11) disappears, provided the native route
   is retired in favour of the one installer (R28 M4).

**What IxCK loses.**
1. Model-theorem η on single-former modeled blocks (`MO:727-737, 814-815`). No frontend
   emits `_model.eta` (grep [read†]), so this is probably lost in name only [estimate].
2. Projection functions as installed constants on modeled members (`MO:709-713`). Under S1,
   elaborated projection functions are ordinary definitions over `.proj`.
3. S1's reservation of `T.proj.<n>` / `T.projTable.0` names (`S1/../Env.lean:628-634`
   [read†]) becomes key-shaped in IxCK. Ixon has no names, so this needs IxCK's own keying,
   not a port.

---

## 7. What I did not read

- **Lean v4.34.1.**
  - `instantiate` / `instantiate_lparams` / `mk_max` in `level.cpp` and `instantiate.cpp`
    (cited via the sub-agent).
  - Whether `instantiate` β-reduces at substituted heads. This bears on `infer_proj`'s
    `has_loose_bvars` test in row 2.23.
  - `replace_fn.cpp` (cited via the sub-agent).
- **S1.**
  - `FieldTele.lean` and `BlockInstallF.lean`: skimmed only. They hold helpers and
    index-threaded twins; I grepped their `throw`s and found nothing verdict-relevant.
  - Positivity.lean lines 46-220 and 336-1100: memoisation, read-back and the
    `replaceApps` machinery.
  - The U4 rule ("no later field reads a non-ordinary field",
    `S1/Positivity.lean:1246-1249`) is unchecked against Lean. Upstream claims official
    rejects every instance (charter item 9). I believe it is checked on walked normal forms
    and so is Lean-equivalent modulo whnf, but I did not confirm it [estimate].
  - `StructParts.lean` beyond 380-480, and `SumParts.lean`.
  - Core.lean beyond the η and `.proj` excerpts.
  - None of the proofs.
- **Upstream after S1.** Read through the sub-agent's notes. I re-read none of the 121 diffs.
- **IxCK.** Every [read†] citation is the sub-agent's. I did not open NativeInstall,
  NativeParts, SumInstall, Modeled or Nested myself.
- **Ix compiler.** The P2 frontend's recursor generator and K rule are [read†]. The
  equivariance of `canonUniv` under the positional index shift is [estimate].
- **IxVM-C.** Not read at all. In particular I did not check whether IxVM-C grants η to
  non-recursive mutual members (the PLAN/D6 conflict above).
- **Not measured.** Nothing was run. The C3 order scan, G6 in report-only mode, and fixtures
  for C9, C11, C12 and C13 remain to be built and run.
