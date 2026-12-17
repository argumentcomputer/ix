# D12 — Rung 2: does upstream's uniform-inductive proof transfer to IxCK, and should it be ported?

Status: **interim, closed early for handoff.** Read-only study; nothing built, nothing edited.
Sections 1-3 rest on proof bodies I read; sections 4-8 mix measurements (scripted diffs) with
estimates. Every claim is tagged **[read]**, **[measured]**, **[header]** (module docstring
only), or **[estimate]**. Section 9 lists what is unread and the exact next steps.

Sources.
- Upstream: `/home/sam/repos/clones/lean/con-leche` at `e3f386afa`, **not fetched** (the brief
  forbade it, so this may be behind upstream's default branch). Snapshots read from
  `git archive`, no checkout.
- IxCK: `/home/sam/repos/ix.e2e-soundness/IxCK/Kernel/` at `29e4825e0` (working tree had 7
  uncommitted status entries), Lean v4.34.1.
- Earlier notes read in full: D11, R28, D10; R26 §2.

Snapshots.

| tag | commit | date | what it is | Lean |
|---|---|---|---|---|
| fork | `ae0c0c4e` | 09-21 | IxCK's fork point; no uniform route | v4.33.0 |
| FLIP | `e2721878b` | 09-23 | uniform route for every non-nested block | v4.33.0 |
| S0 | `4b5310049` | 09-26 | modeller deleted; every non-basis block on the uniform route, sorry-free; stream recursors **checked** | v4.33.0 |
| **S1** | `445b9cf4a` | 09-30 | merge to master; recursors **generated**; dead code pruned | v4.33.0 |
| — | `7efab414` | 10-04 | + cheap projections, #326/#327 | v4.33.0 |
| HEAD | `e3f386afa` | 12-16 | | v4.37.0 |

S0 is the earliest complete and proved snapshot. I use **S1** as the port source: rung 2 wants
generated recursors compared with the input's, and S1 is the first snapshot with that, is on
master, and is 23% smaller than S0 (`Model/Inductives` 68,062 lines against 89,341)
**[measured]**. All five are `sorry`-free outside `ConLeche/Challenge.lean` **[measured, grep]**.

---

## 0. Headline findings

1. **Upstream's model theory at S1 is the same species as IxCK's** **[read]**. Annotated terms,
   `Term` layer with basis constants, `interp`, `denoteMeta`, and `EnvModelM V μ env` with the
   same law fields IxCK has (`caps_ok`, `rec_rules`, `tower_ok`, …) plus two new ones,
   `lfpBlocks` and `lfp_ok`. `declBlock` returns an `EnvModelM` at the new environment. So D10's
   worry that the uniform route "may not supply IxCK's fourteen model laws" is largely
   unfounded: the fourteen laws (`Denotes.lean:658-727`) are derived from `EnvModelM` on both
   sides. What remains is IxCK's edits to a few law definitions (§5b).
2. **R28's predicted first failure does not arise in upstream's design** **[read]**. Upstream
   does not put a Σ-tag on a joint index. The carrier is a meta-level tuple `X : Nat → V`, one
   family per member over that member's own index set (`SetTheory/Derive/LfpTuple.lean`: "No
   member tag enters any index set"), with a new basis constant `BasisConst.lfpTuple k`.
   `tuplerApp_facts`/`recSlot_facts` are not generalised; they are replaced.
3. **The deepest difference is the operator, not the fixpoint.** IxCK's functor is an encoded
   "X-chain" with per-field classified recursive slots (`rss : List (List Bool)`, `slotSet`),
   one family variable and one index telescope built into the construction
   (`Semantics/Tower/FixFamI.lean:337-352, 637-659`) **[read]**. Upstream's is "the
   interpretation of the constructor types with holes at the block's members", with
   monotonicity *derived* from a positivity derivation. Nested blocks need the second form
   either way.
4. **A direct port is feasible in shape but has one structural obstacle** **[read both
   sides]**: upstream's theorem is stated about runs of the reference checker
   (`fueledOps μ F`), and its positivity function calls `ops.whnf`. IxCK's inductive model
   theorems are stated over an abstract judgement package `Judgements md`
   (`Semantics/DeclJ.lean:49-61`), which is how the first-order, circuit-compiled code
   connects, and that package has **no `whnf` relation**. 73 of the route's 234 new files
   (43,945 lines) touch run lemmas **[measured]**.
5. **Recommendation: port, do not re-derive**, behind a Lean-faithful front gate, nested by
   upstream's concrete-instantiation walk (b). Sizes in §8. This is conditional on the
   one-week experiment in §8.3.

---

## 1. Upstream's argument at S1, in dependency order

Paths relative to `ConLeche/` at `445b9cf4a`.

### 1.1 Carrier of the mutual family **[read in full]**
`SetTheory/Derive/LfpTuple.lean` (247 lines), over the bare `SetTheory` interface.
- `lfpTuple w k Is Φ : Nat → V`: least pre-fixed tuple of an operator on tuples; component `m`
  is a family over its own index set `Is m`.
- `lfpTuple_le` (below every pre-fixed tuple), `lfpTuple_mem` (total: the empty tuple if no
  closed tuple exists), `lfpTuple_closed`, `lfpTuple_fixed`, `lfpTuple_eq`, `sepTuple`,
  `lfpTuple_induction` (simultaneous structural induction), `lfpTuple_congr`.
- Term layer: `BasisConst.lfpTuple (k : Nat)` (`Term/Syntax.lean:169-182`),
  `tupleIdxSort`/`tupleFamSort` (`Term/Const.lean:30-57`) **[read, partial]**.

### 1.2 Universe-size bound **[read in full]**
`SetModel/Access.lean` (755 lines). No ordinals, no cardinals.
- `AccTuple`: every element of `Φ X` has a support of at most `A`-many occurrences in `X`,
  `A ∈ univ w`. `AccTuple.monoTuple`: accessible implies monotone.
- `closed_of_acc` (`:242`): at `w ≠ 0`, an accessible operator mapping the tuple space into
  itself has a closed tuple. Iteration along Lean-level Brouwer trees `BT V`; the union is made
  small by coding trees as sets of `A`-paths (`accPaths`, `accPaths_mem`).
- `closedTuple_zero`: at `w = 0` the top tuple `{pt}` is closed.
- Reading-level closure lemmas `accRead_const/hole/binUnion/image/sigma/pi/prod/comp`.
- For nested: `lfpP_acc` (`:512`, the least tuple of an accessible joint operator is
  `accPaths A`-accessible in its parameter), `lfpP_acc_group` (`:608`), `lfpTuple_mixT`
  (`:715`, Bekić at a group).
- DESIGN.md ruling "(W) by ACCESSIBILITY" (lines 79586-79601 at S1) **[read]**.

### 1.3 The operator and the lfp clause **[read in full]**
`Model/Annot/BlockLfp.lean` (389), `BlockLfpMono.lean` (155).
- `LfpDatum V`: members abstracted to free variables (variable `nP + m`);
  `LfpDatum.frame ψ ρp X = consList ((List.range k).map (holeVal ψ ρp X)) ρp`; the hole for
  member `m` is a curried λ-tower over `m`'s own indices reading `app (X m) (tupW (u m) vs)`.
- `HFits`: `SpineFit frame (fields ψ c j) fs` plus result-index readings.
- Two regimes in one definition: `d.inj ψ c j fs = if d.w ψ = 0 then pt else inj j (mkTower
  (fs ++ [pt]))`; `LfpClause.mkZero`, `mkInj`, `injNePt`, `fieldsOk`.
- `LfpClause base2.acval D`: the carrier is `lfpTuple` of the hole operator, with `functor`
  and `fibre` facts. `EnvModelM` gains `lfpBlocks : List (LfpDatum V)` and
  `lfp_ok : ∀ D ∈ lfpBlocks, LfpClause … ∧ LfpStored env D ∧ LfpReads … ∧ LfpCtorReads …`
  (`Model/Annot/EnvModelM.lean`, read 1-260 of 489).

### 1.4 Positivity feeds monotonicity: the exact syntactic invariant **[read in full]**
`Verify/Inductives/PosDeriv.lean:229-372`: one declarative derivation
`PosD ops env ctx : PosJ → List PosTree → Prop`, obtained by one inversion of the run
(`nestPos_deriv`, `Verify/Inductives/PosDerivInv.lean`, 1,120 lines, **not read**). Rules:
- `const`: the whnf reduct mentions no member and no hole;
- `pi`: hole-free domain, positive body;
- `hole`: a member hole at hole-free indices, at full arity (kind recursive or reflexive);
- `frameHole`: a hole of an instantiation in progress;
- `contNew` / `contHit`: a stored inductive at a concrete instantiation `C.{us} ds`, parameter
  arguments closed (`bvarB = 0`), hole-free indices; its frame derived here, or found (cache
  hit at the empty stack);
- `frame`: the container's **whole recorded block** (`nestFrameMates`), its constructors
  walked at `nestCrest`, the instantiation typed;
- `ctorsNil/ctorsCons` (`structUsedLater`, `nestResHead`, hole-free result indices),
  `teleNil/teleCons`, `seed`.

Semantic consumers, by induction on `PosD` **[headers only]**: `PosDerivMono.lean` (891, motive
`MonoJ`), `PosDerivAcc.lean` (609, motive `AccJ`), `NestPosRed.lean` (`posD_red`, `:201`; I
read lines 199-223: the walk's normal form reads like the declared type).

Case lemmas **[read in full]**, `Semantics/Inductives/HoleMono.lean` (198): `FrameRel`,
`MonoOn`, `ConstOn`, `FrameRel.under`, `ConstOn.of_noBVar`, `MonoOn.of_eqOn` (the whnf step),
`MonoOn.pi` (via `piR_subset_mono`), `HoleOn`, `MonoOn.holeApp`, `TeleMonoOn`,
`spineFit_mono`.

Consumers **[read]**: `LfpDatum.CtorPos`, `LfpDatum.hfits_mono`, `monoTuple_of_holes`
(`Model/Annot/BlockLfpMono.lean`); `blockMono_of_pos` (`:251`), `blockFitsMono_of_pos`
(`:273`) in `Model/Inductives/BlockModelRecords.lean`; `tupleLe_of_fibre`
(`SetModel/HoleClose.lean`).

Charter (DESIGN.md at S1, 79321-79552) **[read]**: item 2 "Monotonicity is DERIVED FROM
POSITIVITY, never built into a normal form. The model needs only this least-fixed-point clause
from each inductive"; item 3 "ONE positivity function… It recognises containers AFTER whnf, so
it accepts a superset of official (item 8). The theorem is 'returns true ⇒ the operator is
monotone', proved by inversion of that function's run".

### 1.5 Nested, at the concrete instantiation **[read]**
- Semantic lemma: `LfpClause.carrier_le_on_group'` (`Model/Annot/BlockLfpMono.lean`). For a
  stored container, the reached group-mates' carriers at two parameter frames satisfy
  `carrier ρp g ≤ carrier ρp' g` once the hole fit moves from `ρp` to `ρp'`.
- Proved by `lfpTuple_le_on` (`SetModel/HoleClose.lean:67`): induction plus leastness. The
  source says no Bekić is needed for this direction.
- Where the fact about an installed container comes from: only its recorded `LfpClause`
  (`functor`, `fibre`), reached through coverage: `LfpCover` / `ContCover`
  (`Model/Cover.lean:374`, **not read**; `Model/Inductives/ContSem.lean`, `LfpCover.lean`
  read). Every stored inductive except `Quot` and the block being checked is a member of a
  recorded block.
- **No** "C is monotone/accessible in its parameter" fact is stated or cached. Charter item 4:
  "Positivity and monotonicity are never properties of an abstract container… Monotonicity in
  the holes follows from joint positivity at the instantiation plus the lfp's monotonicity in
  its parameter. Official's nested→mutual encoding is never mirrored." It is false in general
  (`mk : (α → Nat) → C α`). Rejected alternative D-f (line 81909): "it is Lean's design to
  determine positivity at concrete parameters, and that is more general than an abstract
  install-time analysis."

### 1.6 Recursors and ι **[set-level read in full; model level headers only]**
- `SetModel/GraphRec.lean` (285): the recursor is the graph obtained as an lfp of the rules
  read as closure conditions over a set of majors. `GraphRecKit` (fields `Dec, pred, B, st,
  hpred, hB, hst, huniq, ind`); `GraphRecKit.exu` (exactly one value per major), `rec_mem_B`,
  `rec_eq` (the ι law at any decoding).
- `SetModel/UnionRec.lean` (65): majors are `unionSet k Is L` of `tagged c i x`.
- `SetModel/NestRec.lean` (380), `NestRecCls.lean` (140): `NestKit` (`SClause`, `OkAt`, `Adm`,
  `trans`, `calls`, `top`), `claim_step`, `claim`, `top_good`, `NestKit.ind`;
  `NestNodeInd.ind_recNodesOn` carries the induction to recursor classes with several nodes.
- Term-layer leaf: `blockRecAV` = a chosen tuple specified by the ι equations
  (`Semantics/Tower/BlockRecTower.lean`, 1,452) **[header]**.
- Model side **[headers]**: `graphRecPre_core` (`BlockRecGraph.lean`), `RecRuleLaw`/`RecRules`
  (`BlockRecLaw.lean`, 573), two-phase cons (`BlockStageRec.lean`, 793), generated family
  `genRecStage` (`GenRecFinal.lean:54`), `genRecRun_of`
  (`Verify/Inductives/GenRecRun.lean:861`).

### 1.7 Large elimination and Prop families **[read]**
`huniq` is discharged three ways in `GraphRec.lean`: `huniq_of_prop` (motive level 0),
`huniq_of_dec` at `w ≠ 0` through `mkInj`, and at `w = 0` with a large motive through the
subsingleton criterion, which is the kernel's `blockLargeElimAllowed`. Accessibility at a
Prop-codomain Π: `TypeReg`, `RichOn` (`Semantics/Inductives/HoleAcc.lean`, read 1-120 of 433).

### 1.8 Structure projections and eta **[not read]**
`checkBlockTables` stores a projection table at every one-constructor, index-free member
(`Kernel/Inductives/BlockTail.lean`, read in full). The proof is `stageBlockTables`
(`BlockStageTables.lean:234`) and `Semantics/Inductives/DeclBlockEta.lean` (441): unread.

### 1.9 The top theorem **[read in full]**
`Model/Inductives/DeclBlockStep.lean:72`, one 680-line proof:

```
declBlock (hμ : μ.verifiedChecks = true) (mp : EnvModelM V μ env)
  (hE : EtaFamiliesClosed env) (hdp : blockParts? nPd block = some p₀)
  (hrun : Semantics.DeclBlockRun μ F env block p₀ env₂) (hcov : LfpCover mp []) :
  ∃ mp' : EnvModelM V μ env₂, LfpCover mp' []
```

`DeclBlockRun` (`Semantics/Inductives/DeclBlock.lean`, read in full) is a conjunction of the
stage runs of `checkBlock` at `fueledOps μ F`; `declBlockRun_of` obtains it from
`checkBlock … = .ok env₂`. Stage order inside `declBlock`: `blockFormerFacts_of`
(`BlockAssembly.lean:115`) → `blockCtorFacts_of` (`BlockDatum.lean:200`) →
`blockTablesStage_of` (`:402`) → `lfpCover_formers` (`:353`) → `blockCtorPos_of_run`
(`BlockPosRunCont.lean:44`) → `stageBlockCtors` (`BlockStageCtors.lean:457`) →
`blockModelAt_of_records` (`BlockModelRecords.lean:96`) → `blockLfpClause_of_records` (`:335`)
with `blockHoleGrade_of_run` (`BlockHoleGrade.lean:221`) → `blockCtorReads_of`
(`BlockCtorReads.lean:70`) → `EnvModelM.addLfp`, `blockLfpOwn` (`BlockCover.lean:278`) →
`genRecRun_of`, `genRecStage` → `blockTablesCore_of` (`BlockStageTables.lean:142`) →
`stageBlockTables` (`:234`). Of these I read only the call sites, not the callees, except
`BlockModelRecords.lean`.

### 1.10 What is accepted beyond Lean (charter item 8, ruled 2026-09-23) **[read]**
"Each case below is sound and stays accepted": containers reached by reduction (D1, kept only
where the stream carries the auxiliary recursor); nested occurrences equal only up to
reduction (D3); the auxiliary family read by major, not by name or order; coarser
identification of auxiliary types; any stream recursor **rules** accepted (generated rules are
installed, the stream's are never read); recursor types up to defeq; the uniform-parameter
check on the stored type; and "Large elimination on `Sort u` families (2026-09-29,
maintainer): the per-field large-elimination criterion applies only when the sort is
DEFINITELY Prop… Official restricts it; we WANT it… Intended superset". The brief's citation
`Positivity.lean:234` is a HEAD line number; I did not read `Positivity.lean` at any commit.

---

## 2. IxCK's side

### 2.1 Read
- `Semantics/Tower/FixFamI.lean`: lines 1-350, 637-662, 738-815 read; the rest by
  declaration list only.
  - X-frame `(ρp, X, t, fields)` = `consList as (cons t (cons X ρp))`: **one** family variable
    (`Xframe_X` `:45`) and **one** index tuple (`Xframe_t` `:52`).
  - `tuplerApp_facts` (`:111`), `recSlot_facts` (`:149`, `X ∈ˢ lfpFamSpace V w (idxSet u ρp
    Ids)`), `EqAll_eqsXI` (`:245`), `xEntry` (`:305`): all take one `Ids`.
  - `SlotFit` (`:337`), `slotSet` (`:347`): a recursive slot is
    `piTele … (fun bs => app X (tupW u …))`. Strict positivity is built into the shape.
  - `XChainsOk` (`:649`) with fields `hI, hok, hfit, hclosed`; the closure witness is a
    premise.
  - Laws: `fixStepI_mono` (`:738`), `fixFunVI_mono` (`:765`), `fixFunVI_maps` (`:772`),
    `fixFunVI_closed_exists` (`:780`), `fixFunVI_closed_zero` (`:786`, the `w = 0` regime),
    `fixFamI_mem` (`:802`), `fixFamI_app_eq` (`:809`, fixed-point equation),
    `fixFamI_app_eq_sum` (`:947`), `fixStepI_elim` (`:1079`), `fixStepI_zero_elim` (`:1102`).
- `Inductives/NativeParts.lean` 1-135: `RecFieldKind` (`:62`: ordinary, recursive, reflexive,
  negative, unsupported), `recFamOk` (`:83`), `recPositivity` (`:97`). Purely syntactic, **no
  whnf**; a nested occurrence or an occurrence under a redex is `.unsupported`. The module
  docstring still says reflexive fields are not this route's; the code accepts them.
- `Checker.lean`, `.indDecl` arm (within 395-450): `checkIndShape`, `basisPinHit`,
  `indParamsOk`, then `match nativeParts? nP block with | some p => checkNative ops env p |
  none => checkModeled mode ops env block`.
- `Model/Inductives/DeclNative.lean:1385-1444`: `declNativeJ` (`:1393`), `declNative`
  (`:1436`).
- `Semantics/DeclJ.lean:49-70` (`Judgements`, `runJ`), `Model/JudgeRules.lean:1-75` (`rulesJ`
  `:66`), `Model/JudgeSound.lean:44-72`, `Model/ClaimsJ.lean:82-107` (`JudgeFrames`,
  `InferFrameJ`), `Model/Inductives/NativeJudge.lean:56-115` (`JudgeInv` `:56`, `SortClaimJ`
  `:85`), `Verify/Silent.lean:1776-1782` (`RulesPack`), `Model/ThmVal.lean:44-66`
  (`ThmValOk`), `CheckerBase.lean:30-70` (`CheckerOps`).
- `Verify/NativeFast.lean` 1-80 and `Verify/InductivesFast.lean` 1-60 plus theorem list.
- `Inductives/Modeled.lean` 1-140 (`checkIotaSidesTy`, `checkIotaThm`).
- `Denotes.lean:655-730`, field names only: `mem, false_empty, eq_equality, punit_unit,
  defn_value, iota_rule, unit_like, proj_law, proj_type, eta_fn, lit_ops, nat_add, graded,
  cval_params`.

### 2.2 What IxCK proves for a single non-nested inductive
`declNativeJ`: for a block recognised by `nativeParts?` (one former, one recursor; fields
ordinary, finitary recursive or reflexive; indices allowed, index expressions free of the
block) and a run record `DeclNativeRunJ J env p₀ env₂` over **any** judgement package `J`
satisfying `JudgeFrames`, `JudgeSound`, `JudgeInv`, `SortClaimJ`, there is
`mp₂ : EnvModelM V μ env₂` with `ThmValOk mp → ModelExt mp mp₂`. The first-order code connects
through `checkNative_fast_rulesJ` (`Verify/InductivesFast.lean:698`: a run of the generic
installer at the fast operations gives `DeclNativeRunJ J` for any `RulesPack J`) and
`checkNativeFast_eq` (`Verify/NativeFast.lean`: the closure-free function equals the generic
installer at `fastOpsSilent`).

### 2.3 Definitions that hard-wire one family and one index telescope
`NativeParts` extends `InductiveShape` (one former); `recFamOk T …` (one name);
`fixFamI u w ρp Ids rss tlss Eiss Fss Ess` and `fixFunVI`, `fixStepI`, `famFI` (one `Ids`);
`XChainsOk`; `SlotFit`, `slotSet`, `SlotsFitX`; `xEntry`, `chainXIGo`; the X-frame lemmas;
`lfpFamSpace V w (idxSet u ρp Ids)`.

### 2.4 Not read (IxCK)
`FixRecI`, `FixRecCoreI`, `FixSquashI`, `FixLeafI`, `FixIhI`, `FixCaseI`;
`SetTheory/Derive/LfpFam.lean` (IxCK's copy); `SetModel/Container.lean`, `RecGraph.lean`;
`Model/Inductives/FixWitness`, `FixStage*`, `FixRecRead`, `FixRuleOk`; `StructParts.lean`,
`SumInstall.lean`; `PropWhen.lean` (so the "two-regime reading with `PropWhen`" is confirmed
only as the `w = 0` branch in `FixFamI` and the `pw` fields); `Modeled.lean` after line 140;
`MainTheorem.lean`; the conversion from `EnvModelM` to `Model`.

---

## 3. Lemma-by-lemma transfer

"Argument" = the proof idea carries; "text" = the file can be taken and renamed.

| upstream (S1) | IxCK today | transfers as | note |
|---|---|---|---|
| `lfpTuple*` (`LfpTuple.lean`) | `lfpFam*` for one family (`LfpFam.lean`, 162 lines, unread) | **text** | bare `SetTheory`; IxCK's `SetTheory/` is code-identical to the fork (§5b) |
| `BasisConst.lfpTuple k`, `lfpTupleV`, `tupleFamsSpace` | `.lfpFam` in 6 files | text + base change | `bval`, `BConst`, `SetModel/Value` (+212 code lines upstream) |
| `closed_of_acc`, `AccTuple`, `accRead_*` | container kit `SetModel/Container.lean` (657), closure witness as premise `XChainsOk.hclosed` | **different argument**, take as text | upstream deleted the container kit (2026-09-25); accessibility replaces it |
| `closedTuple_zero` | `fixFunVI_closed_zero` (`FixFamI.lean:786`) | argument | same idea |
| `LfpDatum`, `frame`, `holeVal`, `HFits` | X-chain: `xEntry`, `chainXIGo`, `slotSet` | **different construction** | the deepest difference; no IxCK counterpart |
| `LfpClause` (`functor`, `fibre`) | `fixFamI_app_eq`, `fixFamI_app_eq_sum` | argument | IxCK's law is per route, not recorded in `EnvModelM` |
| `EnvModelM.lfpBlocks/lfp_ok`, `addLfp` | none | text + base change | every construction site of `EnvModelM` must supply it |
| `PosD` and `nestPos_deriv` | `recPositivity` + `nativeFieldsOk` (classification, no derivation) | **different argument** | upstream inverts a whnf-based walk; IxCK classifies syntactically |
| `HoleMono` case lemmas | `piR_mono` (`:404`), `piTele_mono` (`:419`), `slotSet_mono` (`:435`), `slotsFitX_mono` (`:718`) | argument; take text | same Π-monotonicity core |
| `monoTuple_of_holes`, `blockMono_of_pos` | `fixFunVI_mono` (`:765`) | argument | single family version exists |
| `carrier_le_on_group'`, `lfpTuple_le_on` | none | text | nested only |
| `LfpCover`, `ContCover` | none | **likely first to fail**, see below | |
| `lfpP_acc`, `lfpP_acc_group`, `lfpTuple_mixT` | none | text | nested only |
| `GraphRecKit`, `exu`, `rec_eq` | `SetModel/RecGraph.lean` (262, unread) | argument; take text | fork had `RecGraph`; upstream rewrote it |
| `NestKit`, `NestNodeInd` | none | text | nested recursors |
| `blockRecAV` (`BlockRecTower.lean`) | `FixRecI`, `FixRecCoreI` (unread) | unknown | |
| `genRecStage`, `Gen*`/`Class*` (19.4k) | `FixStageRec` (2,101), `FixRecRead` (2,420) | text, heavy rework | touches runs |
| `huniq_of_prop/dec` (large elim) | `fixStepI_elim` / `fixStepI_zero_elim`, `FixSquashI` (unread) | argument | |
| `stageBlockTables`, `DeclBlockEta` | `FixStageTable` (1,246), `DeclStructEta` | unknown | IxCK edited `TowerEntryLaw`, `TowerHead`, `EtaLaw` |
| `declBlock` | `declNativeJ` | text, **statement must change** | runs → `Judgements`; conclusion must add `ModelExt` |

**First lemma likely to fail in a port: the cover invariant**, `LfpCover mp []`. It demands a
recorded lfp block for every stored inductive except `Quot`. In IxCK, inductives are also
installed by the basis pins, the native route, the modeled route (model supplied as advice),
the recursor-twin route and the wrap check. A modeled-route container has no lfp clause to
record. Either the invariant is weakened to a covered set (a nested occurrence through an
uncovered container declines), or those routes go.

**Second: `posD_red` and every other use of reference-run lemmas** (§5c).

**Deepest difference between the model theories**: where positivity lives. IxCK builds it into
the model's normal form (classified slots); upstream keeps holes as ordinary open terms and
proves monotonicity from a derivation. The fixpoint, the two regimes, the tagged-tower
encoding of constructors and the `EnvModelM` laws are common.

---

## 4. Nested: which way for IxCK

**Recommendation: (b), upstream's concrete-instantiation walk.**

- (a) does not avoid the hard part **[argument, from what I read]**. To show that the model of
  Lean's auxiliary mutual block is a model of the nested block, the auxiliary type's carrier
  must be identified with the container's carrier at the instantiated parameter. That needs the
  container's recorded lfp clause and the lfp's behaviour in its parameter, which is exactly
  what (b) uses (`carrier_le_on_group'`, `lfpTuple_mixT`). (a) then adds a proof about the
  syntactic translation on top (D11 put it at 10-20k, R28 at 15-30k).
- (b) matches the rung-1 executed checker's output shape **[header: `GenRec.lean`,
  `ClassRead.lean`]**. The generated recursors are Lean-shaped, with one motive per class,
  auxiliary classes included, under the input's names. The proof handles auxiliary motives
  directly (`NestKit`); it does not translate types.
- Ixon's canonical reordering (R28 B1) is absorbed **[header]**: the classes, the prefix layout
  and the inductive hypotheses are read off the input's recursor types by an unverified
  pre-pass, and the family is generated "in the stream's order". A wrong reading can only make
  the generated type differ, so it rejects.
- Mismatch if the checker stayed aux-list-shaped while the proof is instantiation-shaped: the
  theorem is about `checkBlockPositivity`'s walk, so an aux-list checker would need its own
  inversion to a `PosD` derivation. Using upstream's walk as the installer and IxCK's aux-list
  check as a front gate avoids that (§5d).
- Faithfulness: upstream's proof **does not depend on its wider rule**. It consumes a `PosD`
  derivation; a stricter check in front only removes inputs. The reverse direction, that
  upstream's walk accepts everything Lean accepts, is **not proved**: half (A) of
  `nestedBlockPositivity_complete` is parked on branch `agent/uinds-COMPLETE3` under
  hypotheses `WhnfSim` and `FreshOccs` (DESIGN.md 92097-92110 at S1) **[read]**.

---

## 5. Direct port from S1

### (a) File set **[measured]**

Import closure of `Model/Inductives/DeclBlockStep.lean` inside `ConLeche/`: **489 files,
205,789 lines**. Of these, **234 files, 104,317 lines** did not exist at the fork and have no
file at the same path in IxCK. These are the port's payload:

| directory | files | lines | role |
|---|---|---|---|
| `Kernel/Inductives` | 10 | 4,603 | executed: `Positivity` 1,672, `RecCheck` 619, `GenRec` 595, `BlockParts` 451, `BlockInstall` 366, `FieldTele` 313, `BlockInstallF` 208, `BlockTail` 151, `ClassRead` 142, `BlockRec` 86 |
| `Kernel/CheckDecl.lean` | 1 | 222 | dispatch |
| `Model/Inductives` | 152 | 66,465 | proof |
| `Verify/Inductives` | 34 | 15,238 | run inversions and syntactic invariants |
| `Semantics/Tower` | 5 | 6,602 | `BlockRecTower`, `BlockTower`, `SumTower`, `TowerKit`, `FixTower` |
| `Semantics/Inductives` | 6 | 1,772 | `DeclBlock`, `DeclBlockEta`, `HoleMono`, `HoleAcc`, `TeleAcc`, `FieldsEqOn` |
| `Model/Annot` | 9 | 2,156 | `BlockLfp*`, `Lfp*`, `CanonCrest`, `LpDefF` |
| `SetModel` | 6 | 1,720 | `Access`, `GraphRec`, `HoleClose`, `NestRec`, `NestRecCls`, `UnionRec` |
| `SetTheory/Derive` | 1 | 247 | `LfpTuple` |
| `Model` (top), `Semantics` (top), `Verify` (top) | 6 | 2,439 | incl. `Model/Cover.lean` 739, `Model/Fold.lean` 285 |
| `Verify/Cached` | 4 | 2,853 | upstream's own second kernel; **not needed** |

There is no `StreamRecs.lean` at S1; that name is later. Within `Model/Inductives` at S1 the
recursor side is about 37.4k of 68k lines (generated family 19.4k, classes and nodes 9.5k,
recursor laws 8.5k).

### (b) The base the payload stands on **[measured by script; see caveat]**

The other 255 closure files, 101,472 lines, compared three ways after stripping comments and
normalising the namespace, `X md`, `Key`/`LevelParam`:

| class | files | lines at S1 | upstream code Δ since fork | Ix code Δ since fork |
|---|---|---|---|---|
| unchanged on both sides | 18 | 1,796 | 0 | 0 |
| upstream unchanged, Ix edited | 56 | 19,966 | 0 | 2,861 |
| upstream changed, IxCK = fork | 31 | 5,691 | 2,126 | 0 |
| both changed | 145 | 72,903 | 19,364 | 13,780 |
| in fork, absent from IxCK | 5 | 1,116 | 0 | — |

Caveat: "Δ" is added plus deleted diff lines after normalisation; re-wrapped lines count, so
these are upper bounds. The closure is also far larger than what the payload uses, so the
declaration-level view is the useful one. Of the base declarations at S1, **1,194** are
referenced by name from the payload (token match, an upper bound):

| | same in fork, S1 and IxCK | Ix changed only | upstream changed only | both | absent from IxCK |
|---|---|---|---|---|---|
| definitions (whole body) | 273 | 134 | 3 | 10 | 39 |
| theorems (statement) | 604 | 41 | 15 | 9 | 43 |

- "Ix changed only" is inflated by unqualified-name collisions in my matcher (`cons`, `sing`,
  `inj`, `pi`, …). Real Ix edits I confirmed by reading the two bodies: `Expr.letE` has a
  fourth field `LetMeta`; `BinderMeta` has a `display` field; `Level` has a second computed
  field; `IndCaps.etaCtor : Option Name`; `EtaLaw` quantifies over `caps.etaCtor = some C`;
  `TowerEntryLaw` uses `projNodeAV` and `entry.off ≤ 1`; `TowerHead`, `EtaFamilyStored`,
  `RecCtorsStored` restated; `RulesInputs` has three more rows; `CheckerOps` has `leqLevel`.
  Flagged but **not inspected**: `AnnotTerm`, `interp`, `denoteMeta`, `WellDenoted`.
- **Base changes that must come along** (upstream changed, the payload uses them): `IndCaps`
  gains `all`, `nparams`, `ctors` (the container walk reads the whole recorded block);
  `BConst`/`bval` swap `.punitRec` for `.lfpTuple k`; `SetModel/Value.lean` tuple values;
  `Term/Const.lean` tuple sorts; `ndTowerAV` and its lemmas in `Semantics/BasisType`,
  `BasisOk`; `EnvModelM` with `addLfp`; `Expr.replaceConsts`, `nestedRuleSyn`, `bvarBound`,
  `fvarRange` in `ExprOps`; `piR_subset_mono`; `EtaFamiliesClosedExceptL`, `BlockEtaInv`;
  `projAV` (changed upstream, and IxCK's tower law has moved to `projNodeAV`: a conflict);
  about 15 lemma statements changed upstream only.
- **Base changes that need not come along**: upstream's removal of `PUnit` from the basis and
  of `DefEq.unitLike` (`majorToCtor`, `proofIrrel`, `reservedBasisNames`), and the
  indexed-structure projection verdicts in `Core.lean`. I did **not** check whether any
  payload proof relies on `unitLike` being absent.

How much does IxCK's drift cost on route code of this species? Measured on the fork-era route
files IxCK still carries:

| fork directory | files | lines | Ix code Δ | code-identical files |
|---|---|---|---|---|
| `SetTheory` | 16 | 2,231 | 0 | 16 |
| `SetModel` | 8 | 2,610 | 3 | 7 |
| `Semantics/Tower` | 22 | 12,871 | 8 | 20 |
| `Model/Inductives` | 67 | 23,395 | 4,244 | 19 |

So the set-level and tower-level layers transfer as text; model-level files take about 18%
churn, concentrated in the stage files that touch runs (`FixStageRec` 1,097 changed lines of
1,169, `DeclNative` 523 of 1,063, `FixStageTable` 521 of 837).

Port classes, by lines of payload (excluding `Verify/Cached`) **[estimate from the above]**:

| class | lines | basis |
|---|---|---|
| drop-in after namespace rename | ~10k | `SetModel` 1,720 + `LfpTuple` 247 + `Semantics/Tower` 6,602 + `Semantics/Inductives` 1,772; by analogy with the fork-era table, not compiled |
| mechanical (`md`, `Key`, `LevelParam`, `letE`, `BinderMeta`, `msg!`) | ~47k | payload files that mention no run lemma |
| real rework | 43.9k lines in 73 files, of which I expect 8-15k lines to change | every file mentioning `fueledOps` or a reference-run lemma |
| base pulled along | 2-4k | list above |

### (c) How IxCK's first-order code would connect **[read both sides]**

Upstream's theorem is about its installer function: `declBlockRun_of` turns
`checkBlock (fueledOps μ F) env block p₀ = .ok env₂` into `DeclBlockRun`. The installer is
generic in `ops : CheckerOps m`, and IxCK's `CheckerOps md m` has the same five operations
plus `leqLevel`. IxCK's existing pattern applies unchanged in shape:

1. the ported `checkBlock` is the reference, generic in `ops`;
2. `checkBlock_fast_rulesJ`: a run at the fast operations gives `DeclBlockRunJ J`
   (today: `Verify/InductivesFast.lean`, 1,131 lines for native and modeled together);
3. `checkBlockFast_eq`: a closure-free first-order twin equals the generic installer at
   `fastOpsSilent` (today: `Verify/NativeFast.lean`, 2,687 lines);
4. `declBlockJ` over `Judgements`.

Two things make step 4 real work:

- **`Judgements` has no `whnf`.** Fields: `annot, infer, defeq, sort, isZero, thmValue`. The
  positivity walk calls `ops.whnf`, and `PosD`'s rules carry `ops.whnf … = .ok w` premises. A
  `whnf` relation must be added (at `rulesJ` it is `Rules.Red`), with its soundness and frame
  facts, through `runJ`, `rulesJ`, `rulesJND`, `renameJ`, `shapeJ`, `JudgementsHom`,
  `RulesPack`.
- **The payload uses reference-run lemmas directly**: 67 distinct lemmas, 247 uses, in 73
  files (e.g. `inferTypeCore_bridge` 15, `inferTypeCore_openPis_body` 11,
  `inferTypeCore_mkAppN_fn_inv` 11, `whnf_occDeep` 8, `inferTypeCore_mono` 6, `whnf_WScoped`
  5, `whnf_looseBVars` 5). The bridge lemmas become identities at `rulesJ`; the syntactic and
  inversion lemmas need rules-tier counterparts or new `JudgeInv` fields (it has five today).
  I did not check which already exist in `Rules/Inversion.lean`.
- The conclusion must also give `ThmValOk mp → ModelExt mp mp₂`, which upstream does not
  state. IxCK has the stage-wise pattern (`ModelExt.plain`, `.trans`); 28 files mention it.

Size of the first-order side **[estimate by scaling]**: IxCK's native generic installer is
about 1.3k executed lines (`NativeParts` 654, `NativeInstall` 649) against a 2,063-line
first-order twin and the two proof files above. Upstream's installer is 4.6k executed lines.
Linear scaling gives a 5-8k-line twin, a 6-10k-line equality proof and a 2-4k-line `rulesJ`
inversion: **13-22k**. Circuit cost is unknown (D10 already lists it as open).

### (d) Lean-faithful checks and the subset argument

The subset argument works for soundness **[argument]**: with a stricter check `G` in front and
the ported installer still doing the install, `G ∧ checkBlock = .ok env₂` implies
`checkBlock = .ok env₂`, so the theorem applies unchanged. `G` can enforce: no container
reached only by reduction, auxiliary occurrences syntactically equal, recursor types and rules
structurally equal to the generated ones, and Lean's large-elimination rule on `Sort u`
families.

What could break it:
- If `G` needs data the installer produces (the generated recursors), it must run after or
  inside the installer; still sound, but the gate is then part of the first-order twin.
- Ixon's canonical reordering: not a problem for the installer (§4), but `G`'s "same as Lean"
  comparison must be stated against the canonical order (R28 B1 stands for `G`).
- Completeness: if upstream's walk rejects something Lean accepts, the composite rejects it.
  Not proved either way (§4).
- At S1 the stream's recursor **rules** are never read. Sound, because the generated rules are
  what is stored; but an input with wrong rules is accepted, so `G` must compare them.

### (e) Later upstream changes **[log read; not a systematic audit]**

`445b9cf4a..HEAD` on `ConLeche/Kernel/Inductives`: 108 non-merge commits, 18 files,
+1,573/−2,786. I searched commit subjects and DESIGN.md for soundness wording and found no
commit that fixes an unsoundness of the S1 route itself. Candidates to read:

| task | commits | size (`ConLeche/`) | relevance to a port from S1 |
|---|---|---|---|
| #326/#327 | `c48569775`, `f16b10962`, `ea84210ef` | not measured | lfp clause records accessibility instead of monotonicity; refactor |
| #443 | `d260c8fbe` | 11 files, +97/−16 | "a container frame types every group member at its key"; the message says an earlier vacuity argument for a group-mate's hole fails. **Must be read**: I could not tell whether S1's proof used that argument |
| #480 | many, 11-05/06 | large | one install function; the stream's records are installed. Architecture, not needed |
| #630 | `cbb835281` +343/−108, `37f20a405` +117/−67 | | declared feature flags (lean4export 3.2.0). One real verdict change: an impredicative Prop block nested through a Prop structure with projections was accepted. Check whether Lean v4.34.1 rejects it; if so `G` needs the rule |
| #645 | `7ffb11189` | 13 files, +322/−114 | compares the stream's rules. Arises from #480's choice to install the stream's records; at S1 the generated rules are installed, so the self-referential-rule problem (`corner_rule_selfref`) does not exist, only the acceptance gap in (d) |
| #515, #585, #644, #669 | `5066c2775`, `8ff8566e4`, `47a9051cc`, `f04a8a52e` | +964/−2,731; +925/−267; +267/−1,177; +127/−921 | η through the projection table, ι step shape. Simplifications; optional |

### (f) Toolchain

Fork, S1 and `7efab414` are all on v4.33.0; IxCK is on v4.34.1. IxCK already carries 445
fork files moved from v4.33.0 to v4.34.1, including the same-species `Fix*` route, so I know
of no specific blocker. I compiled nothing. The cheapest evidence is upstream's own bump
commit (`c1ea11cb0`, per D10): its diff shows what proof repairs v4.34 needed. Not read.

---

## 6. Staging

Coverage fractions: **none available.** Neither the notes nor the code I read count blocks by
class, and I have not invented any. A census over Init/Std/Mathlib by dispatch outcome is a
run, which the brief forbade.

Under a port, the brief's stages (i)-(iii) collapse. Upstream's proof treats indices, large
elimination, Prop families and reflexive fields uniformly ("k = 1 is an instance of the
general route, never a special case"), and the nested-specific text is a minority: files whose
names match `Nest|Cont|Target|Cover|Outside|Node|Seed|Class` are 75 files / 21.6k lines of
`Model/Inductives` and 11 files / 3.7k of `Verify/Inductives`, and `Class*`/`Target*` also
serve member classes. So the nested increment is at most about 25k of 100k lines
**[measured]**. Cutting the container rules out of `PosD` to land a non-nested proof first is
possible but is itself an edit of every induction over `PosD`.

Proposed staging, by **gate**, not by proof:

| stage | what opens | new proof | evidence |
|---|---|---|---|
| P0 | nothing; set-level layer and `lfpTuple` constant land | ~2k taken as text | §5b table |
| P1 | mutual, non-nested blocks (all of the brief's i-iii) | the whole payload minus container cases in practice; first-order twin | 75-80k of the payload |
| P2 | nested through containers that have a recorded lfp block | cover for the containers' route | needs `List`, `Array`, `Option`, `Prod` covered: they are native-route blocks today |
| P3 | nested in nested; containers from the modeled route | none possible while those containers' models are advice | they stay on today's route |

Can out-of-stage blocks keep today's route without two copies of a decision? Dispatch would be
`nativeParts?` → native; else `blockParts?` and the gate → uniform; else modeled. No block has
two deciders, because the recognisers are disjoint. But positivity then has two
implementations (`recPositivity`, and the ported walk), each of which must be faithful to
Lean; R28 M4 stands. It goes away only if single blocks are also routed through the ported
installer, which replaces the native first-order pair and its circuit.

P2 depends on the decision in §3 ("first lemma likely to fail"): either bridge the native
route's `fixFamI` to an `LfpClause` at `k = 1` (new, 2-5k **[estimate]**; I have not checked
that the two constructor encodings agree, only that both descend from the fork's
`inj j (mkTower …)`), or re-route single blocks.

---

## 7. What I could not establish

- Whether any S1 payload proof depends on upstream's base changes outside the list in §5b
  (`unitLike` removal in particular).
- Whether `Rules/Inversion.lean` and neighbours already give rules-tier forms of the 67 run
  lemmas.
- Structure projections and η on the uniform route (§1.8).
- Whether #443 repairs a gap present at S1.
- Anything about `Positivity.lean`, `GenRec.lean` bodies, `RecCheck.lean`, `BlockInstall.lean`
  at S1 beyond module docstrings.

---

## 8. Sizes

### 8.1 Port from S1

| item | lines | kind |
|---|---|---|
| payload taken as text | ~101k | imported (104.3k minus `Verify/Cached`) |
| of which changed while adapting | 8-15k | rework in the 73 run-touching files |
| base pulled along | 2-4k | §5b |
| `Judgements.whnf` and friends | 0.3-1k | new |
| cover for IxCK's other routes | 2-5k | new |
| first-order twin, equality, `rulesJ` inversion | 13-22k | new |
| **authored or changed** | **25-47k** | on top of ~101k imported |

Main risk: the `Judgements` generalisation (§5c). If the run lemmas have no cheap rules-tier
form, the theorem holds only at reference runs and the first-order kernel cannot use it. Second
risk: carrying 100k lines of foreign proof, three times IxCK's current `Model/Inductives`
(31.3k), in build time and upkeep.

### 8.2 Re-derivation in IxCK's own theory

**45-90k authored lines** **[estimate]**, revised up from D11 (20-39k) and R28 (35-65k).
Reasons, from what I read:
- upstream's pruned proof of the same theorem, in the same model species, is about 100k lines;
- IxCK's reusable part is the scaffolding (`EnvModelM`, laws, stage pattern), not the fixpoint
  construction, which hard-wires one family and classified slots (§2.3) and has to be replaced
  by a hole operator for nested blocks whichever nested route is chosen (§4);
- the recursor side with auxiliary motives is more than half of upstream's proof, and neither
  earlier note sized it from a proof.

The low end assumes taking the 2k-line set-level layer as text anyway and landing the rest at
half of upstream's size. Main risk: rediscovering, at cost, the dead ends upstream already
pruned (the container kit, the primitive-recursion recursor check: FLIP's unpruned tree was
75.7k in `Model/Inductives`).

### 8.3 Recommendation, sensitivities, experiment

**Port.** It authors roughly half as much, the hard mathematics arrives proved, and the
measured drift on same-species files is low outside run-touching code.

Three most sensitive assumptions:
1. the 67 run lemmas (247 uses) have rules-tier counterparts at modest cost, and a `whnf`
   relation fits `Judgements`;
2. cover can be had for native-route containers without re-routing single blocks;
3. the payload compiles on v4.34.1 over IxCK's base at the churn rate measured on fork-era
   files, and the first-order side scales linearly with executed lines.

Bounded experiment (one week, described only):
- Days 1-2. On a scratch branch, take as text `SetTheory/Derive/LfpTuple.lean`,
  `SetModel/{Access,GraphRec,HoleClose,NestRec,NestRecCls,UnionRec}.lean` (1,967 lines),
  `Semantics/Inductives/HoleMono.lean` (198), `Model/Annot/BlockLfp.lean` (389),
  `BlockLfpMono.lean` (155), with the `lfpTuple` basis constant. Build only those modules.
  Record edits per thousand lines per layer. Expected: near zero for the first seven; the two
  `Model/Annot` files are the first to meet `Key md`, `denoteMeta` and `EnvModelM`.
- Days 3-5. Add `whnf` to `Judgements`; restate `PosD` over it; port the `const` and `pi`
  cases of `posD_red` (`Model/Inductives/NestPosRed.lean:201-223`) and their helper
  `red_whnf`. This meets `whnf_bridge`, `whnf_WScoped`, `whnf_looseBVars` at once and decides
  assumption 1.
- Output: two numbers (churn per layer; run lemmas with and without an existing rules-tier
  form, from a pass over `runlemmas.txt` below) and a go/no-go on the port.

---

## 9. Reading record and next steps

### Upstream at S1 (`445b9cf4a`)
- **Read in full**: `SetTheory/Derive/LfpFam.lean`, `LfpTuple.lean`;
  `SetModel/{Access,GraphRec,HoleClose,NestRec,NestRecCls,UnionRec}.lean`;
  `Model/Annot/{BlockLfp,BlockLfpMono}.lean`; `Semantics/Inductives/{HoleMono,DeclBlock}.lean`;
  `Model/Inductives/{DeclBlockStep,BlockModelRecords,ContSem,LfpCover}.lean`;
  `Verify/Inductives/PosDeriv.lean`; `Kernel/Inductives/BlockTail.lean`.
- **Partial**: `Model/Annot/EnvModelM.lean` 1-260; `Semantics/Inductives/HoleAcc.lean` 1-120;
  `Kernel/Inductives/ClassRead.lean` 1-70, `GenRec.lean` 1-95, `RecCheck.lean` 44-70;
  `Kernel/CheckDecl.lean` 164-214; `Model/Inductives/NestPosRed.lean` 199-223;
  `Term/Const.lean` 20-60, `Term/Syntax.lean` 150-190; DESIGN.md 173-242, 79321-79680,
  92097-92135, 92350-92366, 94685-94697; DESIGN.md at HEAD around 109070, 126500, 127840.
- **Module docstring only**: `NestPosMono, NestPosAcc, PosDerivMono, PosDerivAcc, ContWalk,
  ContAccFrame, ContInst, ContFrame, ContN2, ContAcc, ContAccRel, NestPosOut, NestPosAccKit,
  BlockRecGraph, BlockRecAssembly, BlockStageRec, BlockRecLaw, GenRecFinal, GenRecAssembly,
  GenRecStage, GenRecPre, NestedRecRest, TargetClasses, TargetNodeList, GenNodeList,
  BlockRecData` (all `Model/Inductives/`), `Semantics/Tower/BlockRecTower.lean`.
- **Not opened**: everything else, in particular `Kernel/Inductives/{Positivity,BlockInstall,
  BlockParts,FieldTele}.lean`, `Model/Cover.lean`, `Verify/Inductives/PosDerivInv.lean`,
  `BlockTower`, `SumTower`, `TowerKit`, `BlockStageTables`, `DeclBlockEta`, all of S0 and
  `7efab414` beyond line counts.

### IxCK
See §2.1 (read) and §2.4 (not read).

### Scratch artefacts (session scratchpad; may be cleared)
Under `/tmp/claude-1000/s/931617689106/scratchpad/`: snapshot trees `merge/` (S1), `delmod/`
(S0), `oct4/` (`7efab414`), `fork/` (`ae0c0c4e`); scripts `tools/closure.pl`,
`tools/classify.pl`, `tools/blocks.pl`, `tools/decls.pl`, `tools/sigs.pl`; outputs
`closure.declBlock.txt`, `classify.declBlock.tsv` (per-file three-way table),
`classify.forknative.tsv`, `blk.classes` (declaration classes by name), `runlemmas.txt`
(the 67 run lemmas with use counts), `missing.names`. All are regenerable from
`git archive <commit> ConLeche` and the two repositories.

### Next reading steps, in order
1. `Model/Cover.lean` at S1 (`LfpCover`, `ContCover` `:374`) and `Model/BasisBlocks.lean`
   (upstream Δ 624 code lines): how basis blocks are covered, and whether the invariant can be
   stated for a covered subset. Decides P2.
2. `runlemmas.txt` against IxCK's `Rules/Inversion.lean`, `Verify/Rules/*`,
   `Model/Inductives/NativeJudge.lean`: which of the 67 exist over derivations. Decides
   assumption 1 without building.
3. `git show d260c8fbe` (#443) and DESIGN.md "#443 cont. 3": does S1's `PosD.frame` case rely
   on the vacuity argument?
4. `Kernel/Inductives/Positivity.lean` at S1 (1,672 lines) against IxCK's
   `Frontend/InModel/Nested.lean:681-800` (`nestedOcc?`, `nestedScan`, `nestedAuxOk`): write
   the front gate `G` as a list of checks, and find inputs Lean accepts that the walk rejects.
5. `Semantics/Inductives/DeclBlockEta.lean` and `Model/Inductives/BlockStageTables.lean`
   against IxCK's `TowerEntryLaw`/`projNodeAV`: the one base conflict I found (`projAV`).
6. `git show c1ea11cb0` for the v4.34 proof repairs.
7. IxCK `Semantics/Tower/FixRecI.lean`, `FixRecCoreI.lean`, `SetModel/RecGraph.lean` against
   upstream's `GraphRec.lean`: is the native recursor already a graph lfp, which would make
   the native-route cover bridge cheap?
8. Inspect the flagged-but-unread base definitions `AnnotTerm`, `interp`, `denoteMeta`,
   `WellDenoted` (IxCK against fork): real edits, or matcher artefacts?
9. Open questions for the owner: may `IndCaps` gain `all`, `nparams`, `ctors` (it is stored
   and reaches the circuit)? May single blocks move to the ported installer, retiring the
   native first-order pair?
