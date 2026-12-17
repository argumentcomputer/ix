# R22: attack on D8 (converge revision)

Tree `/home/sam/repos/ix.e2e-soundness` @ `29e4825e0`; Lean `~/repos/clones/lean/lean4` @ `bf4206a44f` (read, not
fetched). Read-only, nothing built. Abbreviations as in D8 (PV, CV, IW, CS, FC, …); `EM` =
`IxCK/Kernel/Model/Annot/EnvModelM.lean`, `PC` = `IxCK/Kernel/Model/PartitionCoherence.lean`, `LK` = Lean `src/kernel/inductive.cpp`.

**Verdict: needs another revision.** It does not need a new design. The capstone shapes are right and most of R18/R14 is
resolved. But capstone 1 as written is **false or unprovable on honest inputs** in four places (B2, B3, M1, M2), and
capstone 2's base (`LeafBase.assumed/agree`, (L)) is **false on every honest partition that assumes a theorem**
(B1). S2, the step D8 calls the C1 fix, is underspecified. On the two readings available it either does nothing or
rejects honest proofs (B4). All are fixable on paper, and each fix is given below.

## 1. Status of R18 / R14 findings

| Finding | Status | Note |
|---|---|---|
| R18 B1 dependencies unpinned | RESOLVED | `PublicFidelity` covers every non-aux key of `r.env` (D8:204-209). New defects in its witness range, M1/M2 below |
| R18 B2 unrestricted `X₀` | **NOT RESOLVED** (model-key half) | `agree` exempts model keys (D8:227), which re-admits R18's own second input, "junk at `auxKey T .model`". See B2 |
| R18 B3 `pub` drops aux | RESOLVED | `EnvModelT` is stated over the whole environment |
| R18 B4 natAssumed / Binding | RESOLVED, over-built | `natCert` is redundant: see §3(e) |
| R18 M1 slot∉asm before builders | RESOLVED | `modelSlotsValid` is kept through S7 (D8:513) |
| R18 M2 recBlock | RESOLVED in design | §2.2 checks: canonical, complete, unique |
| R18 M3 fall-backs | RESOLVED | All three branches become `none`. :3562 is not legitimate for a recr-only `recBlock` (`wRecMajorIndAddr?`, CV:2310-2321) |
| R18 M4 admissibility | RESOLVED in design | Gaps in M5/M6 |
| R18 M5 security events | RESOLVED | But `Blake3CollisionWitness` takes `List ByteArray` while leaf bytes are `ByteList` (needs a conversion and a hash-equality lemma) |
| R18 M6 Eval/Binding meaning | **RESOLVED WRONGLY** for Eval | M3 |
| R18 M7 gate | RESOLVED | — |
| R18 M8 proof timing | RESOLVED | — |
| R14 blocker pre-annotation | RESOLVED (option A) | Honest `.prj` nodes name the actual structure, which is in `refs`, so A sees them |
| R14 MF1-MF6 | RESOLVED | MF1 adds `keyEqFO hd.name sn`, which is stricter and fine |

## 2. BLOCKERs

**B1. The aggregate base uses exact equality, but assumed and owned installs differ on every honest partition.**
- Assumed theorem and opaque records are parsed **without** their proof bodies (`parseWConstantAssumedWithRefs`,
  IW:2997-3008), so the assumer's `.thmInfo` value differs from the owner's.
- The same holds for the reducibility hint: `defnInfo … hint`, where the hint is from `Store.readHint`, is
  unauthenticated, and is per leaf (PV:142).
- This is why the existing coherence notions compare `canonCoherent` (PC:531-534; `EnvExtCoherent` PC:1395;
  `CoherentAssumed` PC:2902), which erases theorem values and projection-table guards.
- D8 uses `=` in `LeafBase.assumed` (D8:225), `LeafBase.agree` (:227) and (L) (:390).
- Input: leaf 0 owns `theorem t : True`. Leaf 1 assumes `t` and owns `def h := t`.
  - `X₀.find? t` is the owner's proof term, but `ci` in `r₁.assumedConsts` has no proof, so `assumed` fails.
  - (L) fails for `r₁`.
  - The same happens with two leaves that own the same `def f` with different `p.hints`.
- Capstone 1 (F) has the same fault. `Installs`'s `.thmInfo` arm compares `Rules.Annot 0 v v'` (D8:188-190). On the
  assumer that is false unless S7 makes the assumer parse proofs, which is the perf regression the skip exists to avoid.
- **Fix:**
  - compare `canonCoherent ∘ eraseHint` in `assumed`, `agree` and (L);
  - drop the value from `Installs`'s theorem arm (theorems are never unfolded; IxCK `Env.lean:512-519`);
  - say in S7 that assumed theorem bodies stay unparsed.

**B2. Capstone 1 (T) is false for bases that `LeafBase` admits.**
- `agree` exempts `isModelAux` keys.
- The conclusion requires `EnvExtCoherent r.env X` with `X := installIdempSpec X₀ r.env.consts`. Its `find` field
  covers every key (PC:1395-1400), and `installIdempSpec` keeps the first writer (FC:217-222).
- Input: leaf `r` owns `PTree` with model slots `M_B`. `X₀` is another owner's environment: the same public `PTree`
  and recursors, model `M_A` at `auxKey PTree .model`, and `EnvModelT` holds.
- `LeafBase` holds, `X` holds `M_A`, and `EnvExtCoherent r.env X` is false.
- This is R18 B2's second input, and it is also Q1 surfacing inside capstone 1.
- **Fix:** restrict (T)'s coherence to `¬isModelAux` keys and prove that no public step reads a model key. Or remove
  the exemption by making models canonical (O1 alternative, §7).
- Also check the order: `r.env.consts` is newest-first, so `installIdempSpec X₀ r.env.consts` installs in reverse
  chronological order. The existing theorem (CS:1089) gives only `∃ X'`. Use `.reverse` or keep the existential.

**B3. (F) is unprovable on honest modeled blocks: the recursor family's record is not in `st.order`.**
- `loadModelAdviceStore` stores `recBlock` with `recordLoadedConst` and enqueues only `recDeps ++ advice`
  (PV:861-891, 966-968).
- `order` grows only on `.exit` (PV:1412-1424).
- The block step installs the family at public keys `keyOfAddrWith rt mk (mutMemberProjAddr recBlock j)`
  (CV:3580-3612, 3704).
- `plainIndMembers` gives "types and constructors only" (D8:171), and the (F) witness ranges over `a ∈ r.st.order`.
- Input: `inductive PTree | mk : List PTree → PTree`, subject `def x : PTree := .mk []`. `PTree.rec` and `PTree.rec_1`
  are in `r.env` at non-aux keys, but no `a ∈ order` decodes to them.
- `synthRecIfMissing` (CV:2733) has the same problem whenever it fires, since it has no record at all. S7 deletes it
  only "if E8 allows" (D8:807).
- **Fix:**
  - quantify the witness over every hash-checked loaded record (`constTrieLookup r.st.consts a ≠ none`);
  - make the deletion of `synthRecIfMissing` unconditional, or give `plainConstsOf` a synthesized arm.

**B4. S2 as specified either does not stop the C1 class or rejects honest proofs.**
- Today `advDisjoint` tests only `recBlock ∉ asmSet` (PV:897-901), and `modelSlotsValid` tests only `slot ∈ advice,
  ∉ asmSet` (CV:3488-3496).
- D8 widens the public side to "every loaded non-advice record" (D8:506-508).
- Records carry no provenance. The only notion is `adviceSet` membership, and a slot is in `pHead.advice` by
  construction (`modelSlotsValid`).
- Reading 1, `adviceSet`: Fixtures' payB pattern (CV Fixtures.lean:2305-2322: `D` in `pHead.advice` and used as a
  `recModel` slot) passes S2. `D` is "advice", so it is never a "non-advice record".
- Reading 2, claim-walk provenance: I2 §3 applies. Tags are byte-identical to `Bool`/`Ordering` (1,766 honest
  offenders), so every honest run that loads a modeled block and a user of `Bool` is rejected.
- The check also runs inside `loadModelAdviceStore`, before the walk has loaded all public records. It must run
  after collection.
- "S2 alone stops C1" is moot for the pre-fix input, which is already rejected by the level guard (IW:5394;
  `1f109ec44`). For the slot-is-public class it is false under reading 1.
- So S6's "verdict-neutral" premise (D8:802) is unsupported.
- **Fix:** use I2's V2. After collection, no `dom st.modelKeys` (slot) address is reachable from
  `seeds ∪ assumedSet` along `refs` and owner edges; use a fueled walk. Honest runs give 0 such references (I2 §3).

## 3. MUST-FIX

- **M1. (S) is false for `.muts` seeds.**
  - `seedStored` maps a block address to its members (CV:7692-7702). D8's
    `(r.env.find? (keyOfAddr r.rt a)).isSome` finds nothing at `.id blockAddr`.
  - Input: a CheckEnv whose owned leaves list a block address.
  - Fix: state (S) as `seedsStored … = true`, or as `∀ c₀ ∈ plainConstsOf … a, (r.env.find? c₀.name).isSome`.
- **M2. `Rules.Annot` has no projection-function constructor** (`Rules/Annot.lean:27-48`). Q7 is answered: after S5,
  (F) is false on every honest `.proj` over a modeled structure.
  - Fix: S5 adds a [K] `Annot` constructor, `.proj sn i e ↦ mkAppN (.const (projFnName T i) us) (ps ++ [e'])`.
  - The `projFn`/`projTable` aux keys the subjects reach are outside (F) (`k.isAux = false`). Either justify by
    lemma that they are functions of the block (D6:175-190), or add them to (F).
- **M3. `EvalMeaning` cannot be unconditional.**
  - Eval has a compositional arm (PV:2003-2006, 2033-2036): validator 3 does not mean "no assumption tree".
  - Assumed values are installed unchecked, so a model of `r.env` need not exist.
  - Fix: state (K)-eval under `∀ X₀, LeafBase`, or reject compositional Eval.
- **M4. `hleaf` hides the STARK layer.**
  - The existing results are probability bounds of the form `prob(accept ∧ ¬IxVMCompiledConclusion) ≤ …`, under
    pinned-artifact hypotheses (`compiled_ixvm_package_single_run_soundness`, CompiledChain.lean:2126-2172). They are
    not a deterministic `∃ p, verify p = 1`.
  - For n leaves inside a recursive aggregate, the top level needs a union bound and an extractor per leaf. Name the
    theorem (candidate: `CompiledIxVMAggrE2E.lean:1345ff`).
  - `hadm` (`ChildPinnedAdmissible`, AggrTreePinned.lean:69-78) is a property of the **prover's child vk/proof
    bytes**. It is dischargeable only if an executed digest check pins each child vk; name that check.
  - `hcov` is dischargeable by taking `tbl :=` the witness's preimages; say so.
- **M5. Admissibility must check one universe over the *flattened* family.**
  - Lean rejects a block whose auxiliary types live in a different universe (LK:279-282; the aux declaration goes
    through the same check).
  - Input: `inductive T : Type | mk : Nonempty T → T`. Its `Nonempty_aux : Prop`, so Lean rejects it. IxVM-C
    classifies it modeled (`ctorsHaveNested`), and a trivial model exists.
  - D8's `block_elim` port says "across the block" (D8:578). Make it "across the flat family".
  - Also specify the whnf environment for positivity: block types as axioms, with no recursors and no models
    (LK:453-458, Lean issue #16649).
- **M6. `isModelAux k` does not exist on keys.** The only `isModelAux` takes a `ConstantInfo`
  (`Ix/IxVM_A/Consistency/Statement.lean:523`). Define it.
- **M7. S5 and S8b are not "not more permissive".**
  - S5 newly accepts `.proj` on modeled structures, which HEAD rejects (CF:2187-2207).
  - S8b's `leafRun?` gives self-contained validator-4/11 claims `primEnableForPlan` where they had `.basic` caps.
    `strOfList` is never disabled by `primDisableBySteps` (CV:5755-5765), so `String.ofList` folding turns on.
  - Relabel both as completeness steps and gate them with a 0→1 diff that is justified per input against Lean. Or
    use `PrimEnable.none` for self-contained claims.
- **M8. The repair count is low.** There are 16 `unfold runCertifiedKernelTrie` sites, not "about 8": 6 in PG
  (4538, 5614, 8362, 11703, 14795, 16496), CS:1147 and 4076, PrimEqnsBridge:307 and 379, Soundness:483 and 569,
  EvalSound:1325, VS:3553, PartitionCoherence:583 and 1177.

## 4. §1 details

**(a) Types.**
- `p.index` (PV:105), `ClaimKind` (Wire.lean:1136), `PrimEnable.any` (PrimEqn.lean:144) and `FinalEnv.prim` exist.
- The cited lemmas exist: CS:3144, CS:856, PrimEqnsBridge:1624, AggregateSpec:1049, AggrTreePinned:605-632,
  FC(Verify):417.
- The new definitions (`leafRun?`, `runSteps`, `plainConstsOf`, `Installs`, `PublicFidelity`) are executable or
  plain relations. They are not models in disguise.
- `plainConstsOf` returns `ConstantInfo`, but every source it is "cut from" returns `Declaration × Bool` with a
  hint argument (IW:5373-5459). The conversion is unspecified: opaque to axiom, `.quot` to the pinned block, the hint,
  the `pre` bit.

**(b) No new twin.** `verifyClaimStore` calls `leafRun?`.
- The all-or-nothing pre flag for self-contained claims (D8:709-711) needs an input to the planner that `leafRun?`
  does not pass.

**(c) Vacuity.**
- Self-contained witness `Env.empty`: `EnvModelT.empty` (FoldJ.lean:116), `PrimEnableValidND.empty`
  (CoreFastThmBlind:992). Fine.
- Caps are unconstrained by `Installs` (D8:193). Add `caps = capsOf block`, or rely on `caps_ok` (EM) and say so.

**(d) The four tests.**
- C1 pre-fix: (F) fails, as D8 says (`Annot.const`, Annot.lean:31).
- Rewrite: (F) fails, but only once M2 is fixed. Before that, (F) fails on honest inputs too.
- Owner/assumer: (L) fails. Under B1, (L) also fails on honest inputs, so the test does not discriminate until B1 is
  fixed.
- Wrong Nat op: `LeafBase` is unsatisfiable through `model` alone (below).

**(e) `AssumedNatOpsCertified` is unnecessary.**
- `EnvModelT` contains `EnvModelM.nat_ops` and `div_mod` (EM ~108-116; `NatOps`, Annot/Laws.lean:56-68): every
  Nat op stored as a definition satisfies its equations in the model.
- With `LeafBase.assumed`, a multiplication-bodied role-41 op already makes `model` unsatisfiable.
- The aggregate discharges it from the Binding leaf's model.
- Delete `natCert` and E9's naming task. Keep `prim`, whose weakening needs `PrimOpsPreserved`
  (CoreFastThmBlind:995-1001), not bare `EnvExt` as N1 claims (D8:611). The "S11 blocked" at D8:240 should say
  N3/P3.

**(f) Remaining freedom.**
- Hints change public constants (B1).
- Advice adds checked, plain records at public keys (tags = `Bool`). This is harmless.
- `recBlock` is closed by unique-in-leaf.
- Models live at model keys (B2).

## 5. §2 (aggregate)

- The default policy matches `{3,10}`, unconditional:
  - the aggregate rejects `--binding-proof` (FormalAggregate.lean:1466);
  - 4→3 only through `aggr_discharge_binding`;
  - an 11 root and conditional roots need flags (ClaimPolicy.lean:319-337).
- The default compiled route verifies a **shrunk** envelope (FormalAggregate.lean:1505-1526), one layer above
  `verifyAggregateRoot`; name it.
- RISK: if any tree leaf is not a kernel kind (Contains or eval-root shapes 12-18), `mapM leafRun? = none` and the
  theorem is false. Filter `kernelLeaves` by kind.

## 6. §3 (new checks)

**(c) Honest rejects.**
- `Lean.Elab.InfoTree` nests through `PersistentArray`, whose `root : PersistentArrayNode α` is itself nested through
  `Array` (Lean `Data/PersistentArray.lean:21-23`, `Elab/InfoTree/Types.lean:318-324`). O8 rejects it, which also
  rules out a CheckEnv of Lean core. This is not a regression (genNested declines it today), but D8's "no honest
  input" is wrong. Record it in the register.
- R18's index occurrence `(fun _ => Nat) (@Eq Type Nat T)`: Lean **accepts** it (whnf removes the occurrence), and
  D8's flow rejects it. D8:677-679's "as it fails in Lean" is wrong. It is stricter, which is fine; record it.

**(d) Isolation.**
- D8:509-511 allows only "public records and slots of the same payload". The models reference the generated
  `aux`/`tag`, which are non-slot advice of the same payload (I2 §3: "always reference the generated aux/tag"; 30 of
  142 helpers reference slots).
- Read literally, it therefore rejects every honest payload. Allow "any record in this payload's advice list".
- Note also that `closureOk` has never run on a self-contained honest payload: there is no channel-7 positive
  fixture (I2 §2). E2 must include one.

## 7. O1-O8

- **O1: prefer the alternative.**
  - What it deletes: channel 7, which means `loadModelAdviceStore`, witnesses, the closure and slot checks,
    `modelKeys`/`keyOfAddrWith`/`buildRefKeysTreeWith`, `adviceSet`/`modelRecBlocks`, about 1.5-2.5k executed lines.
  - It also removes S2, B2, B4, Q1/O5/P5's redundancy lemma, I2, and the `ModelKeysOnlyAux`/`ModelAdviceRemapsAddr`
    proofs.
  - Cost: port `genNested`/`genMutual` (IxCK `Frontend/InModel`, 3.1k lines) to first-order executed code, about
    3-5k lines. The circuit grows per modeled block. The models are still kernel-checked as today.
  - The soundness difference: with advice, cross-leaf agreement fails at model keys and the C1 class lives in the
    advice. With generation, models are a function of the bytes, so agreement holds on all keys.
  - Decide it before S2/S6/S7.
- **O2:** syntactic type equality is simpler and stricter. Anonymous Ixon recursors are generated, so E4 decides.
- **O3:** A, as R14 says.
- **O4:** all-or-nothing is fine.
- **O5:** see O1.
- **O6, O7, O8:** fine, apart from the O8 wording.

## 8. Unspecified, to be invented

- `prepareLeafStore`: Binding's prefix differs. It has spec and `allRolesBoundB` checks, role plus evidence work
  items, and no asm set (PV:2057-2075).
- `leafPost`.
- The four `plain*` helpers, including the conversion and the hint.
- `isModelAux` on keys.
- `EvalMeaning`/`BindingMeaning` ("∃ env replaced").
- `stepLeaves`, `childClaimDigest`, `isBinding`, `rootClaim?`, `c.subjects`, `leafHashedBytes`.
- `leafStepAt` (refers to D7 §3).
- The four `modeledAdmissibleFO` parts ("port from" about 2.4k lines of Aiur).
- `projFnConsts`.
- S2's two rules.
- The unique-in-leaf check.
- The positivity whnf environment.
- "As today": the post-checks; the natives; opaque to axiom; the pre flag per path.

## 9. Additional claims from the coordinator (checked in the code)

| # | Claim | Verdict | Does D8 handle it? |
|---|---|---|---|
| 1 | `checkIotaRule`/`checkIotaThm` let a propositional equality become an iota rule, and nothing checks canonicity | **TRUE.** `checkIotaThm` (MOD:68-152) requires only that the theorem `rec … (C x) = rhsS` exists, with `rhsS` defeq to the rule's applied rhs (`ops.isDefEq … rhsS rhsApplied`). Any proved `rhs` is accepted. A model exists, so this is sound, but it is more permissive than Lean | **Yes in design.** S3's `modeledRecsCanonicalFO` uses syntactic rule reconstruction, ported from KC:2740-3031. It is the bulk of S3's 1,200-2,000 lines (D8's own figure), plus the E4 risk. Proving "the accepted list is canonical" without an executed check is indeed impossible, and D8 does not try. On `recBlock` in the plain reading: D8 has `plainRecFamily`, but the family's record is not in `st.order` (my B3), so this part is not handled |
| 2 | A non-positive mutual Prop pair is accepted on the modeled route | **TRUE today.** Input: `A : Prop \| mk : ((A→False)→False) → A`, `B : Prop \| mk : B` (two types, so wire-modeled). Model: `A_m := True`, `mk_m _ := trivial`. A prover-supplied recursor with `rec_m M m a := m (fun f => f trivial)` (proof irrelevance). The iota theorem holds by `rfl` up to proof irrelevance. `checkModeled` (MOD:796-836) checks only types against the model and the iota theorems | **Yes.** `modeledCtorsOkFO` is Lean's whnf-based `check_positivity`. `(A→False)→False` is a Pi whose domain mentions `A`, so it is rejected (LK:424-441). D8 ports the whnf version (`check_modeled_pos_aug`, KM:1215-1265), not a syntactic one. It omits the whnf environment, which must hold the block types as axioms with no recursors or models (LK:453-458, issue #16649); see M5 |
| 3 | The marking cannot be done in IxonWire, and the pre-slot checks and assumed path break | **Half true.** `wSingletonToDeclPreWith` (IW:5373) has no `LoadedEnv`, and `blockIsModeled` needs `st` (CV:2959). The marking therefore needs a new argument (the set of modeled iPrj/ctor addresses) computed by the CV caller, or computed inside the decoder from `consts`. But once a root is `.okUnannot`, `checkPreSlotType` and `checkPreSlotDefVal` return `true` (CV:5372-5399), and `finalizeAssumedExpr` annotates (CV:3950-3953). So the pre-slot and assumed-path concerns are handled by option A | **Partly.** D8 names the IW functions and a "memoized `blockIsModeled` lookup" (D8:627) but not the plumbing. It also does not say how this fits `plainConstsOf rt consts blobs`, whose `ConstantInfo` result has no pre bit, or what happens when `blockIsModeled = none` (container not loaded). Fix: compute it from `consts` inside the plain decoder, and let `none` force `.okUnannot` |
| 4 | Single builder unifies reading, not installation | **TRUE.** Owned steps are installed by `checkDeclTrieFinal` (annotation against the running ctx, or the pre path). Assumed steps go through `finalizeAssumedExpr`/`normAssumedIndType` against `trie₀`, then `advanceAssumedListFinal` (CV:5981-6094; FC:110-123). Assumed theorem bodies are not even parsed (IW:2997) | **Partly.** D8 asks for the prefix-determinism theorem (§1.3 step 3, "annotation congruence", P1) and the pre-flag lemma (§2.9). But D8:429 overstates: one builder makes the *read* declarations equal, not the installed ones. Installed equality holds only up to `canonCoherent` and hints (my B1) |
| 5 | Drivers are not equal; prove directly from `runInterleavedWith_conditional_sound` and delete | **TRUE** (pre flag global vs per step; `.basic` vs `.withPrim` caps; and `primEnableForPlan` for self-contained 4/11, my M7) | D8's S8b already re-bases onto `runInterleavedWith_conditional_sound_keptIn` (D8:704-706). S8a (redefine through `runSteps` and repair 16 `unfold` sites) only buys a stepping stone whose lemmas S8b deletes, and it changes the shipped caps (E6). **The suggestion is cheaper and equally sound: drop S8a.** The condition is that P6 deletes the old capstones only after the new ones are proved |
| 6 | An aux-free base breaks the fold; require disjointness and erase theorem values | **D8 does not require an aux-free base**; that was R18's fix, not D8's. D8's `LeafBase` still does not compose: exact `=` fails on theorem values and hints (B1), and model-key disagreement falsifies (T) (B2) | **Not handled.** Erasing theorem values: yes, adopt it (my B1 fix). Disjointness from the leaf's owned keys: **reject.** It is false on honest trees: the Binding leaf, listed first, owns every role constant that a validator-4 CheckEnv leaf may also own, and shapes 6-9 permit overlapping owners (R15). Use equality up to `canonCoherent ∘ eraseHint` on non-model keys, plus either the no-model-read lemma or canonical models (O1 alternative) |
