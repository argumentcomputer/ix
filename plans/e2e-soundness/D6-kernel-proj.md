# D6: projections on modeled structures (kernel design)

Tree: `/home/sam/repos/ix.e2e-soundness` @ `bd5dc3815`. Read-only. Nothing was built or run.
Inputs: R10, R11, D1b §C.4 and I4 (execution, which arrived mid-task and changes §1).
Lean reference: `~/repos/clones/lean/lean4` @ `bf4206a44f` (2026-12-02). Not re-fetched.

## 0. Summary

- **Finding (a false lemma).** Goal (2), read literally, asks for a projection table on modeled
  structures with `.proj` interpreted by the table. Under the modeled route's semantics (public
  `T` denotes the prover's model, `cvalModeled`, `Semantics/Decl.lean:73`), that reading **cannot
  be modelled**:
  - `Denotes.proj_table` (`Denotes.lean:189-191`) gives `.proj T i e` a value that depends only
    on `e`'s value (`projVal`, `Denotes.lean:145-148`). It ignores levels and parameters.
  - An admissible adversarial model can make the constructor's images at two parameter values
    coincide as sets while their fields differ (§4.2).
  - `ProjLaw`'s iota clause (`Denotes.lean:451-459`) is then unsatisfiable.
  - The existing `off ≥ 2` / `projChainKey` chain reading (`Denotes.lean:129-148`) has the same
    defect. No executed code installs such a table today.
  - No Lean-expressible model theorem rules the collision out, because it is a statement about
    two different types.
- **Chosen design (D).**
  - Native route: unchanged. Its table is semantically sound because tower carriers store their
    fields.
  - Modeled route: keeps projection **functions** as the semantic carrier of `.proj`. They are
    level- and parameter-indexed constants, which the existing soundness argument (`consProjFn`)
    already covers.
  - Everything public is derived from the block bytes:
    - the projection function's type is built from the public constructor, and the model is
      only pinned against it;
    - the projection function's rule is built from the public constructor, as today;
    - eligibility comes from block shape;
    - the caps are fixed (`{}`).
  - The kernel's **annotation pass** turns a `.proj T i e` on a modeled `T` into
    `projFn_i.{us} ps e`, with `us` and `ps` read from `e`'s inferred type. This is the same
    category of change as the ζ-reduction annotation already performs. Every rule Lean has for
    `.proj` (typing, `proj (mk …) ⇝ a_i`, congruence, and no eta when recursive) holds in
    lockstep for the resulting term (§2.4).
  - Both recursor rewrites are deleted (`tryProjRewriteDefn`, `Frontend/ProjRec`).
  - The prover no longer chooses the route: `nativeParts?` alone decides.
  - The three inductive checkers become one definition plus fast instances tied to it by
    equality.
- **What D does not do.** It does not put `.proj` nodes for modeled structures into stored
  terms. That literal form of goal (2) needs a new carrier semantics for nested inductives
  (§7, Q1).

## 1. Current state

### 1.1 Which checker each shipped path runs

| Path | Inductive checker | Projection support on a modeled structure | Theorem it rests on |
|---|---|---|---|
| **IxVM-C** (`runCertifiedKernelTrie` → `checkDeclTrieFinal`, `FinalCheck.lean:404`) | `.indDecl` arm `FinalCheck.lean:502-533`. The **model's presence** picks modeled (`:512`). `checkModeledFO` (`NativeFast.lean:2052`) is shown equal to `checkModeledFast` (`Verify/NativeFast.lean:2605-2637`, `Checker/Indexed.lean:373`) | **None.** No projection function, no table, caps `{}`. I4 confirms by execution. `.proj` on the structure is declined in annotation (`Cached/CoreC.lean:2482-2485` and the matching branch in each core copy) | `checkDeclTrieFinal_step` (`Verify/FinalCheck.lean:1268`, the modeled case at `:1910`) → `checkModeledFast_rulesJ` (`Verify/InductivesFast.lean:1116`) → `DeclIndRunJ` (`Semantics/DeclIndJ.lean:376-386`), which has **no projection phase** |
| **`ixck` / IxCC kernel use** | `Cached.checkDecls`. Modeled = `checkIndDeclSF` (`Cached/CheckerC.lean:239-273`), which mirrors the reference `checkModeled` (`Inductives/Modeled.lean:796-836`). The route is decided by the recogniser alone (`Checker.lean:446-448`) | Projection functions (`checkProjFnS`, `CheckerC.lean:156`), with the **type copied from the model** (`Modeled.lean:502-514`). Caps come from **optional model theorems** (`indBlockCaps`, `:727-737`) | `model_exists` (`MainTheorem.lean:57-74`), via `Cached.checkDecls_sound_cfg` |
| **Reference** `checkDeclsPure` / `checkDecl` (`Checker.lean:446`, `Silent.lean:421`) | `checkModeled` | as in the row above | fixtures (`IxCK/Fixtures/MutualPairRen.lean`), I4 |
| **IxVM-A** (Aiur) | `KernelModeled.lean`. The route is `block_is_modeled` (`:92-110`: ≥2 types or a syntactic nested occurrence) | **Native `.proj`** on members that have 1 constructor, 0 indices, a never-zero sort, at least one field and no negative occurrence (`modeled_proj_eligible`, `:3308-3333`). Typed from the constructor telescope (`KernelInfer.lean:115, 237-298`). Projection models are checked as witnesses (`check_projs`, `:2447`). No rewrite in the circuit | `IxVM.consistent` is an uninstantiated interface (`Ix/IxVM_A/Consistency/Statement.lean` header). The reader it trusts is IxCK's, **with** ProjRec: `Refinement/Audit.lean:454, 1210` carve out `IsProjFnAt` |

So **three different environments** come from the same bytes (I4's tables), and two
model-existence chains talk about different installs. Neither chain claims equality with the
other.

### 1.2 How `.proj` is typed and reduced

- **Table data.** `ProjTable` and `ProjEntry` (`Env.lean:402-459`) hold a body per field
  `F_i[p⃗, f_j ↦ .proj T j #0]`, the Prop guards, and `off`. Native builds them in
  `checkStructProjTableFast` (`NativeFast.lean:1215-1225`) from the annotated constructor via
  `structProjBodiesFO` (`:387-406`; `structProjArgP T i` puts `.proj` nodes in place of earlier
  fields). The guards are `structProjGuardsFO` (`:367-384`) over field sorts inferred by
  `checkStructFieldSortsIFast` (`:1304`).
- **When native installs a table.** `checkNativeTableFast` (`:1509-1526`) installs one whenever
  there is one constructor and `nIdx = 0`, **including recursive structures**: fixpoint carrier,
  `off = 1`. The caps (`nativeCapsAtFO`, `:250-263`) are:
  - `eta = (nIdx = 0) ∧ ¬Prop ∧ ¬rec`;
  - `unitlike = (nIdx = 0) ∧ (0 fields)`.
- **Typing.** `Core.lean:1391-1420` (infer) and `:2032-2064` (annotate) type `.proj` only
  through `findProj?`. With no table they throw `notImplemented "projection on a
  non-structure-like type"`. The same holds in `CoreFinal.lean:2204-2211`, `CoreC.lean:2466-2486`
  and `CoreFast.lean:1008/1162/1962/2264`.
- **Reduction.** `Core.lean:1178-1200`: the table entry's constructor must match.
  `projCertAt`.
- **Projection-function constants** (`projFnName`, `Env.lean:631`). They exist only on the
  reference and Cached modeled path. A projection function is a degenerate recursor with one rule
  from the public constructor (`checkProjRule`, `CheckerBase.lean:337-370`), with:
  - type: `mty.renameConsts projBack` (R10);
  - users: the kernel only. User terms cannot be declared at the key (`keyIsProjFnShapeFO`), and
    no frontend or wire key produces one (I4). The kernel reads it through
    `structEtaProjCerts`/`etaProjs`/`recSlotsAll` (`Core.lean:538-555, 582-615`;
    `CoreFinal.lean:906-1020, 1714`; `CoreFast.lean:678-792, 1489`) for eta and the
    stuck-major rescue on families that have `caps.eta` with projection-function slots;
  - on IxVM-C there are none.
- **Semantics.**
  - `.proj` is read by `Denotes.proj_table`/`proj_fst`/`proj_snd` (`Denotes.lean:189-199`).
  - Projection functions are read through `consProjFn` (`Semantics/ProjFnFacts.lean:62-…`):
    `cval projFn_i := cval proj_i_m`.
  - Their type's denotation is moved from the model type by the syntactic roundtrip `hround`
    (`:72-73, 108-124`).
  - `EtaFnLaw` (`Denotes.lean:564-579`, `Model.eta_fn`) covers eta through projection functions.

### 1.3 Why the rewrites exist

- The kernel declines `.proj` on every family without a table (above), and the modeled route on
  IxVM-C installs neither a table nor projection functions.
- The elaborator spells every projection function `S.f := λ p self, .proj S i self`. So without
  a rewrite, the first projection of a mutual or nested structure-like declines.
  `ProjRec.lean:13-32` names `Lean.Meta.Grind.AC.DiseqCnstr.lhs`, a mutual member.
- The user's 2026-09-06 ruling was "replace these projection functions, only for mutual (not
  direct) inductives, by recursor applications, before installation" (`ProjRec.lean:34-37`). It is
  implemented twice:
  - IxCK reader: `Reader.lean:1432-1437, 1723, 1812`;
  - IxVM-C: `ClaimVerify.lean` `wProjDefnTarget?` `:6185`, `projRecValueFO` `:6363`,
    `inferFieldSortFromType` `:6415`, `findRecForStruct*` `:6459-6507`,
    `tryProjRewriteDefn*` `:6512-6648`, and call sites `:6671, 6697, 6911, 6986, 7102, 7412`
    and `8137-8155`.
- R11 §2 and §6 shows the rewritten value is not definitionally equal to the original in Lean for
  recursive owners.

### 1.4 Lean 4 (checked against the clone)

- `infer_proj` (`type_checker.cpp:240-284`): one constructor, the type's argument count equal to
  params plus indices. **There is no recursion test.** The field type comes from the constructor
  telescope with earlier fields replaced by `mk_proj`. There is a Prop restriction (`:266-283`).
- `reduce_proj_core` (`:412-433`): any constructor application of that inductive, with no
  recursion test.
- Eta needs `is_non_rec_structure` (`inductive.cpp:28-33`: one constructor, no indices,
  `!is_rec`):
  - structure eta: `try_eta_struct_core`, `type_checker.cpp:886-920`;
  - eta-in-iota: `to_cnstr_when_structure`, `inductive.h:61-66`;
  - unit-like: `type_checker.cpp:1186-1187`.
- `is_rec` is block-wide and syntactic over constructor binder domains (`inductive.cpp:296-312`).
- So for every nested or recursive-mutual member, Lean has `.proj` and **no** eta of any kind.
  IxCK native already matches this for direct recursion (`off = 1` table, `eta = ¬rec`).
- Lean also accepts `.proj` on indexed single-constructor families. Ix declines them everywhere,
  which costs completeness only.

## 2. Design D

### 2.1 One route, decided by the bytes

- `FinalCheck.lean:510-516` becomes
  `match nativeParts?FO nP block with | some p => checkNativeFast env p ctx.natOps | none => checkModeledFO env block ctx.natOps`.
  The lookup of `auxKey p.cvT.name .model` at `:512` is deleted.
- This is the decision `Checker.lean:446-448` and Cached already make. Advice for a native-shaped
  block is then never read: the kernel ignores it, and loading it does no harm.
- IxVM-C's `blockIsModeled` (`ClaimVerify.lean:3604-3639`) decides which blocks *load* channel-7
  advice. It should be replaced by the kernel predicate `(nativeParts?FO nP block).isNone`, or
  tied to it by one equality lemma, so that only one decision exists.
- IxVM-A's `block_is_modeled` is a second, hand-written copy. It needs a refinement lemma
  against the same predicate (Q4).

### 2.2 What a modeled block installs (one definition)

`checkModeled` (`Modeled.lean:796`) becomes the only modeled definition. Its body for **every**
block:

1. `recsFormSuffix` and the member checks are unchanged (`checkIndMember … {}`).
   - **Caps are `{}`** for every member. This deletes `indBlockCaps`, `checkEtaThm`,
     `checkUnitThm` and `ctorResidualOk` (`:589-683, 726-781`).
   - Reasons:
     - Lean grants no eta or unit-likeness to recursive members, which is every nested member
       and every recursive mutual member.
     - The remaining non-recursive mutual members losing eta and unit-likeness costs
       completeness only.
     - IxVM-C already installs `{}`.
2. The recursors are unchanged (`checkIndRecs`). The installed recursors are already determined
   by the bytes (R10 §5).
3. **Projection phase, for each eligible member.** This replaces the single-type arm
   `:814-833`. `T` with constructor `C` is eligible when:
   - it is the only constructor of `T`;
   - `ctorTargetsFam C.type T lps nP nF` holds (no indices), as at `:709-713`;
   - `piResultNeverZero cvT.type` holds;
   - `nF > 0`.

   This matches IxVM-A's `modeled_proj_eligible`. The never-zero condition makes Lean's Prop
   guard vacuous, so no guard data is needed. For each field `i` of an eligible member:
   - `pty := projFnTy T C lps nP nF i cvC.type`. This is a new pure function, the
     `structProjBodiesFO` walk with `mkAppN (.const (projFnName T j) lps) (params ++ [#0])` in
     place of `structProjArgP T j`, closed by the parameter Π's and `∀ (s : T p⃗)`.
     - Outline: `instPisAtLiftFO` at the parameters, then `structProjBodiesGoFO'` with the
       projection-function argument, then `replacePis`.
     - It is **computed from the public constructor**, never from the model.
   - Model witness:
     `env'.find? (projModelName T i) = some (.defnInfo mcv _ _)` with
     `mcv.levelParams = lps` and `pty.renameConsts fwd == mcv.type`.
     - `fwd` is the **block renaming** (every block name ↦ `auxKey _ .model`) extended with
       `projFnName T j ↦ projModelName T j`. Today's `projFwd` (`:470-476`) renames only `T`
       and `C`, which rejects mutual members whose fields mention siblings.
     - This keeps `consProjFn`'s `hround` syntactic, so its proof is untouched (§4.1).
   - `checkProjShape` and `checkProjRule` (`CheckerBase.lean:320-370`) and `checkProjIota`
     (`Modeled.lean:525-566`, at `fwd`) are unchanged.
   - Install `.recInfo ⟨projFnName T i, lps, pty⟩ nP nP [projFnRule …]`, as at `:585-587`.
   - Deleted: `checkProjTy` and `projBack` (`:460-467, 500-514`), and the `isSome` skip in
     `installProjFnStep` (`:720-724`).
   - An eligible member **must** have its projection models. A missing one rejects, so the
     installed set is a function of the bytes and not of which advice is present.
4. `checkModeledFast` (`Indexed.lean:373`) is **deleted** as a twin.
   - `checkModeledFO` gets the projection phase as first-order code. Its equality theorem is
     restated as `checkModeledFO env block = checkModeled .verified (fastOpsSilent …) env block`
     (`Verify/NativeFast.lean:2605-2637`).
   - `checkProjIota` re-enters the circuit; the docstring at `Indexed.lean:369-372` says it was
     omitted for size. Its cost is one theorem lookup plus two `checkIotaSidesTy` calls per
     field.
   - Cached `checkIndDeclSF` (`CheckerC.lean:239`) and `checkProjFnS` are changed the same way.
     They keep their existing tie in `Verify/Cached/ModeledRun.lean`.

### 2.3 Equivalence of the routes

- The two routes are now **disjoint by construction**: one predicate on the bytes picks exactly
  one of them. The lemma "if both accept, they install the same constants" is vacuous.
- The useful statement is that the installed list is a function of the block bytes:
  `checkModeled env block = .ok env₁ → checkModeled env' block = .ok env₂ → added env₁ = added env₂`
  for any two advice environments `env`, `env'` that agree on the block's dependencies. It holds
  because:
  - every installed field (`cvA`, rules, `pty`, rule rhs, caps `{}`) is computed from `block`,
    `nP` and the dependency constants;
  - the advice appears only in `unless` guards.
- I recommend proving this as one lemma by inspection of `checkModeled`. It is the fidelity
  premise D1b's capstone needs for inductives. It cannot be computed before the route split:
  - the native route normalises constructor types (`normCtorValFast`, `NativeFast.lean:1379-1393`)
    and tower-installs a table;
  - the modeled route installs projection functions.

  Because each block has exactly one route, that is not a twin.

### 2.4 `.proj` on a modeled structure: elaborated at annotation

The `.proj sn i pe` arm of `annotate` is in `Core.lean:2032-2064`,
`CoreFast.lean:2264`, `CoreC.lean:2466` and the Indexed/Final copies. Its `none` branch becomes:

```
| none =>
  match env.find? (projFnName T i) with
  | some (.recInfo cvp nP _ [_]) =>
      unless T = sn do throw (.invalid "invalid projection: the node names another structure")
      unless te.getAppArgs.length = nP ∧ us.length = cvp.levelParams.length do
        throw (.invalid "projection parameter mismatch")
      pure (Expr.mkAppN (.const (projFnName T i) us) (te.getAppArgs ++ [e']))
  | _ => throw (… as today …)
```

The infer and whnf `.proj` arms stay table-only: annotated terms carry no modeled `.proj`.

Why this is Lean-faithful (for `e : T us ps`, `T` modeled and eligible):
- **Typing.** The term is typed at
  `pty[us][ps, e] = F_i[ps, x_j := projFn_j ps e]`. That is the image of Lean's `infer_proj`
  result `F_i[ps, x_j := .proj T j e]` under the same elaboration.
- **Reduction.** The projection function's only rule fires exactly when `e` reaches weak head
  normal form `C ps' a⃗`. Its rhs is `a_i`, which is `reduce_proj_core`.
- **Congruence.** `projFn ps₁ e₁ ≡ projFn ps₂ e₂` iff `ps₁ ≡ ps₂ ∧ e₁ ≡ e₂`. The parameters
  are forced by typing, so this is Lean's `is_def_eq_proj`.
- **No eta.** Caps are `{}`, so neither eta nor unit-likeness applies. This matches Lean for
  recursive members.
- **Unnameable.** User terms can never name `projFnName` (I4). So the elaboration is a
  bijection between modeled `.proj` nodes and projection-function applications, and
  acceptance coincides with Lean's.
- **R11 §6.** `theorem t : S.n s = S.rec … s := rfl` is now rejected: `S.n` unfolds to a stuck
  `projFn_0 s`, which is not the stuck `S.rec … s`.

This is a representational divergence. It goes in `docs/claims.md` next to the ζ annotation, with
the projection-function laws as the justifying theorem. `Denotes` and `Model` are unchanged.

### 2.5 Kernel deletions this enables

- **`recSlotsAll` / `structEtaProjCerts` / `etaProjs` branches.** No family can hold `caps.eta`
  with projection-function slots any more:
  - native installs no projection function (`allProjFnFreeIdx`);
  - modeled installs caps `{}`.

  So the branches in `Core.lean:538-555, 582-594`, `CoreFinal.lean:906-907, 1002-1020,
  1713-1740`, `CoreFast.lean:678-680, 774-792, 1488-1510, 2342`, `CoreHelpers.lean:957-958` and
  `FEnv.lean:123-128` are dead. Delete them in a late, separate step (§6, step 6).
- **`Model.eta_fn`.** Keep it and discharge it vacuously (no family satisfies its premises).
  Deleting a Model field formally weakens the capstone.
- **`projChainKey` / `off ≥ 2`.** Unused by executed code before and after. It may be deleted
  with the pinned audit regenerated (`Ix/IxVM/ConsistencyModelAudit.lean:203-226`); this is
  optional.

## 3. Recursive structures

- Lean gives no definitional eta (§1.4), and D gives none: caps `{}` on modeled, and `¬rec` on
  native.
- `.proj` works for them on both routes:
  - native: an `off = 1` table, as today;
  - modeled: elaborated to a projection function.

## 4. Proof impact

### 4.1 Theorems

| Theorem (file:line) | Today | After | Est. lines |
|---|---|---|---|
| `EnvFacts.consProjFn` (`Semantics/ProjFnFacts.lean:62`) | `hround : pty.renameConsts (projFwd T C nF) == mcv.type` | The same form with the extended `fwd`. The proof is unchanged once `projFwd_renameOkT` covers block names | 20 |
| `ProjPhaseInvS`, `projFwd_renameOkT` (`Semantics/ProjPhase.lean:32-57`) | public `T`, `C` and the projections denote their models | adds every block member (already true under `cvalModeled`, `EnvFactsCons.lean:~96`) | 60-100 |
| ProjFnR / phase run relation and its inversion (`Verify/Extend/Modeled.lean`, `Verify/Cached/ModeledRun.lean`) | `pty = mty.renameConsts projBack` plus the roundtrip | `pty = projFnTy …`. Drop `projBack` and add the per-member loop | 150-250 |
| `DeclIndRunJ` (`Semantics/DeclIndJ.lean:376`), `checkModeledFast_rulesJ` (`Verify/InductivesFast.lean:1116`) | members and recursors only | adds `ProjFnsRunJ`. **Port** the projection cons (ProjFnFacts plus the projection bottom) to the J currency, and restate it on `checkModeled` | **600-1200** (the bulk) |
| `checkModeledFO_eq(_nat)` (`Verify/NativeFast.lean:2605-2637`) | equal to `checkModeledFast` | equal to `checkModeled .verified fastOps`, including the projection phase | 200-300 |
| `checkDeclTrieFinal_step` modeled case (`Verify/FinalCheck.lean:1268, 1910`) | case split on model presence | one `match` on `nativeParts?` | −30 |
| annotate soundness, `.proj` clause (`Core.lean:2035` cites "the semantic proj clause of `AnnotOk`"), and Fast/Final/Cached equalities | table branch only | adds the elaboration branch: the output is an application typed by the stored projection-function type | 150-300 |
| `indBlockCaps_sortZ` (`Modeled.lean:742`), cap proofs in `Model/IndProjCaps.lean`, `Model/Inductives/StructCaps.lean` (modeled part) | caps from theorems | **deleted** | −300 or more |
| `InModelProjRec` (`Verify/Frontend/InModelProjRec.lean:166, 270, 281`), `Ix/Cert/CtxAgreeProj.lean:75`, `CtxAgreeOwners.lean:338-400` | the rewrite commutes with key renaming | **deleted**. The modeller keeps `projRecValue` internally, with its `mapKeys` lemma moved | −400 |
| IxVM-C: `DeclMatchesSingleton`/`DeclFromLoaded` (`VerifySemantics.lean:4442-4451, 3600-3611`), `MutsDefnMemberDecl`, `SingletonDeclOrigin` (`MutualMemberSemantics.lean:233-272`), `tryProjRewriteDefn_target` (`:405`), `PartitionCanonicalPreAnnot`/`checkOwnedPreSlotsAt_defn_eq` (`PartitionGlue.lean:15152, 15258`) | rewrite disjuncts and the `wProjDefnTarget? = none` hypothesis | disjuncts and the hypothesis **dropped**; proofs repaired | 300-600 repair, net negative |
| D1b capstone | `StoredFromDecl … ∨ ProjRewriteOf …` | `StoredFromDecl (annotated …)` only | 0 (not yet written) |

Total: about **1.6k-3k proof lines** changed. Net is a deletion once the IxVM-C rewrite proofs
and the cap proofs go.

### 4.2 The hard part

1. **Not available: `.proj` read through a modeled table.** Counterexample:
   - `structure S (b : Bool) where n : Nat; xs : List (S b)`, which is nested.
   - Adversarial model: `C_m b n xs := aux.C b (n + ite b 0 1) (pack xs)`, `rec_m` subtracts
     the offset back. The iota theorems are proved by arithmetic, not `rfl`. The kernel checks
     only the statements' shape and that they are theorems (`Modeled.lean:68-152`).
   - Native fixpoint carriers are `inj j (mkTower (fs ++ [pt]))` with fields only, no parameters
     (`Model/Inductives/FixEntryLaw.lean:12-20, 50-60`).
   - So `C_m true 6 [] = C_m false 5 []` as sets. `ProjLaw`'s iota clause would need `projVal`
     of that one set to equal both 6 and 5.
   - Hence no table semantics, and no chain construction, can be proved for modeled carriers.
     D sidesteps this: projection functions are denoted at levels and applied to `ps`.
2. **What remains hard: the J-currency port of the projection cons over mutual blocks.** It
   needs:
   - the extended `fwd` renaming-ok lemma (sibling members denote their models);
   - the iota law for the projection-function rule from `proj_i.iota` (the existing
     "projection bottom");
   - `mem` for `cval projFn_i = cval proj_i_m` at `pty` through `hround`.
   - Model laws the prover must supply, which the kernel checks: `proj_i` at type exactly
     `fwd(pty)`, and `proj_i.iota` with the pinned statement. Nothing else: no eta theorem, no
     unitlike theorem.
3. **Annotation soundness.** The input `.proj` node has no denotation, so the clause must be
   output-only, like ζ. Confirm that `AnnotOk` is output-only (Q2).

## 5. Completeness and producers

Newly rejected honest inputs:
- (a) `.proj` on a modeled member whose sort can be Prop: a Prop or `Sort u` nested or mutual
  structure. Lean accepts at `u ≠ 0`. IxVM-A already declines these.
- (b) eta or unit-likeness on non-recursive mutual members (IxVM-C already gives `{}`).
- (c) a native-shaped block whose only working route was the model (none from honest
  producers: the modeller's `wants` is mutual or nested, `InModel.lean:33-35`, and those always
  fail `nativeParts?`).
- (d) eligible members whose model lacks `proj_i`/`proj_i.iota`, or whose `proj_i` type is not
  exactly `fwd(pty)`.

Newly accepted: every honest `.proj` on modeled eligible members, not only projection-function
definitions. Today only rewritten definitions pass.

Producer changes:
- **IxCK modeller.** `InModel/Mutual.lean:543-586` and `Nested.lean` emit `proj_i` for
  structure-like non-Prop members. Their type must be emitted as `fwd(projFnTy …)`:
  - field types instantiated with `proj_j_m p s` for earlier fields;
  - the declared field types (not `fieldNorm` forms);
  - the parameter binders exactly the constructor's.

  They must emit for every eligible member of mutual blocks, not only the first.
- **Ix compile side (channel-7 advice).** Same requirement for the advice records
  (`ClaimVerify.lean:4077-4118` key kinds `projModel i` / `projIota` already exist).
  `loadModelAdvice` (`:10229`) stops writing `modelRecBlocks` for the rewrite.
- **Delete:**
  - `Frontend/ProjRec.lean`. `projRecValue` moves into the modeller.
  - `Reader.lean:1432-1437, 1723, 1812`.
  - the `ClaimVerify` rewrite family and its call sites (§1.3).
  - IxVM-A `Refinement/Audit.lean:454, 1210` `IsProjFnAt` carve-outs (a statement change; it
    must be recorded).
- **IxVM-A.** No rewrite exists in the circuit, and it already types `.proj` natively on
  eligible modeled members.
  - Mirror needed: none in the kernel, apart from caps (it already restricts eta to non-recursive
    native) and the eligibility predicate, which must equal §2.2's.
  - Its consistency interface faces the same obstruction as §4.2.1 if it is ever instantiated
    with `.proj` left in place (Q3).

## 6. Blast radius and order

- **Pinned closures.** `IxCC/docs/trusted-externs.json` pins `Inductives/Modeled.lean`,
  `Cached/CheckerC.lean`, `CheckerBase.lean`, `Core.lean`, `Denotes.lean`,
  `Frontend/ProjRec.lean` and `Frontend/InModel*.lean`. **Every step except 5 rotates the IxCC
  pins.**
- **Import radius.** `Core.lean` and `CheckerBase.lean` sit under nearly the whole tree;
  `Modeled.lean` sits under Checker, Cached and IxCC.
- **Circuits.** Each of steps 1-4 changes `ixvm-c` (IxCK's FinalCheck/Fast cores run in it).
  `ixvm-a` changes only in step 4 (eligibility equality).

| Step | Change | Circuits / pins | Adversarial fixture | Honest fixture |
|---|---|---|---|---|
| 1 | Route by `nativeParts?` only (`FinalCheck.lean:510-516`); `blockIsModeled` tied to it | ixvm-c, IxCC | I4's honest and adversarial `S` with `S._model` advice: env equals the native one, with eta=true | the native block with no advice; a mutual block |
| 2 | `checkModeled` per §2.2 (projFnTy, extended `fwd`, caps `{}`, all eligible members); `checkModeledFO` mirrors it; delete `checkModeledFast`; restate `checkModeledFO_eq`; port `DeclIndRunJ` | ixvm-c, IxCC | I4 adversarial `proj_0 : S_m → S_m`: **rejected**; an eligible member with no `proj_i`: rejected | I4 honest (two-recursor and nested variants): projection function at `S → Nat`; DiseqCnstr-style mutual member |
| 3 | Annotation elaboration (§2.4) in every core copy, plus soundness | ixvm-c, IxCC | R11 §6 `t := rfl`: **rejected**; `.proj` on a Prop nested structure: rejected | nested `S` with `S.n`/`S.xs` unrewritten, and `example : (S.mk n xs).n = n := rfl` accepted |
| 4 | Delete ProjRec, the reader call sites, the `ClaimVerify` rewrite and their proofs; producer changes; IxVM-A eligibility lemma | ixvm-c (ClaimVerify), ixvm-a statement, IxCC | assumed leaf with a modeled projection value: annotated, not installed raw | a Mathlib slice containing modeled projections, end to end through `IxCCAiur.IxVM.verify` |
| 5 | docs/claims.md entry; regenerate `docs/claim-binders.md` | none | n/a | n/a |
| 6 (optional) | delete the `recSlotsAll` eta branches in all cores | ixvm-c, IxCC | none needed (dead code) | regression corpus |

Steps 2 and 3 must land together or in this order: after step 2 alone, `.proj` still declines,
but the rewrite (until step 4) keeps honest streams working.

## 7. Open questions

1. **Q1.** If the literal goal (2) is required (modeled `.proj` kept in stored terms), the
   semantics needs a parameter-free carrier for modeled structures. Options:
   - a model-shape restriction that makes `C_m` store its fields verbatim (nested `pack` breaks
     this);
   - or a canonical nested-fixpoint carrier with the model used only as a positivity witness.

   Both are research-grade. Not attempted.
2. **Q2.** Is the `AnnotOk` `.proj` clause output-only? I did not locate its definition by name.
   The ζ precedent (`Denotes.lean:653-654`) suggests yes.
3. **Q3.** IxVM-A keeps `.proj` nodes on modeled members. Any future instantiated consistency
   proof for it hits §4.2.1. Should IxVM-A elaborate too, or stay an interface?
4. **Q4.** Is `nativeParts?FO nP block = none` equivalent to IxVM-A's `block_is_modeled` and
   IxVM-C's `blockIsModeled`? There is a probable mismatch for single-type, non-nested blocks with
   ≥2 recursors, or reserved names (I4's two-recursor block).
5. **Q5.** Does `preAnnotated` (`TrieCheck.lean:21`) skip any of the `.proj` annotation branch?
   If so, pre-annotated producers would need projection-function keys, which the wire cannot
   express (I4).
6. **Q6.** Does the honest modeller emit `proj_i` types syntactically equal to `fwd(projFnTy …)`
   (binder metadata, normal forms)? Today's roundtrip passing suggests the shapes are close.
   Settle it by fixture.
7. **Q7.** The I4 coordinator's question whether a dependent field exposes the reference checker's
   wrong `pty` without a direct reference is not settled. It is moot under D (the type is derived
   and modeled eta is gone).
8. **Q8.** `Model.restrict` / D1b `ReachKey` must keep the projection-function keys of reachable
   modeled structures, because elaborated stored values reference them.
