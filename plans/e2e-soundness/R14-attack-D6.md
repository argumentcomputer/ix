# R14: attack on D6 (projections on modeled structures)

Tree: `/home/sam/repos/ix.e2e-soundness` @ `29e4825e0`. D6 was written at `bd5dc3815`. IxCK line
numbers are unchanged. `ClaimVerify.lean` lost about 6.8k lines in `29e4825e0`, so its line numbers
below are the current ones. Lean reference: `~/repos/clones/lean/lean4` @ `bf4206a44f`. It was read
only and not fetched. Nothing was built or run.

## Verdict

- **The chosen design is semantically sound as written.** Its soundness argument is available, and
  D6 lists the right model laws.
- The elaborated form is never more permissive than Lean's `.proj` in any case I could construct.
- **Completeness: blocked.** The elaboration does not run on the shipped IxVM-C fast path
  (pre-annotated terms). Two downstream consumers also miss it: the assumed-block builder and
  IxCC's KernelFront. Step 4, which deletes the rewrite, would then make every projection of a
  mutual or nested structure fail again, as before the rewrite. This is the "ordinary library code
  unverifiable" case. It must be fixed in step 3, not left as Q5.
- D6's argument that the literal design is unprovable is correct in substance, but its
  counterexample is wrong as written.

## 1. Soundness of the elaboration

How each case compares with Lean (`type_checker.cpp:240-284` `infer_proj`, `:412-433`
`reduce_proj_core`, `inductive.cpp:28-33, 296-312`):

| Case | Lean | D6 | Class |
|---|---|---|---|
| `projFn ps₁ e₁ ≡ projFn ps₂ e₂` | `.proj` congruence: `e₁ ≡ e₂` | app congruence: `us₁ = us₂ ∧ ps₁ ≡ ps₂ ∧ e₁ ≡ e₂`, then the stuck fallbacks | FINE. Ix is the same or stricter. Ix is stricter only if defeq subjects could have non-defeq `T` arguments. With caps `{}` no eta or unit-like rule equates terms across types, and proof irrelevance compares types first |
| `projFn ps (C ps' a)` | `args[nparams+i]`, any params | the rule's rhs takes the fields from the major. `paramsBlind := false` (`CoreDefs.lean:1198-1204`) | FINE |
| Subject type is a definition, a β-redex, or a ζ-redex | `whnf(infer e)` | `whnf(inferIO e')` after ζ (`CoreFinal.lean:2503-2510`). The output is re-typed by the app rule, so wrong `ps` are rejected rather than trusted | FINE |
| Levels | `.proj` is level-free | `us` is the head of the whnf'd subject type | FINE. `C.{u}` and `C.{v}` are never defeq, so no stricter case arises in practice |
| `Prop` structure | allowed when the field and every dependent earlier field are props (`:266-283`, evaluated at the instance) | ineligible, so rejected | Strictness |
| `Sort u` structure (`piResultNeverZero`, `CoreDefs.lean:77`, at the generic levels) | allowed at `u ≠ 0` | rejected | Strictness |
| Dependent fields | `F_i[x_j := .proj T j e]` | `F_i[x_j := projFn_j ps e]`. The model iota for `j` justifies the substitution | FINE |
| Indexed, or 0 or ≥2 constructors | indexed single-constructor families are accepted | declined, as today | Strictness |
| Nested (`List (S b)`), reflexive (`Nat → S`), mutual | `.proj` is allowed; there is no eta (`is_rec` is block-wide) | `.proj` is allowed; caps are `{}` | FINE |
| String literal subject | `string_lit_to_constructor` | only for `String`, which is native | FINE |
| Nat literal | `Nat` is not structure-like | same | FINE |
| Eta for a non-recursive mutual member | yes (`is_non_rec_structure`) | no | Strictness. It is a **regression** on IxVM-C, see §4 |

- **MUST-FIX (pseudo-code).** `§2.4` must bind `T` and `us` from the head
  `te.getAppFn = .const T us`, as `Core.lean:2042-2043` does. The snippet uses both names but never
  binds them.
- **FINE.** Q2 is answered: `Rules.Annot` is shape-only, and inference on the output checks
  meaning (`Rules/Annot.lean:9-20, 41-42`). A `projFn` constructor added to `Annot` fits.

## 2. The "literal design is unprovable" claim

**The counterexample is wrong as written.** `C_m b n xs := aux.C b (n + ite b 0 1) (pack xs)`
stores `b`:

- so `C_m true 6 [] ≠ C_m false 5 []`;
- if `b` is dropped instead, `rec_m` cannot be defined for `b = false`: the motive at
  `aux.C 0 _` is not in the image of `C_m false`.

**A repaired counterexample.** Take `T_m b := {t : aux // b = false → ∀ nodes, n ≥ 1}` (a
recursive predicate) and `C_m b n xs := ⟨aux.C (n + ite b 0 1) (xs.map val), _⟩`.

- `C_m b` is then bijective onto `T_m b`, and the iota theorems hold by arithmetic.
- `C_m true 6 [] = C_m false 5 []` as sets.
- It passes `checkMemberVal`'s syntactic type pin (`Modeled.lean:385-404`) and the iota checks.
  The kernel checks only statements and that they are theorems.

So the claim stands: param-free `projVal` (`Denotes.lean:145-148`) cannot satisfy `ProjLaw`.

**The same model is harmless for D6's design.**

- `projFn ps e` denotes `proj_m ps e`, and the parameters are arguments.
- `proj_m b s := s.val.n - ite b 0 1` satisfies `proj_m p (C_m p x) = x_0`.
- Ill-typed cross-parameter redexes such as `projFn true (C false …)` are never formed, because
  the app rule checks `e : T ps`.

**Laws the kernel must check.** D6 §4.2.2 lists exactly these, and the list is complete:

- (a) `proj_i_m` is a `defnInfo` whose `levelParams = lps` and whose type is syntactically
  `fwd(pty)`;
- (b) `proj_i.iota` has the pinned statement `∀ p x, proj_i_m p (C_m p x) = x_i`, with both sides
  slot-checked;
- (c) the existing member and recursor laws.

No injectivity law and no cross-parameter law is needed.

**Missed prior art.** IxVM-A already makes param-free `.proj` sound by pinning the model's shape:

- `check_proj_pure` (`IxVM_A/IxVM_A/Source/KernelModeled.lean:2945`, called at `:2541-2548`) pins
  `T_m := fun ps => Aux ps` and the projection to an unpack through `Aux`'s recursor;
- its "parameter-dependent swap01" fixture is rejected (`Tests/Ix/IxVM/ModeledProj.lean:23-26`).

This is D6's Q1 option 1, already implemented on IxVM-A. Q1 is therefore not "research-grade
untried". D6 should record this. It is not a reason to change the choice.

## 3. Route by shape

- **FINE: the native route.**
  - `nativeShape?` (`Inductives/NativeParts.lean:570-616`) is pure in the block: `sumSplit`,
    `nativeCounts?`, and the constant `reservedBasisNames`.
  - Native is already the route for any native-shaped block without a model, so an adversary
    reaches it today. Removing the model-presence test (`FinalCheck.lean:510-516`) only removes an
    option.
- **FINE: `none` without a model** rejects at `checkMemberVal` (`Modeled.lean:396-399`).
- **Agreement between the three predicates.**
  - The kernel predicate is "not one former plus one recursor". IxVM-C and IxVM-A test "≥2 types
    or a nested occurrence".
  - **Input where they differ:** I4's single non-nested type with two recursors. The kernel says
    modeled; IxVM-C (`ClaimVerify.lean:2959-2981`) and IxVM-A (`:92-110`) say native. Result:
    IxVM-C loads no advice and rejects. IxVM-A's native route may accept, which is an A/C split.
  - **Second difference:** a container occurrence only at a non-parameter position. Lean treats
    only parameter arguments as nested (`inductive.cpp:1032-1060`); IxVM-C scans every argument.
    Lean rejects that input anyway.
  - Neither difference arises from honest Lean. **RISK.**
- **MUST-FIX: `blockIsModeled` is not only an advice-loading gate.**
  - The assumed path builds caps and projection tables from it: `isNativeSingle`
    (`ClaimVerify.lean:5970-6094`), and also at `:4314, 6131, 6423, 6448`.
  - "Replace it by `nativeParts?FO`" therefore needs the block converted first, and the assumed
    install must use the same predicate.
- **MUST-FIX: eligibility mismatch with IxVM-A.**
  - IxVM-A's `modeled_proj_eligible` also requires `1 - block_has_neg_occ(block)` (`:3308-3333`).
  - D6 §2.2 omits it while claiming equality.
  - Either add it to the kernel (strictness only) or prove that such blocks have no model, which
    is a semantic argument and not a refinement lemma.

## 4. Completeness

- **BLOCKER (completeness): the elaboration is skipped on pre-annotated input.**
  - `annotateFinal` with `preAnnotated = true` returns every let-free, closed-scope `.app`, `.lam`
    or `.proj` unchanged (`CoreFinal.lean:2362-2365, 2489-2493`; the same at `CoreFast.lean:2139`).
  - The wire marks a root `.okPre` whenever it has a binder block, and also for binder-free roots
    (`ClaimVerify.lean:5355-5367`). `preOk` gates the whole batch (`:3788, 3903-3910`).
  - Result: `S.n := fun self => .proj S 0 self` keeps its raw `.proj`. Inference then throws
    "projection without a native entry" (`CoreFinal.lean` infer arm) and the decl is rejected.
  - Even if elaboration ran, `checkPreSlotDefVal`/`checkPreSlotType` compare the annotated value
    syntactically with the `.okPre` slot (`ClaimVerify.lean:5371-5395`), and would fail.
  - Fix, either of:
    - the wire converter returns `.okUnannot` for any root containing a `.prj` whose target block
      is modeled, and the pre-slot checks are skipped for those roots;
    - or add a `hasProj` bit to `ExprMeta` and require it false in the skip guard.

    This is a step-3 prerequisite, with proofs (`annotateFinal_sim`, `PartitionGlue` pre-slot
    lemmas).
- **MUST-FIX: assumed modeled blocks install no projection functions.**
  - The assumed builder installs caps `{}` and no projection functions for modeled blocks
    (`ClaimVerify.lean:6041-6094`).
  - Once the rewrite is gone, an assumed value containing a modeled `.proj` fails in two ways:
    - pre-annotated: the raw `.proj` is stored by `finalizeAssumedExpr` (`:3942-3953`), with no
      denotation and no table;
    - unannotated: `annotateFinal` throws.
  - Fix: the assumed builder installs bytes-derived `projFnTy` and `projFnRule` for eligible
    members of kernel-modeled blocks, and assumed values containing modeled `.prj` are forced to
    `.okUnannot`.
- **MUST-FIX: IxCC KernelFront walks source and kernel terms in lockstep.**
  - Sites: `.proj` vs `.proj` at `IxCC/IxCC/Src/KernelFront/Annotate.lean:257`, and
    `Reading.lean:299, 319, 431`.
  - With elaboration, a source `.proj` meets a kernel `.app`, and the walk throws "a Src proj node
    meets a kernel app node". The let case at `Annotate.lean:255` is the precedent for the fix.
- **Regression.** `Tests/Ix/IxVM/MustReject.lean:76-82, 113, 165-179` show `eta/control-iLone` as:
  - `Lone` in a non-recursive mutual block;
  - `(match p with ⟨a,_⟩ => a) = p.a := rfl`, which Lean accepts by eta-in-iota;
  - accepted by IxVM-C today through the rewrite, and **rejected again** under D6.

  `eta/iPos` (accepted today, rejected by Lean) is correctly fixed. Update the divergence list.
- **Frequency** (estimated; there is no Mathlib export locally, and Lean core was grepped).
  - Mutual structures in core are recursive: the grind types in `Meta/Tactic/Grind/*/Types.lean`.
  - Nested structures are Type-valued: `Lean.Doc.Part`, `SnapshotTree`, and the Lsp hierarchies,
    the live fixtures in `ModeledProj.lean:17-19`.
  - Core has 31 `structure … : Prop`, none of them mutual or nested as far as grep shows.
  - Parent-structure `.proj` chains and class instances (native classes) compose fine.
  - **Prop, `Sort u` and non-recursive-mutual eta are rare.** They are not blocking. The pre-annotation
    gap is blocking.

## 5. Proof feasibility

- **Most likely false as stated: the extended `fwd` renaming-ok lemma.**
  - `ProjPhaseInvS` (`Semantics/ProjPhase.lean:32-52`) covers `T`, `C` and the projection
    functions only.
  - D6's `fwd` maps "every block name", **recursors included**. `projFwd_renameOkT` is pruned to
    stored names, so it needs `cval R = cval (auxKey R .model)` for each stored recursor.
  - `cvalModeled` is shown for members only (`EnvFactsCons.lean:96`). I found no such fact for
    recursors.
  - Fix: let `fwd` map only member types, constructors and installed projection functions;
    `pty` never mentions recursors.
- **The J port is realistic in shape, but the estimate is low.**
  - The μ/F projection proofs it must mirror are about 2.8k lines: `Model/ProjInstall.lean` 538,
    `IndBottomProj` 745, `ProjCons` 268, `Verify/Extend/Proj.lean` 723, `Bridge/DeclIndRun` 581.
  - The existing phase is single-type only, so the per-member loop is new.
  - D6's 600-1200 lines for the port and 200-300 lines for the FO equalities are optimistic.
    Each new first-order function needs its own `_eq` lemma.
- **The fast variant exists for circuit size.** `Indexed.lean:369-372` says omitting the
  projection arm "keeps `checkProjIota` out of compiled circuits".
  - Deleting it adds `projFnTy`, `checkProjShape`, `checkProjRule`, `checkProjIota` and
    `checkDefEqList` to `ixvm-c`.
  - Most callees (`checkIotaSidesTy`, defeq) are already present. **RISK**: measure it.

## 6. Forgotten consumers

- **`ProjRec` and `projRecOwners` users D6 does not list:**
  - `Ix/Cert/CtxAgreeProjFields.lean`, `Ix/Cert/SourcePrelude.lean:536-542`, `Ix/Cert/NoCtor.lean`;
  - `Ix/KernelFidelity/Reader.lean:88`;
  - `IxVM_A_Refinement/Assembly/RecordReadBare.lean:291-363`;
  - `Tests/Ix/IxVM/MustReject.lean:162-179`;
  - `Benchmarks/Kernel/CheckIxeReadCache.lean`.
- **Uncommitted work built on the old route test:** `IxCCAiur/IxCCAiur/IxVM/RouteAgree.lean`.
  Its premise is model presence, so step 1 makes it obsolete.
- `IxCCAiur/IxCCAiur/IxVM/ModeledProjFixture.lean` (I4): its `#guard`s change.
- `IxCC/IxCCGrounding/SelRetype.lean:481` uses `eta_fn` and `projFnName`. It stays valid,
  vacuously.

## Experiments before implementing

1. **Pre-annotation coverage.** On a Mathlib slice `.ixe`, count roots that are `.okPre` and
   contain a `.prj` into a modeled block. Expected: most of them.
2. **Agreement of the three predicates.** Evaluate `nativeParts?FO = none`, `blockIsModeled` and
   `block_is_modeled` over every Lean core and Mathlib block, and diff the results.
3. **Projection-model types.** Check that the modeller's `proj_i` types equal `fwd(projFnTy …)`
   syntactically, including binder `pw` (Q6), for mutual blocks such as DiseqCnstr and nested
   ones such as `Lean.Doc.Part`.
4. **Circuit size.** Measure the `ixvm-c` size and proving time with the projection phase in
   `checkModeledFO`.
5. **Regression fixtures.** Run `eta/control-iLone`, `eta/iPos` and R11 §6 through IxVM-C and
   `ixck` after the change.
