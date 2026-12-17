# D8: convergence plan, revised after R14 / R15 / R18

Tree: `/home/sam/repos/ix.e2e-soundness` at `29e4825e0`. Read-only pass: nothing was built or run.
Lean 4 kernel citations are to `~/repos/clones/lean/lean4` at `bf4206a44f` (2026-12-02), read **without
fetching** (the brief forbids it; R14 and R18 read the same commit).

This note **supersedes D7 §4 (natives), §8 (capstones), §9 (step list) and §10 (hypothesis table)**.
D7 §1 (dual reading), §2 (one classifier), §3 (one builder, one driver), §5 (advice closure, no
synthesized recursors, `Store.absent` kept), §5a (strict CheckEnv containment), §6 (IxVM-A side) and §7
(differential gate and divergence register) **stand**, with the amendments in §2 below. An engineer needs
only this note plus D6 §2 (projection functions) and D7 §1-§3, §5a, §6 for the mechanical detail.

File abbreviations (all under the tree root):

| Tag | File |
|---|---|
| PV | `IxCCAiur/IxCCAiur/IxVM/PureVerify.lean` |
| CV | `IxCCAiur/IxCCAiur/IxVM/ClaimVerify.lean` |
| IW | `IxCCAiur/IxCCAiur/IxVM/IxonWire.lean` |
| VS | `IxCCAiur/IxCCAiur/IxVM/VerifySemantics.lean` |
| CS | `IxCCAiur/IxCCAiur/IxVM/ConditionalSound.lean` |
| PG | `IxCCAiur/IxCCAiur/IxVM/PartitionGlue.lean` |
| ATS | `IxCCAiur/IxCCAiur/IxVM/AxiomsTreeSemantics.lean` |
| FC | `IxCK/Kernel/Checker/FinalCheck.lean` |
| NF | `IxCK/Kernel/Checker/NativeFast.lean` |
| MOD | `IxCK/Kernel/Inductives/Modeled.lean` |
| CF | `IxCK/Kernel/Checker/CoreFinal.lean` |
| AGG | `MultiStark/MultiStark/Modules/Aggregation.lean` |
| KM / KC | `IxVM_A/IxVM_A/Source/KernelModeled.lean` / `KernelCheck.lean` |
| LK | Lean `src/kernel/inductive.cpp` |

## 0. What the code says about the reviews

### 0.1 Reviewer claims verified in the code

| Claim | Evidence at `29e4825e0` |
|---|---|
| R18 B4: validators 4/11 keep native `Nat` reduction over **assumed** op constants | `natAssumed := allowNativePrims` (CV:6707); `primEnableForPlan` sets `natAssumed := true` (CV:5755-5763); `advanceAssumedListFinal` disables Nat ops only when `!ctx.prim.natAssumed` (FC:110-123). Owned Nat ops are certified by `certifyNatEqsFinal` (FC:421-436); assumed ones are not |
| R18 M1: assumed builders rename through `keyOfAddrWith` | CV:5775, 5840, 6117, 6153, 6159, 6247, 6316. `modelSlotsValid` (CV:3488-3496) is what keeps a slot out of `asm` |
| R18 M2: the recursor family of a modeled block is named by unauthenticated advice | `recBlock := pHead.recBlock` in `loadModelAdviceStore` (PV:831-975); `collectRecBlockMeta` keys by `keyOfAddr rt (mutMemberProjAddr … recBlock j (.recr r))` (CV:3283-3302) |
| R18 M3: three fall-backs to `fallbackCtors` | `ctorKeysOfRecMajor` CV:3562, 3565, 3578 |
| R18 M4: the modeled route has no positivity or admissibility check | `checkModeled` (MOD:796-836), `checkMemberVal` (MOD:385-404), `checkIotaThm` (MOD:67-152), `checkIndRecs` (MOD:443): type equals the model's up to renaming, each rule has an `iota_j` theorem. Nothing else. The native route has `recPositivityFO` (NF:440), `nativeRulesOkFast` (NF:1121), `checkNativeRecFast` (NF:1468) |
| R18 M5: there is no `StarkBreak`; `Blake3Collision` is binary | no `def StarkBreak` anywhere; events that exist are listed in §1.5 |
| R18 M6: Eval and Binding meaning exists today | `EvalSelfContainedSemantic` (VS:5049), `BindingSemantic` (VS:5113) |
| R18 R1: 184 uses of `runCertifiedKernelTrie` in 14 files | exact |
| R14 blocker: pre-annotated closed let-free subterms skip annotation, `.proj` included | CF:2364, 2382, 2419, 2491 (`preAnnotated && !me.hasLet && bvarBound = 0 && fvarBound ≤ depth → .ok e`) |
| R15: discharge is by tree position; shapes 6-9 skip disjointness | `aggr_assert_difference` AGG:404-429; `aggr_discharge_choice` AGG:448-480 (only `source = 2`, `last_side = 1`); `aggr_pair` AGG:737-775 (disjointness asserted); `aggr_pair_structural` AGG:777-814 (none) |
| R18 R5 (is the binding the same across a join?) | yes: `aggr_assert_same_context_base` requires equal spec, binding and validator (AGG:578-588); `aggr_discharge_binding` requires child validator 4, the same `(spec, binding)` as the Binding claim, and outputs validator 3 (AGG:816-846) |

### 0.2 Where a reviewer or an earlier note is wrong or incomplete

1. **R12 §5 ("recursor rules: IxVM-C compares with the generated recursor. Equivalent") is wrong for the
   modeled route.** Only the native route generates and compares. On the modeled route a recursor's type and
   rules come from the record and are checked against the model (0.1, M4 row). A rule right-hand side that
   is provably but not definitionally the canonical one is accepted and then fires as a reduction rule, so
   IxVM-C can accept a term Lean rejects. IxVM-A does check canonicity (`check_recursor_canonical_at`,
   KC:2740, called at KM:1963). This widens R18 M4: positivity is not the only missing check.
2. **R18 R2 understates why "interleaved driver with empty frontier = trie driver" is false today.** The
   pre-annotation flag (global `preOk` vs per-step `effPre`, CV:5529-5655 vs CV:6661-6698) is one of five
   differences. The others:
   - the initial caps value: `mkFinalEnvWith … = .basic` (`IxCK/Kernel/Env/FinalEnv.lean:149-156`) vs
     `mkFinalEnvWithPrim PrimEnable.none … = .withPrim` (`:161-172`), so `res.1` differs structurally even
     when every projection agrees;
   - the builder: `buildDeclsFromLoaded` vs per-address `buildOwnedDeclsAt` (prefix trie planned with
     `false` vs running plan trie; `convertMutsIndBlock … none` then retry vs always `some planTrie`;
     `allModeledBlocksHavePriorModels` vs `indDeclHasPriorModelsInTrie`; PUnit auto-insert vs lookup);
   - the pre-slot check: `verifyPreSlotsSelfContained` (CV:5492) vs `checkOwnedPreSlotsAt` (CV:5422);
   - owner-block and unsafe checks on projection addresses exist only in `buildOwnedDeclsAt`.
3. **R18's 184 overstates the migration.** 24 occurrences are in executed, fixture or untracked files. Only
   about 8 lemmas unfold the driver (`Soundness.lean:477, 564`; `EvalSound.lean:1315`; VS:3548;
   `PrimEqnsBridge.runCertifiedKernelTrie_facts`; CS:1132; `PartitionCoherence.lean:583, 1177`). About 40
   more are `cases hrun : runCertifiedKernelTrie …` inside theorems that follow a `verify*Store` body
   (VS:5247, 5386, 5548; `MutualMemberSemantics.lean:938, 1078`; `Soundness.lean:741, 774, 804`;
   `EvalSound.lean:1605`) and break on **any** change to that body.
4. **R14's "has-projection metadata bit" needs no new metadata.** `ExprMeta.hasLetProj` already exists and
   is computed in the same walk (`IxCK/Kernel/Checker/SubstFast.lean:51-55`). It is still not sufficient on
   its own (§2.6).
5. **R18 M2 is slightly mis-stated.** Advice does not choose what a public recursor key holds (the key is
   `keyOfAddr` of the recursor record's own address, so the content is that record's reading). It chooses
   **which** recursor records are installed for a block, and nothing checks that they are Lean's.

## 1. Capstones

### 1.1 Executed definitions the statements are phrased with

All of these are **executed** code, introduced by steps S6-S8 of §3. None is a Prop-level model.

```lean
namespace IxCCAiur.IxVM

/-- The one kernel driver: the back half of today's `runInterleavedWith` (CV:6701-6720). -/
def runSteps (prim : PrimEnable) (ev : Evidences .anon) (planned : List (ConstantInfo .anon))
    (steps : List InterleavedStep) : Option (FinalEnv .anon × Env .anon) :=
  let ctx0 := mkFinalEnvWithPrim prim (mkFinalTrie planned) 0
  match execInterleavedFinalLoop ev (ctx0, 0, Env.empty) steps with
  | none => none
  | some (ctx', limit', env') =>
    match Nat.beq limit' planned.length with
    | true => some (ctx', env')
    | false => none

/-- What a kernel-kind leaf ran. `kind` and `validator` are the fields of
`Wire.parseClaimHeader` on the hash-checked claim bytes. -/
structure LeafRun where
  kind      : ClaimKind
  validator : Nat
  rt        : WRoleTable
  st        : LoadedEnv
  seeds     : List DigestWords
  steps     : List InterleavedStep
  fin       : FinalEnv .anon
  env       : Env .anon

/-- `prepareLeafStore` is the shared prefix of `prepareCheckStore` (PV:1731-1807),
`prepareCheckEnvStore` (PV:1834-1919), `prepareEvalStore` (PV:1946-2029) and the first half of
`verifyBindingStore` (PV:2057-2075), with the `.selfContained` arm deleted. -/
def leafRun? (s : Store) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat) : Option LeafRun :=
  match prepareLeafStore s d0 d1 d2 d3 d4 d5 d6 d7 with
  | none => none
  | some (kind, validator, rt, st, seeds) =>
    let evRes := resolveEvEntries rt blake3PureWords st rt.evidence
    let allow := validatorAllowsNativePrims validator
    match planInterleavedLoop rt blake3PureWords st evRes.2 .empty
            { trie := KeyTrie.empty, env := Env.empty, revPlanned := [],
              natOps := true, natAssumed := allow } [] st.order with
    | none => none
    | some (planned, steps) =>
      let prim := match allow with
        | true => primEnableForPlan (mkFinalTrie planned) steps
        | false => PrimEnable.none
      match runSteps prim evRes.1 planned steps with
      | none => none
      | some (fin, env) => some { kind, validator, rt, st, seeds, steps, fin, env }
```

`verifyClaimStore`'s four kernel arms (PV:2124-2139) become
`match leafRun? s d0 … d7 with | none => 0 | some r => leafPost s r`, where `leafPost` is today's
post-check per kind: `seedsStored` (CV:7705), plus `checkEvalEnvPair` (CV:7766) for Eval, plus
`checkRoleEquationsStrictFO`, `res.1.hasStr`, `checkBindingRoleShapesFO`, `checkRoleBindingKinds`
(PV:2076-2105) for Binding.

The plain decoder. Its **type** takes the role table and the hash-checked tries only, so no advice can
reach it (this is R18 B1's fix by construction, not by lemma):

```lean
/-- Every public constant the record at `a` defines, before checking. `consts` and `blobs` are
`LoadedEnv.consts` and `LoadedEnv.blobs` (CV:1641), filled only through `Store.readAuth` (PV:114). -/
def plainConstsOf (rt : WRoleTable) (consts : ConstTrie) (blobs : BlobTrie) (a : DigestWords) :
    List (ConstantInfo .anon) :=
  match constTrieLookup consts a with
  | none => []
  | some lc =>
    match lc.c.info with
    | .defn _ | .axio _ | .quot _ => plainSingleton rt blobs a lc.c
    | .recr _ => plainStandaloneRec rt consts blobs a lc.c
    | .muts ms =>
      match mutsHasIndc ms, mutsAllRecr ms with
      | true, _ => plainIndMembers rt consts blobs a lc.c ms
      | false, true => plainRecFamily rt consts blobs a lc.c ms
      | false, false => plainDefnMembers rt blobs a lc.c ms
    | .iPrj .. | .cPrj .. | .rPrj .. | .dPrj .. => []
```

The four helpers are not new logic. Each is cut from the one existing body below, with every
`keyOfAddrWith rt st.modelKeys` replaced by `keyOfAddr rt` and every `remapLarge` argument dropped. The
single builder (D7 §3) must call **these** for every public constant, so there is one copy:

| Helper | Cut from | Reads |
|---|---|---|
| `plainSingleton` | `wSingletonToDeclPre` (IW:5466), which already exists as `wSingletonToDeclPreWith rt .empty` | the record |
| `plainIndMembers` | the member loop of `convertMutsIndBlock` (CV:3657-3739): types and constructors only, keys `keyOfAddr rt (mutMemberProjAddr …)` | the block record |
| `plainRecFamily`, `plainStandaloneRec` | `convertModelRecBlock` (CV:3580-3614) and the standalone branch, with `ctorKeysOfRecMajor` (CV:3558-3578) returning `none` instead of `fallbackCtors` | the recursor record and its major's block record, both hash-checked |
| `plainDefnMembers` | `convertMutsDefnBlock` (CV:3761) | the block record |

The relation between a decoded constant and what the kernel stores is today's `StoredFromDecl`
(VS:3087-3112), restated per constant and made exact for inductive members (today's `.indDecl` arm only
says `PinnedBasis ci ∨ ci.name.isAux ∨ name ∈ block`):

```lean
/-- `ci` is the kernel's installation of `c₀`: same constructor, name, level parameters and
non-expression fields; each expression slot is the kernel's annotation (`Rules.Annot`, the existing
IxCK statement of `annotateFinal`) of the matching slot. The reducibility hint is not compared: it
is channel-3 advice and has no meaning. An opaque record installs as `.axiomInfo`, as today. -/
def Installs : ConstantInfo .anon → ConstantInfo .anon → Prop
  | .defnInfo cv v _, .defnInfo cv' v' _ =>
      cv'.name = cv.name ∧ cv'.levelParams = cv.levelParams ∧
      Rules.Annot 0 cv.type cv'.type ∧ Rules.Annot 0 v v'
  | .thmInfo cv v, .thmInfo cv' v' =>
      cv'.name = cv.name ∧ cv'.levelParams = cv.levelParams ∧
      Rules.Annot 0 cv.type cv'.type ∧ Rules.Annot 0 v v'
  | .axiomInfo cv, .axiomInfo cv' =>
      cv'.name = cv.name ∧ cv'.levelParams = cv.levelParams ∧ Rules.Annot 0 cv.type cv'.type
  | .indInfo cv _, .indInfo cv' _ =>
      cv'.name = cv.name ∧ cv'.levelParams = cv.levelParams ∧ Rules.Annot 0 cv.type cv'.type
  | .ctorInfo cv nP nF, .ctorInfo cv' nP' nF' =>
      cv'.name = cv.name ∧ cv'.levelParams = cv.levelParams ∧ nP' = nP ∧ nF' = nF ∧
      Rules.Annot 0 cv.type cv'.type
  | .recInfo cv a b rules, .recInfo cv' a' b' rules' =>
      cv'.name = cv.name ∧ cv'.levelParams = cv.levelParams ∧ a' = a ∧ b' = b ∧
      Rules.Annot 0 cv.type cv'.type ∧
      List.Forall₂ (fun r r' => r'.ctor = r.ctor ∧ Rules.Annot 0 r.rhs r'.rhs) rules rules'
  | _, _ => False

def PublicFidelity (r : LeafRun) : Prop :=
  ∀ k ci, r.env.find? k = some ci → k.isAux = false →
    PinnedBasis ci ∨
    ∃ a ∈ r.st.order, ∃ c₀ ∈ plainConstsOf r.rt r.st.consts r.st.blobs a,
      c₀.name = k ∧ Installs c₀ ci
```

`PinnedBasis` is the existing predicate used by `StoredFromDecl`. The existential over `a` is a search of
the finite list `r.st.order`, not a free witness. The caps field of `.indInfo` is deliberately unconstrained
here; it is pinned by the agreement lemma of §1.4 instead (it is a function of the block, D6 §2.2).

The base a leaf is relative to:

```lean
def LeafRun.assumedConsts (r : LeafRun) : List (ConstantInfo .anon) :=
  r.steps.flatMap fun | .assumed cis => cis | .owned _ _ => []

structure LeafBase (V : Type w) [Ix.Kernel.SetTheory V] (r : LeafRun) (X₀ : Env .anon) : Prop where
  /-- A model of the whole base, aux keys included (R18 B3). -/
  model   : EnvModelT V .verified X₀
  /-- The base holds exactly what the leaf installed unchecked, public and aux. -/
  assumed : ∀ ci ∈ r.assumedConsts, X₀.find? ci.name = some ci
  /-- Where the base and the run both define a key that is not a model key, they agree. -/
  agree   : ∀ k ci ci', X₀.find? k = some ci → r.env.find? k = some ci' → isModelAux k = false → ci = ci'
  /-- The binding premise (R18 B4). Vacuous for validators 3/10, where `r.fin.prim = PrimEnable.none`. -/
  prim    : r.fin.prim.any = true → PrimEnableValidND r.fin.prim X₀
  /-- Assumed Nat-op role constants (keys 41..55) carry the certificate an owner establishes. -/
  natCert : (r.validator = 4 ∨ r.validator = 11) → AssumedNatOpsCertified X₀ r.assumedConsts
```

`isModelAux k` is `true` exactly on `auxKey n .model` and `auxKey (auxKey n .model) (.iota j)` (MOD:74,
MOD:395); projection-function keys `auxKey T (.projFn i)` are **not** model keys.
`PrimEnableValidND` is `IxCK/Kernel/Verify/CoreFastThmBlind.lean:986`.
`AssumedNatOpsCertified` is the one definition this note cannot give a body for: it must be the Prop that
`certifyNatEqsFinal` (FC:421-436) establishes for an owned Nat op, which the leaf's native Nat reduction
consumes. Experiment E9 names it; today only the structural guard `natOpStored → natOpGuard` is carried
(CS:387-389). Until E9 answers, S11 is blocked, not skipped.

### 1.2 Capstone 1: single-leaf fidelity

```lean
theorem verify_leaf_fidelity (V : Type w) [Ix.Kernel.SetTheory V]
    (p : VerifyParams) (d : DigestWords)
    (hacc  : verify p d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1)
    (hkind : (Wire.parseClaimHeader p.claim).kind ∈ [ClaimKind.check, .checkEnv, .eval, .binding]) :
    ∃ r, leafRun? p.index d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = some r ∧
      blake3PureWords p.claim = d ∧
      -- (F) fidelity of the executed environment
      PublicFidelity r ∧
      (∀ k, finalFind? r.fin.trie k = r.env.find? k) ∧
      -- (S) the claim's subjects are in it
      (∀ a ∈ r.seeds, (r.env.find? (keyOfAddr r.rt a)).isSome = true) ∧
      -- (T) typing meaning, relative to a base
      (∀ X₀, LeafBase V r X₀ →
        let X := installIdempSpec X₀ r.env.consts
        EnvExt X₀ X ∧ EnvModelT V .verified X ∧ EnvExtCoherent r.env X) ∧
      -- (K) what the kind adds
      (r.kind = .eval → EvalMeaning r) ∧
      (r.kind = .binding → BindingMeaning V r)
```

- `leafRun? … = some r` is a functional witness: `r` is the value `verify` computed, so every conjunct is
  about the executed environment.
- `installIdempSpec`, `EnvExt`, `EnvExtCoherent` are the existing notions of CS:379-392 and CS:1075.
- `EvalMeaning r` is `EvalSelfContainedSemantic` (VS:5049) with its `∃ env` replaced by `r.env`:
  `EvalSound.EvalPairSemantic r.env (keyOfAddr r.rt pIn.addr) (keyOfAddr r.rt pOut.addr)`, the `Rules.DefEq`
  and model-level `cval` equality, and `GroundedEval`. Validator must be 3 (PV:1946-2029), so no base.
- `BindingMeaning V r` is `BindingSemantic` (VS:5113) with `env := r.env`, `ctx := r.fin`:
  `allRolesBoundB`, `AllEqnsBound r.rt`, `r.fin.prim = PrimEnable.none`, `BindingRoleShapes r.env`,
  `PrimEqnEnv r.env`, `PrimEqnEnv r.env.eraseThmVals`, `∀ pe, PrimEnableValidND pe r.env`, and (new, from E9)
  `AssumedNatOpsCertified r.env cs` for every list `cs` of role-key constants of `r.env`. This is the fact
  the aggregate uses to discharge `LeafBase.prim` and `LeafBase.natCert`.

Self-contained corollary (no assumption tree, validator 3 or 10): `r.assumedConsts = []` and
`r.fin.prim = PrimEnable.none`, so `LeafBase V r Env.empty` holds outright and (T) gives
`EnvModelT V .verified r.env`, hence `Nonempty (Model V r.env)` and `Consistent r.env`, with **no** hypothesis.

The other kinds, unchanged and outside this theorem:

| Kind | Meaning | Theorem today |
|---|---|---|
| Contains | the address is a leaf of the tree whose root the claim names. No kernel run, no typing | `verify_contains_semantic` (VS:5749), `ContainsSemantic` (VS:5164) |
| Reveal | the revealed fields are those of the record at the claimed address. No typing | `verify_reveal_semantic` (VS:~5806), `RevealSemantic` (VS:5187) |
| retired, unknown | `verify = 0` (PV:2124-2139) | by `rfl` on the dispatch |

**(a) Non-vacuity.** `Fixtures.lean`'s accepting stores (`checkStore`, `checkEnvStore`, the eval and binding
fixtures) satisfy `hacc`; S0 adds the nested and mutual positives. For each, `LeafBase` is inhabited:
self-contained by `Env.empty`; compositional by the owner leaf's own environment (this is what capstone 2
constructs). A `#guard` that `leafRun?` is `some` on each positive fixture ships with S8b.

**(b) Would it have caught the bug?**

| Bug | Pre-fix behaviour | Which conjunct is false |
|---|---|---|
| C1 (slot renames a public record, levels collapsed) | subject `S` is installed with its reference to `D` converted through `buildRefKeysTreeWith rt modelKeys`, so `S`'s stored type mentions `auxKey … .model` | (F): `plainConstsOf` converts the same reference to `keyOfAddr rt a_D`; `Rules.Annot` relates `.const n us` only to itself (`IxCK/Kernel/Rules/Annot.lean:31`), so `Installs c₀ ci` fails for `S`. Today's `∃ env` conclusions are true on the C1 input |
| Projection-rewrite divergence (R11) | the stored value is `valR`, not the annotation of `valE` | (F): `Installs` has no rewrite disjunct (today's `DeclMatchesSingleton`, VS:4442-4451, has one). Provable only after S5 deletes the rewrite |
| Owner/assumer divergence (R15 claim 3) | assumer installs a different constant than the owner checks | not this theorem: `LeafBase.assumed` makes the leaf's meaning relative to **what it installed**. Capstone 2's conclusion (L) is false |
| Role 41 bound to multiplication (R18 B4) | validator-4 leaf accepts and reduces natively | `LeafBase.natCert` is unsatisfiable, so the leaf claims no typing meaning. D7's statement claimed it unconditionally and was false. Capstone 2 requires the Binding leaf, whose `verify` rejects |

**(c) Hypotheses.**

| Hypothesis | Justification |
|---|---|
| `hacc` | the accept event |
| `hkind` | selects the kernel kinds; the others have their own theorems |
| `[SetTheory V]` | the model universe, as today |

Nothing is assumed about the prover's input. `LeafBase` is a condition on a universally quantified base,
not on `p`. Still prover-chosen, and why it does not matter:

| Freedom | Why the statement is insensitive |
|---|---|
| Model slots and witnesses (channel 7) | they are installed at aux keys only; (F) quantifies over every non-aux key; each model is kernel-checked |
| Which recursor family a block's payload names | canonical by executed check and unique within the leaf (§2.2) |
| Reducibility hints (channel 3) | not compared by `Installs`; kernel soundness holds for every hint |
| Which records are loaded (`st.order`) | (F) and (S) hold for whatever was loaded; a missing dependency rejects (`Store.absent`, PV:152) |
| Unauthenticated trees (`readTree`, PV:137) | hashed against the claim before use; the CheckEnv seeds are their leaves |
| `p.consts` content at an address | §1.5: equal to any reference bytes with that hash, or a named collision |

**(d) Subsumes / assembled from.**

- Subsumes `verify_selfContained_semantic` and `_VSet` (`ConsistencyCorollary.lean:121`),
  `CheckSelfContainedSemantic` (VS:4961), `CheckEnvSelfContainedSemantic` (VS:5004),
  `EvalSelfContainedSemantic`, `BindingSemantic`, `VerifyKernelSemantic` (CS:5649), `CheckShardedSemantic`
  (CS:4993), `KernelModelBundle` (`Soundness.lean:458`). Each has the shape `∃ env, Model env ∧ Consistent
  env ∧ SeedStoredInEnv ∧ ∀ ci ∈ env.consts, ConstOriginInLoaded …`; every one follows by taking
  `env := r.env`.
- `verify_check_no_False_VSet` (`ConsistencyCorollary.lean:137`, ten hypotheses) becomes a corollary with
  three: accept, the reference bytes of the `False` constant, and the reference claim bytes (§1.5).
- Deletes the antecedents `ShardedLeafContract` (CS:4596), `InterleavedLeafCoherent` (CS:591),
  `AssumedBatchCoherent.primValid` (CS:390), `hSC`/`hNoAsm`/`hNoAdv` (`ConsistencyCorollary.lean:137`),
  `ModelKeysOnlyAux` (VS:1066), `ModelAdviceRemapsAddr` (ATS:1436).
- Assembled from: `runInterleavedWith_conditional_sound_keptIn` (CS:~1100) for (T);
  `stepAssumedAt_coherent_of_builders` (CS:3144) to turn `LeafBase.assumed` into the batch coherence that
  lemma wants; `execInterleavedFinalLoop_leafSchedule`; `StoredFromDecl` facts from
  `runCertifiedKernelTrie_keptIn` (VS:3548) re-derived for `runSteps`; and the builder lemma
  `leafStepAt_public` (new, §3 P2: every non-aux name of an owned step's declarations is a member of
  `plainConstsOf` of the step's address; by unfolding, because the builder calls `plainConstsOf`).

### 1.3 Capstone 2: the aggregate

Executed and existing: `verifyAggregateRoot (allowedDigest outClaimDigest : Digest32Words)
(t : AggrTreeWitness) : Nat` (`IxCCAiur/IxCCAiur/Compression/AggregatePure.lean:2323`). Its acceptance
already yields an `AcceptedAggrTree` whose joins carry `JoinRel` / `StructuralJoinRel`
(`verifyAggregateRoot_to_acceptedAggrTree`, `IxCCAiur/IxCCAiur/Compression/Refine/AggrTreePinned.lean:558`;
`Ix/Cert/Aggr/Shapes.lean:581-625`; `Ix/Aggr/Verification.lean:115-123, 697`).

New, all computable:

```lean
/-- Claim digests of a step's non-recursive (IxVM) children, left then right, read as
`verifyAggregateStepWithFloor` reads them. -/
def stepLeaves (s : AggrStepWitness) : List DigestWords :=
  (if stepHasRecChild0 s == 1 then [] else [childClaimDigest s.child0]) ++
  (if stepHasRecChild1 s == 1 then [] else [childClaimDigest s.child1])
def treeLeaves : AggrTreeWitness → List DigestWords
  | .step0 s => stepLeaves s
  | .step1 s sub => if stepHasRecChild0 s == 1 then treeLeaves sub ++ stepLeaves s
                    else stepLeaves s ++ treeLeaves sub
  | .step2 _ sub0 sub1 => treeLeaves sub0 ++ treeLeaves sub1
/-- Binding leaves first (they need no base), then the rest in tree order. -/
def kernelLeaves (tbl : List ByteArray) (t : AggrTreeWitness) : List DigestWords :=
  (treeLeaves t).filter (isBinding tbl) ++ (treeLeaves t).filter (fun d => !isBinding tbl d)
/-- First writer wins, in that order. -/
def aggrEnv (rs : List LeafRun) : Env .anon :=
  rs.foldl (fun X r => installIdempSpec X r.env.consts) Env.empty
```

```lean
theorem aggregate_fidelity (V : Type w) [Ix.Kernel.SetTheory V]
    {allowed out : Digest32Words} {t : AggrTreeWitness} {tbl : List ByteArray}
    (hok   : verifyAggregateRoot allowed out t = 1)
    (hcov  : AggrTreeCovered tbl t) (hadm : AllTreeChildrenPinnedAdmissible t)
    (hroot : rootClaim? tbl out = some c)
    (huncond : c.assumptions = none)               -- the executed policy check, ClaimPolicy.lean:334-337
    (hbind   : c.validator = 3 ∨ c.validator = 10) -- binding checked or discharged, ClaimPolicy.lean:332
    (ps : DigestWords → VerifyParams)
    (hleaf : ∀ d ∈ kernelLeaves tbl t, verify (ps d) d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1 ∧
                                    blake3PureWords (ps d).claim = d) :
    Blake3CollisionWitness (tbl ++ (kernelLeaves tbl t).flatMap (fun d => leafHashedBytes (ps d))) ∨
    ∃ rs, (kernelLeaves tbl t).mapM (fun d => leafRun? (ps d).index d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7)
            = some rs ∧
      let X := aggrEnv rs
      -- (M) one model of everything
      EnvModelT V .verified X ∧ Nonempty (Ix.Kernel.Model V X) ∧ Ix.Kernel.Consistent X ∧
      -- (L) every leaf's environment is a part of it
      (∀ r ∈ rs, ∀ k ci, r.env.find? k = some ci → isModelAux k = false → X.find? k = some ci) ∧
      -- (F) fidelity of the whole
      (∀ k ci, X.find? k = some ci → k.isAux = false →
        PinnedBasis ci ∨ ∃ r ∈ rs, ∃ a ∈ r.st.order,
          ∃ c₀ ∈ plainConstsOf r.rt r.st.consts r.st.blobs a, c₀.name = k ∧ Installs c₀ ci) ∧
      -- (S) every subject of the root claim is in it
      (∀ a ∈ c.subjects tbl, ∃ r ∈ rs, (X.find? (keyOfAddr r.rt a)).isSome = true)
```

- `rootClaim?` is the pure twin of `aggr_parse_check_env` on the preimage of `out` in `tbl`; `c.subjects tbl`
  is the leaf list of its subject tree; `isBinding tbl d` reads the claim kind of `d`'s preimage.
- `ps` and `hleaf` are what the STARK layer supplies for each leaf. They are inputs here so that this
  theorem has no cryptographic hypothesis of its own. The top-level statement composes it with the existing
  extraction (`IxVMCompiledConclusion`, `CompiledChain.lean:173-190`, which already produces
  `∃ p, verify p … = 1 ∧ blake3PureWords p.claim = d`) and inherits that layer's failure events unchanged.
- `Blake3CollisionWitness tbl` with computable `blake3BindingOnB tbl` and the dichotomy
  `blake3BindingOn_or_collision` exist (`AggrTreePinned.lean:~596-640`). `leafHashedBytes p` is the list of
  byte strings `verify p` hashes: `p.claim`, the role-table entry, every entry of `p.consts` and `p.blobs`
  (compare `leafClaimRoleHashedBytes`, PG:~225, and `PartitionGlue.HashedCollision`, PG:212).
- **Conditional roots** (`c.assumptions = some _`, accepted only with `--allow-assumptions`): the same
  theorem with `Env.empty` replaced by a universally quantified `X₀` that satisfies `LeafBase`-style
  `model`/`assumed`/`agree` for the outstanding set. `huncond` is the instance `X₀ = Env.empty`.
- **Binding-assumed roots** (validator 4/11): `hbind` is replaced by the `prim`/`natCert` clauses on `X₀`.

**Proof shape, consistent with R15.** Induction over `kernelLeaves tbl t` in order, never `WellFounded Dep`:

1. *Tree-order discharge* (new lemma, set reasoning over `JoinRel.left_preserved`, `discharge_right`,
   `subjects_iff`; `StructuralJoinRel` extends `JoinRel` so shapes 6-9 need nothing extra):
   for leaf `i` with assumptions `A_i`, every `a ∈ A_i` is in the root's outstanding set or is a subject of
   some leaf `j < i`. This is R15's invariant `O_A ⊇ ⋃_i (A_i \ ⋃_{j<i} S_j)`. It replaces the unenforced
   `TopoShardOrdered` / `PartitionDagClosed` / `OwnerLeafBefore` (PG:14916) and `hAcyc`
   (`Ix/Aggr/Verification.lean:214-227`).
2. *Same role table*: all leaves carry the same `bindingAddr` (AGG:578-588), so equal `rt` or a collision in
   the pool.
3. *Agreement* (new lemma, the heart): if two accepted runs with the same `rt` both hold a non-model key
   `k`, they hold the same constant, or the pool has a collision. By strong induction on `k`'s position in
   the first run's order: `k`'s plain constant is the same function of the same bytes (§1.5), its
   dependencies sit at earlier positions and are present in both runs, and `annotateFinal` depends on the
   trie only at the keys the term reaches (kernel congruence lemma, P1). One builder (S7) makes the assumed
   and the owned installation of a constant the same function, which is what makes this provable.
4. *Step*: `X_{i-1}` satisfies `LeafBase V r_i` by 1 and 3 (`assumed`, `agree`), by the Binding leaf's
   `BindingMeaning` plus weakening along `EnvExt` (`prim`, `natCert`), then capstone 1 (T) extends the model.
   The Binding leaf is the **right** child of `aggr_discharge_binding` (AGG:820-823), so tree order does not
   put it first; it needs no base (validator 3, no assumption tree, PV:2057-2105), which is why
   `kernelLeaves` lists Binding leaves first.
5. *Shapes 6-9, overlapping owners.* Two leaves may both own a modeled block with different model slots.
   Their **public** constants agree (3); their model keys need not. `aggrEnv` keeps the first owner's
   models; (L) excludes model keys. For the later owner the block step is redundant, and its remaining steps
   never read another block's model keys, provided advice is isolated per block (§2.1, executed). This is
   open question Q1 and the reason P5 is a flagged risk.

**(a) Non-vacuity.** The `AggrBindingReuse` shards (`id`, `Nat.add_zero`) and the S0 partition fixture give
accepted trees with `huncond` and `hbind`; a `#guard` that `mapM leafRun?` is `some` ships with P5.

**(b) Would it have caught the bug?** C1 and the rewrite: (F) fails exactly as in capstone 1. Owner/assumer
divergence: the assumer's environment holds a constant at `k` that differs from the owner's, so (L) is false
for one of them. Wrong Nat op: `hbind` forces the Binding leaf into the tree; its `verify` runs
`certifyNatEqsFinal` on the role-41 record as an owned definition and returns 0, contradicting `hleaf`.
A leaf that assumes something no earlier leaf owns: step 1 puts it in the root's outstanding set,
contradicting `huncond`.

**(c) Hypotheses.**

| Hypothesis | Justification |
|---|---|
| `hok` | the aggregate accept event (pure function) |
| `hcov`, `hadm` | the existing hypotheses of the extraction theorem: the preimage table covers the witness; children are pinned-admissible. Both are decidable on `(tbl, t)` |
| `hroot`, `huncond`, `hbind` | facts about the **root claim bytes**, checked by the executed verifier policy |
| `hleaf` | supplied by the STARK layer, not assumed about the prover |

Prover-chosen and harmless: the tree shape and leaf order (the statement holds for the order given), the
sharding, which leaf owns what, every leaf's advice.

**(d) Subsumes / assembled from.** Subsumes `ixvmC_sound_VSet` (`ConsistencyCorollary.lean:772`),
`ixvmC_partition_glued_sound_VSet` (`:1437`), the axioms-tree and alias variants (`:1485-1535`),
`verify_binding_and_check_composed_VSet` (`:410`), `verify_binding_and_eval_composed_VSet` (`:502`), and the
`ShardedLeafContract` antecedent of `IxVMCompiledConclusion` and `IxVMKernelConclusion`
(`IxCC/…/IxVMCertChain.lean`). Deletes `PartitionCanonicalPreAnnot` (PG:15234-15288, false on honest runs
per R15), `PartitionChannelConsistent`, `TopoShardOrdered`. Assembled from capstone 1, the extraction
theorem, `aggrAssertDifferenceFuel_sound` (`AggregateSpec.lean:1049`), `StructuralJoinRel`, and
`primEnableValidND_of_primEqnEnv_erase_weaken` (`PrimEqnsBridge.lean`).

### 1.4 Nothing lost against today's capstones

| Today | Content | Where it goes |
|---|---|---|
| `verify_check_no_False_VSet` and `_anyAdvice` | no accepted Check of a `False`-typed constant, or a named collision | corollary of capstone 1 (F)+(T) and §1.5 |
| `verify_binding_semantic` (VS:5666) | role equations, `PrimEqnEnv` | `BindingMeaning`, about `r.env` |
| Eval semantics | `EvalPairSemantic`, `DefEq`, `GroundedEval` | `EvalMeaning`, about `r.env` |
| `IxVMCompiledConclusion` (CC:173) | STARK accept → `∃ p`, semantic conclusion under `ShardedLeafContract` | same extraction; conclusion replaced by capstone 1; antecedent deleted |
| `runInterleavedWith_conditional_sound` (CS:1075) | model extension under `InterleavedLeafCoherent` | (T), under `LeafBase` |
| `ixvmC_partition_glued_sound_VSet` | glued partition model under ordering hypotheses | capstone 2, ordering derived |
| `verify_contains_semantic`, `verify_reveal_semantic` | membership, opening | unchanged |

### 1.5 Failure events and extractors (R18 M5)

No event is new. Each names its witness as a function of the runs:

| Event | Definition | Witness, computed |
|---|---|---|
| `ClaimBytesCollision p refClaim` | ATS:1376 | `(p.claim, refClaim)` |
| `RoleTableBytesCollision p bindAddr ref` | ATS:1383 | the `p.roles` entry at `bindAddr`, and `ref` |
| `ConstBytesCollision p ref` | ATS:1419 (with `BlockProjImageIn`, ATS:1396) | the `p.consts` entry at `blake3 ref` (or the projection image), and `ref` |
| `Blake3CollisionWitness tbl` | `AggrTreePinned.lean:~600` | found by `blake3BindingOnB tbl = false` (a quadratic scan of a finite list) |
| STARK layer | `MultiStarkCollision` (`Ix/Cert/MultiStarkRefinement/ProgramPin.lean:767`), `RunHashedCollision` (`Ix/Cert/Aggr/CompiledLeaf.lean:324`) | inherited unchanged from `CompiledChain.lean` |

Reference-bytes corollary of capstone 1: for `a ∈ r.st.order` and any `ref` with `blake3 ref = a`, either the
`p.consts` entry at `a` is `ref` or `ConstBytesCollision p ref`. Do not use `Blake3CollisionAt` (VS:3070):
it is a bare `∃ raw'`.

## 2. Review findings resolved in the design

### 2.1 R18 M1: slot-not-assumed, and advice closure

Order, not deletion:

1. S2 makes `advDisjoint` and `closureOk` (PV:902-935) run always, not only when `asmSet` is non-empty, and
   makes the public side of the disjointness test "every loaded non-advice record, owned or assumed".
   After S2 no slot can be a public record. **This is the C1 fix**, in about 60 lines.
2. S2 also adds *per-block advice isolation*: an advice record of block `B`'s payload may reference only
   public records and slots of the same payload. Check it in `loadModelAdviceStore` where the payload's
   slot list is in hand. Honest generators satisfy it (`genNested` declines a container that is itself
   nested or mutual, `IxCK/Kernel/Frontend/InModel/Nested.lean:47-49`); E10 confirms on the corpus.
3. `modelSlotsValid` (CV:3488-3496) stays through S6 and S7. It is deleted in S7, in the same commit that
   removes the last `keyOfAddrWith` from the assumed builders, where it is implied by 1.

### 2.2 R18 M2: which recursors

A block's bytes do not name its recursor family (verified: the modeled branch of `convertMutsIndBlock`
requires `!mutsHasRecr ms`, and reaches the family only through `st.modelRecBlocks`). So "a function of the
authenticated bytes alone" is not available. The checked property instead, all executed:

- *carrier*: every member's first-motive carrier is a type of the block (`recMatchesBlockStore`, PV:563-579;
  `allIndOwnedRecsMatchBlock` in CV:3657-3739). Exists.
- *canonical*: every member is Lean's generated recursor for the block: type up to definitional equality,
  every rule syntactically the reconstruction (§2.4, new, in IxCK).
- *complete*: one recursor per member of the flattened block (`nmot = n_recs`, as KM:1181-1187). New.
- *unique in the leaf*: every loaded recursor record whose first-motive carrier lies in the block is a member
  of the named family; otherwise reject. New, about 30 lines beside `collectStandaloneRecs` (CV:2491-2520).

With these, advice selects among records that all denote the same canonical family, and within a leaf there
is exactly one. Across leaves two families for one block may exist; each sits at its own key and each is
canonical, so agreement (§1.3 step 3) is unaffected.

### 2.3 R18 M3: fall-backs

`ctorKeysOfRecMajor` (CV:3562, 3565, 3578): all three `some fallbackCtors` become `none`. A recursor whose
major's block is not loaded, or is not an inductive projection, rejects. `fallbackCtors` and its parameter
are deleted. Step S1.

### 2.4 R18 M4: never more permissive than Lean on the modeled route

Lean's rule, from the source:

- **Nested occurrence** (`is_nested_inductive_app`, LK:1032-1064): `I As is` with `I` a previously declared
  inductive, at least `nparams(I)` arguments, and an occurrence of a block type among the **first
  `nparams(I)`** arguments. If such an `As` has a loose bound variable, Lean throws.
- **Auxiliary types** (`replace_if_nested`, LK:1075-1140): for each such `I As`, **every** type of `I`'s
  mutual block at `As`, keyed by structural equality; the queue includes the auxiliary types (LK:1157-1187).
- **Positivity** (`check_positivity`, LK:424-441) on the translated block, on the `whnf` of each field: no
  occurrence, or a Pi whose domain has none and whose body is checked, or a valid application.
- **Valid application** (`is_valid_ind_app`, LK:369-387): head a block type, exactly `nparams + nindices`
  arguments, the first `nparams` the block's parameters, no occurrence in an index argument.
- **Constructors** (`check_constructors`, LK:454-498): parameter domains agree, each field's universe is at
  most the result's or the result is `Prop`, the result is a valid application of its own type.
- **Recursors** are generated, never declared.

Executed check, in IxCK, called first in `checkModeledFO` (NF:2052) and in the reference `checkModeled`
(MOD:796):

```lean
def modeledAdmissibleFO (ctx : FinalEnv md) (limit : Nat) (nP : Nat)
    (block : List (ConstantInfo md)) : Bool :=
  match flatFamilyFO ctx limit nP block with          -- members read off the recursor family's motives
  | none => false
  | some flat =>
    nestedAuxOkFO ctx limit nP block flat &&          -- Lean's auxiliary set, as a set
    modeledCtorsOkFO ctx limit nP block flat &&       -- positivity, valid application, universes
    modeledRecsCanonicalFO ctx limit nP block flat    -- type defeq, rules syntactic
```

| Part | Port from | Already in IxCK? |
|---|---|---|
| `flatFamilyFO` | `build_flat_block` (KC:1469), `detect_aux_from_recrs_ex` (KC:1486) | `readMems` in `Frontend/InModel/Nested.lean` reads the same thing for the generator |
| `nestedAuxOkFO` | `check_nested_aux` (KM:1346), `occ_scan` (KM:1444-1486), `occ_params_lower` (KM:1503-1512, the loose-variable refusal) | **yes**: `nestedOcc?`, `nestedScan`, `nestedWalk`, `nestedAuxOk` (`Frontend/InModel/Nested.lean:681-800`) with a transport lemma (`Verify/Frontend/InModelNestedAux.lean:464`). Re-target from the generator's `Ctx` to `FinalEnv` |
| `modeledCtorsOkFO` | `check_modeled_pos_aug` (KM:1215-1265), `check_modeled_ctor_guards` (KM:1294) | the native single-type analogue `recPositivityFO` (NF:440) |
| `modeledRecsCanonicalFO` | `check_recs` (KM:1913-1973) → `check_recursor_canonical_at` (KC:2740), `canonical_rules_at_pos` (KC:2802), `build_rule_rhs` (KC:3031), `build_rec_type_from` (KC:1928), `check_rec_header_lets` (KC:2710) | no; only the single-type `structRecTyRFast` (NF:1017) and `nativeRulesOkFast` (NF:1121). This is the bulk |

Also port `block_elim` (KM:1199-1209): one level list and one result universe across the block, and large
elimination exactly when that universe is never `Prop`.

Honest inputs it could reject (each is "stricter than Lean", acceptable, and each goes in the register):

- a field whose occurrence is visible only after `whnf` of a reducible wrapper **inside a nested
  parameter**: the occurrence scan is syntactic (as Lean's is), positivity is on the `whnf` (as Lean's is),
  but the port's `whnf` runs in `ctx`, which must already hold the wrapper;
- a recursor record whose rule differs from the reconstruction by anything but the rule itself, for
  example a frontend that η-expands minors; E4 measures this on Init, Std and a Mathlib slice;
- a container whose own block is modeled (Lean accepts nested-in-nested; `genNested` declines it, so there
  is no honest model today anyway).

It rejects nothing the native route accepts: it runs only on the modeled route.

### 2.5 Native reduction: keep, and what must be proved

Decision per PLAN §5 W1: keep Int, BitVec, String and Nat natives exactly where enabled today (validators
4/11 for `primEnableForPlan`; Nat natives everywhere unless an uncertified Nat op is assumed under 3/10).
D7 §4 and D7 S6 are **withdrawn**.

Executed tidy-up only (S10, no verdict change): `natAssumed` has three sources today (CV:5201 default
`false`, CV:5762 `true`, CV:6707 `allowNativePrims`; `stepAssumedAt`'s default at CV:6470). After the single
builder it is one value, `validatorAllowsNativePrims validator`, passed once. Its meaning: *assumed Nat-op
role constants keep native reduction because a Binding leaf for the same `(spec, bindingAddr)` owns and
certifies them.*

To prove:

- **N1 (IxCK seam).** `checkDeclTrieFinal_step_rulesJND` takes `PrimEnableValidND ctx.prim envLeaf` on the
  leaf's own environment (the scope note at CS:401-407). Generalize it, in
  `IxCK/Kernel/Verify/{CoreFast,CoreFinal,CoreFastThmBlind}.lean`, to `PrimEnableValidND ctx.prim X` for
  any `X` the leaf is coherent with. Native reductions are `Red` steps, and `Red` is monotone along
  `EnvExt`. Then `AssumedBatchCoherent.primValid` (CS:390) is deleted and `LeafBase.prim` replaces it.
- **N2.** `BindingMeaning` gives `∀ pe, PrimEnableValidND pe r_B.env` (already in `BindingSemantic`);
  weaken to `aggrEnv` by `primEnableValidND_of_primEqnEnv_erase_weaken`.
- **N3 (Nat).** Name the invariant (E9), add it to `BindingMeaning`, consume it at the assumed-step lemma
  for `natAssumed = true`. The disabling theorem for 3/10 exists
  (`advanceAssumedListFinal_disables_natOps`, `IxCK/Kernel/Verify/FinalCheck.lean:413`).

### 2.6 R14 blocker: pre-annotated roots skip elaboration

With D6, annotation elaborates `.proj sn i e` on a modeled structure into an application of the projection
function. A root that the wire converter marks `.okPre` (`convertRootSlotCtx`, IW:5359-5368) is never
annotated when its step is pre-annotated, so the raw `.proj` reaches `inferFinal`, which finds no projection
table for a modeled structure (CF:2187-2207) and rejects an honest input.

| Option | Change | Cost |
|---|---|---|
| **A. Mark the root unannotated at the builder** when one of the record's references belongs to a modeled block | `wSingletonToDeclPreWith` (IW:5373-5459) and the muts-defn converter return `.okUnannot`; one memoized `blockIsModeled` lookup per reference | about 40 executed lines; only constants that mention a modeled block lose the fast path. A fourth consumer of the classifier (same function, so still one decision) |
| A'. Mark unannotated when the root contains **any** projection node | decided inside the converter, no classifier | about 10 lines; every projection-using constant loses the fast path. E5 measures how many |
| B. Skip only when `!me.hasLetProj` | CF:2364, 2382, 2419, 2491 and the twins in `CoreFast.lean:2139` and `Cached/CoreC.lean` | the bit exists, but it is **insufficient alone**: the pre-slot check compares the stored term with the wire term by `exprEqFO` (CV:5371-5395) and fails once elaboration changed it. It also needs A or A', touches three kernel copies and their proofs, and rotates the IxCK pin |

Decision: **A**. It needs no kernel change and its cost is confined to the constants affected. The marking
is a verifier function of authenticated bytes, so a wrong mark can only reject.

### 2.7 R14 must-fixes

1. *Bind `T` and `us`.* In `annotateFinal`'s `.proj` arm the head is already bound
   (`exprAsConst? sp.fn = some hd`, CF:2508-2517). When `finalFindProj? ctx.trie hd.name i = none` and
   `auxKey hd.name (.projFn i)` is stored: require `keyEqFO hd.name sn` and
   `sp.args.length = numParams(hd.name)`, and return
   `mkAppN (.const (auxKey hd.name (.projFn i)) hd.levels) (sp.args ++ [pe'])`. Otherwise `.error ()`.
2. *The classifier also feeds assumed caps and projection tables* (CV:4314, 5976, 6131, 6423, 6448). The
   single builder (S7) produces the installed constants of a block by one function for owner and assumer.
3. *Eligibility omits IxVM-A's `1 - block_has_neg_occ`* (KM:3289-3333). After §2.4 an accepted modeled block
   has no negative occurrence, so the owner cannot disagree with IxVM-A. The assumer does not check, so the
   eligibility function itself must not depend on it: define eligibility syntactically (one constructor, no
   indices, not `Prop`-valued) in the builder, and prove "owner accepts → no negative occurrence" once.
4. *Assumed modeled blocks install no projection functions* (CV:6041-6094; `finalizeAssumedExpr`,
   CV:3942-3953). The single builder installs `projFnConsts block` (D6 §2.2: type from the **public**
   constructor) on both paths.
5. *IxCC `KernelFront` lockstep.* `IxCC/IxCC/Src/KernelFront/Annotate.lean:257` and `Reading.lean:299, 319,
   431` walk annotation in lockstep. Add the elaboration arm there, following the `let` precedent at
   `Annotate.lean:255`. This is in S5 and is why S5 rebuilds IxCC.
6. *The extended renaming must exclude recursors.* `fwd` for the projection-model witness maps types and
   constructors only (`ProjPhaseInvS`, `IxCK/Kernel/Semantics/ProjPhase.lean:32-52`; `cvalModeled` is
   defined for members only, `EnvFactsCons.lean:96`).

Also from R14: the regression `eta/control-iLone` (`Tests/Ix/IxVM/MustReject.lean:76-82, 113, 165-179`) is
the honest fixture for S5; the J-port estimate is 2.8k lines, not D6's 0.6-1.2k; and the consumers D6
forgot are in S5's file list (§3).

### 2.8 The three "is modeled" predicates

| Predicate | Rule today |
|---|---|
| Wire, `blockIsModeled` (CV:2959-2975) | two or more types → modeled; one type → `ctorsHaveNested`; `none` if undecidable |
| Kernel route (FC:509-516) | `nativeParts?FO = none` → modeled; `some p` **and a model is stored** → modeled; else native |
| IxVM-A, `block_is_modeled` (KM:93-110) | two or more types → 1; one type → `ctors_nested` (any argument mentions the block, head an inductive, KM:163-198) |

They differ from each other (the kernel's depends on advice presence) and from Lean (first `nparams`
arguments only). Resolution:

- The kernel routes on `nativeParts?FO` alone; the model-presence disjunct at FC:512 is deleted (D7 §2).
- The wire classifier keeps its rule and adds D7's two-recursor rule: a wire-modeled block must carry at
  least two recursors, a wire-native block exactly one. Then wire-modeled implies `nativeParts?FO = none`
  (its `sumSplitFO` wants one recursor), and a wire-native block that the kernel finds shapeless goes down
  the modeled route with no model and rejects. Disagreement can only reject.
- The difference from Lean's nested rule is closed by §2.4, not by the classifier: a block classified
  modeled only because of an occurrence in an index argument fails `modeledCtorsOkFO`, as it fails in Lean
  ("non valid occurrence") and in IxVM-A (KM:1249-1251).
- IxVM-A's predicate is aligned by the differential gate; any residue is a register entry.

Lemma (P2): `verify` accepts → for every owned block, wire-modeled ↔ kernel route modeled.

### 2.9 One driver: the cheapest sound migration

A literal equality of the two drivers is false today (§0.2 item 2). It becomes true in two executed moves,
each small, and the theorems transport by unfolding:

- **S8a.** Introduce `runSteps` (§1.1) and *redefine* the old driver through it:
  ```lean
  def runCertifiedKernelTrie (pre : Bool) (ev) (ds) :=
    match planDeclsFinalFrom pre KeyTrie.empty Env.empty ds with
    | none => none
    | some planned => runSteps PrimEnable.none ev planned [.owned ds pre]
  ```
  This changes one thing: `ctx0` is `mkFinalEnvWithPrim PrimEnable.none …` instead of `mkFinalEnv …`. The
  facts `mkFinalTrieFrom Env.empty planned = mkFinalTrie planned`, the `natOps` argument and
  `addedRecCtorsOkIdx … = …` are already `rfl` in the proof at CS:1132. E6 checks that every projection of
  the two caps values agrees; if one does not, fix `mkFinalEnv` to be `mkFinalEnvWithPrim PrimEnable.none`
  in IxCK (one line, [K]). The 8 root lemmas are repaired by one `simp [runSteps,
  execInterleavedFinalLoop]`; nothing downstream changes.
- **S8b.** After the single builder (S7), `verify`'s self-contained arms call `leafRun?`. The old driver
  then has no executed caller and is deleted with its 8 root lemmas; the ~40 `cases hrun` sites are in
  theorems about `verify*Store` bodies, which S8b changes anyway. They get minimal repair onto
  `runInterleavedWith_conditional_sound_keptIn` plus one new lemma: a step list with no `.assumed` step
  satisfies `InterleavedLeafCoherent` for `X = Env.empty`.

The pre-annotation flag stays per step (a global flag would undo the fast path on every sharded leaf).
To keep S8b from being more permissive on self-contained claims, the builder computes, for a claim with no
assumption tree, the **all-or-nothing** value today's `buildDeclsFromLoaded` computes (`preOk`, then
`verifyPreSlotsSelfContained`), and per-step values otherwise, exactly as each path does today. The two
collapse to per-step in P1, by the lemma "annotation with the flag set accepts only what annotation without
it accepts, with the same result" (the true content of the deleted `PartitionCanonicalPreAnnot`).

Estimate: S8a 60 executed lines, 150-300 lines of repair. S8b 150 executed lines, 600-1,200 lines of repair
across VS, `Soundness.lean`, `EvalSound.lean`, `MutualMemberSemantics.lean`, `PrimEqnsBridge.lean` (39
occurrences, the Binding path) and PG.

## 3. Ordered steps (replaces D7 §9)

Tags: **[C]** changes the `ixvm-c` circuit; **[A]** the `ixvm-a` circuit; **[K]** an IxCK file in IxCC's
pinned closure (re-record `IxCC/docs/trusted-externs.json` in the same commit); **[P]** proofs and tests
only. The `ixvm-c` pin gate goes red at S1 and stays red until S13; that is permitted, a weaker verifier is
not. The pinned circuit artifact is stale (`Tests/Ix/IxVM/Harness.lean:70-73`) and gates nothing: every
fixture runs through **native** `verify`.

Rules for every executed step: one adversarial and one honest fixture, both through native `verify`;
existing proofs get the smallest repair that compiles; **no new theorem about a function is written before
the last step that changes it** (the last-change step is named in the proof table).

### 3.1 Experiments first (none needs a circuit build)

| # | Experiment | Decides |
|---|---|---|
| E1 | Replay the C1 input and the R11 rewrite input through native `verify` at `29e4825e0`; record verdicts | baseline for S2, S5 |
| E2 | Run the honest nested and mutual corpus (`PTree`, `PRose`, `PEv`/`POd`, `PNest`, users of `Bool` and `Ordering`) through native `verify`, with timing | completeness baseline for every step |
| E3 | For each honest modeled block: recursor count, and `nativeParts?FO` | the two-recursor rule (§2.8) |
| E4 | Prototype `modeledAdmissibleFO` as a native Lean function over Init, Std and a Mathlib slice; count rejects; compare with IxVM-A's accept set | whether §2.4 rejects honest inputs; S3's size |
| E5 | Count roots that contain a projection node, and roots that reference a modeled block | A vs A' in §2.6 |
| E6 | In a scratch file, `example : (mkFinalEnvWithPrim PrimEnable.none f l).X = (mkFinalEnv f l).X := rfl` for each projection `X` | whether S8a is one line or two |
| E7 | Two leaves that both own `PTree` with different slot addresses, joined by shape 6, through native leaf `verify` and `verifyAggregateRoot`; and read `CoherentAssumed` and `EnvExtCoherent` for what they say at aux keys | Q1, the shape of P5 |
| E8 | Does `closureFrom` / `closureFromRoots` (`Ix/IxVM/ClaimHarness.lean:261-314`) always include the recursor record | whether deleting `synthRecIfMissing` (CV:2733) rejects honest inputs |
| E9 | Find the Prop that the owned Nat-op certificate establishes and the lemma that consumes it; try N1 on one lemma | `AssumedNatOpsCertified`, N1's size |
| E10 | Scan honest advice payloads for a reference to another block's slot | per-block isolation (§2.1) |
| E11 | Honest CheckEnv closures against strict containment (D7 Q-S5) | S9 |

### 3.2 Executed steps

**S0 [P]. Gates.** D7 S0-S3 stand (twin deletion, differential gate and register, positive fixtures,
deletion of the untracked `RouteAgree.lean`), with one change: the gate compares **native** `verify` with
native IxVM-A, never the pinned artifact. Files: `Tests/Ix/IxVM/BackendDiff.lean`, `Divergences.lean`,
`ParamsOfEnv.lean`. Build: `lake build ixvm-backend-diff`. About 400 lines. Not more permissive: no executed
change.

**S1 [C]. Fall-backs reject (§2.3).** CV:3558-3578. Delete `fallbackCtors`. Adversarial: a recursor whose
major's block is absent → 0. Honest: E2. Build: `lake -d IxCCAiur build IxCCAiur.IxVM.Fixtures
IxCCAiur.IxVM.VerifySemantics`. 15 lines, 50 of repair. Strictly more rejects. **Independent.**

**S2 [C]. Advice is disjoint and isolated, always (§2.1).** PV:902-935 and CV:3440. Adversarial: the C1
replay → 0; a payload referencing another block's slot → 0. Honest: E2. 60-90 lines, 100-200 of repair.
Strictly more rejects. **Independent of S1.**

**S3 [K][C]. Modeled admissibility (§2.4).** New `IxCK/Kernel/Checker/ModeledAdmit.lean`; call sites
NF:2052 and MOD:796. Adversarial: a block with an occurrence in a container index, a non-positive field
with a matching model, a recursor whose rule is provably but not syntactically canonical, a family with a
motive too many → 0. Honest: E2 and E4's corpus. Builds: `lake build IxCK.Kernel.Checker.NativeFast
IxCK.Kernel.Verify.NativeFast`, then `lake -d IxCCAiur build IxCCAiur.IxVM.Fixtures`. 1,200-2,000 executed
lines (the nested part re-targets about 150 existing lines; the recursor reconstruction is new), 200-400 of
repair (one more guard in `checkDeclTrieFinal_step`'s modeled case,
`IxCK/Kernel/Verify/FinalCheck.lean:1910`). Strictly more rejects. **Independent of S1, S2. Risk 1.**

**S4 [K][C]. Route by shape (§2.8).** FC:506-516; the two-recursor rule beside `blockIsModeled` in
`loadModelAdviceStore`. Delete the model-presence route, the prior-models family
(`allModeledBlocksHavePriorModels` CV:5520, `indDeclHasPriorModelsInTrie`). Adversarial: a native-shaped
block with a model slot → it now takes the native route, and its verdict is the native check's; a
wire-modeled block with one recursor → 0. Honest: E2, E3. 80 lines, proofs shrink by about 30. Not more
permissive: a wire-native block loads no advice (the `some false` arm in PV:831-975), so the only inputs
that reached the deleted disjunct are wire-modeled blocks with one recursor, which now reject. Depends on S3.

**S5 [K][C]. Projection functions on the modeled route (D6 Design D, with §2.6 and §2.7).** Files: MOD,
NF, CF and its twins (`CoreFast.lean`, `Cached/CoreC.lean`), `IxCK/Kernel/Checker/Indexed.lean:373`
(delete `checkModeledFast`), IW:5373-5459, CV (delete `tryProjRewriteDefn*`, `isModeledProjDefn`, the PUnit
auto-insert, the `valR`/`valE` plumbing), `IxCC/IxCC/Src/KernelFront/Annotate.lean`, `Reading.lean`, and
the consumers D6 missed: `Ix/Cert/CtxAgreeProjFields.lean`, `Ix/Cert/SourcePrelude.lean:536-542`,
`Ix/Cert/NoCtor.lean`, `Ix/KernelFidelity/Reader.lean:88`,
`IxVM_A_Refinement/Assembly/RecordReadBare.lean:291-363`, `Benchmarks/Kernel/CheckIxeReadCache.lean`.
Adversarial: `proj_0 : S → S`; an eligible member with a missing projection model; the R11 input.
Honest: `eta/control-iLone`, a `DiseqCnstr`-style mutual structure, a pre-annotated root that projects from
a modeled structure. Builds: `lake build IxCK`, `lake build IxCC.Src.KernelFront`, `lake -d IxCCAiur build
IxCCAiur.IxVM.Fixtures IxCCAiur.IxVM.VerifySemantics`. 400-600 executed lines; 2.8-4k of proof (the J-port,
plus dropping the rewrite disjuncts). Not more permissive: projection types now come from the public
constructor instead of the model, caps go to `{}` (eta is lost for a non-recursive mutual member: the one
known strictness regression), and the rewrite, which installed a term other than the one in the bytes, is
gone. Depends on S3, S4. **Risk 4.**

**S6 [C]. Public readings are channel-7-free (D7 §1).** IW:4978-4986, 5373-5459 (split
into the plain decoder and `wModelToDecl`, with the exact-count guard `d.lvls = indLvls + 1` on the model
side only); the owned call sites in CV; `checkOwnedPreSlotsAt`'s remap copy (CV:5432-5441). Introduce
`plainConstsOf` and route the owned builder through it. `keyOfAddrWith` (IW:4441) and `modelSlotsValid`
**stay** for the assumed builders until S7. Adversarial: the C1
replay (still 0); a slot equal to a loaded record (still 0, by S2). Honest: E2. ±400 lines, 400-800 of
repair. Verdict-neutral on every input: after S2 no slot is a public record, so the public reading never
consulted `modelKeys` on an accepted or a newly rejected input. Depends on S2.

**S7 [C]. One builder (D7 §3).** `leafStepAt` for owned and assumed; delete `buildDeclsFromLoaded`
(CV:5529-5655), `buildAssumed*Cis` (CV:5775-6408), the promotion loop (`promoteAssumedModeledLoopStore`, PV:1684-1793,
`blockPromotedToOwned` CV:6452), `synthRecIfMissing` (if E8 allows), `PreparedKernelClaim`'s two arms, then
`keyOfAddrWith`, `buildRefKeysTreeWith` and `modelSlotsValid`. Add the unique-in-leaf recursor check
(§2.2). Self-contained claims keep the all-or-nothing pre flag (§2.9). Adversarial: an assumed modeled block
whose owner would install projection functions (the assumer now installs the same); a second recursor
record for an owned block → 0; an assumed address that is also a slot → 0. Honest: E2, the partition
fixture, `AggrBindingReuse`. About −1,500 / +500 executed lines; 1.5-3k of repair, most of it in PG and CS.
Not more permissive: argued per deleted branch in the commit, and enforced by a fixture-corpus diff of old
vs new native `verify` (any input that flips from 0 to 1 blocks the commit). Depends on S5, S6. **Risk 2.**

**S8 [C][K?]. One driver (§2.9).** S8a then S8b; introduce `leafRun?` and `leafPost`. Adversarial and
honest: the whole fixture corpus, verdict-identical. Sizes in §2.9. S8a is **independent** of S1-S7 and can
land first.

**S9 [C]. Strict CheckEnv containment (D7 §5a, D7 S5).** PV:1000-1104, 1407-1505, 1834-1917; flip
`Fixtures.lean:272`. Adversarial: `unownedDepStore`. Honest: `checkEnvStore`, an Init slice. 150 lines, 200
of repair. Strictly more rejects. **Independent** of S3-S8 (needs E11).

**S10 [C]. One source for `natAssumed` (§2.5).** CV:5201, 5762, 6470, 6707. No verdict change (a fixture
diff shows it). 30 lines. Depends on S7.

**S11 [A]. IxVM-A side (D7 §6, D7 S8).** Unchanged from D7. **Independent** of every [C] step.

**S12 [P]. Close the register.** Every remaining divergence has an entry, a direction and an owner decision.

**S13 [C][A]. Re-pin.** One rotation for `ixvm-c`, one for `ixvm-a`. The gates go green here.

### 3.3 Proofs (each after the last step that changes its function)

| # | Theorem work | Last-change step | New proof lines |
|---|---|---|---|
| P1 [K] | N1 seam generalization; annotation congruence (trie agreement on reached keys); the pre-flag refinement lemma, then collapse the all-or-nothing rule (a no-op by the lemma); `modeledAdmissibleFO` acceptance facts | S5 | 1,500-2,500 |
| P2 | `leafStepAt_public`; `Installs` from the kept-in lemmas, exact for inductive members; route agreement (§2.8); `PublicFidelity` for `leafRun?` | S8 | 800-1,400 |
| P3 | (T) under `LeafBase` from `runInterleavedWith_conditional_sound_keptIn`; `EvalMeaning`, `BindingMeaning` about `r.env`; N2, N3 | S10 | 1,000-1,800 |
| P4 | `verify_leaf_fidelity`, its self-contained corollary, the reference-bytes corollary, the `no_False` corollary | S10 | 300-500 |
| P5 | tree-order discharge; agreement; redundancy of a re-owned block; `aggregate_fidelity`; composition with `CompiledChain` | S10 | 1,500-2,500 |
| P6 | Delete what is subsumed (§1.2 d, §1.3 d) and re-state `IxVMCompiledConclusion` / `IxVMKernelConclusion` | P5 | net −5k or more |

Builds: `lake build IxCK.Kernel.Verify.FinalCheck` (P1); `lake -d IxCCAiur build
IxCCAiur.IxVM.ConsistencyCorollary` (P2-P4); `lake -d IxCCAiur build IxCCAiur.IxVM.CompiledChain` and
`lake build IxCC.AiurBackend.IxVMCertChain` (P5, P6). Each is a whole-library build in practice; ask
before starting one.

### 3.4 Order, independence, risk

Order: E1-E11 → S0 → {S1, S2, S8a, S9, S11 in any order} → S3 → S4 → S5 → S6 → S7 → S8b → S10 → S12 → S13
→ P1 → P2 → P3 → P4 → P5 → P6. S6 may move ahead of S3 (it depends only on S2).

Three riskiest (a fourth is S5, whose proof cost R14 found under-estimated by a factor of two to four):

1. **S3**: the largest new executed code, a hand port of about 2.4k lines of Aiur, whose agreement with
   Lean's C++ is argued, not proved; it can reject honest inputs (E4 is the guard).
2. **S7 with S8b**: the twin builders differ in five ways; the repair lands in the 15k-line PG; the
   no-weakening argument rests on a corpus diff plus per-branch reasoning.
3. **P5**: overlapping owners under shapes 6-9 (Q1). If the redundancy lemma does not go through, the
   capstone needs an executed change, not a hypothesis.

## 4. Open questions and owner decisions

### 4.1 Open questions

| # | Question | Cheapest experiment |
|---|---|---|
| Q1 | Two leaves own one modeled block with different models. Is a later owner's block step redundant for the glued model, given per-block advice isolation? | E7, E10 |
| Q2 | What exactly certifies an assumed Nat op (`AssumedNatOpsCertified`)? | E9 |
| Q3 | Does the canonical-recursor check reject any honest record? | E4 |
| Q4 | Does every honest closure carry its recursor records? | E8 |
| Q5 | Do the two initial caps values agree on every projection? | E6 |
| Q6 | How many roots lose the pre-annotation fast path under A and under A'? | E5 |
| Q7 | Does `Rules.Annot` need a new constructor for D6's elaboration arm (it has none for a `.proj` that becomes an application)? | read `IxCK/Kernel/Rules/Annot.lean` against D6 §2.4 before S5 |
| Q8 | Does strict CheckEnv containment reject an honest closure? | E11 |

### 4.2 Owner decisions

| # | Decision | Recommendation | Alternative |
|---|---|---|---|
| O1 | Where models come from | keep channel-7 advice with the checks of §2.1, §2.2, §2.4 | the verifier runs `genNested` itself and channel 7 is deleted: no prover freedom, unknown circuit cost |
| O2 | Recursor type canonicity | definitional equality, rules syntactic (IxVM-A's rule) | syntactic for the type too: stricter, may reject honest records |
| O3 | Pre-annotated roots (§2.6) | A: mark by reference to a modeled block | A': mark every root with a projection (simpler, slower) |
| O4 | Pre flag for self-contained claims | all-or-nothing until P1's lemma, then per step | per step at S7, accepting an unproved monotonicity argument |
| O5 | Overlapping owners (Q1) | prove redundancy under advice isolation | make models canonical (O1's alternative), which removes the question |
| O6 | Eta for a non-recursive mutual member | accept the strictness regression | port caps from IxVM-A (`KernelWhnf::struct_is_rec`) |
| O7 | Old capstones after P6 | delete; keep `no_False` as a corollary | keep the `_VSet` family as corollaries of the new two |
| O8 | A container whose own block is modeled | reject (no honest model exists today) | extend `nestedAuxOkFO` to follow it, as Lean does |
