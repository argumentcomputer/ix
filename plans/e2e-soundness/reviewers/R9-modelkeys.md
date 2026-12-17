# R9-modelkeys: channel-7 model advice and the `modelKeys` renaming (IxVM-C)

Tree: `/home/sam/repos/ix.audit-694` @ `3772dda3b`. Static review only; nothing was built or run.
All paths below are relative to `/home/sam/repos/ix.audit-694/` unless absolute.
Abbreviations: `CV` = `IxCCAiur/IxCCAiur/IxVM/ClaimVerify.lean`, `PV` = `IxCCAiur/IxCCAiur/IxVM/PureVerify.lean`, `IW` = `IxCCAiur/IxCCAiur/IxVM/IxonWire.lean`, `NF` = `IxCK/Kernel/Checker/NativeFast.lean`, `FC` = `IxCK/Kernel/Checker/FinalCheck.lean`, `VS` = `IxCCAiur/IxCCAiur/IxVM/VerifySemantics.lean`, `PG` = `IxCCAiur/IxCCAiur/IxVM/PartitionGlue.lean`.

## Verdict

**I found a plausible wrong accept on the default IxVM-C path (R9-1, Critical).** It is the product of three gaps:

1. **No consistent level renaming.** A "large" channel-7 model entry renames the universe variables of whatever record sits at that address (`0 ↦ indLvls`, `k+1 ↦ k`). The record's level-parameter list is permuted to match only when its arity is exactly `indLvls+1`. With `indLvls = 0`, a two-universe definition `D.{u,v}` is installed as `D.{u,u}`.
2. **Unconstrained slot addresses.** Nothing requires a model-slot address to be a model record. Any loaded constant, including a subject's genuine dependency, can be listed.
3. **Route can bypass the slot checks.** The kernel inspects the slots only on the modeled install route. The route is chosen by whether a declaration exists at `auxKey T .model`, not by the verifier's own "is this block modeled" test. That test is a syntactic Ixon scan, while the native checker whnf-normalises constructor fields. A single inductive with a whnf-hidden nested occurrence is therefore "modeled" to the verifier (so its payload is consumed) but accepted on the native route (so no slot is consulted).

Put together, a prover can make the kernel check a subject `S : D.{0,1}` against `D.{0,0}`. The claim that is accepted is false by content.

Apart from this, the renaming behaves as intended:
- `φ := keyOfAddrWith rt st.modelKeys` is injective on accepted runs;
- content is always the hash-checked bytes of the same address;
- accounting is by address;
- mismatches between the plain and model key functions fail closed.

## Findings

### R9-1: a channel-7 "large" model slot collapses a dependency's universe parameters, and the native install route skips every slot check, so a false `Check` claim is accepted
- Severity: Critical (a false statement accepted on the default `ix` IxVM-C path; with aggregation, a closed `False` root, see below).
- Confidence: plausible. I traced every gate statically end to end; it was not executed. Refutation criteria are listed at the end of this finding.

**Locations**
- Level remap without the matching parameter-list permutation:
  - `IW:5377-5392` (`wSingletonToDeclPreWith`): `univsTree` uses `mapWUnivsLargeIxon` whenever `remapLarge` is set (`IW:5384-5385`), but `lps` is permuted only if `d.lvls == indLvls+1` (`IW:5390`).
  - The remap function is at `IW:4974-4984`.
  - `.axio` reuses the remapped `conv` with an unpermuted `lps` (`IW:5430-5438`).
  - The same shape appears in `checkOwnedPreSlotsAt` (`CV:7723-7734`).
- Slot addresses are unconstrained:
  - `CV:4063-4105` (`insertSimpleModels`, `insertRecAndIotaModels`; `remapLarge := m.isLarge`, `isLarge := r.lvls == indLvls+1` at `CV:4054`);
  - `PV:948-970`;
  - the only checks on slot addresses are the role-bound check `PV:960` and a count match `PV:943-946`.
- Route choice by presence of the type model, not by `blockIsModeled`:
  - `CV:7512-7517` (planning) and `FC:509-516` (execution): `if (indexedFind? trie (auxKey T .model)).isSome then checkModeledFO else checkNativeFast`.
- Classification mismatch:
  - `blockIsModeled` / `ctorsHaveNested` / `wExprHasNestedStackFuel` (`CV:3477-3532, 3578-3639`) flag any application `I a⃗` of a loaded external `.iPrj` whose argument mentions self, anywhere in the constructor body. That includes inside a beta-redex or under a reducible head.
  - The native checker normalises each field domain that mentions `T` by `whnfFinal` before positivity (`normPosDomFast` `NF:1339-1359`, `normFieldDomsFast` `NF:1362-1376`, `normCtorValFast` `NF:1379-1393`, called from `checkSumCtorFast` `NF:1403`). Positivity (`classifyFixKindsFast` `NF:1530-1536`) then sees only the normal form.
- Slots are consulted only on the modeled route: `checkMemberValFast` `NF:1965-1982` and `checkIotaRulesFast` `NF:1951-1962`, reached only from `checkModeledFO` `NF:2052-2061`.

**Scenario** (self-contained `Check` or `CheckEnv`, default role table, no flags):

1. **Block `B`.** A one-inductive `.muts` with no inline recursor:
   - `T : Type` (0 universe params, 0 params, 0 indices);
   - one constructor `mk : ((fun (_ : Type) => T) (Option T)) → T`, with `T` as `.recur 0` and `Option` as a ref to its `.iPrj`. Any loaded external inductive works, and so does a reducible head such as `Const T (Option T)`.
   - The Ixon scan sees `Option` applied to a self-mentioning argument, so `blockIsModeled = some true` (`CV:3493-3518, 3589-3590`). `Option`'s iPrj is a cDep of `B`, so it is entered before `.checkModel B` (`PV:1386-1398`).
2. **Recursor `R`.** A standalone `.recr` record: the canonical native recursor of the normalised type `mk : T → T`. It has `lvls = 1`, so it is large: `r.lvls == indLvls+1` with `indLvls = 0`.
3. **Definition `D`.** A safe `.defn` with `lvls = 2`, type `Prop`, value `@Eq (Type (max u v)) (ULift.{v,u} (Sort u)) (ULift.{u,v} (Sort v))`. Its instance `D.{0,1}` (`ULift Prop = ULift Type`) is false in Lean, refutable by cardinality.
4. **Subject `S`.** A theorem `S : D.{0,1}` (a ref to `D` with universe arguments `[0, 1]`), with value `@Eq.refl (Type) (ULift.{0,0} (Sort 0))`. Put `B` in the run by making `iPrj(B,0)` a second CheckEnv root, or by mentioning `T` in `S`'s value.
5. **Channel-7 payload for `B`** (`PV:846-970`):
   - `recBlock = R`, `advice = []`, `witnesses = []`;
   - `typeModels = [Z1]`, `ctorModels = [Z2]`, `recModels = [D]`, `iotas = [Z3]`, no proj tail;
   - `Z1`, `Z2`, `Z3` are addresses absent from `p.consts`.
   - All checks pass: `B` and `R` are hash-checked; `advDisjoint` and the closure check are vacuous because there are no assumptions (`PV:902-907, 919-922`); the counts are `(1,1,1,1)`; nothing is role-bound.
   - Result: `D ↦ (auxKey (keyOfAddr R) .model, remapLarge = true, indLvls = 0)`, and `modelRecBlocks[B] = R`.
6. **Declaration build** (`buildDeclsFromLoaded`, `CV:7937-8062`):
   - `D` becomes `defnDecl ⟨K, [0,1], Prop⟩ v'`, where `v'` has both Ixon universe vars mapped to param 0 (`IW:4974-4984`). `v'` is `ULift.{u,u}(Sort u) = ULift.{u,u}(Sort u)`, which is well-typed. `declAnchorOkFO` and `keyIsCompilerTrust` place no restriction on an aux key (`FC:404-440`).
   - `S`'s type converts to `.const K [0,1]`, because the reference goes through `φ` (`IW:5382`, `IW:4437-4441`).
   - `B` becomes `indDecl [T, mk, R-rec]` via `modelRecBlocks` (`CV:4576-4587`; `allIndOwnedRecsMatchBlock` holds since `R` is the only recursor).
7. **Kernel.**
   - `auxKey T .model` is absent because `Z1` is never installed, so `checkNativeFast` runs (`CV:7514-7516`, `FC:512-515`).
   - The field `(fun _ => T) (Option T)` whnf-reduces to `T`, which classifies as recursive. `R` matches the canonical recursor, so `B` is accepted. No model slot is ever looked up.
   - `D'` checks.
   - `S`'s type unfolds to `ULift.{0,0} Prop = ULift.{0,0} Prop`, and `S`'s value checks.
8. **Seeds.** `seedsStored` looks up `S` at its plain key `.id S` (`CV:12049`) and finds it.
9. **Result.** `verify = 1` for a claim asserting `S : D.{0,1}`, which is false for `D` as its bytes define it.

**With aggregation:** an honest leaf proves `nD : ¬ D.{0,1}`. A third leaf checks `F : False := nD S` assuming `{S, nD}` (no channel 7, plain keys). Assumptions are discharged by address at joins, so the aggregate root `F : False` closes.

**Why the theorems do not catch it.**
- `DeclMatchesSingleton` (`VS:4374-4378`) and `DeclFromLoaded` (`VS:3533-3547`) tie declarations to the `modelKeys`-converted record. They exclude remapped addresses.
- `ModelKeysOnlyAux` (`VS:1062`) only shows that override keys are aux.
- The single-leaf no-False corollaries need the subject's type to be literally `.ref falseAddr` (`ConsistencyCorollary.lean:46-62`), and the leaf environment above does have a model.
- The partition theorems assume `PartitionChannelConsistent` and `PartitionCanonicalPreAnnot` (R9-2), which this run violates.

**Refutation attempts (none found a guard).**
- Searched every use of `modelRecBlocks` (`CV:4417, 4576, 6404, 6474, 6723, 7165-7221, 9022-9044`) for a "consumed payload ⇒ modeled route" check.
- Checked `declAnchorOkFO` (`IxCK/Kernel/Env/Indexed.lean:952-977`): it pins only role anchors.
- Checked `allShapeCtorsOk` / `nativeShape?FO` (`NF:692-727`): there are no syntactic field-shape checks.
- Checked `checkDeclTrieFinal`'s `.defnDecl` branch (`FC:411-440`): there is no aux-name restriction.
- Checked `verifyAnchorPinOnConst`: binding claims only.

**What would refute it:**
- a parse-level rejection of a modeled `.muts` without an inline recursor whose single inductive is native-acceptable;
- a kernel rejection of unused declared level parameters;
- a check, which I did not find, that every channel-7 slot address is installed.

**Fix direction** (any one closes the exploit; all four are advisable):
- Apply the large remap only together with the `lps` permutation (`d.lvls == indLvls+1`, never `.axio`); otherwise reject.
- When `modelRecBlocks` has the block, force `checkModeledFO`, or require `auxKey T .model` to be installed.
- Require every slot address to be in `pHead.advice` (hence owned and checked), and not a seed or a non-advice dependency.
- Make `blockIsModeled` agree with the native checker's whnf-based positivity.

### R9-2: no theorem states that the model-key conversion is a faithful renaming; partition theorems assume cross-shard channel-7 agreement that no circuit enforces
- Severity: Low (the coverage gap that R9-1 falls through).
- Confidence: confirmed.
- Locations:
  - `PG:14919-14939`: `LoadedChannelsAgree` / `PartitionChannelConsistent` require equal `modelKeys` lookups on shared loaded addresses.
  - `PG:15291`: `PartitionCanonicalPreAnnot` requires `addrModelLookup st.modelKeys addr = none` for assumed definitions.
  - `VS:3533-3547`, `VS:4374-4378`, `VS:1062-1065`.
- What is wrong:
  - Channel 7 is unauthenticated per-leaf advice (`PV:141-142`). No leaf or aggregation check enforces these hypotheses, and `docs/claims.md` does not list them.
  - The CLI cites no IxVM-C partition theorem (only IxVM-A's `circuitShardedComposed`, `Ix/Cli/ClaimPolicy.lean:614`), so this is a scope and coverage issue rather than a misstatement.
- Fix direction: prove that `φ` is injective and that conversion commutes with it, or enforce the R9-1 fixes, which make these hypotheses hold by construction.

### R9-3: model-slot addresses are not tied to the advice list; a modeled block may use an assumed (leaf-unchecked) definition as its model
- Severity: Info (subsumed by R9-1's fix).
- Confidence: confirmed.
- Locations:
  - `CV:4063-4105`;
  - closure check only over `recBlock :: pHead.advice`, and only when assumptions are present (`PV:919-931`);
  - `advDisjoint` guards only `recBlock` (`PV:902-907`);
  - assumed installs use `φ` (`CV:8793`).
- Effect: on the modeled route this is sound under the compositional reading (the slot is still level- and type-checked, and the assumed constant is checked by its owner leaf). It contradicts the stated intent that the model is checked advice (`Ix/IxVM/Model.lean:16-28`).

## Answers to the brief's questions

### Q1. What channel 7 is, its authentication, and what `modelKeys` maps

**What a model is.** IxCK installs a mutual or nested inductive against model declarations looked up at aux keys (`IxCK/Kernel/Inductives/Modeled.lean:385-404, 443-458`; `NF:1965-1982, 1689-1692`):
- `T_model`, `ctor_model`, `rec_model` at `auxKey k .model`;
- `iota_j` at `auxKey (auxKey rKey .model) (.iota j)`;
- the optional `(proj_i, proj_i.iota)` pairs.

**Who writes it.** The prover (`Ix/IxVM/Model.lean`, `crates/ixon/src/model_advice.rs`).

**Authentication.**
- The model records are channel 2, hash-checked on load (`PV:114-123`).
- The channel-7 payload, keyed by block address, is free (`PV:141-142`). The claim binds none of it.

**Wire format.**
- Head: `recBlock`, `advice[]`, `witnesses[]`.
- Tail (`CV:3955-3975`): `typeModels[#inductives]`, `ctorModels[#ctors]`, `recModels[#recs of recBlock]`, `iotas[#rules]`, optional proj pairs (`CV:4131-4178`).

**Map shape.** Each payload address maps to an aux key built from the **plain** `keyOfAddr` of B's member projections or of `recBlock`'s recursors (`CV:3987-3998, 4042-4105`). Rec and iota entries carry `remapLarge` and `indLvls`.

**Use.** `keyOfAddrWith` (`IW:4437-4441`) consults `modelKeys` before the role table, for self keys and reference keys.

**Default-path use sites:**
- Map construction:
  - `PV:948, 951, 954, 957`; the role check at `PV:960-970` (defined at `PV:436-441`).
  - Callers: `PV:1005` (pre-pass; its state is discarded at `PV:1889-1893`) and `PV:1423`. `.checkModel` is emitted for owned inductive blocks only (`PV:1091, 1392`).
- Self key with `remapLarge`:
  - `IW:5377`, used by `CV:7951, 7978` (`buildDeclsFromLoaded`) and `CV:9061, 9077` (`buildOwnedDeclsAt`);
  - `CV:7723, 7743` (`checkOwnedPreSlotsAt`).
- Self or member key through `keyOfAddrWith`:
  - `CV:4655` (mutual definition members), `CV:4293, 4307` (`convertModelRecBlock`), `CV:3108, 3120` (`collectStandaloneRecs`);
  - assumed builders: `CV:8252, 8317, 8594, 8630, 8636, 8724, 8793`;
  - `CV:6370, 6382` (`findRecForStruct`), `CV:7640`.
- Reference keys through `buildRefKeysTreeWith`:
  - `IW:5382`;
  - `CV:3110, 3122, 4290, 4544, 4646, 7728, 7749, 7761, 8275, 8310, 8460, 8664, 8713, 8812, 8828`.
- `convertModelRecBlock`: defined at `CV:4283-4317`, called from `CV:4584`.

**Plain-key sites:**
- inductive and constructor self keys: `CV:4557, 3024, 8477`;
- `.recur` keys (`mutRecurKeys` `CV:2941-2946`);
- the model-key bases: `CV:3992-3995, 4046-4054`;
- `seedStored` (`CV:12019, 12028, 12049`);
- evidence (`CV:4782, 4787`);
- pins (`CV:5050-5111`, using `.empty`).

**Twins** (not compiled, same logic): `CV:10017-10035`, `CV:9439-9444`, `CV:13166-13184`.

### Q2. Threat analysis

**(a) Can a model address also be a subject, an assumed constant, a role-bound constant, or a dependency?**
- **Role-bound:** rejected (`PV:960, 970`).
- **Owned subject:** installed at the aux key, so `seedStored`'s plain-key lookup misses and the run fails closed (`CV:12049`).
- **Assumed constant:** installed under `φ` with authentic bytes and no level remap (`CV:8793-8830`).
- **Dependency of a subject:** owned and checked under `φ`, or assumed. The subject's reference resolves to the same key.
- There is only one install per address. `φ` is injective on accepted runs: plain keys are `.id` / `.role`, overrides are `.aux` with distinct bases, and a shared `recBlock` duplicates recursor keys, which the strict push rejects (`CV:7421-7431, 7521-7523`). So the idempotent assumed install (`CV:8807-8808, 8823-8824`) cannot substitute one address for another.
- A projection or `.recur` target placed in `modelKeys` dangles, which fails closed.
- **What is not safe:** the content installed for `D` is altered by the large level remap (R9-1).

**(b) Where the content under a model key comes from.** From the hash-checked bytes of the same address (`IW:5371-5392`), never from separate advice. The only transformation is the level remap, which is unsound when `d.lvls ≠ indLvls+1` (R9-1).

**(c) What the closure checks enforce.** In compositional mode only (`PV:919-922`):
- `recBlock ∉ asm`;
- `recBlock` and the advice records are loadable, safe, and not an axiom or quot;
- their references stay within the block, its projections, its dependencies, `recBlock`, the advice, witness-verified addresses, or witnessed container blocks (`PV:784-830`).
They place no constraint on the slot addresses, and nothing at all applies in self-contained mode.

**(d) Accounting.** Seeds use plain keys. The assumption tree, `asmSet`, `ownedSet`, `adviceSet` and `assumedSet` are all by address (`PV:1013-1027, 1429-1457, 1864-1908`). The key-function mismatch does not let a dependency escape owned/assumed accounting. The R9-1 break goes through a dependency that is owned and kernel-checked, but under altered universe semantics.

### Q3. Theorems
- **`ModelKeysOnlyAux`** (`VS:1062-1065`): override keys are aux. Proved, but it says nothing about meaning.
- **`ModelAdviceRemapsAddr`** (`AxiomsTreeSemantics.lean:1430-1456`): the escape disjunct of the no-False theorems. It is discharged by the executed `noRoleBoundInModelKeys`, for role-bound targets only. That is adequate for those theorems' literal-`False` single-leaf scope.
- **`ConditionalSound`** (`:1536-1540, 2811-2827, 3031-3038`): `hNotPt` holds by key shape; `hOwn` is an assumption. Both concern the renamed environment.
- **`PartitionChannelConsistent` and `PartitionCanonicalPreAnnot`'s `modelKeys = none`** (`PG:14919-14939`, `PG:15291`): assumptions, not enforced.
- No theorem connects the accepted environment to content-addressed meaning across the model renaming. R9-1 falls in that gap.

### Q4. Exploit scenario
See R9-1. Minimal ingredients:
- one native-acceptable but syntactically "nested" single inductive `B`;
- its large standalone recursor `R`;
- a two-universe definition `D`;
- the payload `recModels = [D]`, with unloaded addresses in the other slots;
- the subject `S : D.{0,1}`.

## Boundary assumptions
- IxCK `checkModeledFO` / `checkNativeFast` are sound for whatever environment they are given. R9-1 does not contradict this: the leaf environment is consistent, but it is not the content-addressed one.
- `inferFinal` fails on a missing constant (per R1). Dangling remapped references rely on this.
- Composition at joins is by address (A9 / R1).

## Verified sound
- The role-binding guard is executed and fails the run.
- A remapped subject fails closed at `seedsStored`.
- `φ` is injective on accepted runs, and there is no cross-address substitution.
- Mismatches between plain keys and `φ` (projections, `.recur`, recursor meta keys) fail closed.
- On the modeled route, every type, constructor, recursor and iota slot is checked for level parameters and type (`NF:1965-1982, 1951-1962, 1689-1692`), and model-shaped member names are refused (`NF:1970`). On that route the large remap is forced to `d.lvls = indLvls+1`, where it is a consistent permutation.
- Proj-pair entries are not level-remapped.

## Coverage
- **Read in depth:**
  - `PV:95-160, 380-470, 560-1132, 1352-1510, 1680-1941`;
  - `CV:2941-3000, 3400-3640, 3950-4330, 4339-4372, 4537-4686, 6390-6530, 7394-7550, 7937-8062, 8786-8860, 8904-9210, 12015-12057`;
  - `IW:4405-4492, 4530-4610, 4960-5010, 5355-5445`;
  - `NF:211-230, 400-500, 658-760, 1339-1447, 1500-1606, 1951-2061`;
  - `FC:404-520`;
  - `Modeled.lean:380-480`;
  - `IxCK/Kernel/Env/Indexed.lean:952-977`;
  - the `VS` / `AxiomsTreeSemantics` model predicates;
  - the `PG` channel hypotheses.
- **Skimmed:**
  - `checkNativeRecFast` / `nativeRulesOkFast` (I assumed the attacker can supply the canonical recursor for the normalised type);
  - `projRecValueFO`;
  - `checkIotaThmFast` beyond the level-parameter check.
- **Not reviewed:**
  - the proofs in `ConditionalSound` / `PartitionGlue`;
  - the twins beyond confirming the same guards;
  - IxVM-A `KernelModeled.lean`. It may have an analogous route mismatch; worth a check;
  - the Rust prover's ability to emit such a payload. It is irrelevant to soundness, since a malicious prover controls `VerifyParams`.
- **Not executed:** a minimal fixture (`B`, `R`, `D`, `S`, payload) run through `IxCCAiur.IxVM.verify` in `Fixtures.lean` would confirm or refute R9-1 cheaply.
