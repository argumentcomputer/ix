# R18: attack on D7 (converge IxVM-C on IxVM-A)

Tree `/home/sam/repos/ix.e2e-soundness` at `29e4825e0` (CV = `ClaimVerify.lean` at that commit, i.e. D7's `CV@WT`;
PV, IW, FC as in D7). Lean kernel read at `~/repos/clones/lean/lean4` `bf4206a44f` (not fetched). Read-only; nothing built.

**Verdict.** Do not start the plan as written. §1 (dual reading) is sound in the way that matters: C1 dies at the plain
reading of `D`. But the plan has three faults. The capstone (§8) is unprovable or too weak as stated. S4 is underscoped
and leaves an intermediate verifier more permissive than HEAD. §4 leaves `natAssumed` undecided, so it is either
a regression or catastrophic for performance. Four findings are BLOCKERs, eight are MUST-FIX, and the rest are RISK
or FINE.

---

## BLOCKERs

### B1. `LeafMeaning` does not pin the subjects' dependencies (§8, front 6a)
- `LeafMeaning` (D7:403-408) constrains `X₁` only by `X₀ ⊑ X₁`, `Model (pub X₁)`, and `PlainAt` on **subjects**. A
  subject's transitive dependencies (owned, non-subject, non-assumed: every dependency of a `Check` target, §5a) may
  hold any value in `X₁`. The argument `X` (the executed `res.2`) is never used.
- Input: the C1 shape on the *pre-fix* verifier. The subject is `S : D.{0,1}`, and `D`'s bytes make `D.{0,1}` false.
  Choose `X₁` with `.id D ↦ fun _ => True`. Then `Model`, `Consistent` and `PlainAt S` all hold. So the capstone
  would have been satisfied by the very C1 bug it is meant to exclude.
- This also violates AGENTS §2, "Accept means fidelity": the existential state is not tied to the executed call.
- Fix: add `∀ k ∈ pub X₁, ∃ a, k = keyOfAddr rt a ∧ PlainAt ix rt X₁ a` (every public key holds its address's plain
  reading), or state it on `res.2` directly (`X₁ := X₀ ⊔ res.2`). D5's `reachEnv(plain readings)` did this, and D7
  removed it.

### B2. `LeafMeaning` is unprovable for an unrestricted `X₀` (§8)
- The statement quantifies over every `X₀` with a model and `PlainAt` on the assumed records.
- Input: `X₀ = {.id S ↦ axiom S : True}`, where `S` is the subject. `X₀` has a model. No `X₁ ⊒ X₀` can hold
  `PlainAt S` unless `S`'s bytes are that axiom.
- The same failure occurs with junk at `auxKey T .model` in `X₀`, against the leaf's own model install.
- Fix: require `X₀` to be plain and aux-free (every key is `keyOfAddr rt a` holding `PlainAt a`). D7 says "for
  asm = none, X₀ is the basis environment", but the formula says `∀ X₀`.

### B3. `pub` drops aux constants that public meaning needs (§8)
- `pub X := filter (¬ isAux)` (D7:400). But public semantics read aux keys:
  - `cvalModeled cval n` reads `cval (auxKey n .model)` (`IxCK/Kernel/Semantics/Decl.lean:73`);
  - after S11, `installedForm` of a `.proj` on a modeled structure is `.const (projFnName T i)` =
    `auxKey T (.projFn i)` (`IxCK/Kernel/Env.lean:631`; D7 `annotate_proj_modeled`).
- So `Model (pub X₁)` needs native semantics for nested/mutual blocks, which IxCK avoids by modeling, and a model of
  an environment that is not reference-closed.
- Input: the S11 honest fixture `(S.mk n xs).n = n := rfl` with nested `S`.
- Fix: state `Model X₁` over the whole environment, and confine fidelity to non-aux keys (B1's clause).

### B4. P2 omits `BindingHolds` for validators 4/11, and S6 leaves `natAssumed` undecided (§4, §8)
- `runInterleavedWith` sets `natAssumed := allowNativePrims` (CV:6707). With `natAssumed = true`, assumed Nat-op roles
  (41..55) keep native reduction without certification (`IxCK/Kernel/Checker/FinalCheck.lean:110-122`). Their
  correctness comes only from a separate `Binding` claim.
- Input: a validator-4 compositional leaf.
  - The role table binds role 41 (`Nat.add`) to an assumed record `f` whose body is multiplication.
  - The subject is `t : f 2 3 = 5 := rfl`, which checks natively.
  - Every `X₀` satisfying `PlainAt f` makes `t` false. So `verify_leaf_fidelity` with only `hΩ, hV` is false at
    validator 4.
- D5 §(b) had the premise `v = 4 → BindingHolds`. D7 kept it only in `AggrClaimMeaning`.
- S6 deletes the `allowNativePrims` parameter without saying what `natAssumed` becomes:
  - `true` regresses validators 3/10 (Finding 55);
  - `false` disables all Nat natives whenever a shard assumes any Nat op, which is catastrophic. It also falsifies
    D7's "Int/BitVec stay near-linear because Nat is native".
- Fix: keep `natAssumed := validator ∈ {4,11}` explicitly, and add `c.validator ∈ {4,11} → BindingHolds rt X₀` to
  `LeafMeaning`.

## MUST-FIX

### M1. S4 deletes `modelSlotsValid` while the assumed builders still rename (§1, §9)
- `modelSlotsValid` (CV:3488-3497) is what keeps slots out of `asm`.
- The assumed builders install an assumed record at `keyOfAddrWith rt st.modelKeys addr`, i.e. at the **aux key**,
  unchecked: CV:5775, 5840, 6117, 6153, 6159, 6247, 6316.
- S4's touch list (D7:518) does not include these lines (`CV@HEAD:8433-9235`). "Model readings are owned steps"
  arrives only in S12.
- Input, between S4 and S12: a compositional Check whose `asm` contains the iota-theorem slots (with false
  statements) of an owned modeled block. They are installed unchecked as models, so the public recursor's rules are
  unjustified. The verifier is strictly more permissive than HEAD.
- Fix: either keep `slot ∉ asm` (and `slot ∈ pHead.advice`) until S12, or move the assumed-builder conversion and
  the owned model steps into S4.

### M2. `recBlock` is not "aux-only" (§1, front 1d)
- For modeled blocks the **public** recursor constants come from `recBlock`: `rKey = keyOfAddr rt (mutMemberProjAddr
  recBlock j)` (CV:3293-3296), and the public recursor is `convertModelRecBlock` (CV:3580-3610, 3704).
- D7:114 says that "None changes any constant at a public key", which is false.
- What confines it is IxCK's recursor and iota checks against the models (D6). The ledger row "recBlock: advice
  validated by IxCK" must say so, and P7 must cover the public recursor list.

### M3. `Store.absent` is not completeness-only (§5, front 3)
- `ctorKeysOfRecMajor` (CV:3558-3578) falls back to `fallbackCtors` (the block's own constructor keys) when the
  major's `iPrj` is **absent** (`constTrieLookup = none`, CV:3565). This is the fallback, not the legitimate
  `.recur`/`none` case at :3562.
- Input: an aux recursor `T.rec_1` with major `List T`, where `List` is assumed and omitted. Its rules are labelled
  with `T`'s constructors instead of `List`'s, so the installed content depends on absence.
- Fix: make :3565 and :3578 return `none`.
- Note that §2's `.missing` path is already fail-closed (CV:2895-2898).

### M4. `blockIsModeled` is not "Lean's own rule" (§2)
- Lean's `is_nested_inductive_app` (`src/kernel/inductive.cpp:1032-1066`) counts only the first `nparams`
  arguments, requires a full application (`nparams ≤ args`), and **rejects** loose bound variables in them.
- IxVM-C's scan (CV:2869-2895) flags **any** argument, including partial applications.
  - Index-only occurrence: `inductive T | mk : (fun _ => Nat) (@Eq Type Nat T) → T`. Lean accepts it natively with
    one recursor. IxVM-C calls it modeled, so the S7 "≥ 2 recursors" rule rejects it (completeness).
  - Loose bound variable: `mk : (α : Type) → List (α × T) → T`. Lean rejects it. IxVM-C routes it modeled.
- `checkModeled` (`IxCK/Kernel/Inductives/Modeled.lean:796-836`) has **no positivity or admissibility check**, so any
  block with type-correct prover models is accepted. This includes a non-positive mutual `Prop` pair with trivial
  `True` models. That is sound by the model, but more permissive than Lean.
- Fix: port Lean's predicate exactly, and either add an admissibility check on the modeled route or register it as a
  divergence in `docs/claims.md`.

### M5. Undefined or ill-typed security disjuncts (§8c)
- `StarkBreak` has no definition anywhere in the tree.
- `Blake3Collision` takes two arguments (`Ix/Cert/AiurCompression/StatementBinding.lean:70`), but D7 applies it to
  one.
- `RunHashedCollision` takes `(hashedBlobs refs)` (`Ix/Cert/Aggr/CompiledLeaf.lean:324`), but D7 applies it to `p`.
- Leaf-store bytes live in the STARK witness, so `hashedOf proofBytes claimBytes` cannot be computed from public
  bytes. The collision must come from a **named extractor's** witness.
- `StarkBreak` must not be "accepts ∧ ¬conclusion", which would make the theorem a tautology (AGENTS §2).
- Avoid `Blake3CollisionAt` (`VerifySemantics.lean:3070`, a bare `∃ raw'`). By pigeonhole it is plausibly true.

### M6. P2 drops the Eval and Binding meaning (§8)
- `LeafMeaning` has no clause for an Eval output or for Binding correctness. Today's
  `verify_binding_and_eval_composed_VSet` (`ConsistencyCorollary.lean:502`) has them.
- AGENTS §2: "never weaken a conclusion". Add per-kind clauses.

### M7. Gate v1 is stale from S4 to S14 (§7, §9)
- `programArtifact` executes the **pinned** artifact (`Tests/Ix/IxVM/Harness.lean:70-73`). Until S15, v1 therefore
  tests the old IxVM-C.
- Fix: the per-step IxVM-C gate must be the native `IxCCAiur.IxVM.verify` exe (v2), plus `Fixtures` `#guard`s.

### M8. Proofs scheduled on code that S12/S13 delete (§9)
- `DeclFromLoaded` repair (S4), `prepareCheckEnvStore_closed` (S5) and `builder_route_agree` (S7) are stated about
  `buildDeclsFromLoaded`, `prepareKernelStore` and the builders, all of which S12/S13 replace.
- Fix: do the executed steps S4–S13 with fixtures only, and move all theorem work after S13.

## RISK (experiments)

- **R1. S13 size.**
  - `runCertifiedKernelTrie` has 184 occurrences in 14 files (about 61k lines): `PrimEqnsBridge` 39,
    `PartitionGlue` 36, `Soundness` 24, `ConditionalSound` 18, `VerifySemantics` 17.
  - `buildDeclsFromLoaded` has 142 occurrences in 11 files; `keyOfAddrWith` 202 in 9; `modelKeys` 398 in 13.
  - The 1-2k-line estimate is not credible, and S4's proof repair is unbudgeted.
- **R2. Driver equivalence.** The self-contained path uses one global `preOk` with `runCertifiedKernelTrie`
  (CV:6900). The interleaved path uses per-step `effPre` (CV:5675) and `resolveEvEntries`. Run both drivers natively
  on every `Fixtures` store before S13 (Fixtures build only, no circuit).
- **R3. Q-S4.** Lazy delta across `.id S_m` and the aux model. Iota theorems are not δ-unfoldable. The S2 fixture
  needs a native run.
- **R4. Sharder splits mutual blocks.** "Block owned if any member owned" plus strict CheckEnv may reject honest
  shards. Do a host scan of `ix shard split` output for blocks split across shards. No build is needed.
- **R5. Cross-leaf `rt`.** `PlainAt ix rt` composes across leaves only if the role tables agree. Check that the
  aggregation join requires an equal `bindingAddr`.
- **R6. Q-S9.** `closureFromRoots` pushes every block member, including `rPrj` (`Ix/IxVM/ClaimHarness.lean:301-314`).
  The graph variant (`:261-276`) needs checking.

## FINE

- `keyOfAddr_not_aux` holds by construction: only `.id` or `.role` (IW:4428-4432; `Key.isAux`,
  `IxCK/Kernel/Units.lean:40`).
- D7:104's "FinalCheck refuses aux keys" is **false**: `checkDeclTrieFinal` defn/thm accept any key
  (`IxCK/Kernel/Checker/FinalCheck.lean:404-440`). It is not needed once keys come only from `keyOfAddr`, so fix the
  text.
- C1 replay: `S` refers to `.id D` plainly, and `D`'s checked plain reading makes `D.{0,1}` false, so the check of
  `S` fails. The variants:
  - slot = subject or assumed record: rejected or relative, but see M1;
  - slot = projection or muts record: the model reading returns `none` (IW:5390-5450);
  - duplicate slot: `insertSimpleModels` and the others reject on `addrModelLookup` (CV:3315, 3325, 3337); keep it.
- `≥ 2 recursors`: every Lean nested occurrence adds at least one aux type (`inductive.cpp:1086-1140`). Honest
  nested single-type blocks pass.
- Hints affect only `headHint` lazy-delta order (`IxCK/Kernel/CoreDefs.lean:171-180`), so `eraseHint` is enough.
- Strict CheckEnv against partial defs: Lean forbids safe→partial references, so they do not occur in honest input.
