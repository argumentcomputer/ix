# R11: the IxVM-C projection rewrite (`valR` in place of `valE`)

Tree: `/home/sam/repos/ix.e2e-soundness` @ `05f10abcd`. `CV` = `IxCCAiur/IxCCAiur/IxVM/ClaimVerify.lean`.
Lean reference: `~/repos/clones/lean/lean4` @ `bf4206a44f` (2026-12-02). That tree was not re-fetched: the
review was read-only. The cited kernel functions have been stable for years.
Read-only review. Nothing was built or executed.

## Verdict

**OPEN (fidelity), with a bounded impact.** `valR` is not in general definitionally equal to `valE` in the
environment the bytes denote under the official Lean kernel. Nothing checks either relation, and no lemma
states one. The divergence is deliberate spec-level design: IxCK's own reader does the same rewrite
(`IxCK/Kernel/Frontend/ProjRec.lean:29-32`, user design). So IxVM-C is faithful to IxCK here, and IxCK
itself departs from Lean. I found no way to get a *false proposition* from it, because `valR` and `valE`
are provably equal pointwise. What I did find is a concrete way to get a constant **accepted that the Lean
kernel rejects** (§6).

## 1. When it fires

The singleton call is at `CV:8137-8155`. The other call sites are the mutual definition blocks (`CV:6681-6704`
via `CV:8214-8228`), the assumed CIs (`CV:8864-8887`, `8937-8969`, `9045-9069`), owned decls (`CV:9252`), and
the pre-slot check (`CV:7728-7732`). It fires only if every one of these holds:

- **Record shape (authenticated bytes).** `wProjDefnTarget?` (`CV:6185-6235`) requires:
  - `kind = .defn` and `safety = .safe`;
  - the value is `λ…λ. .prj refIdx (.prjTail fidx (var 0))`, possibly through `.share`.
  - It returns `(c.refs[refIdx], fidx)`.
- **Target is a modeled block.** `isModeledProjDefn` (`CV:6837-6846`) requires:
  - the target record is an `.iPrj pos blk`;
  - `st.modelRecBlocks[blk]` is set.
  - "Modeled" is decided by bytes (`blockIsModeled`, `CV:3604-3639`: ≥2 inductives, or nested).
  - The entry is written only by `loadModelAdvice` (`CV:10229`), from the **untrusted channel-7 payload's
    `recBlock`**.
- **Inside `tryProjRewriteDefn` (`CV:6581-6648`):**
  - `recBlock` and the block are loaded;
  - the inductive has `ind.indices = 0`, `d.lvls = ind.lvls`, a syntactically non-zero sort
    (`wIndTypeSortNever`, `CV:4134`), exactly one ctor, `ct.params = ind.params`, and `fidx < ct.fields`;
  - `findRecForStruct` (`CV:6473-6507`/`checkRecMatchesStruct` `CV:6433-6457`) finds a `.recInfo` in the
    planned trie at the recBlock member's key. It must have `lps+1` levels, `r.params = nP`,
    `r.indices = 0`, and a major-premise head equal to `T`;
  - a level `ℓ` is found, either from `T._model.proj_i.iota` in the trie (an advice-supplied model
    constant) or from the inference fallback `inferFieldSortFromType`, `CV:6415`;
  - `projRecValueFO` (`CV:6363-6411`) passes its guards: exactly `nP+1` lambdas, body `.proj T i #0` with
    the same `T` and `i`, motive/minor telescopes that split exactly, and major head `T`.
- **What the prover controls.**
  - Through channel 7: the choice of `recBlock`, the `ℓ` artifact, and its presence.
  - Through loading: order and which records are supplied. These decide whether `T.rec` is already in the
    planned trie, which is built only from decls emitted earlier (`CV:8142-8147`).
  - The prover can therefore turn the rewrite **off** (fallback to `valE`).
  - It cannot pick a different `T`, field, or ctor: `T` and `i` are guarded equal to `valE`'s
    (`CV:6373`), and `C` is hash-derived from the block (`CV:6624`).
  - A wrong `ℓ` or wrong motive/minor counts give an ill-typed `valR` or `none`. They never give a second
    well-typed target.
  - The owned paths have no way to choose among targets. Turning it off gives `valE`, whose `.proj` on a
    modeled `T` the checker declines (`ProjRec.lean:21-27`). So off means reject, a completeness issue only.
  - The assumed path is different. There, `valE` (`convertRootUnannotFallback`) is **installed unchecked**,
    so one leaf can hold `f := valE` and another `f := valR` (`CV:8882-8887` vs `8869-8880`). See §4 on
    partition coverage.

## 2. What `valR` is

`valE = λ p⃗ (self:T p⃗). .proj T i self`. `valR = λ p⃗ self. T.rec.{ℓ,u⃗} p⃗ M⃗ m⃗ self`, where:

- the motive for `T` is `λt. R`, with `R` the declared codomain;
- the other motives are `PUnit.{ℓ}`;
- the minor for `C` is `λ fields ihs. field_i`;
- the other minors are `PUnit.unit` (`CV:6306-6358`).

The lambda domains of `valE` are reused verbatim. The recursor is whatever `.recInfo` the planned trie holds
at the public key. Only the kernel's processing of `T`'s `indDecl` puts a `.recInfo` with major head `T`
there (I did not trace `planDeclCisFinal`'s generator end to end). Given a genuine recursor, iota gives
`valR p (C p a⃗) ≡ a_i ≡ valE p (C p a⃗)`. For a **neutral** `self` the two agree only under
structure-eta-in-iota. In Lean that holds only for non-recursive structures:

- `to_cnstr_when_structure` requires `is_non_rec_structure` (`src/kernel/inductive.h:61-66`,
  `inductive.cpp:28-33`);
- `is_rec` is block-wide (`inductive.cpp:296-312`).

**Classification:**

- **(a)** For a mutual block with no cross-reference, `valR ≡ valE`.
- **(b/c) fail** for every nested or recursive-mutual owner, which is most of the modeled route. There,
  `valR ≢ valE` in Lean. The difference is propositional only: `∀ p self, valR = valE` is provable by
  cases.

## 3. What the kernel checks

When the rewrite fires, `valE` is discarded:

- the decl list carries `.defnDecl cv valR hint` (`CV:8151/8154`);
- `checkPreSlotDefVal` returns `true` without comparing anything (`CV:7731`).

Only `valR : cv.type` is checked. Nothing compares `valR` with `valE`, and `valE` is never typechecked.
`valE`'s shape is pinned, so an "ill-typed `valE`" can differ from `valR`'s typing only in the relation
between `R` and the field type. `valR` needs `R[C p x⃗] ≡ F_i[x⃗]`. Lean's `valE` needs
`R[self] ≡ F_i[self.0…]`.

On the assumed paths, `valR` is not typechecked at all. It is only annotated (`finalizeAssumedExpr`).

## 4. Proofs

- **`DeclMatchesSingleton` and `DeclFromLoaded`** have the disjunct `d₀ = defnDecl cv valE ∧ d = defnDecl cv
  valR` with only `wProjDefnTarget? = some _` and no relation between the values:
  - `DeclMatchesSingleton`: `VerifySemantics.lean:4442-4451`;
  - `DeclFromLoaded`: `VerifySemantics.lean:3600-3611`.
- **`MutsDefnMemberDecl`** has the same form (`MutualMemberSemantics.lean:233-247`).
- **`SingletonDeclOrigin`** is weaker still: any `valR`, with no target condition
  (`MutualMemberSemantics.lean:265-272`).
- **`tryProjRewriteDefn_target`** (`MutualMemberSemantics.lean:405-411`) proves only that the rewrite
  implies a `wProjDefnTarget?` hit.
- **IxCK** (`IxCK/Kernel/Verify/Frontend/InModelProjRec.lean:166,270,281`) proves only that `projRecValue`
  commutes with key renaming. `Ix/Cert/CtxAgreeProj.lean:75` uses that result.
- **Partition.** `PartitionCanonicalPreAnnot` and `checkOwnedPreSlotsAt_defn_eq` *assume*
  `wProjDefnTarget? = none` (`PartitionGlue.lean:15152,15258`). Partitions with an assumed modeled
  projection are therefore outside the discharged hypothesis. They are not covered.
- **Searches.** I found no lemma relating `valR` and `valE` under `IxCK/Kernel/` or `IxCCAiur/`. The
  `structEta*` lemmas (`Rules/Derived.lean:210`, `Verify/PairM.lean`) concern the kernel's own `.proj` eta,
  not this rewrite.
- **What is proved.** Consistency of the env *containing `valR`* (the kernel checked `valR`). **Not proved:**
  any relation between that env and the byte reading.

## 5. Why it exists, and what to do

It exists for **correctness and completeness, not performance**. IxCK serves `.proj` only on directly
installed, non-recursive structures. Every projection function of a mutual or nested structure-like would
decline, and Mathlib fails on the first one (`ProjRec.lean:13-32`). There is also an **IxVM-C/IxCK drift**:

- IxCK requires the in-process modeller's `projIota` artifact and gates by `projRecOwners`
  (`Reader.lean:1432-1437`, `ProjRec.lean:336-364`; theorem records too).
- IxVM-C takes the artifact from prover advice, falls back to inference, gates by "modeled block", and
  uses a stricter sort test.

The options:

- **Delete the rewrite.** This loses all mutual and nested projection functions (a completeness collapse)
  unless the kernel gains native `.proj` typing and reduction on modeled structure-likes. That native
  support is the faithful fix: type via the ctor, and reduce `.proj T i (C p a⃗) → a_i`, as Lean does. It
  removes the machinery and lets `DeclMatchesSingleton` drop the disjunct.
- **Executed defeq check `valR ≡ valE`.** Infeasible. The kernel cannot type or reduce `valE`'s `.proj` on a
  modeled `T`. Even with that support, the check would *fail* in Lean semantics for recursive owners.
- **Prove a lemma.** The needed statement is: if the recursor is genuine and `valR : cv.type` is checked,
  then (i) `valR`, `valE` agree on every ctor application, and (ii) the env with `f := valR` is conservative
  for propositions over the env with `f := valE`. (i) is easy. (ii) is an extensional-type-theory
  conservativity argument (hard, research-grade), and it still would not make Check verdicts match Lean.

**Recommendation:** do native modeled `.proj` support and then delete the rewrite. Until then, as a minimal
step, restrict the rewrite to non-recursive blocks. There `valR ≡ valE` holds in Lean, and
`ProjRewriteSound` reduces to the struct-eta-iota lemma. Also align the IxVM-C gating and `ℓ` source with
IxCK.

## 6. Concrete divergence and how to confirm it

`structure S where n : Nat; xs : List S` is nested, so it takes the modeled route. `S.n := λ self. .proj S 0
self` is rewritten to `λ self. S.rec.{1} (λ_. Nat) (λ_. PUnit.{1}) (λ n xs _. n) PUnit.unit (λ _ _ _ _.
PUnit.unit) self`.

A later `theorem t : ∀ s, S.n s = S.rec.{1} (λ_. Nat) … s := λ s. Eq.refl _` is accepted by IxVM-C (and
IxCK) through δ-unfolding. Lean rejects it: `S` is recursive, so there is no struct-eta, and `s.1` and
`S.rec … s` are distinct neutrals.

The statement is true in Lean (by cases), so this is a fidelity failure, not a `False` proof.

**Fixture:** compile `S`, `S.n`, `t` into `.ixe`, then:

- run `ix verify` and `ixck`, expecting both to accept;
- run `lean4export | lean4checker`, or plain Lean (`example … := rfl`), expecting a reject.

A second probe uses a declared type that mentions the rec form of an earlier field (§3). It shows a
definition that Lean rejects being accepted.
