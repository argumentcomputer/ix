# I2: completeness probe for E1 `adviceIsolatedB`

Worktree: `/home/sam/repos/ix.e2e-soundness`. Kept module: `IxCCAiur/IxCCAiur/IxVM/AdviceIsolation.lean`. It builds, has no `sorry`, and nothing calls it. The scratch probe was deleted.

## Verdict

**The check as designed rejects honest inputs.** The fixtures alone did not show this, because they have no honest end-to-end modeled acceptance. The producer did: a real Lean compile run through `IxVM.Model.generateReport` produces advice records that are byte-identical to `Bool` and `Ordering`, and thousands of ordinary records reference them.

## 1. What the check does (`AdviceIsolation.lean`)

- `inAdviceB st a := addrSetContains st.adviceSet a || (lookup a).any (ownerInAdvice st.adviceSet ·.c.info)`. If `a` is not loaded, it counts as advice only when it is listed in `adviceSet`.
- `adviceIsolatedB st seeds` checks three clauses:
  - **refs:** a structural walk over every entry of `st.consts` (keyed by trie key), not over `st.order`. This matches the design's `∀ a lc, constTrieLookup … = some lc` quantifier.
  - **seeds:** no seed is in advice.
  - **assumed:** no key of `st.assumedSet` with value > 0 is in advice.
- Everything is first-order `match` code in namespace `IxCCAiur.IxVM.ClaimVerify`, so it can move into `ClaimVerify.lean` unchanged.

## 2. Fixtures (evaluated at the design's insertion point via `prepareCheckStore`)

`Fixtures.lean` has **no** `VerifyParams` that carries a channel-7 payload and is `#guard`ed to `verify = 1`. `Tests/Ix/IxVM/ModelAdvice.lean` and `ModeledProj.lean` exercise IxVM-A or the Rust prover, not this verifier.

| Fixture | Accepted today | `adviceIsolatedB` |
|---|---|---|
| C1 `S`, no advice / payA / payB | no (`verify = 0`; rejected before the insertion point) | n/a |
| C1 `D`, no advice | yes | true (advice set empty) |
| C1 `D` + payB | yes | true (block not in `D`'s closure, advice set empty) |
| F52 `payGood`, asm = {evil} (loader level, synthetic) | loader ok | true |
| F52 `payGood`, asm = {advGood}: the "positive control 4" collision documented in `Fixtures.lean` 34g (a tag enum hashing to `Bool ∈ asmSet`) | loader ok | **false** (assumed clause, offender = advGood) |

The F52 collision row is the in-tree statement that the producer intends the advice to overlap the assumed set. The design's assumed clause rejects it.

## 3. Producer, measured on a real compile

Setup: `loadSharedIxonEnv` was run on `PTree | mk : List PTree → PTree`, `PRose | mk : Array PRose → PRose`, the mutual `PEv`/`POd : Type`, the structure `PNest` (val, `List PNest`), and users of `Bool` and `Ordering`. The role closure also pulled in `Lean.Syntax`. Then `generateReport` (4341 compiled consts, 117 listed advice addresses, 58 slots).

Results:

- **Compiled constants that are advice records:** `Bool`, `Bool.true`, `Bool.false`, `Bool.rec`, `Ordering`, `.lt`, `.eq`, `.gt`, `Ordering.rec`, and both blocks. None of them is a slot.
- **Refs-clause offenders:** 1766 (non-advice record → advice). Examples: `Bool.and → Bool.rec`, `Nat.le_of_testBit → Bool.true`, `BitVec.msb → Bool`.
- **Non-advice → slot references:** 0. **Slot collisions with compiled constants:** 0.
- **Non-slot advice records that reference a slot** (helpers such as `pack`/`unpack`): 30 of 142.

### Why (code)

- The tag enumeration is `tag : ∀ p⃗, Sort W` with one nullary-over-indices constructor per motive, and `W = Type` when the block has no indices (`IxCK/Kernel/Frontend/InModel/Mutual.lean:384-418`, `Nested.lean:1005-1039`).
- `encInductive` emits the tag's `muts` block, its `iPrj` and its `recr`. `sharedRecord` deliberately canonicalises tables so that a tag "is the same record" as the compiled Lean enumeration of its size (`Ix/IxVM/Model.lean:199-206`, `362-419`). `tagsCoincide` (`Tests/Ix/IxVM/ModelAdvice.lean:418`) tests exactly this for `Tri`.
- `blockAdvice` lists every non-`cPrj` record in `advice` (`Model.lean:1315`). The constructors are caught through `ownerInAdvice`.
- Consequence: any monomorphic, parameter-free, index-free block with k motives has a tag that is byte-identical to the compiled k-constructor enumeration. k = 2 gives `Bool`; that covers any nested-through-`List` single type and any 2-type mutual block in `Type`. k = 3 gives `Ordering`; that covers `Array`-nested blocks and `Lean.Syntax`.
- Any run that loads such a block together with a user of `Bool` fails the refs clause. A `CheckEnv` that owns `Bool` fails the seeds clause. A compositional leaf that assumes `Bool` fails the assumed clause.
- Lesser risks, not observed here:
  - generated `Eq.refl`/congruence helpers equal to a user lemma declared after the block (`extractEqReflHelpers` only reuses earlier env helpers, `Model.lean:900, 1691-1706`);
  - parameterised enumerations.
- Generated `_model` defs, iotas and projection models always reference the generated `aux`/`tag`, so honest user bytes cannot equal them.

## 4. What the proof needs isolated

- `keyOfAddrWith rt mk a` differs from `keyOfAddr` only when `addrModelLookup mk a ≠ none` (`IxonWire.lean:4441`).
- `buildRefKeysTreeWithAux_congr` (`VerifySemantics.lean:1530`) needs only `∀ r ∈ refs, addrModelLookup mk₁ r = addrModelLookup mk₂ r`.
- So §4.1 (with `mk₂ = .empty`) needs, for the converted record `a` and every `r ∈ a.refs`, `addrModelLookup st.modelKeys · = none`.
- **The set to isolate is `dom st.modelKeys` (the slots), not `adviceSet`.** The design's own self-test `hasModelKey` uses the same set.

## 5. Weakest sound variant

**V1 (local, minimal edit).** Keep the subject test `¬inAdviceB a`, but replace the referent test with `slotB r := (addrModelLookup st.modelKeys r).isSome`. The seeds and assumed clauses use `slotB` too.

- It passes the honest measurement above (0 slot refs).
- It meets the property exactly as the brief states it: keys agree for everything reachable through non-advice records.

**V1 is not enough for fidelity.** The claimed closure passes *through* advice records: user → `Bool`, where `Bool` is a tag. Those records are converted with `modelKeys`, and V1 never looks at their refs. A forged claim could route a user record to an advice record that names a slot.

**Recommended V2 (weakest that suffices).** No slot is reachable from `seeds ∪ assumedSet` along `c.refs` and projection-owner edges over `st.consts`. Implement it as a fueled walk with fuel = the number of loaded records, and a visited `AddrNatTrie`.

- Honest inputs pass: slots are reachable only from slots and from generated helpers, and no honest user record can equal those.
- Every reachable record then converts plainly (§4.1 applies to it whether or not it is advice).

## 6. A design gap found along the way

`claimedEnv` filters out only `.aux` names (`isModelAux`, `Ix/IxVM_A/Consistency/Statement.lean:523`). Non-slot advice records are installed under plain `keyOfAddr` keys:

- the tag and `aux` blocks;
- 30 of 142 here are helpers that reference slots.

So `claimedEnv` contains constants that are not plain readings, and the §2.3 clause `∀ ci ∈ claimedEnv, … PlainReadingAt` fails even under E1. Fix: restrict the claimed environment to the seed-reachable closure, which is key-closed so `Model.restrict` applies. This pairs naturally with V2.

## 7. Not determined

- No honest end-to-end IxVM-C `VerifyParams` with a payload was built. I did not find a host builder for IxVM-C params from an `Ixon.Env`, and running `verify` interpreted would be costly. The producer-level measurement stands in for it.
- I did not check whether this verifier currently *accepts* honest runs that load a modeled block alongside `Bool`, i.e. today's completeness.
- I did not check whether generated helpers collide with Mathlib-scale lemmas.
