# EP1 bridge: from the certified binary to CertiFRI soundness

**Status: design only (2026-11-30).** Nothing here is implemented. This is
lane L7 of the EP1 swarm: PLAN P5, the paper half of P4, and decision D5
(`/home/jcb/projects/ix-paper-review-2026-11-29/ep1-verifier/PLAN.md`).

The goal is a machine-checked chain:

    the certified EP1 binary printed `#1` and exited 0 on input x
      ⇒ the EP1 verifier accepts x
      ⇒ CertiFRI's soundness bound applies to x

This document gives the existing theorems link by link, the gaps, and three
routes. It recommends one route, sets out an order of work, and gives a
candidate top-level statement.

**Refs** (paths are relative to the repository root of each ref):
- `X` = ix `origin/jcb/ixcc` @ `fbecd6b15`, the base of this branch.
- `S` = ix `remediation/t4-ix-stark` @ `1eb54aa87`. It has moved on from
  the `8f603d622` the lane files cite: `VerifierRefinement/Ood.lean` is now
  committed.
- `C` = CertiFRI `remediation/t4-certifri` @ `9ae7dc7`.
- `CW` = the uncommitted CertiFRI worktree
  `/home/jcb/projects/ix-remediation/t4-certifri`, which holds Milestone 4.

**Evidence tags.** Unmarked citations were read in code at the ref. [inf]
marks my inference; every effort estimate and the route comparison are [inf]. Efforts use PLAN's scale: S < 1 week, M 1–3 weeks,
L 1–2 months, XL more.

## 0. Summary

1. **Link 1 (binary ⇒ kernel meaning) exists for `Nat` and enum roots.**
   - `verifySound_sound` gives `Tier1`: exit 0 means stdout renders an
     answer that `Agrees`. In every model of IxCK's reading of the committed
     environment, the target applied to the argument terms denotes what the
     answer's constant denotes.
   - EP1 needs a `ByteArray` root (P3, lane L6) and grounding for it (P4).
2. **The briefed Link 2 ("true in every IxCK model ⇒ Lean's
   `verifyEp1 … = true`") has no lemma.** Three reasons, set out in §3:
   - No theorem in `Ix/Cert/**`, `IxCK/**` or `IxCCGrounding/**` mentions a
     Lean constant as a Lean function. `CompileCorrect` relates *data* (an
     `Ix.Environment`) to Ixon.
   - Lean cannot construct a `SetTheory` instance, so "every model" yields
     nothing in Lean without a hypothesis (ω inaccessibles).
   - Any proof is therefore a per-program adequacy proof: CD3's translator,
     or a logical relation over set models. That is L–XL research.
3. **Recommended: Route D.** Keep the whole chain inside IxCK's meaning,
   which is the owner's stated goal (`X:IxCC/docs/end-to-end.md:17-28`).
   - Compile T1.5/T1.6's theorems into a *theorem environment* `E_thm` that
     IxCK accepts.
   - Combine them with `Tier1` in every model of `E_thm`, by model
     restriction and a deep modus ponens.
   - New proof work beyond P3/P4 is S–M. Route D needs no translator, no
     `EnvSubstPullback`, no `CommutesStrong` and no environment-identity
     lemma between the two Ixon readers.
4. **Alternative: Route L**, if the conclusion must be a Lean proposition.
   It uses CD3's translator over IxCC's source evaluator (SrcEval), bypasses
   IxCK, P4 and `CompileCorrect`, and its translator is L–XL research.
5. **Route M (as briefed)** needs Route L's adequacy work in a harder
   setting, plus environment identity and a set-theory hypothesis, so it is
   dominated.
6. **Decision D5′ (lead, 2026-11-30): Route D.** The whole chain stays in
   IxCK's semantics. Route L stays a documented alternative only. §10 lists
   the remaining open questions.

## 1. Link 1: binary ⇒ kernel meaning (IxCC)

### 1.1 The headline theorem

`verifySound_sound` (`X:IxCC/IxCCCorrect/VerifySound.lean:734-748`)

**Premises:**
1. `verifySound claim r core cfg P cert sc κ Sl Inst = some m`. The checker
   (`:201`) is `verifySoundCore` (`X:IxCC/IxCC/VerifySound.lean:229`). It:
   - replays the certificate (`replayOne`, `:105`);
   - rebuilds the executable (`buildExeK`, `:143`) and checks it byte-equal
     to `core`;
   - checks the shape certificate (`SrcShape.certOk`);
   - runs `groundShapePred` (`X:IxCC/IxCCCorrect/VerifySound.lean:177`).
2. `ReadsClaim claim envBytes r` (`:644`):
   - `Ixon.V3.decodeAnonymousEnv` (`X:IxCC/IxCC/Ixon/V3/Env.lean:212`, 16 MiB
     default budget) decodes the bytes;
   - the root and role table are the claim's;
   - `readEnv` (`X:IxCC/IxCCCorrect/Reading.lean:99`), IxCK's reader with
     phase A of its fold and no typing, produces `r`.
3. `HasModel r.kenv` (`Reading.lean:45`): for every `V` with
   `Ix.Kernel.SetTheory V`, `Nonempty (Model V r.kenv)`. IxCK's acceptance
   gives it (`accepted_hasModel`, `admits_of_accept`,
   `X:IxCC/IxCCCorrect/AdmitsKernel.lean:195,200`).

**Conclusion:** `Admits ∧ Tier1 ∧ LayoutIs ∧ MetricsMatch`.
- `Tier1` (`X:IxCC/IxCCCorrect/Tiers.lean:201`): for every `ArgsOk` invocation,
  every `LoadedFile` loader state and every `FileTrace`, exit 0 implies that
  stdout is `claim.abi.render answer` for an answer with
  `Agrees claim r xs answer`.
- `Agrees` (`:167`) is
  `SameDenotation r.kenv (mkAppN (const target []) (argTerms params xs)) out`.
- `SameDenotation` (`:109`): in every model `M : Ix.Kernel.Model V kenv`, over
  every `V`, `φ` and `ρ`, both terms denote the same `X`.
- For an enum result, `answerTerm` (`:142`) maps `#t` to the constant at
  `ctors[t]`.

So with `claim.abi.result = .enum [Bool.false, Bool.true]`, "printed `#1` and
exited 0" gives `⟦target xs⟧ = ⟦Bool.true⟧` in every model. §7.1 proves this
step in Lean (`agrees_true_of_render`).

**Shipped variants:**
- `verifySoundShipped_sound` (`X:IxCC/IxCCCorrect/VerifySoundShipped.lean:420`)
  adds `Tier2`, on the trailered file.
- `verifySoundShippedMode02_sound` (`:480`) adds the `0x02` header equalities,
  but `proofBytes` is unconstrained (`:138-160`).

**EP1 must use mode `0x01` or the plain `verifySoundShipped`.** Lane B §4.5
covers why.

### 1.2 Scope today, and what EP1 needs from P3/P4

- **`Nat` parameters only.**
  - `GroundOkR` (`VerifySound.lean:228`) requires
    `abi.params = replicate arity .nat`, and `fragmentRaw`
    (`X:IxCC/IxCC/VerifySound.lean:118`) at most 5 `Nat` parameters.
  - Results are `nat` or enum: `result_not_word` (`:254`), `result_not_data`
    (`:268`).
  - EP1's root is `ByteArray → Bool` (or three `ByteArray`s; see G7). The
    `Bool` result is already in scope as a two-constructor enum.
- **Plain `--exe` only, argv decimal only.** `Convention.argvDecimal`
  (`X:IxCC/IxCCCorrect/Claim.lean:125`). There is no `read` in
  `Process.Syscall` and none in `Abi.sysAllowed` (`Tiers.lean:215`).
  - This is P3 / lane L6 (B5).
- **Grounding for bytes.** `X:IxCC/IxCCGrounding/RootCheckExt.lean` already
  proves, in every model:
  - `.byteArray` roots (`FoTyExt`, `:54`);
  - the byte-literal term `byteArrayE` (`:139`);
  - its membership in `⟦ByteArray⟧` (`foValExt_denotes`, `:555`;
    `foValExt_byteArray_canonical`, `:937`).
  
  Nothing in `IxCCCorrect` uses it yet. Wiring it, the `arr` fact family and
  `SrcShape` array shapes are P4 (B6).
- **Production path.** Only `IxCCTests/EvalCert/VerifySoundProbe.lean` runs
  `verifySound` (on `fib`); `verify-exe` gives the SrcEval-relative theorem
  (lane B §2.2, risk 3). This is gap G8.

### 1.3 The SrcEval-level statement under Link 1 (used by Route L)

Inside `verifySound_tier1Core` (`VerifySound.lean:656`), the step before
grounding is `plain_exe_sound_of_neverWrong` (and its RC twin)
(`X:IxCC/IxCC/Shape/Progress.lean:289,303`).

- **What it says:** every finite trace satisfies
  `PlainExeOutcome (srcPlainEval a.src a.checked a.front.view) (fun _ => False) …`.
  The process prints the observation of a value that SrcEval
  (`srcPlainEval`, `X:IxCC/IxCC/Exe/Plain/Exe.lean:137`; `srcRun`,
  `X:IxCC/IxCC/Lam/Erase/Proof/Correct.lean:261`) returns at some clock.
- **What it needs:** `NeverWrong` (`Progress.lean:72`). This statement does
  not mention IxCK.

## 2. What exists for Links 2 and 3

### 2.1 IxCK: models

- **`Denotes` and `Model`.**
  - `Denotes` (`X:IxCK/Kernel/Denotes.lean:153`) and `Denotes_functional`
    (`:215`).
  - `Model` (`:659`) has `mem` (every stored constant is in its type's
    denotation: theorems hold), `false_empty`, `eq_equality` (`Eq` is set
    equality), δ (`defn_value`), ι, the projection, unit and η laws, the
    `Nat` literal laws and `graded`.
  - `consistent_of_model` (`:733`).
- **Strong models.** `StrongModel` (`X:IxCK/Kernel/Ixon/Values.lean:85`).
  Existence from `AcceptsRef` (`:164`) and from executed acceptance
  (`checkBytesTiered_has_model`, `X:IxCK/Kernel/Admission/TierTheorems.lean:146`).
- **Restriction.**
  - `Model.restrict` (`X:IxCK/Kernel/Model/Restrict.lean:228`): a model of
    `env` is a model of a sub-environment that agrees on the keys it
    mentions.
  - `Denotes.mono_env` (`:67`).
  - Already used by IxVM's `claimedEnv`.
- **Set theory.** `SetTheory` (`X:IxCK/Kernel/SetTheory/Core.lean:100`) has
  an ω-chain of Grothendieck universes.
  - **Lean cannot construct one** (`X:IxCK/Kernel/SetTheory/FiniteChain.lean:8-16`,
    Gödel II): only finite chains.
  - `carneiro_implies_setTheory` (`X:Models/SetTheory/IxSetTheoryModel/Carneiro.lean:174`)
    builds one from `OmegaInaccessibles` (`:32`), with Mathlib.

### 2.2 Ix.Cert: Lean → Ixon compile correctness

- **`CompileCorrect`** (`X:Ix/Cert/CompileCorrect.lean:262`), proved with no
  premises as `Ix.Cert.ReaderStreamsTrace.compileCorrect`
  (`X:Ix/Cert/CompileCorrectProof.lean:38`).
  - **Premises:** `SourceAcceptsQ` (`X:Ix/Cert/Statement.lean:1234`), the
    report, `NoFailure`, the artifact checks and the role evidence.
  - **Conclusion:** `Published ∧ IxonCommutesCovering` (`:165`), which
    holds:
    - `IxonAcceptsRef … envA` (`X:Ix/Cert/Statement.lean:1162`): acceptance
      by the pure fold *at some fuel*;
    - `RenamesSource` (`:145`), a **syntactic** fact: `envA` is quotient
      Source `envQ` renamed, with the same types and values;
    - `CommutesStrong` (`X:Ix/Cert/StrongCommutation.lean:29`): from every
      *strong* model of `envA`, one law model of `envQ`;
    - `ReadingCovers` (`:107`).
- **`CompileCorrect.checked`** (`:404`) is the form on executed checks.
  - It takes `(V) [SetTheory V]`, because `sourceAcceptsQ_of_check`
    (`Statement.lean:1249`) does.
  - So **even the syntactic half needs a set-theory witness** when derived
    from the executed check.
- **Partiality.** The statement is partial: nothing is said when quotient
  Source refuses, the compile fails or a constant fails. For EP1 we only use
  it on executed, successful runs, so partiality costs nothing.
- **Nominal Source.**
  - `CompileCorrect.nominalPullback` (`:686`) needs `EnvSubstPullback`
    (`X:Ix/Cert/Quotient.lean:653`), which is undischarged ("left for future
    work", `X:Ix/Cert/Quotient.lean:652`, `X:Ix/Cert/CompileCorrect.lean:685`).
  - It matters only when going from models of *quotient* Source to models
    of *nominal* Lean. Neither Route D nor Route L does.
- **Two Ixon types.**
  - Root Ix's compiler writes `Ixon.Env` (`X:Ix/Ixon.lean:1369`, `putEnv`).
  - IxCC decodes the bytes with its own `IxCC.Ixon.V3` decoder.
  - IxCC's `readEnv` installs with phase A of IxCK's fold, in IxCK's check
    order, over the whole file. `IxonAcceptsRef` installs `envA` by
    `AcceptsRef` in a closure order of the seeds.
  - No lemma identifies the two installed environments. Only Route M needs
    one (gap M-env).

### 2.3 IxCCGrounding

- **SrcEval ⇒ denotation in every model.**
  - `agrees_of_srcPlainEvalR` (`X:IxCC/IxCCCorrect/VerifySound.lean:316`).
  - `neverWrong_of_groundShapeR`.
  - The `Ground*`/`Word*`/`Rec*` library.
- **`RootCheckExt` for byte roots** (§1.2).
- **Not the route.** `Models/KernelBridge` (simulation of SrcEval by kernel
  reduction) is marked "Not the route" (`X:Models/KernelBridge/README.md`).
- **S8 is still open.** "Nothing relates SrcEval to the meaning of the Lean
  definition" (`X:IxCC/docs/certification-design.md:78-79`).
- **CD3** (`:2526`) is the planned proof-producing translator from a Lean
  constant to SrcEval of its compiled program. It is marked "not on the
  spine".

### 2.4 Link 3: Lean ⇒ CertiFRI (other teams)

- **T1.5 refinement.** Not yet written for EP1. What `S` has:
  - `VerifierRefinement/Basic.lean`:
    - `digest_toBytes_injective` (`:637`), `sampleBaseStrict_refines_sampleBaseWith` (`:697`);
    - `v6BatchInit` (`:804`), `challengerState_sponge_step` (`:846`);
    - `messagesAccumulator?_refines` (`:1130`).
  - `VerifierRefinement/Ood.lean`: `checkCircuitOod_refines_circuitOk` (`:1766`).
  - **Gap:** transcript, PCS/FRI and the top-level theorem are missing, and
    the target is still the batch, binary-fold `verifyBatchTensor`
    (`C:CertiFri/Stark/Verifier.lean:617`), not `verifyTensorMultiArity`
    (`:636`).
  - **Stale docstring:** `S:Scripts/VerifyMultiStark.lean:9-10` still claims
    a refinement that does not exist (PLAN T1.0).
- **CertiFRI, committed** (`C`):
  - **PCS/FRI at 128 bits (Johnson):**
    - `goldilocksExt3_compact400KBBalanced_sponge_blake3_full`
      (`C:Proofs/CertiFriProofs/Exec/MultiArity/SpongeSoundness.lean:3564`);
    - `…_ultraCompact400KBZk_sponge_blake3_full` (`:3678`).
  - **STARK level, unique decoding:**
    - `soundness_verifyTensorMultiArityPrunedSponge`
      (`C:Proofs/CertiFriProofs/Exec/Stark/SoundnessTensorSponge.lean:3125`);
    - the `compact400KBBalanced` instance
      (`C:Proofs/CertiFriProofs/P3/GoldilocksExt3MultiAritySoundness.lean:1521`).
- **CertiFRI, Milestone 4 (`CW`, uncommitted):**
  `soundness_verifyBatchTensorMultiArityPrunedSpongeJ_compact400KBBalanced`
  (`CW:Proofs/CertiFriProofs/P3/GoldilocksExt3JohnsonStark.lean:267`) and its
  `ultraCompact400KBZk` twin (`:300`).
  - **Hypotheses:** `sys.fri = …`, `FixedOk`, `HeightOk`, `BoundsLE sys B N`,
    `N < p`, the constraint and zeta bounds `hC`/`hZ`, and the slot and
    width sizes.
  - It is a *batch* theorem. EP1 is a single proof, so either a one-shard
    batch or a single-proof twin is needed.
- **The random-oracle link.**
  - The experiments run the *same* executable `Stark.verifyTensorMultiArity`
    with hasher and challenger built from an oracle `f`:
    `verifyTensorMultiArityPrunedAccepts`
    (`C:Proofs/CertiFriProofs/Exec/MultiArity/StarkSoundness.lean:3235`),
    `…PrunedSpongeAccepts` (`SoundnessTensorSponge.lean:2885`).
  - EP1 uses concrete BLAKE3 hashers. The formal half is an equation:
    concrete = model at the BLAKE3 oracle (`DomainSep`, `Blake3Parity`).
    The heuristic half (BLAKE3 as a random oracle) is a ledger entry.
- **The meaning of a STARK claim.**
  - The bound speaks about the outer Plonkish circuit the pinned VK fixes.
  - That this circuit verifies the inner aggregate is outside this bridge.
    `starkShrinker_v6_sound_128` is abstract and stated for BLAKE2b (lane C
    §2.5, step 5).

## 3. Why "true in every model ⇒ Lean's `verifyEp1 … = true`" is not a lemma

PLAN P5 / D5 phrase Link 2 as `Ix.Cert.compileCorrect` (with
`EnvSubstPullback`) plus "agreement between model and Lean semantics for
closed `Bool` results". Three facts rule that out as a bounded lemma.

1. **No existing theorem speaks of Lean's shallow constants.**
   - `CompileCorrect`'s source side is `env : Ix.Environment`, data that the
     Lean→Ix ingress produced at the meta level.
   - Its conclusions are about `envQ : Env .source`, a deep embedding.
   - A Lean proposition `verifyEp1 vk x = true` mentions the *function*
     `verifyEp1`, and nothing relates that function to the term
     `envQ.find? verifyEp1`. Lean has no internal quotation, so no theorem
     can relate them uniformly. The only way is per constant: a generated
     proof that the deep body computes the shallow function.
2. **"Every model" yields nothing in Lean without a set-theory hypothesis.**
   - `SameDenotation` and `HasModel` quantify over `V` with `SetTheory V`.
     Lean cannot exhibit such a `V` (`FiniteChain.lean:8-16`).
   - The contrapositive argument ("if `verifyEp1 x = false`, then some model
     makes the target denote `false ≠ true`") needs one model, so it needs
     `OmegaInaccessibles` (`Carneiro.lean:32`) as a hypothesis.
3. **"For closed `Bool` results" does not make it local.**
   - `x` is universally quantified, so the agreement is about the function
     on every input.
   - Agreement between the deep `⟦verifyEp1⟧_M` and the shallow `verifyEp1`
     is a logical relation over *every* definition in the runtime closure:
     about 320 verifier definitions, CertiFRI's executable layer, and the
     parts of Lean core used (`ByteArray`, `Array`, `UInt64` over `BitVec`,
     the `Option`/`Except` monads, `brecOn`, WF fixpoints). It must hold in
     an arbitrary model.

**Conclusion.** Every route to a *Lean-level* `verifyEp1 … = true` contains a
per-program adequacy proof. The cheapest form of that proof is CD3's
translator over SrcEval (Route L): there, types and proofs are erased,
primitives have evaluator semantics written as Lean functions [inf], and there is no set theory.

**The alternative is not to come back to Lean at all** (Route D).
`ep1_sound` is itself a Lean theorem, so `ix compile` can compile it and IxCK
can check it. Its statement then holds in every model of the same
environment as the binary's target.

## 4. Routes

### Route D: keep the chain in IxCK's meaning (recommended)

Objects:
- **`E_bin`:** the binary's committed environment (`claim.env`), read by
  IxCC as `r` (`ReadsClaim`).
- **`E_thm`:** a pinned, larger environment containing:
  - `verifyEp1` (the same constant: Ixon addresses are content hashes, so
    its address and closure are the same in both);
  - `T : ∀ x, verifyEp1 x = true → Acc x`, the composition of T1.5 and the
    instantiation's acceptance statement;
  - `T' : ε-soundness` (T1.6 + Milestone 4).
  
  IxCK accepts `E_thm`, reading `rT`. `HasModel rT.kenv` comes from
  `checkBytesTiered_has_model` / host admission.

Chain, in every `V` with `SetTheory V` and every `N : Model V rT.kenv`:
1. **Restriction.** `N.restrict : Model V r.kenv`, by `SubReading r rT`, an
   executed check (G5).
2. **The binary's fact.** `Tier1` plus §7.1 gives
   `⟦verifyEp1 a⟧ = ⟦Bool.true⟧` in `N.restrict`, where `a` is the argument
   term. `Denotes.mono_env` moves it to `N`.
3. **Deep modus ponens.** `Model.mem` at `T`, `eq_equality` and `piR` at
   regime 0 give `Holds N (Acc a)` (G6).
4. **The bound.** `Model.mem` at `T'` gives `Holds N ⌜bound⌝`.

**What the reader learns.**
- `Acc a` is a closed decidable statement: the CertiFRI model verifier
  accepts the decoded input.
- So its truth in one model (non-vacuity: `HasModel` plus `OmegaInaccessibles`)
  is its truth. This is the same meta step `Tier1` already relies on for
  every IxCC claim.
- That `T`, `T'` and `verifyEp1` in `E_thm` are the Lean statements the
  auditors read is `CompileCorrect`'s **syntactic** half (`RenamesSource`)
  on the executed compile of `E_thm` (G9).
- `CommutesStrong`, `EnvSubstPullback` and the identity of the two Ixon
  readers are not used.

**Why a second environment.** Putting `T'` into `E_bin` would put
CertiFRI's Mathlib closure through:
- IxCC's ingress (16 MiB decode budget, `Env.lean:212`);
- the `0x01` trailer, which `verify-exe` re-checks.

`E_thm` is checked once by IxCK's host checker. IxCK has checked all of
Mathlib (`X:docs/kernel.md:1783-1787`, 14.7 GB streaming), so this is an
engineering task. Its risk is per-constant time on CertiFRI's `decide`-heavy
numeric proofs.

### Route L: SrcEval translator (Lean-level conclusion)

1. **The binary's fact at SrcEval level.** P3's byte-root version of
   `plain_exe_sound_of_neverWrong`: exit 0 printing `#1` gives SrcEval of
   `a.src` on `enc x` returning `v` with `view v = .ctor 1 []`.
2. **The translator** (CD3, adapted as translation validation): a generated
   Lean theorem `∀ x, ∃ k, Src.run P_ref k root [enc x] = .ok (encB (verifyEp1 x))`,
   with an executed check `a.src = P_ref`.
3. **Determinism and readback.** `Src.run_mono` and determinism give
   `v = encB (verifyEp1 x)`, and the readback gives `verifyEp1 x = true`. The
   translator also gives `NeverWrong`, so the shape certificate and P4's
   grounding are not needed.
4. **The rest is shallow Lean.** T1.5 ⇒ `CertiFri.Stark.verifyTensorMultiArity … = true`,
   then T1.6 / Milestone 4.

**Trade-offs.**
- No `SetTheory` hypothesis, no IxCK, no `CompileCorrect` and no P4.
- The trusted base: Lean's kernel, the x86/loader/syscall models, and the
  executed checker.
- The cost: the translator over the runtime closure (L–XL, research per
  CD3). And SrcEval is "an evaluator IxCC wrote", which the owner's goal
  explicitly moves away from (`end-to-end.md:22-28`).

### Route M: as briefed (dominated)

The chain: `Tier1` ⇒ environment identity between IxCC's `readEnv` and
`IxonAcceptsRef`'s `envA` ⇒ `CommutesStrong` (strong model of `envA` ⇒ law
model of `envQ`) ⇒ adequacy of law models of `envQ` against the shallow Lean
constants ⇒ `verifyEp1 x = true`.

Why it is dominated:
- The adequacy step is the same per-program work as Route L's translator,
  but over set-theoretic denotations of *kernel* terms. These terms carry
  types, levels, `PropWhen` annotations, `brecOn` and `Acc.rec`, where Src
  has erased types and pinned primitives.
- It adds:
  - the environment identity (M–L);
  - `EnvSubstPullback`, if the adequacy is stated over nominal names. It can
    be avoided by keying the relation by `quotientKey`
    (`quotientKey`, `X:Ix/Cert/CompileCorrect.lean:63`).
  - `OmegaInaccessibles` as a hypothesis.
- It needs P4 as well.

### Comparison

| | Route D | Route L | Route M |
|---|---|---|---|
| Conclusion | `Acc x` and `T'` hold in every model of `E_thm` | Lean: `verifyEp1 x = true`, then shallow CertiFRI | Lean: as L |
| Needs P4 (B6) | yes | no | yes |
| Per-program adequacy | none | translator over SrcEval (L–XL) | logical relation over set models (XL) |
| `CompileCorrect` | syntactic half only, for readability (G9) | not used | semantic half plus environment identity |
| `EnvSubstPullback` | no | no | avoidable |
| Set theory | non-vacuity only (as every IxCC claim) | none | hypothesis |
| New bridge proofs | G3, G5, G6: S–M | L1–L4: S, plus the translator | XL |
| Fits the owner's goal (grounded in IxCK) | yes | no (SrcEval) | yes |

## 5. Gaps

**Shared by every route:**

| # | Gap | Approach | Effort | Owner |
|---|---|---|---|---|
| G1 | Byte-input ABI: `Convention.stdinBytes`, a `read` row in `Process.Syscall` and `Abi.sysAllowed`, the byte shell, `plain_shell_sound` redone, `Tier1`/`Tier2` restated | B5 (lane B §3) | L | L6 (P3) |
| G7 | **Root signature contract.** The binary's target and the theorem `T` must mention the *same* constant: `verifyEp1 : ByteArray → Bool` with the VK compiled in (lane B Q2), or three `ByteArray`s (lane C §2.6). The claim lists the result as `.enum [Bool.false, Bool.true]` by address | agree it now with the T1 team; the input framing is `verifyEp1`'s own job, inside the proved code | S | L7 + T1 team |
| G8 | Production path: a `verify-exe` mode that runs `verifySound` (byte variant), records `sc`, `κ`, `Sl`, `Inst`, and runs G5's check against the pinned `E_thm` digest | lane B risk 3 | M | P6 |
| G10 | T1.5: `verifyEp1 x = true → CertiFri.Stark.verifyTensorMultiArity (prunedMmcs …) … challenger3V6Single (v6SingleInit sys) … = true`; for ZK, L8's v6-zk verifier refinement | lane C C9 | L (3–6k lines) | T1 team; L8 |
| G11 | T1.6: instantiate Milestone 4 (single-proof or one-shard form); discharge `FixedOk`, `HeightOk`, `BoundsLE`, `hC`, `hZ` for the **pinned** VK; the ROM instantiation equation (concrete BLAKE3 MMCS and challenger = `hasherOf f`, `uChallengerTensor f` at the BLAKE3 oracle) | lane C C10, `DomainSep`, `Blake3Parity` | M after M4 | T1 team |
| G12 | Outer-VK meaning: the pinned VK digest (T1.7) and what the outer circuit proves | ledger entry; `starkShrinker` is a separate workstream | S (ledger) | T1 team |

**Route D:**

| # | Gap | Approach | Effort |
|---|---|---|---|
| G2 | Tier 1 for the byte root: `GroundOkR` with a `.byteArray` parameter (wire `RootCheckExt`), the `arr` fact family, `SrcShape` arrays, `argTerms` = `byteArrayE`; **export** `⟦argTerm⟧ ∈ ⟦ByteArray⟧` (`foValExt_denotes`) for G6 | B6 (§9 lists what to expose) | L–XL (P4) |
| G3 | `Bool` readback: `Tier1`, exit 0 and stdout `#1` give `⟦target · a⟧ = ⟦Bool.true⟧` in every model | **done in §7.1** (`agrees_true_of_render`, `tier1_true_of_exit`), type-checked on the box | S, done |
| G4 | Build `E_thm`: `ix compile` of `{verifyEp1, T, T'}`; IxCK host check; pin its digest | engineering. **Spike now** on `goldilocksExt3_compact400KBBalanced_sponge_blake3_full`'s closure to measure IxCK time and memory and flush out unsupported constants | M (spike S) |
| G5 | `SubReading r rT`: every constant of `r.kenv` is in `rT.kenv` with the same entry; key agreement on `E_bin`'s addresses; `E_bin` closed under the keys its stored terms mention (`Expr.RefsIn`, `LitKeys`) | executed decidable check; soundness via `Model.restrict` and `Denotes.mono_env` (`Restrict.lean:67,228`) | S–M |
| G6 | Deep modus ponens: `thmInfo` with type `∀ x : ByteArray, @Eq Bool (verifyEp1 x) Bool.true → Acc x` in `rT.kenv`, `⟦a⟧ ∈ ⟦ByteArray⟧` and `⟦verifyEp1 a⟧ = ⟦Bool.true⟧` in `N` give `Holds N (Acc[a])` | `Model.mem`, `piR` at regime 0 (`X:IxCK/Kernel/SetModel/Ops.lean:60`), `eq_equality`, and an instantiation lemma for the public `Denotes` (IxCK's `X:IxCK/Kernel/Verify/Denote/Inst.lean` proves one for its internal `Term` reading; the public form may need writing [inf]); plus the type's `PropWhen` annotations (the binder over a proof must be regime 0) | S–M |
| G9 | Readability: `CompileCorrect.checked` on the compile that produced `E_thm`, so `T`'s stored type is the Lean statement renamed (`RenamesSource`). Formally conjoining it needs the IxCK host reading of `E_thm` to equal `IxonAcceptsRef`'s `envA` (both come from IxCK's `prepareWith` + fold; `ixonAccepts_ref`, `X:Ix/Cert/Statement.lean:1201`) | paper-level citation first; a formal conjunct optional | M (optional) |
| G13 | Non-vacuity: `OmegaInaccessibles` | standing IxCK assumption; ledger | — |

**Route L:**

| # | Gap | Approach | Effort |
|---|---|---|---|
| L1 | Public SrcEval-level theorem for byte roots, from `verifySoundCore` with a trivial `groundPred` | lift `plain_exe_sound_of_neverWrong` (after G1) | S |
| L2 | Translator: `∀ x, ∃ k, Src.run P_ref k root [enc x] = .ok (encB (verifyEp1 x))` for the runtime closure, with an executed check `a.src = P_ref`; `enc` must match P3's input encoding (`byteArrayVal?`, `RootCheckExt.lean:153`) | CD3 (`certification-design.md:2526`): per definition from its equation lemmas, with primitive lemmas (words, the 12 `ArrOp`s) | L–XL, research |
| L3 | Determinism and `NeverWrong` from L2 | `Src.run_mono` | S |
| L4 | Readback of `.con boolTrue` as `#1` | `Known.boolTrue` | S |

## 6. Order of work

**Now (in parallel with P1; no dependency on bytes):**
1. **D5′ decision** (Route D or L), and G7 (root signature) with the T1
   team. Both are paper work.
2. **G4 spike.** Compile a CertiFRI soundness theorem's closure and run
   IxCK's host check on it. This is the one Route D risk not under our
   control. If IxCK cannot check CertiFRI's proofs at acceptable cost,
   Route L becomes the fallback.
3. **G5 and G6 on today's `Nat` roots.** Build a demonstrator gate (a test
   fixture, not a claim):
   - a `Nat → Bool` root `isEven`;
   - a theorem `∀ n, isEven n = true → n % 2 = 0`, in a second environment;
   - the composed statement in every model.
   
   This proves the machinery (§7.1's lemmas, restriction, deep modus ponens)
   before any EP1 code exists.

**After P3/P4 (G1, G2):**

4. Restate §7.2 over the byte root. G3's lemma is unchanged; G6's argument
   membership comes from P4's export.

**After T1.5/T1.6/M4 (G10, G11):**

5. Build `E_thm` for real (G4) and the production path (G8).
6. Release: the G9 citation, ledger entries (§8), and the paper and release
   statements.

**Route L instead:** L1 (after G1), then L2 (the long pole), then L3/L4.
P4 is then off EP1's critical path.

## 7. Candidate top-level statements

### 7.1 Type-checked on the box: the `Bool` readback (G3) and the Route D statement

The file is in the gitignored scratch area
(`IxCC/plans/ep1-bridge/Ep1BridgeStatement.lean`, sha256 `0837073a…2f70`).

**How it was checked.** On the box against `X`: `lake env lean` after
`lake build IxCCCorrect.VerifySound`.
- Box logs: `~/runs/ep1-l7/logs/base.log` and `stmt.log`.
- Exit 0.
- `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for both
  `agrees_true_of_render` and `ep1EndToEndD_of`.

**Why it is here.** It is reproduced verbatim so that it can move into
`IxCCCorrect`, with the ledger update, once Route D is chosen. It has no
`sorry`.

**What it contains:**
- `agrees_true_of_render` and `tier1_true_of_exit` close G3.
- `Ep1EndToEndD` is the candidate top-level proposition.
- `ep1EndToEndD_of` is the **residual theorem**: the statement with its open
  obligations as hypotheses. They are:
  - `h1`: `Tier1` for the byte root (G1, G2);
  - `hsub`, `htransfer`: G5;
  - `himplies`: G6;
  - `hmodel`: IxCK's acceptance of `E_thm` (G4).

The argument there is plain composition, so the remaining work is exactly
those hypotheses.

```lean
import IxCCCorrect.VerifySound

/-!
# EP1 bridge, Route D: the `Bool` readback and the top-level statement (lane L7, design)

Statement file for `IxCC/docs/ep1-bridge.md` §7.1. Two proved lemmas (gap G3), the top-level
proposition `Ep1EndToEndD`, and the residual theorem `ep1EndToEndD_of`, whose hypotheses are
the open obligations: `Tier1` for the byte root (P3/P4: G1, G2), the sub-reading check and its
transfer (G5), and the deep modus ponens at the stored theorem (G6). No `sorry`.
-/

set_option autoImplicit false

namespace IxCC.Correct.Ep1Bridge

open IxCC.X86.Exe.Process
open IxCC.Grounding (KEnv KKey KExpr)
open Ix.Kernel.SetTheory

universe w

/-! ## G3: a `#1` answer of a `Bool` root agrees with `Bool.true` -/

/-- **A `Bool` answer rendered `#1` is `Bool.true`'s constant.** With the result listed as the
enumeration `[Bool.false, Bool.true]` (by address), an answer that agrees with the kernel meaning
and renders as `#1` makes the target applied to the argument terms denote, in every model, what
the constant at `Bool.true`'s address denotes. -/
theorem agrees_true_of_render {claim : Claim} {r : EnvReading} {xs : List Nat}
    {answer : Answer} {aF aT : Ixon.Address}
    (hres : claim.abi.result = .enum [aF, aT])
    (hout : claim.abi.render answer = claim.abi.render (.node 1 []))
    (hag : Agrees.{w} claim r xs answer) :
    ∃ target kT, r.keyAt claim.target = some target ∧ r.keyAt aT = some kT ∧
      SameDenotation.{w} r.kenv
        (Ix.Kernel.Expr.mkAppN (.const target []) (argTerms claim.abi.params xs))
        (.const kT []) := by
  obtain ⟨target, out, ht, hans, hsame⟩ := hag
  have hrender : ∀ a : Answer, claim.abi.render a =
      match a with
      | .nat n => X86.Exe.Plain.renderPlain (.enum 2) n
      | .node k _ => X86.Exe.Plain.renderPlain (.enum 2) k := by
    intro a
    cases a <;> simp [Abi.render, Abi.resultKind, hres]
  cases answer with
  | nat n => simp [answerTerm, hres] at hans
  | node t fs =>
    cases fs with
    | cons f fs => simp [answerTerm, hres] at hans
    | nil =>
      have hr : X86.Exe.Plain.renderPlain (.enum 2) t =
          X86.Exe.Plain.renderPlain (.enum 2) 1 := by
        have h := hout
        rw [hrender, hrender] at h
        exact h
      simp only [answerTerm, hres] at hans
      match t, hans, hr with
      | 0, _, hr => exact absurd hr (by decide)
      | 1, hans, _ =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some,
          Option.map_eq_some_iff] at hans
        obtain ⟨kT, hk, rfl⟩ := hans
        exact ⟨target, kT, ht, hk, hsame⟩
      | _ + 2, hans, _ => simp at hans

/-- **`Tier1`, a run that exits 0 after writing `#1`, and a `Bool` result** give the reading,
the arguments, and `⟦target args⟧ = ⟦Bool.true⟧` in every model of the reading. -/
theorem tier1_true_of_exit {claim : Claim} {envBytes exe : ByteArray} {aF aT : Ixon.Address}
    (h1 : Tier1.{w} claim envBytes exe) (hres : claim.abi.result = .enum [aF, aT])
    {args : List (List Nat)} (hargs : ArgsOk args) {s₀ : X86.ByteEval.State}
    (hload : LoadedFile exe args s₀) {σ : List Sys} (hσ : FileTrace exe s₀ σ)
    (hexit : exitStatus σ = some 0) (hout : stdout σ = claim.abi.render (.node 1 [])) :
    ∃ r xs target kT, Admits.{w} claim envBytes r ∧ claim.abi.parse args = some xs ∧
      r.keyAt claim.target = some target ∧ r.keyAt aT = some kT ∧
      SameDenotation.{w} r.kenv
        (Ix.Kernel.Expr.mkAppN (.const target []) (argTerms claim.abi.params xs))
        (.const kT []) := by
  obtain ⟨r, hadm, hall⟩ := h1
  obtain ⟨-, hex⟩ := hall args hargs s₀ hload σ hσ
  obtain ⟨xs, answer, hparse, hstd, hag⟩ := hex hexit
  obtain ⟨target, kT, ht, hk, hsame⟩ := agrees_true_of_render hres (hstd.symm.trans hout) hag
  exact ⟨r, xs, target, kT, hadm, hparse, ht, hk, hsame⟩

/-! ## The top-level statement (Route D) -/

/-- **A closed proposition term holds in a model**: at every level and variable assignment it
denotes a truth value that contains the proof point. -/
def Holds {V : Type w} [Ix.Kernel.SetTheory V] {kenv : KEnv} (M : Ix.Kernel.Model V kenv)
    (p : KExpr) : Prop :=
  ∀ (φ : Ix.Kernel.LevelParam → Nat) (ρ : Ix.Kernel.BVarIdx → V),
    ∃ S, Ix.Kernel.Denotes M.cval kenv φ ρ p S ∧ (pt : V) ∈ˢ S

/-- **G5, the executed check**: the binary's reading is a sub-reading of the theorem
environment's: every constant it installed is installed alike there, and every key it gives an
address the other gives too. (The executed check also decides that the binary's stored terms
mention only its own keys, the premise `Ix.Kernel.Model.restrict` needs.) -/
def SubReading (r rT : EnvReading) : Prop :=
  (∀ c ∈ r.kenv.consts, rT.kenv.find? c.name = some c) ∧
  (∀ a k, r.keyAt a = some k → rT.keyAt a = some k)

/-- **G5, what its proof gives** (`Ix.Kernel.Model.restrict`, `Denotes.mono_env`): every model
of the theorem environment restricts to a model of the binary's environment whose equal
denotations stay equal in the larger model. -/
def Transfers (r rT : EnvReading) : Prop :=
  ∀ (V : Type w) [Ix.Kernel.SetTheory V] (N : Ix.Kernel.Model V rT.kenv),
    ∃ M : Ix.Kernel.Model V r.kenv, ∀ (e₁ e₂ : KExpr) φ ρ (X : V),
      Ix.Kernel.Denotes M.cval r.kenv φ ρ e₁ X → Ix.Kernel.Denotes M.cval r.kenv φ ρ e₂ X →
        Ix.Kernel.Denotes N.cval rT.kenv φ ρ e₁ X ∧ Ix.Kernel.Denotes N.cval rT.kenv φ ρ e₂ X

/-- **G6, what the deep modus ponens gives** at the stored theorem
`T : ∀ x, verifyEp1 x = true → Acc x` of the theorem environment: in every model, if the target
applied to the argument terms denotes what `Bool.true` denotes, the accepted proposition
`acc args` holds. -/
def Implies (rT : EnvReading) (target kTrue : KKey) (acc : List KExpr → KExpr)
    (args : List KExpr) : Prop :=
  ∀ (V : Type w) [Ix.Kernel.SetTheory V] (N : Ix.Kernel.Model V rT.kenv),
    (∀ φ ρ, ∃ X, Ix.Kernel.Denotes N.cval rT.kenv φ ρ
        (Ix.Kernel.Expr.mkAppN (.const target []) args) X ∧
      Ix.Kernel.Denotes N.cval rT.kenv φ ρ (.const kTrue []) X) →
    Holds N (acc args)

/-- **EP1 end to end, kernel meaning (Route D).** The theorem environment `rT` has a model in
every set theory; and for every invocation, loader state and finite trace of the shipped core on
which the process exits 0 after writing `#1`, the invocation denotes arguments `xs`, the
committed environment is read (`Admits`) as a sub-reading of `rT`, and in every model of `rT` the
accepted proposition `acc` (the compiled `Acc`: CertiFRI's model verifier accepts the decoded
proof) holds of the argument terms. `T'` (the soundness bound) holds in the same models because
it is a stored theorem of `rT` (`Model.mem`). -/
def Ep1EndToEndD (claim : Claim) (envBytes core : ByteArray) (rT : EnvReading)
    (acc : List KExpr → KExpr) : Prop :=
  HasModel.{w} rT.kenv ∧
  ∀ args, ArgsOk args → ∀ s₀, LoadedFile core args s₀ → ∀ σ, FileTrace core s₀ σ →
    exitStatus σ = some 0 → stdout σ = claim.abi.render (.node 1 []) →
    ∃ xs, claim.abi.parse args = some xs ∧
      ∃ r, Admits.{w} claim envBytes r ∧ SubReading r rT ∧
        ∀ (V : Type w) [Ix.Kernel.SetTheory V] (N : Ix.Kernel.Model V rT.kenv),
          Holds N (acc (argTerms claim.abi.params xs))

/-- **The residual theorem**: `Ep1EndToEndD` from `Tier1` of the shipped core (today
`verifySound_sound`; for EP1 its byte-root restatement, P3/P4), the `Bool` result, the theorem
environment's models (IxCK's acceptance), and gaps G5 and G6 as hypotheses. -/
theorem ep1EndToEndD_of {claim : Claim} {envBytes core : ByteArray} {rT : EnvReading}
    {acc : List KExpr → KExpr} {aF aT : Ixon.Address}
    (h1 : Tier1.{w} claim envBytes core) (hres : claim.abi.result = .enum [aF, aT])
    (hmodel : HasModel.{w} rT.kenv)
    (hsub : ∀ r, Admits.{w} claim envBytes r → SubReading r rT)
    (htransfer : ∀ r, SubReading r rT → Transfers.{w} r rT)
    (himplies : ∀ r xs target kT, Admits.{w} claim envBytes r →
      r.keyAt claim.target = some target → r.keyAt aT = some kT →
      Implies.{w} rT target kT acc (argTerms claim.abi.params xs)) :
    Ep1EndToEndD.{w} claim envBytes core rT acc := by
  refine ⟨hmodel, fun args hargs s₀ hload σ hσ hexit hout => ?_⟩
  obtain ⟨r, xs, target, kT, hadm, hparse, ht, hk, hsame⟩ :=
    tier1_true_of_exit h1 hres hargs hload hσ hexit hout
  refine ⟨xs, hparse, r, hadm, hsub r hadm, ?_⟩
  intro V _ N
  obtain ⟨M, hmono⟩ := htransfer r (hsub r hadm) V N
  refine himplies r xs target kT hadm ht hk V N ?_
  intro φ ρ
  obtain ⟨X, hX₁, hX₂⟩ := hsame V M φ ρ
  exact ⟨X, (hmono _ _ φ ρ X hX₁ hX₂).1, (hmono _ _ φ ρ X hX₁ hX₂).2⟩

end IxCC.Correct.Ep1Bridge

#print axioms IxCC.Correct.Ep1Bridge.ep1EndToEndD_of

#print axioms IxCC.Correct.Ep1Bridge.agrees_true_of_render
```

### 7.2 Route L (plan; needs root Ix and CertiFRI, so it cannot live in IxCC)

It would live in a package beside `Models/KernelBridge` that requires `ix`,
`ix-cc` and `certifri-proofs`:

```lean
/-- PLAN, not compiled. `P_ref`, `enc`, `encB` come from the translator (L2). -/
theorem ep1_endToEnd_L
    (hcore : verifySoundCore claim.layout core cfg P cert sc (fun _ _ _ _ => true) = some m)
    (href : (replayOne cfg P cert).map Replayed.src = some P_ref)        -- executed
    (hbool : claim.abi.result = .enum [addrBoolFalse, addrBoolTrue])
    (args) (hargs : ArgsOk args) (s₀) (hload : LoadedFile core args s₀)
    (σ) (htrace : FileTrace core s₀ σ) (hexit : exitStatus σ = some 0)
    (hout : stdout σ = claim.abi.render (.node 1 [])) :
    ∃ x : ByteArray, claim.abi.parseBytes args = some x ∧
      Ix.Cert.Ep1.verifyEp1 x = true ∧
      CertiFri.Stark.verifyTensorMultiArity (prunedMmcs (baseHasherSep .v6Single))
        (prunedMmcs (ext3HasherSep .v6Single)) challenger3V6Single (v6SingleInit sys)
        sys.toCertiFri (claimsOf x) (proofOf x).toCertiFri = true
-- with T1.6's bound applied to the last conjunct's verifier, shallowly.
```

## 8. Trust, ledger entries and packaging

**Trusted** (Route D; Route L drops the set-theory items):
1. **The x86-64/Linux process model.**
   - `Process.Loaded`, `Step` and `Syscall`, with the new `read` row (G1).
   - The x86 table; ledger entries `x86-linux-exe-shell` and
     `x86-v0-local-semantics`.
2. **Lean's kernel with its three standard axioms.** It checks IxCC's and
   IxCK's theorems and §7.
3. **The executed checks.** The consumer runs `verifySound`, IxCK's
   acceptance of `E_bin` and `E_thm`, and G5's sub-reading check, as
   Lean-compiled code.
   - Lean's compiler and runtime are trusted *for those runs*. This is a
     ledger entry.
   - `verifySound` is kernel-reducible (`X:IxCC/IxCCCorrect/VerifySound.lean:197-200`),
     so a kernel or IxVM discharge can retire the entry later.
4. **ω inaccessible cardinals** (`OmegaInaccessibles`): only for the
   non-vacuity of "every model". This is IxCK's standing assumption
   (`X:docs/kernel.md`, "Assumptions").
5. **BLAKE3.**
   - As a random oracle: the soundness bound, through CertiFRI's sponge
     experiment.
   - Collision resistance: "the file I hold is the file the claim names",
     `Claim.Binds` (`Tiers.lean:16-23`).
6. **The pinned outer VK** (T1.7): its digest and how it is derived
   (`derive_fixed_root`). What the outer circuit proves about Ix's inner
   claim is outside this bridge.

**Not trusted:**
- IxCC's compiler: checked by replay.
- `ix compile`: `CompileCorrect` is proved, and only its syntactic half is
  cited.
- Rust, Plonky3 and multi-stark.
- Lean's compiler for the *verifier*. The binary is IxCC's; the
  Lean-compiled Track 1 verifier is not in this chain.

**Not needed:** `NatLib.Spec` and BigNat. They are not on EP1's path
(PLAN §0).

**Paper statement (Route D), draft:**
> If the consumer's checker accepts the EP1 binary `B` with claim `c`, and
> `B`, run on input bytes `x` under the x86-64/Linux model, exits with status
> 0 after writing `#1`, then in every model of the certified kernel's
> reading of the pinned environment `E_thm` (which contains the verifier,
> its refinement to CertiFRI's verifier, and CertiFRI's soundness theorem,
> all checked by the certified kernel), CertiFRI's model verifier accepts
> the proof and claim decoded from `x`. In those models, CertiFRI's theorem
> bounds by `ε(Q)` the probability that a `Q`-query adversary, with BLAKE3
> as a random oracle, produces an accepted input whose claim the outer
> circuit (pinned by its VK digest) does not satisfy.

**Release notes, draft:**
> The EP1 verifier binary is compiled by certified IxCC. A machine-checked
> theorem shows that whenever it accepts, CertiFRI's verifier accepts the
> same proof, and CertiFRI's soundness theorem bounds the error. Assumptions:
> the x86-64/Linux model, BLAKE3 as a random oracle and collision resistant,
> the pinned outer VK, and the standard set-theoretic assumption of the
> certified kernel. Lean's compiler and Rust are not trusted for the
> verifier.

These drafts are not to be published until G1–G6 and G10–G11 land.

## 9. P4 preparation: what P4 must expose for the bridge

For Route D:
1. **Keep the shapes.** Keep `Tier1`'s and `Agrees`' shapes. P4 changes
   `argTerms` (a `.bytes` arm yielding `byteArrayE`) and `Abi.parse`, but
   §7.1 must apply unchanged.
2. **Export argument membership.** For the byte argument term:
   `∀ M : Model V r.kenv, ∃ X T, Denotes … argTerm X ∧ Denotes … ⌜ByteArray⌝ T ∧ X ∈ˢ T`.
   This is `foValExt_denotes` (`RootCheckExt.lean:555`). G6 needs it.
3. **`Bool` result.** Bool is an enum root already. Make sure
   `groundShapePred` accepts `.enum [Bool.false, Bool.true]` by address.
4. **Key agreement.** `r.keyAt` of `Bool.true`'s address is the key `T`'s
   stored type uses. Both come from the same reader, so this is "same
   address, same table" (G5).

For Route L:

5. **Publish the SrcEval-level theorem** for byte roots (L1). Document the
   Src value the shell passes for a `ByteArray` argument (`enc`).

## 10. Open questions and decisions

1. **D5′: decided 2026-11-30 by the lead: Route D** (kernel meaning). Route L
   (Lean proposition through the SrcEval translator) is kept as a documented
   alternative only. PLAN D5's framing (Route M) is dominated by both.
2. **G7 (T1 team):** the root signature, and whether the VK is compiled in.
   Route D's `T` must be stated about exactly the binary's target.
3. **G4 spike outcome:** can IxCK check CertiFRI's proof closure (including
   the `decide` proofs of the numeric side conditions) within the host
   checker's budgets?
4. **Where §7.1 lands:**
   - `IxCCCorrect` (it needs only `IxCCCorrect.VerifySound`; the ledger
     update goes with it);
   - or a bridge package beside `Models/KernelBridge`, which G6 likely needs
     because it imports IxCK's `Denote` lemmas.
5. **ZK profile:** `T` must split on the envelope mode. The ZK branch needs
   L8's v6-zk verifier, its refinement, and full-STARK v6-zk soundness (D2).
