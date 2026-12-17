# R2-kernel-deep: is the judgment IxCK accepts the one the user means?

Tree: `/home/sam/repos/ix.audit-694` at `3772dda3b`. Static review only; nothing was built or run.
This builds on A2-ixck, A3-ixon and A4-compile.

Framing. `model_exists` only says that some set-theoretic model satisfies what was
accepted. It does not say that every accepted statement is provable in Lean. So
"IxCK accepted T" can differ from "Lean accepts T" in two ways. (i) The record means
something other than the Lean declaration. That is a question about the reader and the
compiler. (ii) The kernel is more permissive than Lean but still sound in the model.
IX-46 already discloses three conversion rules of type (ii). The main new result below
is of type (i), and it is a design property rather than a bug: anonymous content
addressing makes Lean's *generative* constants equal whenever their content is
α-equivalent, and the user docs never say so.

## Findings

### R2-kernel-deep-1: α-equal opaques, `partial` defs, inductives and axioms share one address, so Ix certifies statements Lean cannot prove; the docs describe the compiler map as an "injective name renaming"
- Severity: Medium. Tags: DOC-MISMATCH.
- Confidence: confirmed by reading, for the mechanism and for the documentation gap.
  The `partial def` instance depends on how Lean builds the opaque value of a
  `partial def` (`mkInhabitantFor`), which I took from my knowledge of Lean and did not
  re-read here.
- Locations:
  - `/home/sam/repos/ix.audit-694/IxCK/Kernel/Ixon/Reader.lean:37-55` and `:421-425`. A
    constant is keyed by the address its references use. One address gives one key.
  - `/home/sam/repos/ix.audit-694/Ix/CompileM.lean:806-824` and `:477-490`. Names are
    erased, and `internRef` deduplicates addresses, so `foo = bar` becomes
    `@Eq _ (ref 0) (ref 0)` once `foo` and `bar` compile to the same bytes.
  - `/home/sam/repos/ix.audit-694/Ix/Cert/CompileCorrect.lean:1-50` and `:420-440`. The
    compiler theorem is over *quotient Source* ("Lean with its alias fibers collapsed").
    It reaches nominal Lean only under `NominalQuotientAgreeAt`, and the comment says that
    hypothesis fails on "the deliberately aliased fixtures".
  - `/home/sam/repos/ix.audit-694/Ix/LeanIngress/NominalQuotient.lean:40-75`.
    `GroupIntraInjective` requires injectivity only *within* one mutual group. Two
    top-level declarations may alias.
  - Docs:
    - `/home/sam/repos/ix.audit-694/docs/claims.md:76` describes the compiler theorem as
      giving an "injective name renaming (`RenamesSource`)". It is injective on quotient
      Source, not on Lean names.
    - `docs/claims.md:197-199` (IX-46) says "That an accepted environment is the one a
      Lean source meant is the subject of the compiler theorem and of the address
      comparison."
    - `docs/claims.md:259` and `docs/cli.md:107-115` say to "audit the anonymous
      constant's body and type against your specification".
    - No user doc mentions alias fibers, α-collapse or quotient Source beyond the bare
      phrase "quotient-Source acceptance". I grepped `docs/*.md`,
      `IxCC/docs/release-0.5-claim.md` and `AGENTS.md`.
- What is wrong:
  - In Lean, `opaque`, `axiom` and `inductive` (including `structure` and `class`) are
    generative. Two such declarations with the same content are different constants.
    `foo = bar` for `opaque foo : Nat` and `opaque bar : Nat` is independent of Lean: it
    is neither provable nor refutable.
  - In Ix both compile to one record. IxCK and IxVM-C read both references as the same
    key `.id X`, so `foo = bar` holds by `Eq.refl`.
  - The sharpest case is a `partial def`. Lean's kernel sees it as a safe `opaque` whose
    value is an inhabitant of its type. The body is reachable only through
    `implemented_by f._unsafe_rec`.
    - So `partial def f (n : Nat) : Nat := 0` and `partial def g (n : Nat) : Nat := 1`
      become two opaques with identical type and identical inhabitant value, and hence
      one address.
    - Ix therefore proves `f = g`, and from it `f 0 = g 0`. That is false under the
      functions' intended (compiled) semantics, and Lean cannot prove it.
    - The opaque is safe, so it passes `claimableConsts` (`Ix/IxVM/ClaimSeeds.lean:161-174`
      drops only unsafe and partial *bodies* and inert users).
  - The same holds for `Bool` and a user `inductive Two | a | b` (`Bool = Two`,
    `HEq Bool.false Two.a`), for two same-shaped structures, and for two user axioms with
    the same type (`a = b`). User axioms already need `--allow-axioms`.
- Scenario ("prove my spec"):
  1. The relying party writes the spec in Lean, `def Spec : Prop := ∀ n, f n = g n`, with
     `f` and `g` two `partial def`s of the same type.
  2. They self-compile it and obtain `Spec`'s address S.
  3. They ask a prover for a theorem whose stored type is `ref S`. That is the "audit the
     anonymous constant's type against your specification" route.
  4. The prover hand-writes the anonymous record `theorem t : Spec := fun n => rfl`. Lean
     would reject it, but it is an Ixon record, not Lean source.
  5. IxCK and IxVM-C accept it: `Spec` unfolds to `∀ n, X n = X n`.
  6. The relying party concludes that `Spec` holds, which no Lean proof could give them.

  This does not affect the plain self-compile route. There the user's Lean has already
  checked the proof, and the theorem's address includes that proof.
- What I checked to refute it:
  - I looked for any check that refuses a statement whose references collapse distinct
    Lean names. There is none. `GroupIntraInjective` is per group. `RenamesSource` and
    `ReadingCovers` explicitly map a dropped alias name to its representative
    (`CompileCorrect.lean:86-99`).
  - Consistency is not at stake. Identifying α-equal generative constants is consistent:
    the set model interprets them structurally.
  - The ZK route is already weak for a different reason (A3-ixon-2: Reveal digests do not
    bind the `refs` table). This finding stands on its own for routes that download the
    record.
- Suggested fix:
  - Document alias fibers in `claims.md` §2/§3. Replace "injective name renaming" with
    "injective on alias fibers".
  - Have `ix env addr` / `ix compile` warn when a name the user asks about shares its
    address with another name (the `.meta` reader already builds the fiber,
    `Reader.lean:1441-1447`).
  - Alternatively, salt generative records (opaque, axiom, inductive) with their name hash
    when the user asks for nominal semantics.

### R2-kernel-deep-2: IxVM-C's block conversion is a second, independent Ixon reader. I found no type or value divergence, but it differs from the host reader in four places, and no theorem relates the two
- Severity: Info. This widens the description of disclosed IX-19.
- Confidence: confirmed for the differences listed. Coverage is partial; see Coverage.
- Locations:
  - Circuit:
    - `/home/sam/repos/ix.audit-694/IxCCAiur/IxCCAiur/IxVM/ClaimVerify.lean:4378-4460`
      (`convertMutsIndBlockCircuit`)
    - `:4487-4535` (`convertMutsDefnBlockCircuit`)
    - `:3035-3098` (`convertWCtorsCircuit`, `convertWRecRules`, `convertWRec`)
    - `:3375-3400` (`synthRecIfMissing`)
    - `IxCCAiur/IxCCAiur/IxVM/IxonWire.lean:5369-5447` (`wSingletonToDeclPreWith`)
  - Host: `/home/sam/repos/ix.audit-694/IxCK/Kernel/Ixon/Reader.lean:1852-2132`.
- Differences:
  1. **Member order.** The host orders an inductive block's types in motive order, derived
     from the recursor types (`buildIndex`, `:371-412`). The circuit uses `ms` order.
  2. **Parameter count and safety.** The host takes `numParams` from the first type and
     declines when members disagree (`:1999-2001`). The circuit takes the first
     `ms` inductive's `params` without an agreement check. The kernel's `indParamsOk`
     (`IxCK/Kernel/Env.lean:620-628`) and the generated-recursor comparison then decide.
     The circuit applies the safety policy in its collectors (`wConstIsUnsafe` at
     `ClaimVerify.lean:5971, 6751, 7316, 9944`), not in the converter.
  3. **Missing recursor.** For a one-type block with no recursor in the loaded
     environment, the circuit *synthesizes* a recursor (`synthRecIfMissing`). The host
     declines (`unindexedShape`, `:1830-1840`).
  4. **Recursors stored in the block.** The circuit pairs a recursor stored inside the
     inductive `muts` with the whole block's constructor list (`ctorKeys`). The host uses
     the major's own constructors (`readRecursor`, `:1865-1873`). For a nested block whose
     auxiliary recursor's rule count equals the block's constructor count, the circuit
     would give those rules the wrong constructor keys.
     - This is unreachable on an accept. The circuit fails closed for modeled blocks that
       carry in-block recursors (`mutsHasRecr ms → none`, `:4419`).
     - A non-modeled block is installed by the native route, which compares the rules
       with the generated ones.
  - Mutual definitions are emitted in `ms` order, with no `defOrder`. A forward `recur`
    then fails to resolve, which fails closed.
- Why this is Info:
  - Each difference either fails closed or is decided by the shared kernel, so none
    changes the type or value of an accepted member. I could not construct an input where
    the circuit installs a member whose type differs from the host's reading.
  - Since the claim binds only addresses, a reading divergence would matter only if both
    readers accepted with different meanings.
- Suggested fix: state a refinement lemma `convertMuts*BlockCircuit ⊑ Reader.readRecord`,
  or at least differential-test the two readers on Init+Std blocks.

### R2-kernel-deep-3: `wSingletonToDeclPreWith` remaps the universe table under `remapLarge` even when it does not remap the level-parameter list
- Severity: Info (no exploit found).
- Confidence: confirmed as an inconsistency. Whether any input exercises it is speculative.
- Location: `/home/sam/repos/ix.audit-694/IxCCAiur/IxCCAiur/IxVM/IxonWire.lean:5377-5392`.
  - `univsTree` uses `mapWUnivsLargeIxon` whenever `remapLarge`.
  - `lps` is remapped only when `remapLarge && d.lvls == indLvls + 1`.
  - For axiom and quotient records, `lps` is never remapped, but the remapped `univsTree`
    still applies.
- What is wrong:
  - Take a record at a channel-7 model address with `remapLarge = true` and
    `lvls ≠ indLvls + 1`. Its body's universe variables are shifted (`0 ↦ indLvls`,
    `k+1 ↦ k`) while its declared parameters stay `[0..lvls-1]`.
  - The checked declaration then differs from the stored one. For example, with
    `lvls = 2` and `indLvls = 0`, the two parameters collapse into one.
  - Positional instantiation at reference sites no longer matches the record.
- Why I believe it is not exploitable: `remapLarge` is set only on recursor-model and
  iota-theorem slots (`ClaimVerify.lean:4076-4095`). The modeled install then requires
  those artifacts' level parameters to equal the recursor's
  (`IxCK/Kernel/Inductives/Modeled.lean:79-80`, `cvt.levelParams = lps`), which forces
  `lvls = indLvls + 1`. The model theorem covers consistency in any case.
- Suggested fix: gate the `univsTree` remap on the same condition as `lps`.

### R2-kernel-deep-4: Reader fields that are neither validated nor used make addresses malleable, and the spec digest does not identify the kernel
- Severity: Info.
- Confidence: confirmed.
- Locations:
  - `/home/sam/repos/ix.audit-694/IxCK/Kernel/Ixon/Reader.lean:1852-1875` and
    `:2005-2009`.
  - `/home/sam/repos/ix.audit-694/Ix/SpecDigest.lean:1-80`.
  - `/home/sam/repos/ix.audit-694/IxCK/Kernel/CoreDefs.lean:733-800`.
- Unvalidated reader fields:
  - The host reader never checks `Inductive.indices` (by design, `Env.lean:612-616`).
  - It ignores `Recursor.lvls` unless it equals `block lvls + 1`. The recursor is
    installed with `recLps large blockLps`, whatever `r.lvls` says.
  - It ignores `Definition.asserts`, constructor `fieldModes` and the binder section.
  - Consequence: one meaning has several canonical encodings. That is harmless, because
    a reference names one address and the user compares against their own compile.
- The spec digest:
  - It commits to the role specifications, names, inertness, quotient kinds, native-op
    table and validation schedule.
  - It does not commit to kernel-code constants the checker enforces independently, such
    as `natOpEquations`, `divModCertStmts` and the `stdAxiomOk` pins.
  - So two kernel releases with the same specifications share a spec digest. A claim
    digest names no kernel version.
  - This is acceptable because every release's fold has its own model theorem, and the
    circuit is pinned by its verifying key.
  - The "Specification version 5" comments versus `specVersion = 4`
    (`IxCK/Kernel/Audit/Roots.lean:735-959`) are comment drift, already reported in
    A4-compile-3.

## Boundary assumptions

- **Compiler (A4 / IxCC):**
  - The compiler emits `recur j` with `j` = position in the `muts` payload
    (`Ix/Mutual.lean:84-92`; constructor entries land at indices ≥ `members.length`, which
    the reader refuses, so it fails closed).
  - It emits recursor rules in the major inductive's constructor order. The reader
    assigns rule constructors positionally (`Reader.lean:1871-1873`).
  - It stores `canonUniv` levels. Value preservation is proved
    (`Ix/CompileCert/CanonUnivEmit.lean:1098`, `canonUniv_eval`). The module docstring
    `Ix/IxonUniv.lean:33-35`, "Verify-layer proofs are deferred", is stale.
- **IxCC / Aiur compilation (A6 / A7):** the circuit's semantic theorems are about the
  Lean definition `IxCCAiur.IxVM.verify` (`verify_check_no_False_runHashed_anyAdvice`,
  `AxiomsTreeSemantics.lean:2369`). They quantify over all `VerifyParams`, including
  channels 3, 7 and 8. Their transfer to the compiled circuit is IxCC's.
- **Aggregation (A10 / A11):**
  - Assumed constants are installed from `parseWConstantAssumedWithRefs` (value skipped)
    as typing-only entries. Soundness then rests on the assumption tree being discharged.
  - For channel-7 advice with an empty `asmSet` there is no address-closure check
    (`ClaimVerify.lean:9971-10003`). Model addresses are renamed onto `auxKey _ .model`
    keys (`insertSimpleModels` and following, `:4063-4130`), guarded only by
    `noRoleBoundInModelKeysCV`. The renaming is consistent: the record installs under the
    same key that references read. I found no meaning change, but this is a large
    prover-controlled surface.

## Verified sound (read end to end)

1. **Reader reference functions unchanged by the perf commits.** Lines 1-2315 of
   `IxCK/Kernel/Ixon/Reader.lean` (`convExpr`, `readRecord`, `readInductive`,
   `readRecursor`, `lowerInductiveDecls`, `lowerTwin`, `buildIndex`, the keys) are
   byte-identical between `201c708d2^` and HEAD (diff). Every change in 201c708d2 and
   5c16459fa is a fast path behind a proved `@[csimp]`: `readRecord_eq_fast`,
   `readRecords_eq_fast`, `convExpr_eq_fast`, `MemberReader.mk'_eq_fast`,
   `natural_eq_fast` and the `InternCache` equalities. "Defer Phase B theorem bodies" is
   in `Ix/KernelCheck`, not the certified path (A2).
2. **Expression decoding.**
   - Out-of-scope `var` reaches the kernel as a loose `bvar`. `checkConstantVal`
     (`CheckerBase.lean:153-175`), the value checks and the twin-rule check
     (`TwinInstall.lean:147`) reject `!looseBVarsBounded 0`.
   - An out-of-range universe variable becomes `.param i` and fails
     `allLevelParamsDefined`. An out-of-range `univs`, `refs` or `sharing` index, or a
     forward or self share, is `malformed`.
   - Sharing is substituted syntactically, with no bvar shifting, which is correct for
     Ixon's use-site sharing.
   - Literal blobs must be canonical naturals or valid UTF-8.
   - A `ref` to a blob address fails `resolve`, so it is `malformed`.
   - `letE nonDep` is passed through and ignored by the core (no `nonDep` in `Cached/CoreC`
     or `Core`), as in Lean.
3. **Projections and keys.**
   - `iPrj`/`cPrj`/`rPrj`/`dPrj` need empty tables, an existing `ms[idx]` of the right
     kind, and `ctor.cidx == p.cidx` (`resolveSource`, `:191-217`).
   - A member's key is its projection record's address.
   - A non-canonical twin of a projection gets a different key that is installed nowhere,
     so the reference is unresolved and the check fails closed. The same holds in the
     circuit, which keys members by the canonical projection address it hashes
     (`mutMemberProjAddrCircuit`).
4. **Inductive fields.**
   - `numParams`: checked (`indParamsOk`), and members must agree.
   - Constructor `params`: checked. `fields` = Π-telescope length minus params: checked.
     `cidx` = position: checked.
   - Recursor `params`/`motives`/`minors`/`k` and `indices` (against the motive's
     telescope): checked for non-nested blocks. `k` must be false for nested blocks.
   - `isRec` and `isReflexive`: recomputed from the constructors.
   - `isUnsafe` on an inductive, constructor, recursor or axiom: declined.
   - For nested blocks, the recursor counts (hence `majorIdx`/`rulePrefix`) are
     unvalidated by the reader but pinned by the modeled install's iota-theorem shape
     checks (`Modeled.lean:79-120`).
5. **Recursor rules.** These are taken from the record and then tied to the inductive on
   every route:
   - native: generated and compared (`NativeParts.lean:41-56`);
   - modeled: per-rule `_model.iota_j` theorems with head, arity, prefix, major and index
     checks (`Modeled.lean:60-120`);
   - twins: against the stored canonical recursor by `wrapRelOk`, with constructor and
     field-count equality (`TwinInstall.lean:142-180`).
   A twin is keyed by its own address and cannot change the canonical recursor.
6. **Definitions.**
   - A safe definition block that references itself is refused, because the reference is
     unresolved during its own check (`defOrder`, `:1608-1625`), as Lean has no safe
     mutual definitions.
   - `unsafe` or `partial` definitions and `unsafe` opaques decline. A `partial` opaque is
     accepted, as in Lean.
   - Theorems are never unfolded and their type must be a `Prop` (A2).
   - Opaques are stored as axioms. The projection rewrite applies only to owners of
     modeled structures and is kernel-checked.
7. **Hints and annotations.**
   - Host `anonHints` and channel-3 hints are quantified over by the `checkBytesWith`
     theorems (A2) and the `_anyAdvice` theorem.
   - The host reader ignores the record's PropWhen binder data (`pw := never`) and the
     annotation pass recomputes it.
   - The circuit's pre-annotations are covered by `checkDeclsSilentPre_strongModel`
     (`IxCK/Kernel/Audit/SilentAudit.lean:35-40`). It quantifies over every
     `ds : List (Declaration md × Bool)`, so over every binder `pw` and every
     `preAnnotated` flag. Fuel and evidence are implicit and universally quantified.
   - Channel 8 can only skip constants already in the authenticated `asmSet`
     (`shouldSkipAssumedCircuit`, `ClaimVerify.lean:9331-9337`). Skipping a needed
     constant fails closed.
8. **Codec malleability (task 5).**
   - Every address the circuit loads is re-hashed.
   - A leaf's dependencies are exactly the addresses written in its own refs bytes, and
     the root's DAG is fixed by its hash chain. A host-built canonical root therefore
     cannot reach a non-canonical twin.
   - The only prover-chosen records are channel-7 advice and evidence. They are
     kernel-checked, and their renaming onto `.aux` keys is consistent.
   - I found no host/circuit address split.
9. **Tiers and prelude (task 4).**
   - On the default whole-run `ixck` path, nothing is accepted with less than the
     certified fold (A2).
   - Basis blocks (`Nat`, `Eq`, `PUnit`, `Empty`, `False`, `Quot`) are recognised up to
     `canon` and installed as `basisDecl`. Their install is part of the proved fold, so
     prelude validity needs no CI re-check.
   - Tier records (unsafe and partial bodies) are typed-only and fenced (A2-ixck-1).
   - The circuit's pinned-block recognisers (`isCanonicalBasisMutsBlockCircuit`,
     `basisRecFallback?`) go through the same `basisDecl` install.
10. **Kernel features compared with Lean.**
    - Theorem types must be propositions. Universe parameters are positional, so there are
      no duplicate-name issues. A duplicate key or record address is rejected.
    - Projections out of `Prop` structures are guarded (`ProjTable.guards`,
      `Env.lean:416-423`). Literal support is gated on bound `String.ofList`.
    - `Nat` operations are accelerated only under role keys whose stored definitions pass
      `certifyNatEqs` and their evidence.
    - Positivity: the native route mirrors `check_positivity`, and nested or reflexive
      cases go to the modeled route, whose acceptance implies a model.
    - The only places IxCK is wider than Lean that I could locate are the three disclosed
      in IX-46 plus `eta/iPos`. Each is model-sound, and none decides a statement that is
      independent of Lean except through R2-kernel-deep-1.

## Coverage

- **Read in depth:**
  - `IxCK/Kernel/Ixon/Reader.lean`, lines 1-1030 and 1376-2363 (every reference
    function), and the diff of the perf commits.
  - `Env.lean` 400-640 (declarations, `indParamsOk`).
  - `Cached/ParsedC.lean` (`checkDeclC`, all arms).
  - `Inductives/TwinInstall.lean`, `TwinDiscovery.lean`, `WrapCheck.lean`.
  - `NativeParts.lean` header and positivity, `Modeled.lean` 1-120, `CheckerBase.lean`
    120-175.
  - `Audit/SilentAudit.lean`, `Ix/SpecDigest.lean` header and encoder.
  - `Ix/CompileM.lean` expression emission and the mutual-context builders,
    `Ix/Mutual.lean`.
  - `Ix/IxonUniv.lean` canonicaliser, `Ix/Cert/CompileCorrect.lean` 1-140 and 420-440,
    `Ix/LeanIngress/NominalQuotient.lean` header.
  - In IxVM-C: `wSingletonToDeclPreWith`, `convertMutsIndBlockCircuit`,
    `convertMutsDefnBlockCircuit`, `convertWCtors*`, `convertWRec*`, `synthRecIfMissing`,
    `loadModelAdviceCircuit`, `insert*Models`, `constHintTagCircuit` and
    `shouldSkipAssumedCircuit`.
- **Skimmed:**
  - `Cached/Policy.lean` header, `StdAxioms` and `DeclCheck` (`stdAxiomOk`), `CoreDefs`
    (`natOp*`), `NativeInstall`.
  - `ClaimSeeds`, `docs/claims.md` 160-240.
- **Not reached:**
  - The proofs themselves (relied on statements plus axiom guards).
  - `Frontend/InModel/*` (the host modeller).
  - `Shape.lean` (recursor analysis).
  - `StructInstall*`, `SumInstall*`, `NativeInstall` bodies.
  - `Cached/CoreC.lean` (whnf, defeq, literal folding: `Nat.sub` truncation,
    division/modulo by zero, `pow`, shifts, the string literal ↔ `String.ofList`
    expansion). I relied on the model theorem rather than on a hand comparison with Lean.
  - The circuit's `buildAssumed*Cis`, `verifyModelWitnessesCircuit`,
    `wExprToKernelExprTreeFuel` body, the bottom-up binder-annotation code, and
    `MutualMemberSemantics.lean`.
  - `RoleData.lean` / `Prelude.lean` (generated).
