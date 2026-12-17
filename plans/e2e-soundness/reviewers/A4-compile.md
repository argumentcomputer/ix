# A4-compile: Ix elaboration and Lean-to-Ixon compilation

Tree: `/home/sam/repos/ix.audit-694` at `3772dda3b`. Static review only. Nothing was built or run.

## Summary

I found no path by which `ix compile` or `ix elab` makes a verifier accept a false typing
statement. Every claim names an anonymous content address, and IxCK or IxVM re-checks the record
stored there. The compiler and frontend therefore only affect one question: does the address mean
the Lean (or `.ix`) declaration the user believes it means? On that question:

- The shipped `ix compile` really does run the function the theorem is about. The parallel
  executor returns `{r // r = Ix.Cert.compileReport env}`.
- The theorem's other premises are never established on the CLI path.
- The bytes written are not `compileReport`'s output. They are `finalize`d, optionally stripped,
  and may have §7 appended.
- The docs say three times that no shipped verifier uses a frontend circuit or accepts an
  elaboration STARK. In fact `ix verify` does both.

## Findings

### A4-compile-1: `ix verify` accepts elaboration (frontend-circuit) STARKs, contrary to three doc statements

- **Severity:** Low. Tag: DOC-MISMATCH.
- **Confidence:** confirmed.
- **Locations:**
  - `/home/sam/repos/ix.audit-694/Ix/Cli/VerifyCmd.lean:156-176` (`verifyStandaloneElabInputs`)
  - `/home/sam/repos/ix.audit-694/Ix/Cli/VerifyCmd.lean:178-206` (`verifyPairedElabProof`)
  - `/home/sam/repos/ix.audit-694/Ix/Cli/VerifyCmd.lean:271-305` (dispatch; `reportPairedElab`)
  - `/home/sam/repos/ix.audit-694/Ix/Cli/FormalAiur.lean:3343-3380` (`verifyElabProofWrapper`)
  - `/home/sam/repos/ix.audit-694/Ix/Cli/ClaimPolicy.lean:289-295` and `:649-660`
  - Pinned frontend keys: `/home/sam/repos/ix.audit-694/tools/formal-aiur.keys:26-33`
- **What the docs say:**
  - `docs/claims.md:66`: "No shipped verifier accepts an elaboration STARK, and `ix verify`
    reserves that tag."
  - `docs/security.md:117`: "No shipped verifier uses a frontend circuit for `ElabClaim`".
  - `docs/security.md:134` and `docs/claims.md:78`: "no shipped verifier uses a frontend circuit".
- **What the code does:**
  - When every input is an `ElabClaim` proof, `ix verify` dispatches to
    `verifyStandaloneElabInputs`. That path verifies the STARK against the pinned frontend circuit
    (`frontend-parse`, `frontend-elab-stx`, `frontend-elab`, `frontend-ixon-lite`), admits the claim
    under `--allow-elab-claim`, and prints `ok: frontend proof … verifies elab claim …`.
  - `--elab-proof <p>` verifies the elaboration STARK next to a `check`/`checkEnv` proof. It then
    links `ec.outputAddr` to the typing claim's root or constant and prints
    `ok: paired elab proof … links source … -> output …`.
  - The paired path never calls `ClaimPolicy.admit` on the `.elab` claim, only
    `ClaimPolicy.statement`. So it is reachable without `--allow-elab-claim`.
  - The frontend theorems' hypothesis `CertifiedFrontendLinked` is never constructed (the docs
    disclose this). The CLI does print `theorem: none` for this route.
- **Scenario:** a consumer reads the docs and assumes any proof that `ix verify` accepts is a
  typing or binding proof. Separately, a verifier operator sees "ok: paired elab proof links
  source S -> output R" and treats it as end-to-end source binding. In fact it rests on the
  frontend circuits alone, whose linking hypotheses are not instantiated. No false typing claim is
  accepted. The typing proof is still admitted under the normal policy.
- **Refutation tried:**
  - I looked for a build flag or legacy gate that removes these paths. There is none: both are
    reached from `runVerifyCore`.
  - I checked whether `ClaimPolicy` refuses `.elab` outright. It does not; it only requires the
    flag on the standalone path.
- **Fix direction:** either correct the three doc statements, or remove/gate both elaboration
  paths. If they stay, put the paired path behind `--allow-elab-claim` too.

### A4-compile-2: `CompileCorrect`'s premises are not established on the shipped `ix compile` path, and the written bytes are not the theorem's subject

- **Severity:** Low. Tags: DOC-MISMATCH (partly DISCLOSED).
- **Confidence:** confirmed.
- **Locations:**
  - Theorem statement: `/home/sam/repos/ix.audit-694/Ix/Cert/CompileCorrect.lean:284-295`
    (`CompileCorrect`), `:211-219` (`artifactCheck`), `:242-246` (`compileChecked`), `:400-418`
    (`CompileCorrect.checked`)
  - CLI: `/home/sam/repos/ix.audit-694/Ix/Cli/CompileCmd.lean:297-337`
  - `/home/sam/repos/ix.audit-694/Ix/CompileCertified.lean:204-275` and `:416-495`
  - The only executors of the missing checks:
    `/home/sam/repos/ix.audit-694/Tests/Ix/Cert/ExecutedChecks.lean:48-69`
- **What is wrong.** `CompileCorrect` assumes five things beyond the compile itself:
  - `SourceAcceptsQ …`, the executed form being `Ix.LeanIngress.checkSourceCollapsedBundledAt`;
  - `PublishedRolesBound`;
  - `PublishedAgree`;
  - `EvidenceCheck.EvidenceAgrees`;
  - `RoleClosure.RoleEvidenceChecks`.

  `compileChecked` / `artifactCheck` is the wired form of the middle three. Outside `Ix/Cert`,
  only `Tests/Ix/Cert/ExecutedChecks.lean` calls `compileChecked`, `artifactCheck`,
  `evidenceCheck` or `checkSourceCollapsedBundledAt`. That test runs on fixture roots in the
  `cert-statement` suite. Here is what the CLI covers:
  - It runs `compileReport` through `ReadyCompile.reportIO`. This part is sound; see Verified
    sound.
  - `Ix.RoleBinding.sourceAddresses` refuses duplicate ingress spellings, which is stronger than
    `PublishedAgree`.
  - `unboundPublishedRole` amounts to `PublishedRolesBound`, but it runs only when `binderData` is
    inline and `defaultRoles` is set. Those are the defaults.
  - It never runs `SourceAcceptsQ` or `EvidenceAgrees`.

  The bytes written are also not `compileReport`'s output. They are
  `serEnv (strip (finalize backend … (compileReport env).1))`, plus the §7 section appended at
  `CompileCmd.lean:331`. `--anon` strips names and comms after finalization.

  `docs/claims.md:318` discloses that finalize is outside the theorem. But the one-line claim at
  `docs/claims.md:76` ("quotient-Source acceptance and clean compile imply …") leaves out the
  artifact and evidence premises. And no CLI command decides `SourceAcceptsQ` for a user's file.
- **Scenario.** This is not a typing-soundness break, because IxCK re-checks the `.ixe`. It
  limits the assurance behind the documented 5-step self-compile workflow (`docs/claims.md:269-289`):
  that `ix env addr MyModule.myTheorem` is the user's statement. That assurance is a theorem only
  for artifacts on which `SourceAcceptsQ` and `EvidenceAgrees` were also decided. For CLI output,
  nobody decides them.
- **Refutation tried.** I grepped every `.lean` outside `Ix/Cert/**` for `artifactCheck`,
  `compileChecked`, `checkSourceCollapsedBundledAt`, `evidenceCheck` and `roleEvidenceCheck`. The
  only hits are tests, a benchmark docstring and the `LeanIngress` definitions. I also read
  `finalize` and `checkFinalized`. They check that original addresses and hints are preserved and
  that the role binding is consistent. They do not check the quotient-Source premise or the
  evidence-bundle premise.
- **Fix direction.** Either add an opt-in `ix compile --certify` that runs `compileChecked` and
  `checkSourceCollapsedBundledAt` on the selected roots, or state in `docs/claims.md:76` that CLI
  output is outside the theorem's premises.

### A4-compile-3: Rust role-spec generator is dead code, and its "check" is not wired; spec-version comment drift

- **Severity:** Info.
- **Confidence:** confirmed.
- **Locations:**
  - `/home/sam/repos/ix.audit-694/Scripts/RustRoleSpecs.lean:7-12`
  - `/home/sam/repos/ix.audit-694/Ix/RoleBinding/RustSpecGen.lean:89-93` (the header says
    "Run Scripts/RustRoleSpecs.lean to regenerate or check this file")
  - `/home/sam/repos/ix.audit-694/IxCK/Kernel/Roles.lean:1088` (`specVersion = 4`) against
    `/home/sam/repos/ix.audit-694/IxCK/Kernel/Audit/Roots.lean:735,777,828,917,959`
    ("Specification version 5")
- **What is wrong:**
  - `crates/` has no `SpecGroup`, no `fn specification(role…)` and no `required_role`. The rendered
    Rust is consumed nowhere.
  - `--check` compares only `Tests/Fixtures/role-binding-v2/spec-shape.tsv`, never the rendered
    source. No workflow runs it; that path appears only as a path filter at `nix.yml:95`.
  - The Lean-side rendering (`IxVM_A/IxVM_A/Source/KernelRoleSpec.lean`) is properly gated:
    `ix dev codegen --check` runs inside `Scripts/CheckFormal.lean:832-834`, which CI runs at
    `.github/workflows/ci.yml:1681-1694`.
  - The "version 5" comments in `Audit/Roots.lean` disagree with `specVersion = 4` and with the
    rendered `spec_version() = 4`.
- **Fix direction:** delete the Rust generator or give it a consumer and a CI check. Fix the
  comments.

### A4-compile-4: Unauthenticated compile outputs (§7 circuit metadata, sidecars); no trusted consumer found

- **Severity:** Info (boundary for A5).
- **Confidence:** plausible (consumers outside my scope were not read in depth).
- **Locations:**
  - `/home/sam/repos/ix.audit-694/Ix/Cli/CompileCmd.lean:323-372` (§7 appended after
    serialization; `.equations.json`, circuit-schedule and guesses JSON)
  - `/home/sam/repos/ix.audit-694/Ix/Ixon.lean:3214-3234` ("optional unhashed §7")
- **Finding.** All of these are outside every hash and every claim. In Lean, `deEnvWithCircuitMeta`
  is used only by tests. `IxCC.Compile.compile` derives its unfolding hints from the environment
  ("the unfolding hints a sidecar used to supply are derived inside", `IxCC/IxCC/Compile.lean:22-27`).
  So no trusted consumer is visible.
- **For A5:** confirm that no `ixcc` CLI path (non-`--no-opt`, multi-root) takes the
  definition→equation association from the sidecar without re-deriving it.

### A4-compile-5: Certificate source olean is resolved from CWD-relative directories

- **Severity:** Info.
- **Confidence:** confirmed (the behaviour). The impact is bounded.
- **Location:** `/home/sam/repos/ix.audit-694/Ix/RoleBinding/Compile.lean:726-770`.
- **What it does.** `nativeCertSource` prepends `.lake/kernel/lib/lean`, `../.lake/…` and
  `../../.lake/…` to the olean search path. It then imports `IxCK.Kernel.PinGen.Certs` from
  whatever is there. Those certificate theorems are compiled into the artifact's role evidence.
- **Impact.** A hostile working directory can substitute that module. The resulting
  evidence/binding still has to pass kernel admission downstream. A full-table binding must also
  equal the default table address (`CompileCertified.lean:463-473`). So the worst case should be a
  refused or non-default binding.
- **Fix direction:** resolve the certificate module relative to the binary or toolchain, not the
  CWD.

### A4-compile-6: Frontend oracle and seeded axioms are recognised only generically; `--allow-axioms` cannot tell `∀ p, p` from the prelude

- **Severity:** Info. Tags: DISCLOSED in part.
- **Confidence:** confirmed.
- **Locations:**
  - `/home/sam/repos/ix.audit-694/Ix/Frontend/Elab/Tactic.lean:110-190` (on-demand seeding of
    `propext`, `Classical.em` and `Nat.*_trans` as axioms), `:192-235`, `:2522-2536`, `:2690-2703`
  - `/home/sam/repos/ix.audit-694/Ix/Cli/ElabCmd.lean:274-345`
- **What I verified:**
  - Default `ix elab` never adds `_Ix.decideCert`. The decision procedures close a goal with it
    only if `decisionOracleEnabled` holds, which checks name, empty levels, safe, and exact type.
    Otherwise the goal is an error.
  - `--decide-oracle` refuses `--lite`, `--with-syntax`, `--with-exports`, `--claim-out`, `--kind`
    and `--verify-claim`.
- **Gaps (none is a soundness break):**
  - A source that declares `axiom _Ix.decideCert : ∀ (p : Prop), p` gets oracle behaviour in
    default mode, and an `ElabClaim` is still emitted. This is documented at `Tactic.lean:205`.
  - Downstream the oracle is just a user axiom, refused by address-generic user-axiom policy
    (`IxCK/Kernel/Admission.lean:119-147`, `ClaimPolicy.lean:328-330`). No name-based or
    type-based recognition exists anywhere.
  - Every prelude-seeded `ix elab` environment already carries `Char` plus 19 axioms. So any
    typing claim derived from it needs `--allow-axioms`. The claim then binds only the
    `AssumptionTree` root, and an inconsistent axiom is indistinguishable from the benign
    primitives without manual leaf audit.
  - `docs/quickstart.md:40-48` lists the prelude primitives and "order relations and `Decidable`
    instances". It does not list the tactic-seeded `propext` (over the elaborator's own `Iff`/`Eq`),
    `Classical.em` or `Nat.le_trans`-style axioms. `kernelNotes` does print them at run time.

## Boundary assumptions (for cross-checking)

1. **IxCK/IxVM re-check every record.** The compiler's recursor records, inductive flags,
   `safety` and `kind` bytes are not trusted: the kernel regenerates or validates them. Unsafe and
   partial records stay outside the logic (`claimableConsts`, `Ix/IxVM/ClaimSeeds.lean:161-173`).
   Compile correctness only matters for intent.
2. **The kernels are sound for arbitrary §3 reducibility hints.** §3 hints (`Ixon.Env.anonHints`)
   are outside record hashes and outside claim roots.
3. **Binder data (`pw`) is validated by kernel rules, not trusted.** The compiler hashes the
   annotator's output, which comes from a lenient IxCK install, into each record. Its correctness
   relies on the kernel's `pwEqFO` checks (`IxCK/Kernel/Checker/CoreFinal.lean:1339-1373,
   1589-1602, 1739-1766`) and on IxVM validating it the same way (`Ix/IxVM/PwHints.lean:11-20`).
   This is for the kernel/IxVM reviewers.
4. **Role-table selection is stopped by claim policy, not the compiler.**
   `Ix.RoleBinding.Compile.finalize` emits untrusted binding/evidence bytes
   (`Ix/RoleBinding/Compile.lean:11-15`). A custom or partial table produced by a `--consts`,
   `--local` or `--module` compile is refused by `ClaimPolicy.refusal` unless there is a binding
   proof or `--allow-custom-binding` (`Ix/Cli/ClaimPolicy.lean:318-327`). Kernel admission must
   check evidence against `Role.spec`.
5. **Annotations (A5 owns the consumer side).** Modes and DefAsserts are hashed into records
   (`Ix/Compile/SourceContract/Transport.lean:23-110`); theorems are stripped of modes. They are
   checked as follows:
   - binder, let and field modes by `IxCK.Resource.check`, at the producer (`Ix/ModeCheck.lean`)
     and again at the consumer (`IxCC/IxCC/Compile.lean:201`, `defaultModeCheck`);
   - DefAsserts (`no_rc`, `no_alloc`, `bounded_stack`, `in_place`, `unboxed`) only by IxCC's
     `checkFunAsserts`. `Ix.ModeCheck` checks placement only (`Ix/ModeCheck.lean:16-22`).

   IxCC selects the zero-RC format from modes (`IxCC/IxCC/Own/Plain/Check.lean:375-760`). The
   Resource checker's `ModeSafe` is about the reference evaluator `runR`, not machine code
   (`IxCK/Resource.lean:40-45`). A5 should confirm the zero-RC (immortal) backend's memory safety
   does not depend on the modes being true. `let @[borrow]` and result `@[borrowed]` have no
   checker of their own (`IxCC/docs/annotations.md` table).
6. **Admission hash.** `Address.admissionHash` is `implemented_by Address.blake3` (Rust); this is
   disclosed (`Ix/Address/Admission.lean`). Theorems treat the Rust hasher as opaque.

## Verified sound

- **The CLI runs the certified compiler.** `ix compile` calls `compileAndFinalize` →
  `compileCertified` → `ReadyCompile.reportIO`. That returns
  `{ r // r = Ix.Cert.compileReport env }`, built from `driverIO`'s
  `{ r // r = compileEnvFold … }`, `driver_decomposition` and `report_decomposition`
  (`Ix/Compile/ReadyCompile.lean:56-139`).
  - The `@[csimp]` replacements in the core are proved equalities: `validate_eq_par`,
    `checkReport_eq_par`, `compileReport_eq_shared`, `groundSplit_eq_lazy`, `assembleEnv_eq_par`,
    `waveTasks_eq_projected`, `collectExprTables_eq_worklist`, `preseedExprTables_eq_worklist`.
  - I found no `implemented_by`, `@[extern]` or `unsafe` in `Ix/Compile/Ready*`, `Worker*`,
    `CompileDriver`, `CompileM`, `Cert/Compile` or `Sharing`, apart from pointer-equality memo
    keys confirmed by `withPtrEq`.
  - `compileCorrect` carries `#print axioms` guards for the standard three only
    (`Ix/Cert/CompileCorrectProof.lean:42-64`).
- **Canonicalisation.** `canonInput` joins `canonChunk` slices in order;
  `Ix.Cert.Canon.canonChunkCorrect` is cited. I did not re-derive it.
- **Fail-closed accounting.**
  - An ungrounded or failed constant propagates to its dependents. `checkReport` enforces
    "published xor failed" for every input (`Ix/Cert/Compile.lean:2570-2615`).
  - The CLI refuses to write on any failure unless `--allow-partial` is passed
    (`CompileCmd.lean:378-397`). Even then, a dependent of a dropped constant is itself dropped, or
    the kernel finds its reference missing. No dependency can be silently axiomatised.
- **finalize preserves the original artifact.** It cannot move an original published address or
  hint, or overwrite an original record or blob (`mergeSupport`, `preserveRequestedWith`,
  `checkFinalized`; `Ix/RoleBinding/Compile.lean:95-140, 645-686`). A full-table binding must sit
  at the default table address (`Ix/CompileCertified.lean:463-473`).
- **Display names are not used to resolve dependencies on the check path.** `Ix.Typing` reads
  `env.named` only to refuse published role names at non-table addresses
  (`Ix/Typing.lean:152-213`). Roles resolve through the role table, whose address the claim binds.
- **Axiom faithfulness.**
  - A Lean axiom compiles to an `axio` record.
  - A user axiom α-equal to `sorryAx` collapses onto the inert `sorryAx` role, so its uses are
    declined, not hidden (`Ix/Cert/CompileCorrect.lean:95-117`).
  - α-equal copies of `propext` or `Classical.choice` are the same statement, so collapsing them
    is semantically harmless.
  - The compiler-trust roles (`trustCompiler`, `ofReduceBool`, `ofReduceNat`) are inert axioms
    that install nothing (`IxCK/Kernel/Audit/Roles.lean:20-30`). `native_decide`-dependent
    constants are excluded from `claimableConsts`.
- **Equations add no axioms.** Unfolding equations come from `Lean.Meta.getUnfoldEqnFor?`. Word,
  Array and String equations are elaborated as `theorem`s with proofs in the input environment
  (`Ix/Compile/WordEquations.lean:167-176`). Errors abort the compile, and IxCK re-checks the
  theorems.
- **Sharing.** It is part of the hashed record, it is inside `compileReport` (so covered by
  `CompileCorrect`), and IxSharingVerify checks it with a sorry-frontier audit. A wrong sharing
  table only yields a different record, which the reader expands and the kernel checks.
- **KernelRoleSpec drift is gated.** `IxVM_A/IxVM_A/Source/KernelRoleSpec.lean` is checked by
  `ix dev codegen --check` inside the CheckFormal CI gate.
- **`ix elab` oracle defaults.** These behave as documented; see A4-compile-6.

## Coverage

**Read in depth:**
- `Ix/Cli/CompileCmd.lean`, `Ix/Cli/CompileMain.lean`, `Ix/CompileCertified.lean`,
  `Ix/Compile/ReadyCompile.lean`
- `Ix/Cert/CompileCorrect.lean` (statement and helpers, lines 1-420),
  `Ix/Cert/CompileCorrectProof.lean`, `Ix/Cert/Compile.lean` (header, `roleKind`/`roleRecordKind`,
  `compileReport`/`checkReport` wiring)
- `Ix/RoleBinding/Compile.lean` (`finalize`, `mergeSupport`, `checkFinalized`, `nativeCertSource`)
- `Ix/ModeCheck.lean`, `Ix/Compile/SourceContract/Transport.lean`, `Ix/Compile/Equations.lean`,
  `Ix/Compile/WordEquations.lean` (`add`)
- `Ix/Cli/ElabCmd.lean` (oracle and verify parts), `Ix/Frontend/Elab/Tactic.lean` (oracle and
  seeding parts)
- `Ix/Cli/VerifyCmd.lean` (elaboration paths), `Ix/RoleBinding/RustSpecGen.lean`,
  `Scripts/RustRoleSpecs.lean`, `Scripts/CheckRoleSpecDependencies.lean`
- `IxCC/docs/annotations.md`, `IxCC/fixtures/annotations/README.md`

**Skimmed:**
- `Ix/CompileM.lean` (structure only), `Ix/Ground.lean`, `Ix/Compile/KernelAnnotate.lean` (header
  and `annotate`), `Ix/Typing.lean` (`typingInput`), `Ix/Compile/ReadyQueue.lean` (no unsafe),
  `Ix/Address*.lean`, `Ix/Meta.lean` (`getFileEnvCore`, `buildFile`), `Ix/EnvScope.lean`
  (scopes)
- `Ix/Cli/ClaimPolicy.lean` (refusal and elab parts), `IxCK/Resource.lean` header,
  `IxCK/Source/AssertsAttr.lean` header, `Ix/IxVM/PwHints.lean` header, `Ix/IxVM/RoleSpecGen.lean`
  header, `Ix/IxVM/ClaimSeeds.lean` (`claimable`)
- `IxCC/IxCC/Compile.lean` header, `IxCC/IxCC/Own/Plain/Check.lean` (`zeroRc`)

**Not reached (an unreviewed area must not be read as reviewed):**
- The `CompileCorrect` proof body (`ReaderStreamsTrace`, `LayoutsHold`, `TraceFold`, all other
  `Ix/Cert/*` support). I relied on the `#print axioms` guards only.
- The internals of `Ix/CanonM.lean`, `CondenseM`, `SOrder`, `GraphM`, `Mutual` and `Ix/Sharing/*`.
  I did not independently re-derive α-canonicalisation or mutual-block ordering. Question 3's
  "same address for different meaning" is answered only through `RenamesSource` and the design.
- `Ix/LeanIngress*`, `Ix/LeanExport*`, `Ix/CompileCert/`, `Ix/Compile/SourceContract/{Elab,Resolve,
  Syntax,Marker}.lean`, `Worker*`/`ReadyPublication` proofs.
- The frontend Parser, Scope, SccPass, CanonBlock, AuxDecls, Merge and Circuit, and
  `Tests/Ix/Frontend.lean`. There I only checked how axioms are added; parser-level reserved-name
  injection was not audited beyond observing that `ix elab` attaches no role binding.
- `Ix/PrimAddrs.lean`, `Ix/SpecDigest*` internals, `IxCK/Resource/Proof`, and the IxCC Recheck
  `in_place`/`unboxed` checkers (A5).
- The source of the PR's 783,115 → 689,237 → 684,691 counts. It is not in the tree. The plausible
  reading is α-alias collapse plus exclusion of unsafe/partial and inert-axiom users
  (`claimableConsts`). I did not verify it numerically.
