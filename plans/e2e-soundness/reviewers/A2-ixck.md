# A2-ixck: certified kernel `IxCK` and standalone `ixck` checker

Tree: `/home/sam/repos/ix.audit-694` at `3772dda3b`. Static review only; nothing was built or run.

Overall verdict: on the default path (`ixck check <bound.ixe>` with no selection, no cap and no
`--allow-*`), exit 0 is reached only through `Ix.HostAdmission.certify`. That call carries a
proof term for `checkBytesWith … = .ok env`, and every headline theorem covers that term. I
found no path to exit 0 or to an `IXHC` receipt that skips the certified fold. The findings
below are exit-code and documentation gaps. None is a soundness break of the certified entry.

## Findings

### A2-ixck-1: Selected or capped runs exit 0 on typed-only tier records, including unsafe axioms. Exit 9 never fires outside whole-artifact admission.
- Severity: Low, DOC-MISMATCH
- Confidence: confirmed (read both the producer of the verdict and the exit computation)
- Locations:
  - `/home/sam/repos/ix.audit-694/Ix/Cli/CheckLeanCmd.lean:667-668` (`success` counts `"typed"` as a pass)
  - `/home/sam/repos/ix.audit-694/Ix/Cli/CheckLeanCmd.lean:741-749` (`runExit`)
  - `/home/sam/repos/ix.audit-694/Ix/Cli/CheckLeanCmd.lean:1425-1430` (the tier notice is computed only when `artifactAdmission` is `some`)
  - `/home/sam/repos/ix.audit-694/Ix/Cli/CheckLeanCmd.lean:1786-1788` (the per-name path calls `runExit report false`)
  - `/home/sam/repos/ix.audit-694/Ix/KernelCheck/Pool.lean:450-459` (a tier record that types is emitted with outcome `"typed"`)
  - `/home/sam/repos/ix.audit-694/docs/cli.md:23` ("`0` accepted … `9` tier axiom or tier main")
- What is wrong:
  - `report.tier` (`TierNotice`: tier axioms and a tier `main`) is filled only after a whole-artifact admission ran.
  - On a `--consts`, `--consts-file` or `--max` run, a selected unsafe axiom (for example `lcProof : ∀ p : Prop, p`) is read by the tier reader and typed. Its target outcome is `"typed"`, which counts as success, and `runExit` returns 0.
  - The documented exit 9 for a tier axiom therefore never fires on these runs.
  - On whole runs, exit 9 covers only tier axioms and a tier `main`. A tiered artifact with only tier definitions exits 0 even when a tier definition has an empty type. `IxCK/Fixtures/Tier.lean` lists "a self-recursive partial definition" as typed, so a definition of shape `partial def bad : False := bad` is accepted.
  - `Checked.no_empty_type` explicitly excludes the tier, so exit 0 does not imply that every record has a model.
- Scenario: a script runs `ixck check --consts Foo.bar x.ixe` and treats exit 0 as "Foo.bar is accepted". If the record is flagged `unsafe` (its safety byte is attacker-chosen), it lands in the tier. The script then sees exit 0 and `--json` status `"ok"`, and only the human-readable line says "(1 typed only)".
- What I checked to refute it:
  - The fence (`Step.lean:522-530`) stops logical records from depending on tier records, so nothing logical becomes unsound. The issue is only the verdict on the tier record itself.
  - Selected runs are documented as "uncertified per-record verdicts". That disclosure does not say that exit 9 is unreachable on them.
  - `ix verify` does not consume this exit code.
- Suggested fix: compute the tier notice from the per-record rows (any `typed` target gives exit 9 or a distinct code), and document that exit 0 on a tiered whole run still leaves typed-only records.

### A2-ixck-2: Exit 0 means two different things on selected or capped runs, and the per-record driver behind it is outside every theorem and runtime audit
- Severity: Low, partly DISCLOSED
- Confidence: confirmed
- Locations:
  - `/home/sam/repos/ix.audit-694/Ix/Cli/CheckLeanCmd.lean:1555` (`wholeRequested` is false as soon as `--consts` or `--max` is given)
  - `/home/sam/repos/ix.audit-694/Ix/Cli/CheckLeanCmd.lean:741-749`
  - `/home/sam/repos/ix.audit-694/Ix/Cli/CheckLeanCmd.lean:956-1234` (`runModeAnonStream`: deferred theorem bodies, `commitAnonState` pruning, `markPersistent`)
  - `/home/sam/repos/ix.audit-694/Ix/KernelCheck/Pool.lean:245-512`
  - Runtime audits: `/home/sam/repos/ix.audit-694/Ix/HostAdmission/Audit.lean:88-93` and `/home/sam/repos/ix.audit-694/Ix/RoleBinding/ArtifactAudit.lean` cover only `certify`, `verifyAddressed` and `Artifact.*`.
- What is wrong:
  - `--consts`, `--consts-file`, `--max`, and `--allow-declined` combined with a selection all return exit 0 when every selected record passes the Phase A/B per-record pool.
  - That pool reuses kernel pieces (`Installer.stepRecord`, `checkPending .verified`) but its own orchestration is not modelled: prefix views, deferred theorem bodies, interning, and reader-state pruning outside `indDeps`.
  - Selected runs on unbound artifacts also exit 0, under the default table and committed prelude.
  - The docs call these verdicts "uncertified", but the exit code and the JSON `status:"ok"` are the same as for a certified accept. `docs/cli.md:23` also links "kernel exit codes" to `IxCK/Kernel.lean`, which documents none of them (it mentions exit 6 only).
- What I checked to refute it:
  - Host output is refused on these runs (`parseOptions`, `:1576-1577`). `emitReport` writes a receipt only from a certified statement.
  - The deferred-theorem fallback fails closed. The placeholder value is `.sort .zero` (`Stream.lean:222`). `checkPending` requires the theorem type to be a proposition (`Level.isZero`) and then checks the type of `Prop` (`Sort 1`) against it, so the placeholder can never pass (`IxCK/Kernel/Cached/Installed.lean:294-310`). Resolver errors map to failures (`Pool.lean:256-262`).
  - No disk state is read: `markPersistent` is only an RC flag.
- Suggested fix: give uncertified passes a distinct exit code (or require an explicit `--uncertified-ok`), and fix the doc link.

### A2-ixck-3: Record-to-environment fidelity is stated only for singleton records, and the reader itself defines what a record "describes". The scope-limits section omits the IxCK counterpart of IX-19.
- Severity: Info, DOC-MISMATCH (the scope-limits list is incomplete)
- Confidence: confirmed (read the statement shapes)
- Locations:
  - `/home/sam/repos/ix.audit-694/IxCK/Kernel/Admission/Theorems.lean:365-406`: `Installed.singleton` and `Installed.consts` require `isSingleton c.info` (`.defn`, `.axio` or `.quot` only).
  - `/home/sam/repos/ix.audit-694/IxCK/Kernel/Admission/Theorems.lean:469-476`: the docstring says "installed what they describe".
  - `/home/sam/repos/ix.audit-694/IxCK/Kernel/Ixon/ReaderSpec.lean:48-54`: `StreamRead` is defined by the executable `readRecord`.
  - `/home/sam/repos/ix.audit-694/IxCK/Kernel/Ixon/ReaderSpec.lean:394-420`: `SingletonRead.type` is the executable `MemberReader.read`.
  - `/home/sam/repos/ix.audit-694/IxCK/Kernel.lean:42-46` lists "fidelity" among the public theorems.
  - `/home/sam/repos/ix.audit-694/docs/claims.md:183-205`
- What is wrong:
  - For `muts` blocks (mutual definitions and theorems), inductive blocks, and their `dPrj`/`iPrj`/`cPrj`/`rPrj` projections, no theorem ties the installed constants' types, constructors or recursors to the record bytes. Even for singletons the type is "whatever `definitionReader.read` returns".
  - So a headline accept says that the reader's output has a model. Whether the reader translates Ixon faithfully is unproved apart from `read_ref`-style lemmas.
  - For compiled artifacts this is closed indirectly: `IxonAcceptsRef` (`Ix/Cert/Statement.lean:1162`) is stated over the same `prepareWith`, so the compiler theorem pins meaning through this reader.
  - For a third-party `.ixe` checked with `ixck`, the reader is the semantics. The reader was heavily rewritten in the perf commits (`IxCK/Kernel/Ixon/Reader.lean`: about 1,300 changed lines in 5c16459fa and about 770 in 201c708d2).
- The scope-limits section discloses the analogous IxVM-C limit (IX-19) and not this one.
- What I checked to refute it:
  - The `Installed.skels` theorem fixes names, kinds, arities and recursor-rule constructors for all records, but not types.
  - The compiler collapses standalone definitions to `.defn` (`Ix/CompileM.lean:2320-2325`), so singletons are the common case.
- Suggested fix: add a scope-limit entry, or state block fidelity as a theorem over an independent Ixon reading specification.

### A2-ixck-4: An `IXHC` receipt binds less than a consumer may assume, and its meaning depends on the verifier's flags
- Severity: Info
- Confidence: confirmed
- Locations:
  - `/home/sam/repos/ix.audit-694/Ix/HostAdmission/Codec.lean:22-29, 55-82`
  - `/home/sam/repos/ix.audit-694/Ix/HostAdmission.lean:168-222`
  - `/home/sam/repos/ix.audit-694/Ix/Cli/VerifyHostCmd.lean:26-66`
  - `/home/sam/repos/ix.audit-694/Ix/Cli/CheckLeanCmd.lean:1664-1677`
- What a v1 receipt binds: kind (with logical and tier roots), the frozen spec digest, the role-binding hash, the Merkle root of record addresses, and `main`.
- What it does not bind: a whole-file digest, names, `anonHints`, unreferenced blobs, limits, pin mode and checker build.
- Consequences:
  - A receipt issued under `--allow-custom-literal-support` (custom `String.ofList` and related roles) replays only if the verifier also passes that flag. Without it, `bindingGate` refuses (exit 3), so this fails closed. The receipt alone does not say which pin mode produced it. v2 binds it, but v1 is the default.
  - A receipt is also written on exit-9 runs.
  - "Authenticated" means only `admissionHash(bytes) == addr`. "Replayed" means a full re-run of `certify` and a structural comparison, so the receipt carries no evidentiary weight beyond naming the statement.
  - Decoding is canonical (it re-encodes and compares), so the address is not malleable.
- No downstream consumer: a repository-wide grep found no IXHC reader other than `verify-host`. `ix verify`, `ix prove` and IxCC do not read receipts.
- Suggested fix: document the v1 binding set, and consider making v2 the default.

### A2-ixck-5: The headline model theorems are conditional on a `SetTheory V` instance that Lean cannot construct without `OmegaInaccessibles`
- Severity: Info, DISCLOSED (claims.md §3, but only for `VSet`)
- Confidence: confirmed
- Locations:
  - `/home/sam/repos/ix.audit-694/IxCK/Kernel/SetTheory/Core.lean:100-133` (an ω-chain of Grothendieck universes)
  - `/home/sam/repos/ix.audit-694/Models/SetTheory/IxSetTheoryModel/Carneiro.lean:168-175` (the instance only from `OmegaInaccessibles`)
- Detail: `model_exists` quantifies over every `[SetTheory V]`. No unconditional instance exists, so inside Lean the statement is vacuous unless one assumes ω inaccessibles, which is the usual strength of Lean's metatheory. The §2 IxCK row ("For each `SetTheory V` …") does not repeat the §3 caveat.

## Boundary assumptions (for cross-checking)

- **Ixon parsing (A3).** The `ixck` CLI parses with `Ixon.deEnvVerifiedLazyIO` or `deEnvVerifiedForVerify`, both outside the audited closure.
  - `certify` re-authenticates every record from `rawBytes` (`Ix/RoleBinding/Artifact.lean:314-321`) and does not trust `LazyConstant.cache`.
  - The parser still decides which byte windows count as records, blobs, `roleBinding`, `main`, `assumptions` and `anonHints`.
- **Ixon meaning (A4).** Ixon has no meaning apart from IxCK's `readRecord` and `MemberReader.read`. The compiler theorem's `IxonAcceptsRef` (`Ix/Cert/Statement.lean:1162-1169`) goes through the same `prepareWith`.
- **BLAKE3.** `Address.admissionHash` is implemented by the Rust BLAKE3 (`Ix/Address/Admission.lean:23`, an explicit unproved agreement assumption). The model theorems hold for every hash. BLAKE3 matters only for identity: content root, binding hash and receipt address.
- **Lean trust.** The theorems rest on Lean's kernel and compiler, `@[csimp]` (proved), `@[computed_field]` (31 ruled), 43 inherited `unsafe` and 122-136 inherited externs from Init/Std (`Ix/HostAdmission/Audit.lean:89,102`). They also rest on the `#guard_kernel_axioms` command being a real check; I did not review its implementation.
- **IxCC.** IxCC calls `Ix.Kernel.Admission.checkBytesTieredUsing` with its own prelude source (`IxCC/IxCC/Compiler/Proof.lean:787`, `Ring0/Proof.lean:1373`). That is not the host path, so the IxCC reviewer should check prelude pinning there.
- **`ix verify` (not my scope, observed in passing).**
  - `checkPinnedLiteralRoles` returns early when `pol.customBinding` is set (`Ix/Cli/ClaimPolicy.lean:758`). So `--allow-custom-binding` also admits moved literal-support roles and moved `True`/`True.intro`, with no `--allow-custom-literal-support` and no warning. The `claims.md:23` table says `--allow-custom-binding` covers a "custom literal class", so this may be intended. The verify reviewer should confirm that `True`/`True.intro` are meant to be released.
  - Kernel table admission is informational: `refusal` ignores `tableAdmitted` (`ClaimPolicy.lean:308`). The opt-in disk cache (`IX_TABLE_ADMISSION_CACHE=1`) therefore cannot cause an accept.
- **Resource modes and definition assertions.** These are hashed into addresses but erased by kernel typing. Host preflight refuses theorems that carry assertions (`modesCanonical`, `CheckLeanCmd.lean:189-190`). Their enforcement and `OracleCanonBridgeOn` are IxCC's.

## Verified sound

- **The default path reaches exit 0 only through certified admission.**
  - Whole bound runs take `wholeFirst` (`CheckLeanCmd.lean:1301`), then `certify`, then `wholeOnlyReport`, which also checks that every target's key was emitted (`:1253-1264`).
  - With `--json`, `--verbose`, `--per-const` or `--fail-out`, the per-record pool runs first and then `certify`.
  - A certify error is never downgraded. A decline gives exit 6. A per-record pass followed by a certify failure gives exit 3 (`:1393-1401`).
  - Unbound whole runs exit 4. Thin artifacts (non-empty `assumptions`) are refused.
- **What runs is what the theorem covers.**
  - `checkFromInput` executes exactly `Cached.checkDecls .verified w.evidence w.declarations limits.fold` and builds the `checkBytesWith` proof from that call (`Artifact.lean:521-538`). The parallel variants carry proved equalities (`prepareRecordsPar_eq`, `checkBytesUnderPar_eq`).
  - `model_exists_cfg` and the `checkBytesWith_*` theorems quantify over every hash, binding, prelude, hint function, fold configuration (fuel, `levelBudget`, workers) and evidence set. Pins, prelude pinning and unauthenticated hints therefore cannot affect consistency.
  - Fuel exhaustion returns `.error`. Exit-code classification maps it to 6 or 3, never to 0.
- **Preparation checks.**
  - `prepareRecordsFor` (`Artifact.lean:309-338`) runs preflight, unique keys, authentication, `admitBinding` and `admitLevels`. It then checks role coverage and that no two roles designate one member (`checkBindings`), prelude shape and fallback recursors, and prelude roles and records pinned to the committed ones (`checkPreludePinned`, which has a proved `_sound` lemma).
  - The requested order is a permutation of all records (size equality, no duplicates, every entry a member).
  - `checkEvidence` requires every bound operation to be a definition.
- **Role pins.**
  - `admitPinnedRoles .committed` pins the string and char literal support (`Role.literalSupportPinned`) and `True`/`True.intro`. `Nat` is pinned as a prelude block.
  - `bindingGate` always refuses a moved `True` or `True.intro`.
  - The `.trusted` `CheckMode` is unreachable from any CLI path (grep over `Ix/`).
- **User and inert axioms.**
  - Without `--allow-user-axioms`, user axioms decline (exit 8).
  - With the flag, a whole conditional run exits 5 and issues no receipt. An empty axiom list becomes the certified receipt via `ReceiptConditional.toReceipt` (T1).
  - `sorryAx` and the compiler-trust declarations are never installed, any use declines, and they are excluded from the `Installed.singleton` installation claim.
  - Host output is refused with `--consts`, `--max` or `--allow-declined` (`:1576`).
- **IXHC.**
  - v1 decoding is canonical (`Codec.lean:79-82`). The address is checked before parsing (`HostAdmission.lean:217-222`). Replay compares the full statement, including `hostSpecDigest`, which ties the receipt to this build's specification.
  - The v2 header is built from local policy, never from the receipt. v2 refuses `asBound`. `mainTag` is recomputed on replay.
  - `verify-host` runs `bindingGate` and then a full `certify` under local limits and pins.
- **Perf commits** 5c16459fa, 201c708d2, 606c61923 and 4ba0908fb:
  - `addrBeqFast` checks the size and falls back to a full `decide (a = b)` (no truncation), with a proved `@[csimp]`. `Key.beqPtr` and `Key.beqStruct` are `@[csimp]` with proofs.
  - Reader `InternCache` entries carry equality proofs.
  - Deferred theorem bodies fail closed. In Phase B the raw theorem value still goes through `annotValC` guards (`Installed.lean:299-306`).
  - "Persist" means `markPersistent`, an RC flag. 4ba0908fb changes only `PropRead` and a test harness. There is no disk cache on the check path.
  - The `IxCK`, `HostAdmission`, `KernelCheck`, `RoleBinding` and `SpecDigest` trees contain no `native_decide`, `sorry`, `axiom` or new `implemented_by`/`@[extern]` (grep). The only `implemented_by` is `admissionHash`, plus v2's audited sharing pointer hint, which requires structural equality on a hit.
- **Spec digest.** It is a static digest of the role specifications plus IxVM per-role metadata and schedule, frozen by `#guard_msgs` on its value and its byte length (`Ix/SpecDigest/Audit.lean:31-42`). It is not per-artifact. An artifact's own table is identified by the binding hash, the BLAKE3 of the table bytes, so a partial table naturally gets a different hash. Non-pinned role deviations are allowed and printed, and they are sound because the theorems hold for every table and every evidence set.
- **Soundness-critical checks exist in the certified fold** (relying on the proofs for strictness):
  - positivity (`IxCK/Kernel/Inductives/SumInstall.lean:140-160`)
  - large-elimination and subsingleton criteria (`SumInstallF.lean:58,78`, `SumInstall.lean:116-135`)
  - basis and quotient pin recognition, with a mismatched quotient package declined (`Basis.lean:68`, `Env.lean:546-559`)
  - duplicate names, reserved names, loose bound variables and undeclared universe parameters (`Installed.lean:96-114`)
  - theorem types must be propositions (`Installed.lean:300`)
  - literal support gated on bound `String.ofList` (`CoreC.lean:1931`)

## Coverage

- **Read in depth:**
  - `Ix/Cli/CheckLeanCmd.lean` (all), `Ix/Cli/VerifyHostCmd.lean`, `Ix/Cli/IxckMain.lean`, `Ix/Cli/CheckCmd.lean`
  - `Ix/HostAdmission.lean` with `Codec`, `V2`, `Theorems` and `Audit`
  - `Ix/RoleBinding/Artifact.lean`
  - `IxCK/Kernel/MainTheorem.lean`, `IxCK/Kernel/SetTheory/Core.lean`
  - statements in `IxCK/Kernel/Admission/Theorems.lean` (fidelity and headline sections)
  - `Ix/KernelCheck/Pool.lean` (Phase B), `Ix/KernelCheck/Stream.lean` (deferral), `Ix/KernelCheck/Step.lean` (loop, tier, fence)
  - the `Key.lean` diff of 201c708d2
- **Skimmed:**
  - `Ix/SpecDigest.lean` and its `Audit`, `IxCK/Kernel/Ixon/RoleTable.lean` (pins), `IxCK/Kernel/Admission.lean` (`RolePins`), `IxCK/Kernel/Ixon/ReaderSpec.lean`
  - `IxCK/Kernel/Admission/Tier.lean` (partition and reader), `IxCK/Kernel/Cached/Installed.lean` (`checkPending`), Reader interning
  - `Ix/RoleEvidence.lean` header, `IxCK/Resource.lean` header, `IxCK/Source/Asserts.lean` header
  - `Ix/Cli/ClaimPolicy.lean:725-850`, `Ix/Cli/TableAdmission.lean`
  - `git show --stat` for the four perf commits
- **Not reviewed:**
  - the kernel proofs themselves (`IxCK/Kernel/Cached/*`, `Model/*`, `Inductives/*` proofs, `Verify/*`); I relied on Lean and the axiom guards
  - the full expression translation in `Reader.lean` (the perf rewrite)
  - `IxCK/Resource/Proof/*` and `OracleCanonBridgeOn`
  - `Ix/RoleBinding/{Compile,Generate,ArtifactTiered,ArtifactOrderTheorems}.lean`
  - `Ix/KernelCheck/{Meta,Binding,Run}.lean`, `IxCK/Host/Limits.lean` in detail, `Ix/Cli/KernelLimits.lean` in detail
  - the implementations of the `#guard_kernel_axioms` and closure-manifest commands
  - the Ixon codec (A3) and CompileCorrect (A4)
  - `Scripts/CheckIxckDifferential.py`
