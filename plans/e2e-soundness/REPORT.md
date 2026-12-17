# Ix 0.5.0 (PR 694) and CertiFRI: read-only soundness audit

Date: 2026-12-16

## Scope and method

| | |
|---|---|
| Ix tree | `origin/jcb/ixcc` at `3772dda3b976ab15bd94e264725b8523f8ceed68`, worktree `/home/sam/repos/ix.audit-694` |
| CertiFRI tree | `784c2b8995cd581e7088e8332d74845db6c76fbf` (the rev Ix pins in `lakefile.lean`, `lake-manifest.json`, `Cargo.toml`), worktree `/home/sam/repos/CertiFRI.audit-05` |
| Reviewers | 26 Opus 5.5 high-effort reviewers: 17 survey (round 1), 8 deep dives (round 2), 1 narrow follow-up (round 3) |
| Method | Static reading only. Nothing was built, no test suite was run, no forgery was attempted. One reviewer ran a standalone `lean --run` arithmetic script in scratch. |
| Verification | Every High and Medium below was re-read against the code by the coordinating session unless marked otherwise. |

The PR description names CertiFRI `927cad7`; the tree pins `784c2b8`. The two differ by 57 files (lb5 presets and theorems); the diff was reviewed and is benign.

Per-reviewer reports are in `/home/sam/repos/ix-pr694-audit/reviewers/`. Limits the docs already disclose (`ChildKnowledgeAfter` assumed, `theorem: none` on default routes, no composition theorem for the 4-hop ladder, and so on) are not re-reported here.

## Verdict

**One plausible Critical was found in the last round and is not yet confirmed by execution (C1).** It is a statically traced path by which the default IxVM-C leaf verifier accepts a `Check` claim for a constant whose type, by content, is false, and by which an aggregate could close a root containing a proof of `False`. It contradicts no machine-checked theorem: the single-leaf theorems hold, and the partition theorems carry the hypothesis the attack violates. It should be confirmed or refuted with a fixture before the release is tagged.

Apart from C1, no reviewer found a way to make default `ix verify` or `ixck` accept a false statement. `ixck` is not affected by C1. No `sorry`, non-standard axiom, `native_decide` or `bv_decide` is reachable from any cited theorem or verifier path.

One High and nine Medium items also remain. The High is on the standalone EP1 verifier ELF route, not on `ix verify`. One Medium is a real soundness-margin gap in executed code (the FRI arity schedule). The other eight are places where a label or a document promises more than the code or theorem delivers, which matters for a release whose product is the claim.

The audit's recurring pattern matches the prior experience with this stack: each layer is sound for the judgment it defines, and the gaps are where one layer's judgment is presented to the next layer, or to the user, as a stronger one.

## Findings

### Critical (plausible, not executed)

**C1. Channel-7 model advice can install a dependency with collapsed universe parameters, and the native install route never checks the slot.** (R9; R2 saw the first gap independently and judged it unreachable. Six code facts verified by the coordinating session; end-to-end acceptance not executed.)

Channel 7 is prover advice that no claim binds. It tells the IxVM-C verifier which loaded records are the "model" declarations of a modeled (mutual or nested) inductive block, and renames those records onto auxiliary keys. Three gaps combine:

1. **The universe remap is applied without the matching parameter-list permutation.** For a slot flagged large, `wSingletonToDeclPreWith` remaps the record's universe table (`param 0 ↦ param indLvls`, `param (k+1) ↦ param k`; `IxCCAiur/IxCCAiur/IxVM/IxonWire.lean:4974-4979, 5384-5387`), but permutes the declared level parameters only when the record has exactly `indLvls + 1` of them (`:5389-5391`). With `indLvls = 0`, a definition `D.{u,v}` is installed as `D.{u,u}` with two declared parameters. *Verified.*
2. **Slot addresses are unconstrained.** `insertSimpleModels` and `insertRecAndIotaModels` insert whatever addresses the payload lists (`ClaimVerify.lean:4063-4092`); the caller checks only counts and that none is role-bound (`PureVerify.lean:943-970`). A slot can name a subject's genuine dependency. *Verified.*
3. **The kernel consults the slots only on the modeled route, and the route is chosen differently from the verifier's own classification.**
   - The verifier consumes a payload when its syntactic scan says the block is modeled. The scan flags any application of a loaded external inductive to an argument mentioning the block's type, including inside a beta-redex (`ClaimVerify.lean:3494-3518`). *Verified.*
   - The kernel takes the modeled route only if a declaration exists at `auxKey T .model`; otherwise it runs `checkNativeFast` (`ClaimVerify.lean:7512-7516`, `IxCK/Kernel/Checker/FinalCheck.lean:509-515`). *Verified.*
   - The native checker whnf-normalises field domains before positivity (`IxCK/Kernel/Checker/NativeFast.lean:1339-1349`). So `inductive T | mk : ((fun _ => T) (Option T)) → T` is "modeled" to the verifier and native to the kernel. *Verified.*
   - Nothing restricts a definition declared at an auxiliary key (`FinalCheck.lean:411-413`). *Verified.*

Scenario, as traced by the reviewer (default role table, no flags):

- Block `B` is the inductive above. The payload names a standalone large recursor `R` as `recBlock`, lists a two-universe definition `D` as the recursor model, and lists unloaded addresses in the type, constructor and iota slots.
- `D.{u,v} : Prop` is chosen so that `D.{0,0}` is true and `D.{0,1}` is false. The subject is a theorem `S : D.{0,1}` whose proof only proves `D.{0,0}`.
- The type-model slot is never installed, so the kernel takes the native route for `B` and never looks at any slot. `D` is installed at an auxiliary key as `D.{u,u}`. `S`'s reference to `D` follows the renaming, so `S` checks.
- `S` is found at its plain key, and `verify` returns 1 for `Check S`.
- With aggregation, an honest leaf proves `¬ D.{0,1}`, a third leaf checks `F : False` from the two assuming both, and joins discharge assumptions by address. The root then covers a proof of `False`.

Why no theorem catches it:

- The single-leaf corollaries (`verify_check_no_False_*_anyAdvice`) concern a subject whose type is literally `False`, and the leaf's renamed environment does have a model.
- The byte-tie `DeclMatchesSingleton` excludes remapped addresses (`VerifySemantics.lean:4374-4376`).
- The partition theorems assume `PartitionChannelConsistent`, i.e. that all leaves agree on `modelKeys` for shared addresses (`PartitionGlue.lean:14917-14939`; *verified*). No circuit enforces it and `docs/claims.md` does not list it.

Not verified by anyone: that `checkNativeFast` accepts `B` with the supplied recursor end to end, that the payload parser accepts unloaded slot addresses, and that the aggregation join closes as described. The reviewer skimmed `checkNativeRecFast` and did not review IxVM-A's `KernelModeled`, which may have the same route mismatch.

Confirmation: a small fixture in `Fixtures.lean` run through `IxCCAiur.IxVM.verify`. This needs a build and was not run.

Fix (any one closes the traced path; all are advisable):

- apply the large remap only together with the parameter-list permutation, and reject otherwise;
- when a payload was consumed for a block, force the modeled route or require `auxKey T .model` to be installed;
- require every slot address to be in the payload's advice list, hence owned and checked;
- make the verifier's modeled-block scan agree with the native checker's whnf-based positivity.

### High

**H1. The standalone EP1 verifier ELF binds neither the inner verifying key nor the statement.** (A5, A11, R7; verified)

- The 1-hop outer circuit `verify_multi_stark_proof(system_digest, claims_digest)` takes the inner system bytes as a witness and exposes only their hash (`MultiStark/MultiStark/Modules/Recursion.lean:15-33`). It verifies a proof for any inner system.
- The ELF checks the outer VK digest against its pin and, for the claims, only that there are at most 4 of at most 64 words each (`Ix/Cert/MultiStark/OuterCompiledPinned.lean:138-156, 186-191`).
- `verifyEp1CompactPinned_sound_bits_124_ep1` concludes that some claims bytes in the frame were accepted under the pinned outer key (`Ix/Cert/MultiStark/OuterCompiledPinnedSound.lean:311-329`). It names no claim.
- `Scripts/Ep1/MakeEp1Frame.lean:106-116` and `MakeEp1Tiling2Frame.lean:182-195` copy the inner key digest and claim digest from envelope header bytes 70..134 without comparing them to anything.
- `ix verify` on the same envelope does bind both: it recomputes the expected inner key from the pinned aggregation key and the expected statement (`Ix/Cli/FormalAggregate.lean:1295-1296`, `Ix/Cli/BatchVerifier.lean:530-537`).
- Consequence: a prover can prove an inner system of its own design whose claim is the statement bytes of a false Ix claim, wrap it under the pinned outer key, and the ELF prints `#1`. A relying party who then checks only the claim digest is fooled.
- Disclosure: `docs/security.md:131`, `docs/claims.md:316`, `IxCC/docs/ep1-bridge.md:75` and `Scripts/VerifyEp1Elf.sh:116,285` say claim binding is the relying party's job ("Only the public claim commitment requires independent validation"). Only the `MakeEp1Frame.lean` docstring mentions the two header digests. No document says the claim contains the inner aggregation key digest, how to compute the expected 18-word claim, or that claim policy must also be applied, and no tool does it.
- Fix: make the ELF (or a certified companion) pin the aggregation key digest and take the expected statement as input; or document the exact comparisons and ship a tool that performs them. Until then do not present the ELF as a verifier of Ix claims.

### Medium

**M1. The FRI arity schedule is prover-chosen in the Rust verifier and in the recursion circuit; only the Lean verifier enforces the canonical schedule.** (C2, R3, R4, R5; mechanism verified)

- Rust reads `log_arities` from the proof, range-checks each, constrains the sum, and absorbs them into the transcript only after the final polynomial (`CertiFRI multi-stark/src/p3_adapter/fri_batching.rs:416-524`; compact decoder `crates/stark-shrinker/src/compact_codec.rs:1037-1052`).
- The circuit mirrors this (`MultiStark/MultiStark/Modules/PcsMultiArity.lean:259-273, 849-897, 1103-1105`). Lean's `scheduleOfShape` fixes the schedule (`CertiFri/MultiArity.lean:125, 656-686, 740-745`), and the theorems are about that verifier.
- Reach: every path with max arity above 1, which is the EP1 outer presets only. On default `ix verify` the terminal hop is checked by Lean, but hops 1–3 of the 4-hop ladder are verified only inside the next hop's circuit, so they run with a free schedule. Under `--rust-verifier` the terminal hop does too, because `BatchVerifier.checkOuter` returns early (`Ix/Cli/BatchVerifier.lean:511-515`).
- Size: the outer presets admit 121,415 schedules (about 2^16.9). Each round's Merkle root is absorbed before its beta and binds leaf width and path depth, so the realistic loss is small (about 1.5 bits if arity counts as fixed at commit time); a naive union bound gives about 17 bits. Neither is proved. No height can be skipped. No forgery is known.
- Fix: assert the canonical schedule in Rust and in-circuit (this changes hop keys and needs a re-pin), or absorb each arity before its beta. At minimum, remove the "133-bit" comment at `compact_codec.rs:68` and document the gap.

**M2. `--nat-cells` executables are labelled "grounded" with no trap-freedom theorem.** (A5, R7; code facts verified)

- `IxCC/IxCC/Exe/Cert/CellsGrounded.lean:439-443` accepts the trap-allowing shape (`certOkT`), and `IxCC/IxCC/Cli.lean:2060-2062, 2185` prints `certification: grounded`.
- Every shipped theorem for such a file needs the undischarged `hnoTrap` (`IxCC/IxCCCorrect/CellsGroundedSound.lean:231-308, 651, 851-1111`).
- `GroundedShipped` / `Embedded.shipped_of_grounded`, cited by `IxCC/docs/release-0.5-claim.md:53-63` for "the grounded level is trap-free", never covers Mode 0x03.
- Fix: print a distinct label for the trap-allowing shape, or reject it at the grounded level.

**M3. The relying-party loop for `CheckEnv` is not closed by the documented workflow.** (A3, A9, A13, A14; verified)

- Constants that transitively use `sorryAx`, `Lean.ofReduceBool`, `trustCompiler`, or that are unsafe or partial, are dropped from the claimable set (`Ix/IxVM/ClaimSeeds.lean:88-175`). The root still verifies. A note is printed only when `--ixe` is passed (`Ix/Cli/FormalAggregate.lean:1446-1449`).
- Step 5 of the audit workflow ("compare the root `ix verify` prints with `ix tree env` / `ix claim check-env`") cannot succeed for a multi-shard aggregate: `defaultStructuralAbove = 0` makes every join structural (`Ix/Aggr/Parameters.lean:27`, `Ix/Aggr/Reference.lean:96`), `joinStructural` builds a free-form node (`Ix/Aggr/Host.lean:130-131`), and `ix claim check-env` takes a root as input (`Ix/Cli/ClaimCmd.lean:97-110`). The same environment under two manifests has two roots.
- Plain `ix verify --aggregate <root>` checks the proof against no environment and prints "the canonical tree with root r".
- The classification of native-eval axioms reads unauthenticated display names (`Ix/ClaimContext.lean:50-118`).
- The working comparison is `ix verify --aggregate --ixe X --ixes M`. `docs/cli.md:113` and `docs/claims.md:286-288` do not mention it.
- Fix: document that command as step 5 (including for `IXSTARK6`), print the covered/excluded count on every `CheckEnv` verify, and say in the docs what is excluded.

**M4. `ix verify --elab-proof` accepts an elaboration STARK without claim policy, while the docs say no shipped verifier accepts one.** (A4, A6, A13; verified)

- `verifyPairedElabProof` rejects only `ec.fullCompiler` and checks the output address; it never calls `ClaimPolicy.admit` on the elaboration claim (`Ix/Cli/VerifyCmd.lean:156-206`).
- `docs/claims.md:66`: "No shipped verifier accepts an elaboration STARK".
- Fix: apply policy on the paired route or correct the doc.

**M5. Rust BLAKE3 runs on paths documented as Lean-only, including `ixck`.** (A1, R5; verified)

- `Address.admissionHash` is `@[implemented_by Address.blake3]` (`Ix/Address/Admission.lean:22-27`); the docstring discloses an unproved, owner-approved substitution.
- The "pure-Lean" `--ixvm-vk`/`--aggr-vk` path hashes claim bytes with `Address.blake3` (`Ix/Cli/PureStarkVerifier.lean:79-82`) and packs public inputs with `Blake3.Rust.hash` (`Ix/MultiStark/Wire.lean:27-31`). The verifier core itself uses CertiFRI's pure-Lean BLAKE3.
- The TCB table at `docs/security.md:140-148` marks Rust as not trusted for both.
- The differential test compares 13 deterministic inputs up to 3,072 bytes (`Tests/Ix/Kernel/AddressPure.lean`).
- Fix: correct the TCB table; widen the differential test (random inputs, chunk and block boundaries, large inputs).

**M6. `--rust-verifier` drops every Lean-side guarantee and is documented as "Rust verifier alone".** (R5, C2, A12)

- Dropped: the Lean batch verifier, the pure-Lean production verifier, `consumerKeyCheck`, `outerAcceptsStrict`, the Lean outer claim check, `outerKeyChecksPinnedVk`, and with them the canonical schedule (M1) and the zk outer-VK `admitted_budget` call that only Lean covers (`tiling2_backend.rs:5522-5666`).
- `docs/cli.md:84` lists none of this. The default route also prints `theorem: none` in 0.5, so the banner does not separate the two.
- Not a wrong-accept finding: Rust's claim and chain logic matches Lean field by field, no `debug_assert` on a verify path is load-bearing, and FFI fails closed.
- Fix: document as diagnostic-only or move under `ix dev`.

**M7. The 61.5-bit QROM theorems conclude witness existence with unconstrained fixed columns.** (C1; predicate read, column claim not independently traced)

- `BatchHasWitness` (`CertiFRI Proofs/CertiFriProofs/Qrom/StarkPinnedQrom.lean:3125`) quantifies existentially over the witness tuple and the challenges and names no fixed trace. The variants that bind the trace need `balanceKeyOk`, which grouped Aiur keys fail. So no QROM theorem binds the fixed tables of a shipped inner key.
- The classical byte-ROM path does bind the trace; the 124-bit claim is unaffected.
- Disclosed in the `Ix/Cert/Security/SecurityAudit.lean` module docstring, not in `docs/security.md:9-20,93`.
- Fix: state the scope in `docs/security.md`, or prove a keyed QROM theorem in field-balance form.

**M8. Anonymous addressing identifies constants that Lean treats as distinct, and no user document says so.** (R2; docs grep verified, `partial def` example not built)

- Two opaques, `partial def`s, axioms, inductives or structures with identical content compile to one record, so their equality holds by `Eq.refl` under IxCK and IxVM-C. Lean can neither prove nor refute it. The theory stays consistent.
- The compiler theorem is stated over "quotient Source … Lean with its alias fibers collapsed" (`Ix/Cert/CompileCorrect.lean:9-14`); `docs/claims.md:76` calls the map an "injective name renaming".
- It matters when a relying party audits a prover-written record against their own specification. A self-compiled, Lean-checked theorem is unaffected.
- Fix: define alias fibers in `docs/claims.md` and say which statements can differ from Lean.

**M9. More of the IxVM-C link gate rests on natively compiled Lean than the TCB table says, and the docs mislabel the 31 substitutions.** (A6, A7, R6)

- Kernel reduction re-checks only the Lean-side bodies of the 31 bound functions. The Aiur wrapper bodies, library checks, package and key pins, and several exhibited hypotheses rest on the native verdict of `ShippedLinkGate.ok` (`Scripts/CheckIxvmFir.lean:156-185`, `ShippedLinkGate.lean:139-243`).
- `docs/claims.md:321` and `docs/security.md:131` call the substitutions "Rust/AIR chips covered by mirror-parity tests". They are Lean-level substitutions with kernel-checked contracts, which is stronger. Gate docstrings say "23 audited certified bindings" (`CertifiedBuild.lean:2539` and six more sites); the build pins 31. `README.md:27` says the proof "remains open".
- Fix: name the native gate programs in the TCB table and correct the three descriptions.

### Low

Verifier and CLI:

- **L1.** With `--binding-proof`, `--allow-custom-binding` silently skips the host-side pins on literal support and `True`/`True.intro` while printing "discharged by the verified binding proof" (`Ix/Cli/ClaimPolicy.lean:758-760, 836-841`). (A2, R1)
- **L2.** `ixck --consts`/`--max` runs exit 0 and report `status:"ok"` from typed-only tier records or an uncertified pool (`CheckLeanCmd.lean:667, 741-749, 1425-1430`). (A2)
- **L3.** Bare `--dev-keys` on the frontend artifact path drops the committed identity pin (`FormalAiur.lean:3221, 3243, 3264, 3371`). (A13)
- **L4.** `IX_IXVM_COMPILED_PIN` with `IX_IXVM_COMPILED_PIN_DIGEST` substitutes pin metadata on the default path (`FormalAiur.lean:1031-1071, 1150-1219`). `IX_AGGR_FIXED_IXVM_VK` flips the aggregation-mode default and is undocumented. (A13, A14)
- **L5.** The opt-in `IX_KEY_CHECK_CACHE` record carries no build identity, so a file under `~/.ix/cache` can stand in for the Lean outer key check (`BatchVerifier.lean:242-372`). (A11, A12)
- **L6.** The 133-bit guards run only under `--qrom64`; `docs/security.md:48` reads as if they were default (`BatchVerifier.lean:140-148, 167-182`). (A12)
- **L7.** A `Reveal` claim's commitment is the constant's own address and revealed digests do not pin the type (`ClaimVerify.lean:1554-1598`). Refused by default. (A3)
- **L8.** `verify-exe --nat-cells` on a non-0x03 file exits 0 on replay only (`IxCC/IxCC/Cli.lean:2193-2246`). (A5)

EP1 ladder:

- **L9.** FixedHop hops 2–4 do not hash `key_values` in-circuit; the statement commits to a table digest (`StarkShrinkNarrow.lean:162-178`). Hop keys 1–3 are trusted blobs not in the tree. (A11)
- **L10.** The 4-hop notice cites `outerVerify_sound` (124-bit) although only `outerKeyChecksPinnedVk` runs (`BatchVerifier.lean:449-453, 548-556`). (A11)
- **L11.** `lake exe ep1-tiling2-pinned-keys` is cited as the evaluator of theorem hypotheses and does not exist. (A11)
- **L12.** `docs/security.md:44-46` gives the wrong proximity parameters for the lb5 presets (proved at 27/128 L=13 and 109/512 L=12). (C1)

Circuit and admission:

- **L13.** The fixed-key aggregator's unsegmented-ROM flag is a syntactic heuristic weaker than the native check, with no forbidden-MEMSEG check, and `aggregateDigestWithIxvmKey` accepts any key that parses (`MultiStark/MultiStark/FixedIxvmKey.lean:313-352, 945, 984`). The pinned keys are cleared by native checks in CI (`ci.yml:1948-1957`); the IxVM-A check is not in CI. A flagged key would allow a false IxVM evaluation, so this is a hazard for anyone re-keying. (A10, R3)
- **L14.** The generic in-circuit detector is a roughly 2,000-line hand port with no equivalence argument to native. Shape-17 external keys are safe only through CLI policy (`ClaimPolicy.lean:891-896`). (R3)
- **L15.** The program-link hypotheses (`checkChipEnables`, `Shaped.check`) are evaluated for `ixvm-c` only. The fixed-aggregation theorem takes `linkA : DigestLink` as a hypothesis nothing evaluates (`CompiledIxVMFixedAggrE2E.lean:186`; verified). `docs/claims.md` names only `ChildKnowledgeAfter` as the aggregation condition. (R8)
- **L16.** Comments in `Ix/Cert/MultiStark/AdmissionSpec.lean:21-32, 52-60` and `crates/aiur/src/trace/stark/batch.rs:938-946` claim soundness theorems for the row-weight analyser that do not exist. The proved chain does not use the analyser. (A8, R8)
- **L25.** The IxVM-C partition theorems assume `PartitionChannelConsistent` and `modelKeys = none` for assumed definitions (`PartitionGlue.lean:14917-14939, 15291`). No circuit enforces either and no theorem shows the model-key renaming preserves meaning. This is the coverage gap C1 falls through. (R9)
- **L17.** `NoBlockAssumedRef` is undischarged and can be false on an accepted IxVM-A run through a reference the kernel never follows; the sharded theorem then does not apply. Nothing false is accepted. Fix: make `assert_not_block_ref` unconditional (`KernelClaim.lean:486-490`). (A9, R1)

Compiler:

- **L18.** `compileCorrect`'s premises (quotient-Source acceptance, `EvidenceAgrees`) are never checked by the CLI, and the bytes written are `finalize` output, not `compileReport`'s (`CompileCorrect.lean:284-295`, `CompileCmd.lean:297-337`). (A4)
- **L19.** Docs give compiled-IxVM fuel as 2^61, unfused, no constant folding; shipped is 2^62−1, fused, with constant folding. The cited witness is for the other parameters. (A6, A14)

Gates and tests:

- **L20.** Several cited theorems have an axiom fence but no statement lock: the EP1 pinned-verifier theorems, the zk outer theorems, `Ep1Bridge.verify_sound`, the host-admission theorems, `model_exists_cfg`. In CertiFRI, 240 of 297 axiom-pinned theorems are unlocked because `check-locks.sh` scans only `Audit128/*.lean`. (A1, C1)
- **L21.** Non-vacuity witnesses mention capstones as `let _ := @Thm`, which instantiates nothing (`NonVacuityWitnesses.lean:415`). (A1)
- **L22.** Route D `VerifyEp1Elf.sh`, `ep1-pinned-keys --profile` and `KernelReplay --include-deps` run nightly only (`nightly.yml:235-292`). (A1, A5)
- **L23.** Tamper tests are weak where it matters: 4-hop tests die on byte checks, real-artifact tests are `#[ignore]`, compact-zk has 8 generic tampers on lb4 only with no lb5 vector, and hiding-verifier error paths are untested. (A11, C2, C3, R4)
- **L24.** CertiFRI `System::check_well_formed` does not recompute max degree or the VK digest (`system.rs:374-455`). (C3)

### Info

- CertiFRI's preprocessing disk cache (`MULTI_STARK_PREPROC_CACHE_DIR`) supplies a commitment unchecked and its integrity tag is unkeyed. In Ix a poisoned cache can only cause rejection, because the commitment lands in pinned key bytes. It is a real issue for standalone CertiFRI users. (C3, R5)
- The whole 128-bit CertiFRI claim rests on the new `curveListCA_fp3`, with 83.5% and 99.6% of the budget used. (C1)
- The default circuit decodes with the lenient codec; non-canonical encodings verify under a different address that `ixck` refuses. No byte string reads two ways. (A3)
- The circuit's block conversion is a second Ixon reader with no theorem tying it to the host reader; the four differences fail closed. (R2)
- Three different "environment roots" exist (`Ix/Claim.lean:223-228`, `IxCC/IxCC/Ixon/V3/Env.lean:186`). (A14)
- Stale comments and counts: `specVersion = 4` against a comment saying 5; manifest counts 59,789 against 60,000; `read_salt` 16 against 32 bytes; `StarkVerifierOuterHop.lean:17-19`; `BigNatProof.lean:754-756`; CertiFRI `TODO.md` and README. `ix verify` has no `--json` despite `docs/cli.md`.

## Checked and found sound

- **Proof hygiene.** No real `sorry`, extra axiom, `native_decide` or `bv_decide` outside test fixtures; fences fail closed; all 10 closure manifests match their SHA-256.
- **IxCK.** An `ixck` exit 0 goes through the certified fold. The reader is byte-identical across the perf commits. Out-of-scope variables and indices are rejected. Recursor rules are tied to the inductive on every route. The model theorem quantifies over all annotations and all prover advice.
- **Ixon.** The circuit reader is proved to refine the shared codec; every load re-hashes; Merkle nodes are domain-separated.
- **IxVM-C gadgets.** All 31 substitutions have kernel-checked backward contracts with bodies pinned by digest. BigNat has exact `Nat` semantics with fail-closed overflow. Pointer equality is used in the sound direction only. `.trusted` mode is unreachable from the circuit.
- **Shard boundary.** Assumed constants come from hash-authenticated bytes; omitted content leads to rejection; inert constants are rejected in-circuit on both backends. Apart from C1, the model-key renaming is injective on accepted runs, content is always the hash-checked bytes of the same address, accounting is by address, and a remapped subject fails closed.
- **LogUp.** On the default path, "accepted ⇒ every looked-up fact was provided by a constrained row" is backed by theorems plus executed checks at the full cap: require multiplicities are boolean on every row, a nonzero provide multiplicity forces an active constrained row, wrap-around is excluded by a budget proved below 2^63, batch messages are memory-segment only, and one arity is fixed per channel.
- **Lean and Rust verifiers.** The default is the conjunction of Lean, pure-Lean and Rust. Transcript order, stage-1 pinning, shared challenges across shards, and canonical decoders match. The v6-zk and EP1 single-proof verifiers match step by step apart from M1.
- **Recursion circuit.** Nothing wraps at two-adicity 32. Parameter literals match across Lean, Rust, circuit and CertiFRI. The weakest external key the circuit accepts is blowup 2, 128 queries, 20 PoW bits, cap 0, arity 1, pinning on.
- **Rust.** `panic = "abort"`; no verify extern returns a Bool or a default-initialised struct; no `debug_assert` on a verify path is load-bearing (`verifier.rs:693` is backed by `:1120-1130`). CI enforces Rust/Lean key byte parity. The two newest commits are prover-side only.
- **Hiding.** Salts, blinding rows, randomizer and mask come from OS `getrandom` on every commit; intermediate hop proofs are never exported.
- **IxCC.** About 38 golden encodings and 60 table opcodes match the SDM; CI runs objdump and a native hardware differential in which SIGILL fails the gate. Zero-RC and immortal compile to identical code with no frees. Segments are W^X.

## Not covered

- Proof bodies. Correctness of the theorems rests on Lean's kernel and the axiom fences; reviewers read statements and wiring.
- A hand comparison of IxCK's definitional-equality core (Nat literal folding, string literals) against Lean's kernel.
- Whether `aggregation-c`'s chips pass `checkChipEnables` (needs a run).
- The FixedHop circuit's mirror of the zk checks; the in-circuit admission analysis line by line against `AdmissionSpec.lean`.
- CUDA code; the `unsafe` in `blake3_simd.rs` (off the verify path); net/iroh code.
- IxMP Field/Fixed/Frodo, Ring0, seccomp bytes, the DefAsserts checkers, `Encode.lean` REX/VEX construction line by line.
- The 123.7-bit figure was not re-derived.
- No dynamic testing of any kind.

## Recommended before tagging 0.5

0. **C1:** build the fixture and run it through `IxCCAiur.IxVM.verify`. If it accepts, apply the fixes (a circuit change, so `ixvm-c` and its dependent keys need re-pinning) and check IxVM-A's `KernelModeled` for the same route mismatch. If it rejects, record which check stops it and still tie the remap to the parameter permutation.
1. **H1:** bind the inner key and statement on the ELF route, or document the comparisons and ship a tool.
2. **M1:** enforce the canonical arity schedule in Rust and in-circuit, or document the unproved margin and drop the 133-bit comment.
3. **M2:** stop labelling trap-allowing `--nat-cells` output "grounded".
4. **M3, M4:** fix the audit workflow in `docs/cli.md` and `docs/claims.md`; apply policy on `--elab-proof` or correct the claim.
5. **Docs pass:** TCB table (M5, M9), `--rust-verifier` (M6), QROM scope (M7), alias semantics (M8), fuel (L19), lb5 parameters (L12), the nonexistent `ep1-tiling2-pinned-keys` (L11), 4-hop notice (L10).
6. **Gates:** move the Route D and EP1 pin checks onto PRs (L22), add statement locks for cited theorems (L20), add the IxVM-A unsegmented-ROM check to CI (L13), evaluate the aggregation program link (L15).
7. **Cheap hardening:** make `assert_not_block_ref` unconditional (L17); make `--allow-custom-binding` with `--binding-proof` print what it skips (L1).
