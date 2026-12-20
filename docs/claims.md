# Claims, Proved Theorems, and Named Assumptions

`ix verify` reports the claim kind, subject and the scope of the check it ran.
A related theorem can require additional evidence. A `theorem: none` line
means the verification run does not establish those preconditions.
Section 2 links the declarations and their binder inventory.

## 1. Claim Kinds and Default Policy

`ix verify` is **fail-closed**. Without explicit `--allow-*` opt-in flags, `ix verify` accepts **only**:
- Unconditional `Check` and `CheckEnv` claims (and `Catalog` roots whose members satisfy the same rules),
- Using this build's frozen `Ix.SpecDigest.specDigest`,
- Using only the standard three Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
- Under the default role table, **or** a custom role binding discharged by a verified `--binding-proof` whose pinned literal-support roles match the default role table (running diagnostic `--binding-env` kernel table admission alone does **not** waive `--allow-custom-binding`; moving pinned literal-support roles requires `--allow-custom-literal-support`, matching `ixck check`).

All other claim classes and relaxations require an explicit flag and print a warning naming what is outside the typing theorem:

| Claim / Condition | What it asserts | Default `ix verify` | Opt-in flag |
|---|---|---|---|
| `Check` / `CheckEnv` (unconditional, default table) | Constant or Merkle-rooted environment checked under Ix rules. Full two-run validity also needs an accepted binding proof. | **Accepted by policy** | — |
| `Binding` (`ix prove binding`) | Role table meets this build's `Ix.SpecDigest` | Refused standalone; accepted via `--binding-proof` | `--allow-binding-claim` |
| `Catalog` (`ix aggregate --ixc`) | Multi-toolchain bundle of member claims | Accepted with `--aggregate --ixc` (member policies enforced) | per-member `--allow-*` |
| Custom role binding (without `--binding-proof`) | Non-default role table or custom literal class | **Refused** | `--allow-custom-binding` |
| Extra axioms beyond standard three | Environment relies on additional axioms | **Refused** | `--allow-axioms` |
| Assumed binding (`--assume-binding`) | Binding checked separately, not discharged here | **Refused** | `--allow-assumed-binding` |
| Conditional typing assumptions (`--asm`) | Typing modulo an undischarged assumption tree | **Refused** | `--allow-assumptions` |
| `Eval` (`ix claim eval`) | Definitional equality on the handwritten route with an accepted binding run. No normal-form guarantee. | **Refused** | `--allow-eval-claim` |
| `Contains` (`ix claim contains`) | Leaf membership in a Merkle tree (no typing theorem) | **Refused** | `--allow-contains-claim` |
| `Reveal` (`ix claim reveal`) | Field projection of a committed constant (no typing theorem) | **Refused** | `--allow-reveal-claim` |
| Dynamic linking (Tier-1 `DynamicLinkStatement` `0xE8 0x0D` / Mode-3a `LinkedClaim` validators `12`/`13`) | External circuit execution or Mode-3a eval bridge (host-validated `--dynamic-vk` required) | **Refused** | `--allow-dynamic-circuit` / `--allow-linked-circuit` + `--dynamic-vk` |
| Legacy pairing proofs (`IXL3BN1`/`IXL3BL1`, `--aiur-gl`, `--aiur-chain`; confined to `ix legacy`) | BN254 (~100b exTNFS) / BLS12-381 (~113.4b Cheon) KZG/PLONK demonstrations (0b PQ) | **Refused** by `ix verify` | `ix legacy verify --backend ixvm-a` |

The compiler's role table is untrusted input. `roleBindingError` checks
internal agreement with the published names. A partial table gets its own
binding digest even if every included role agrees with the default. IxCK
checks the binding, prelude pins, literal-support pins and role evidence in
artifact admission. For circuit claims, `ix verify` compares the context
digest to the default or checks an explicit binding proof for a custom table
under the selected policy.

The [version 5 specification](../IxCK/Kernel/Roles.lean) has 111 roles.
Indices 0–107 keep their meanings. Indices 108–110 designate annotation
wrappers. A recursor can consume a wrapper only after checking its arity
and body. Partial tables can omit unused
roles. A full binding needs all 111. [Binding verification](../IxCCAiur/IxCCAiur/IxVM/BindingWrappers.lean)
checks that each wrapper has one universe parameter and returns its first
argument, even when no recursor uses the wrapper. Recompile version 4 artifacts
to produce a current binding. Changing a table changes its binding hash
and requires fresh proofs for claims that commit to it.

**Release scope.** The version 5 binding and recursor-index results describe
the source programs. The version 4 verifier and aggregator
[keys](../Ix/Cli/RetiredKeys.lean) are rejected even if an older release
manifest selects them. The [release manifest](../tools/formal-aiur.keys)
and [compiled program pin](../tools/ixvm-c.pin.json) must match the current
programs before the verification commands can establish a release verdict. The closure manifests below pin
the Lean statements and definitions only.

The release key list contains no `binding` or `binding-c` proof digest. Default
digest equality alone does not establish the second run. For full two-run
coverage, supply a matching `--binding-proof` and confirm the verifier reports
that it discharged the binding. A binding environment alone cannot do so.

**Aggregation limit (IX-5).** The [generic child verifier](../Ix/Cert/Aggr/Recursion.lean)
cannot supply a whole-batch IxVM-C leaf for the current compiled key.
Circuit 134 has zero row weight in the generic Lean mirror. The
[fixed child model](../IxCCAiur/IxCCAiur/Compression/WireBridge/FixedChild.lean)
proves weak pinned verification from its own checks. For an observed
fixed leaf dispatch, [the extraction theorem](../IxCCAiur/IxCCAiur/Compression/Refine/Aggr/FixedLeafExecution.lean)
recovers the batch, matches the header claims to the controller's public
claim and derives the weighted row, closure-width and integer budget checks
under the program, key and trace conditions. The proof now covers the fixed transcript,
individual shards and out-of-domain evaluations. With the sampler bound
and a canonical proof smaller than `2^40` bytes, it derives weak pinned
verification and identifies the digest returned to the parent in both
the decoded claim and the proof preamble. Deriving all required dispatches
and their bounds from parent acceptance remains open.
An accepted aggregate alone does not establish inner IxVM validity
through this argument.

Separate non-STARK or auxiliary claim tools in Ix 0.5:

- **Host admission receipts (`IXHC` v1 by default, v2 with explicit opt-in):** produced by standalone `ixck check --host-out` (or `ix check kernel --host-out`) and replayed by `ixck verify-host`; see [Ix/HostAdmission.lean](../Ix/HostAdmission.lean).
- **Frontend elaboration commitments** use `Ixon.ElabClaim` (`0xE8 0x0B`). `ix elab --verify-claim` reruns Ix's native frontend for `parseOnly`, `alphaEnv`, `ixonEnv` or `singleConst`. A match establishes no typing judgment or agreement with Lean. The four certified frontend circuits in `IxCCAiur/IxCCAiur/Frontend/CompiledEndToEnd.lean` are separate. `ix verify` refuses `ElabClaim` by default (`ClaimPolicy` requires explicit `--allow-elab-claim`, both standalone and paired via `--elab-proof`, and rejects `fullCompiler = true`).
- **Margin inclusion proofs (`ix margin <export|prove|verify>`):** 257-byte BLAKE3 Merkle inclusion proofs over tables of at most 256 constants (≤ 262 bytes). A table is tied to a verified `CheckEnv` root only when it is the whole claimable set of the proven environment. A curated subset of a larger environment is checked against a root the caller supplies and establishes inclusion only ([quickstart, section 7](quickstart.md)).

## 2. Machine-Checked Theorems

Every theorem listed below is checked by Lean 4 using **only** the standard three axioms `[propext, Classical.choice, Quot.sound]` — zero `sorry`, zero custom axioms, zero `native_decide`, zero `bv_decide`, guarded by `#print axioms` fences and all 10 SHA-256 definitional closure manifests in CI (`Scripts/CheckCiFilters.lean`, `Scripts/CheckFormal.lean`). That is a statement about the proofs. Whether the hypotheses of a theorem hold for a shipped key, package or proof is a separate question, answered per route under "Applying these results to a proof" below. The last column says what each row's theorems conclude and names the hypotheses that matter most.

| Layer | Headline Theorem(s) | Module | What it proves |
|---|---|---|---|
| **Certified Kernel (`IxCK`)** | `Ix.Kernel.model_exists`, `Ix.Kernel.model_exists_cfg`, `Ix.Kernel.Admission.checkBytesWith_no_empty_type`, `Ix.Kernel.Admission.checkUniformWith_strongModel`, `Ix.Kernel.Admission.checkUniformWith_inductive`, `Ix.Kernel.Admission.checkUniformTieredUsing_inductive`, `Ix.Kernel.Admission.checkUniformWith_no_False_theorem`, `Ix.HostAdmission.Checked.fidelity`, `Ix.HostAdmission.Checked.no_empty_type`, `Ix.HostAdmission.Checked.tierTyped_readTier` | `IxCK/Kernel/MainTheorem.lean`, `IxCK/Kernel/Admission/Theorems.lean`, `IxCK/Kernel/Admission/UniformProof.lean`, `IxCK/Kernel/Admission/UniformFidelity.lean`, `IxCK/Kernel/Admission/BlockFidelity.lean`, `Ix/HostAdmission/Fidelity.lean`, `Ix/HostAdmission/Theorems.lean` | For each `Ix.Kernel.SetTheory V` the logical environment has a model in which every denoted stored type is nonempty. `Consistent` alone excludes the literal `False` type. Each logical inductive carries its own decoded records into the checked fold. The separate tier is typed against its decoded declarations. |
| **Lean-to-Ixon Compiler** | `Ix.Cert.ReaderStreamsTrace.compileCorrect` (`Ix.Cert.CompileCorrect`) | `Ix/Cert/CompileCorrect.lean`, `Ix/Cert/CompileCorrectProof.lean` | Partial correctness of pure `Ix.Cert.compileReport`: quotient-Source acceptance (Lean with **alias fibers** collapsed: distinct constants with identical content—such as two `opaque`s, `partial def`s, axioms, inductives, or structures—compile to the same anonymous address, so their equality holds by `Eq.refl` under IxCK and IxVM-C even though Lean treats them as distinct) and clean compile imply reference acceptance (`IxonAcceptsRef` uses `prepareWith` and the reference fold, a different entry from the shipped uniform check), injective name renaming on the quotient (`RenamesSource`), and value-model preservation (`CommutesStrong`). |
| **IxVM-A (Independent-TCB Aiur-Authored, `--backend ixvm-a`)** | `IxVM.Refinement.Endpoint.circuitComposed`, `IxVM.Refinement.Endpoint.circuitComposed_recursorFidelity` | `IxVM_A_Refinement/Endpoint/ComposedResidual.lean`, `IxVM_A_Refinement/Endpoint/ConsistencyCorollary.lean` | Two accepted IxVM-A runs, a typing run for an axiom-free, assumption-free `Check` / `CheckEnv` claim and a `Binding` run for the same role table, give a model of the claimed records' environment or a BLAKE3 collision among the hashed inputs. For self-hashed views, non-basis recursors retain the annotated type, universe parameters, major and rule-prefix indices, rule count, constructor keys, field counts and annotated rule bodies. The equality statement does not fix K or all firing flags. Readings at the same address under the same role table agree on these fields unless the loaded bytes collide. A default `ix verify --backend ixvm-a` checks one run and no binding proof is pinned, so it prints `theorem: none` unless a matching `--binding-proof` is supplied. |
| **IxVM-C (default compiled backend), with the aggregation, outer and frontend theorems stated over it** | `Refine.EndToEnd.CompiledIxVMClosureManifest` (**483 roots**; constant count and digest under "Closure manifests" below; across `Refine.EndToEnd.CompiledIxVM128`, `Refine.EndToEnd.CompiledIxVMAggrE2E`, `Refine.EndToEnd.CompiledIxVMFixedAggrE2E`, `Refine.EndToEnd.StreamDriverFixedE2E`, `Refine.EndToEnd.CompiledIxVMOuterE2E`, `Refine.EndToEnd.CompiledIxVMOuterExtract`, `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E`, `Refine.EndToEnd.FrontendMultiHopE2E`, `Refine.EndToEnd.CompiledIxVMDlcOuterE2E`, `Refine.EndToEnd.CompiledIxVMDlcWitness`, `Refine.EndToEnd.CompressWrapMultiHopE2E`, `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E`, `Refine.EndToEnd.CompiledIxVMOuterQrom`, `Refine.EndToEnd.CompiledIxVMFullQrom`, `Refine.EndToEnd.CompiledIxVMShippedOuterQrom`, `Refine.EndToEnd.CompiledIxVMRecursiveBounds`, `IxCCAiur.Frontend.CompiledEndToEnd`) | `IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/CompiledIxVMClosureManifest.lean`, `IxCCAiur/IxCCAiur/Frontend/CompiledEndToEnd.lean` | The roots of the compiled-IxVM manifest. They are conditional statements, and how much of each is discharged differs. **Direct IxVM-C proof:** the pinned single-run bound of `StreamDriverFixedE2E` (124 bits of hashing work at row cap `2^39`; the two-run bound is 123 bits and needs a binding proof, and none is pinned). Its Boolean hypotheses must pass the CI gate on the matching package, and `ix verify` must check those pins. It assumes `VSet.OmegaUniverses`, and its consumer-level no-`False` corollary covers singleton constants ("Scope limits" below). **Aggregation:** 123-bit bounds for both aggregators, conditional on `ChildKnowledgeAfter`, root-to-leaf linkage and the agreement of assumed declarations with their owners. A root verdict alone supplies none of these hypotheses. **Outer and multi-hop capstones** (`MAX_AIUR_HOPS = 8` is the envelope limit): stated for chains of hops that each carry a tiling2 link structure. No declaration in the tree constructs one, so no capstone is instantiated at a pinned key; for the shipped 1-hop and 4-hop shrinkers the statement that applies is the bound on the one outer verifier in the Outer STARK row. **Post-quantum:** ideal-sponge standard-QRO bounds in quantum oracle queries, about 61.5 bits per verifier call at the full cap; the multi-circuit and multi-hop results verify explicit witnesses and proofs for every layer, and the eight-hop figures are for a model ladder that is not the shipped one. **Frontend:** the four circuit theorems of `CompiledEndToEnd` take `CertifiedFrontendLinked` or `CertifiedFrontendLinkedBelow` as a hypothesis, nothing in the tree constructs either, and no shipped verifier uses a frontend circuit. |
| **Host file and pin policy** | `Ix.HostAdmission.FileFrame.check_covers`, `Ix.HostAdmission.FileFidelity.theoremAt`, `Ix.Cli.CheckLeanCmd.checkWhole_fidelity`, `Ix.Cli.CheckLeanCmd.checkWhole_rolePins`, `Ix.Cli.VerifyHostCmd.verifyFile_fidelity` | `Ix/HostAdmission/FileFrameProof.lean`, `Ix/Cli/HostPins.lean` | The whole-file verdict and file replay bind the statement to the checked file header, blob and constant sections. The caller selects the replay policy. The version 1 receipt alone does not specify it. |
| **Host receipt replay** | `Ix.HostAdmission.certify_fidelity`, `Ix.HostAdmission.verifyAddressed_fidelity`, `Ix.HostAdmission.V2.verifyAddressed_fidelity`, `Ix.HostAdmission.Checked.omittedTheoremAt`, `Ix.HostAdmission.Checked.projRewrite_none`, `Ix.HostAdmission.Checked.rawTheoremAt` | `Ix/HostAdmission/Pins.lean`, `Ix/HostAdmission/TheoremConsumer.lean`, `IxVM_A_Refinement/Endpoint/HostProjection.lean` | The actual prelude and prefixes rule out projection rewrites on this path. Addressed replay retains the chosen role pins and the selected theorem reading. |
| **Compiler and uniform admission** | `Ix.Cert.UniformTheorem.check_singleton` | `Ix/Cert/UniformTheorem.lean` | For a singleton theorem at the compiler’s published address and an accepted host opening, the qualified source result transfers to the uniform reading or the two inputs disagree on a role or blob. This requires successful uniform admission. |
| **IxVM-A displayed proofs** | `Ix.Cert.IxVMBridge.ixvm_two_run_soundness_cli`, `IxVM.Refinement.Endpoint.displayed_theorem_fidelity` | `IxVM_A_Refinement/Endpoint/DisplayedEvidence.lean`, `IxVM_A_Refinement/Endpoint/DisplayedFidelity.lean` | The direct CLI frame and binding gate select the same observed runs for the theorem, dependency, wrapper and family results. The probabilistic statement retains the program and key hypotheses. |
| **IxVM-C proof consumers** | `IxCC.AiurBackend.IxVMCertChain.fullClaimReceipt`, `IxCC.AiurBackend.IxVMCertChain.fullClaimReceipts`, `IxCC.AiurBackend.IxVMCertChain.fullClaimFrames`, `IxCC.AiurBackend.IxVMCertChain.CompiledReceipt.bindingAt` | `IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/CompiledConsumer.lean`, `IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/DisplayedClaims.lean`, `IxCCAiur/IxCCAiur/IxVM/ReceiptConsumers.lean` | The leaf and paired conclusions yield the actual verified inputs at the displayed digests. The field agreement includes the table, validator, subject and optional roots up to collisions involving the run. |
| **Displayed claim bounds** | `Refine.EndToEnd.ShippedLinkGateSound.shipped_link_gate_single_run_displayed`, `Refine.EndToEnd.ShippedLinkGateSound.shipped_link_gate_two_run_displayed` | `IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/SelectedSoundness.lean` | Under the checked-link and translation hypotheses, the single-run and paired-run events quantify over the CLI serialization of each displayed claim. The bounds retain the same work terms, binding policy and collision alternatives. |
| **Pinned direct proofs** | `Ix.Cli.RetiredKeys.checkDirect_bytes`, `Refine.EndToEnd.CliAcceptanceEvent.cli_direct_accept_displayed`, `Refine.EndToEnd.CliAcceptanceEvent.cli_two_run_accept_displayed` | [Key check](../Ix/Cli/RetiredKeys.lean), [acceptance events](../IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/PinnedAcceptance.lean) | On the pinned route the direct check hashes the verifier's actual key bytes in Lean and checks the entry. If the pin names the release key, different bytes witness a collision. Otherwise acceptance at the displayed bytes gives the corresponding event under the experiment's log and output premises. |
| **Proof-level theorem comparison** | `Ix.Cert.BackendAgreement.check_singleton_of_leaf`, `Ix.Cert.BackendAgreement.check_member_of_leaf` | `IxCCAiur/IxBackendAgreement.lean` | The same comparison follows from the compiled proof-level leaf conclusion without assuming a separate deterministic execution or a preimage of its structured parameter format. |
| **Shard replay and coverage** | `IxCCAiur.IxVM.ShardCoherence.checkAssumed_iff`, `IxCCAiur.IxVM.ShardCoherence.verifyFrames_sound`, `IxCCAiur.IxVM.ShardCoherence.verifyManifest_sound`, `Aggr.auditAggregateConstantsWith_coverage` | `IxCCAiur/IxCCAiur/IxVM/ShardCoherence.lean`, `IxCCAiur/IxCCAiur/IxVM/ShardFrames.lean`, `IxCCAiur/IxCCAiur/IxVM/ShardManifest.lean`, `Ix/Cert/Aggr/ClaimCoverage.lean` | The frame checker verifies each leaf and replays assumed copies against prior owners. The CLI coverage audit proves both inclusions and absence of duplicate subjects or residual assumptions. The frame checker requires the frames separately. |
| **All environment addresses** | `Aggr.auditAggregateConstants_all`, `Ix.Cli.FormalAggregate.requireCoverage_all`, `Ix.Cli.FormalAggregate.excluded_from_statement` | [Environment coverage](../Ix/Cert/Aggr/EnvironmentCoverage.lean), [CLI coverage](../Ix/Cli/AggregateCoverage.lean) | After the aggregate audit, passing `--require-all` means every environment key occurs exactly once in the public subject tree. The exclusion list reports precisely the addresses absent from that tree. |
| **Full environment replay** | `IxCCAiur.IxVM.ShardCoherence.verifyEnvironment_sound`, `IxCCAiur.IxVM.ShardCoherence.matchesRecords_read` | [Record replay](../IxCCAiur/IxCCAiur/IxVM/ShardEnvironment.lean) | With a successful replay and outside the stated collision case, every input constant has an in-bounds storage window whose bytes hash to its key and parse in the owning shard. The replay checks overlapping blob reads and requires every leaf to read the same role table as the environment under the committed pin policy. This result requires the public frames. |
| **Theorem bodies in a partition** | `IxCCAiur.IxVM.ShardCoherence.EnvironmentResult.theorems`, `IxCCAiur.IxVM.ShardCoherence.extracted_environment`, `IxCCAiur.IxVM.ShardCoherence.prob_environmentFailure_le` | [Owner checks](../IxCCAiur/IxCCAiur/IxVM/OwnerChecked.lean), [physical slots](../IxCCAiur/IxCCAiur/IxVM/EnvironmentTheorems.lean), [root events](../IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/ShardEnvironment.lean) | The replay identifies the owner’s actual kernel call on the decoded type and proof. The statement has a witness in the common model. This includes theorem members at their canonical projected addresses, even if their projections have no separate record. Connecting the replay to a proof requires routes in the extracted tree at that root. |
| **Host file entries** | `Ix.HostAdmission.FileFidelity.openings`, `Ix.HostAdmission.Checked.singletons`, `Ix.HostAdmission.Checked.hints_source`, `Ix.HostAdmission.FileFrame.check_change_hints` | `Ix/HostAdmission/Openings.lean`, `Ix/HostAdmission/Singletons.lean` | The checked file supplies each opened record. The singleton result distinguishes declarations, quotient checks and inert entries. Replacing hints preserves the frame check. This gives no guarantee that it preserves the verdict. |
| **Host selection** | `Ix.Cli.CheckLeanCmd.wholeEntry_scope`, `Ix.Cli.CheckLeanCmd.checkWhole_no_subset`, `Ix.Cli.CheckLeanCmd.runExit_whole` | `Ix/Cli/HostPins.lean` | A whole-file result requires the complete selection. A successful diagnostic subset run supplies no such result. |
| **Published theorem addresses** | `Ix.Cert.UniformTheorem.check_singleton_aligned`, `Ix.Cert.UniformTheorem.check_member_aligned`, `Ix.Cert.UniformTheorem.check_singleton_default`, `Ix.Cert.UniformTheorem.check_member` | `IxVM_A_Refinement/Endpoint/CompilerMember.lean` | The source transfer covers singletons and physical slots in mutual blocks. It requires compiler acceptance, host acceptance and matching keys, with the stated coverage of sibling projections for a block. Two different openings at the same hash give the collision alternative. |
| **IxVM-A typing walk** | `Ix.Cert.IxVMBridge.ixvm_single_run_walk` | `IxVM_A_Refinement/Endpoint/SingleWalk.lean` | One typing proof under an admitted table gives the observed seed and dependency walk. Full validation of the binding table still uses the binding proof. |
| **IxVM-A recursor checks** | `IxVM.Refinement.Endpoint.recursor_guards`, `IxVM.Refinement.Endpoint.circuit_binding_recPins` | `IxVM_A_Refinement/Endpoint/RecursorDispatch.lean`, `IxVM_A_Refinement/Endpoint/FamilyOrder.lean` | The walk supplies the observed K and safety checks. The family result relates the physical record fields to the shape list by the kernel’s recursor checks. |
| **Statements and proofs across the three checkers** | `Ix.Cert.BackendAgreement.Agreement.singleton_binders`, `Ix.Cert.BackendAgreement.Agreement.member_binders` | `IxCCAiur/IxBackendBinders.lean` | For every expression form, the stored statements agree after inlining lets and resetting binder metadata. IxCK retains the raw proof. Both VMs store annotations of it. The comparison keeps the collision alternatives described below. |
| **Expression conversion** | `Ix.Cert.BackendAgreement.Binders.readRoot`, `Ix.Cert.BackendAgreement.Binders.RootDecodes.exact`, `Ix.Cert.BackendAgreement.Sharing.slots`, `Ix.Cert.BackendAgreement.SelfKeys.member`, `Ix.Cert.BackendAgreement.Literal.align` | `IxCCAiur/IxBackendBinders/Reading.lean`, `IxCCAiur/IxBackendBinders/SharingLookup.lean`, `IxCCAiur/IxBackendBinders/SelfKeys.lean`, `IxCCAiur/IxBackendBinders/Literal.lean`, `IxCCAiur/IxBackendBinders.lean` | The readers agree on shared expressions, physical member keys, literal values, projection keys and universe arguments when their input tables and blobs agree. |
| **Kernel annotation** | `Ix.Kernel.Rules.Annot.annotOf`, `Ix.Kernel.Rules.Annot.annotOf_of_reset` | `IxCK/Kernel/Verify/Rules/AnnotOf.lean` | For a scoped expression, the annotation rules preserve the result of capture-avoiding let substitution up to binder metadata. This includes both ways the kernel substitutes a let value. |
| **Shared definition dependencies** | `Ix.Cert.BackendAgreement.Agreement.definitions`, `Ix.Cert.BackendAgreement.DefinitionOrigin.singleton`, `Ix.Cert.BackendAgreement.DefinitionOrigin.member`, `Ix.Cert.BackendAgreement.DefinitionSource.native` | `IxCCAiur/IxBackendBinders/Dependencies.lean`, `IxCCAiur/IxBackendBinders/DefinitionOrigin.lean`, `IxCCAiur/IxBackendBinders/DefinitionSource.lean` | For common singleton and mutual definitions, one pair of VM environments gives the same annotated types and values as the host, up to binder metadata or a stated collision. Each environment may use its own reducibility hints. |
| **Theorem and opaque dependencies** | `Ix.Cert.BackendAgreement.DefinitionSource.compareHeader`, `Ix.Cert.BackendAgreement.DefinitionSource.compareMemberHeader` | `IxCCAiur/IxBackendBinders/Headers.lean` | For a common canonical record and a lookup of the expected kind in both VMs, the stored types and universe parameters agree up to the same annotation and collision conditions. Opaques expose only their headers. |
| **Standard axiom dependencies** | `Ix.Cert.BackendAgreement.DefinitionSource.compareAxiom` | `IxCCAiur/IxBackendBinders/AxiomHeaders.lean` | Common canonical records at the `propext` and `Classical.choice` keys determine the stored type and universe parameters when both VMs install an axiom header. The same annotation and collision conditions apply. |
| **Shared kernel basis** | `Ix.Cert.BackendAgreement.Dependencies.exactBasis` | `IxCCAiur/IxBackendBinders/Transitive.lean` | For every reserved key present in the host and compiled checker, all three lookups equal the entire pinned declaration. Native presence follows from the binding table and its inclusion in the typing environment. |
| **Compiled family provenance** | `IxCCAiur.IxVM.FamilyInstallation.ofRun`, `IxCCAiur.IxVM.FamilyInstallation.lookup`, `IxCCAiur.IxVM.FamilyInstallation.checked` | `IxCCAiur/IxCCAiur/IxVM/FamilyInstallation.lean`, `IxCCAiur/IxCCAiur/IxVM/FamilyOrigin.lean`, `IxCCAiur/IxCCAiur/IxVM/FamilyReading.lean` | In a self-contained compiled check with byte-valued parameters, a non-reserved, non-auxiliary inductive, constructor or recursor lookup identifies the authenticated family and recursor records. Recursor rules retain constructor keys, field counts and right-hand sides up to annotation. |
| **Recursor universe order** | `IxCCAiur.IxVM.RecursorLevels.remap`, `IxCCAiur.IxVM.RecursorLevels.undeclared`, `IxCCAiur.IxVM.RecursorLevels.binderParams`, `IxCCAiur.IxVM.RecursorLevels.parameters`, `IxCCAiur.IxVM.RecursorLevels.resolve_eq` | `IxCCAiur/IxCCAiur/IxVM/RecursorLevels.lean` | The compiled reader and IxCK use the same parameter order in recursor levels. An index outside the declared range stays outside it, including the first index after the elimination parameter and block variables. |
| **Recursor expressions** | `Ix.Cert.BackendAgreement.Binders.readRootWith`, `Ix.Cert.BackendAgreement.RecursorReading.conversion`, `Ix.Cert.BackendAgreement.RecursorReading.checked`, `Ix.Cert.BackendAgreement.RecursorReading.uniform` | `IxCCAiur/IxBackendBinders/Reading.lean`, `IxCCAiur/IxBackendBinders/RecursorReading.lean` | A user recursor lookup in a compiled run determines its physical record. A canonical opening of that owner in an accepted host stream gives agreement up to annotation for each successful type or rule reading in the same universe and blob context, or a stated collision. |
| **User inductive and constructor dependencies** | `Ix.Cert.BackendAgreement.Family.host`, `Ix.Cert.BackendAgreement.Family.ctorBound`, `Ix.Cert.BackendAgreement.Family.input`, `Ix.Cert.BackendAgreement.Family.compare`, `Ix.Cert.BackendAgreement.Family.common` | `IxCCAiur/IxBackendBinders/FamilyHost.lean`, `IxCCAiur/IxBackendBinders/FamilyMember.lean`, `IxCCAiur/IxBackendBinders/Families.lean` | A common family opening gives agreement on stored types and universe parameters, with explicit alternatives for a rechecked telescope or a record or blob collision. The physical constructor index bound follows from parsing the block. |
| **Transitive dependencies** | `Ix.Cert.BackendAgreement.Agreement.transitiveValues`, `Ix.Cert.BackendAgreement.Dependencies.followFamilies`, `Ix.Cert.BackendAgreement.Dependencies.followValues`, `Ix.Cert.BackendAgreement.Agreement.transitive`, `Ix.Cert.BackendAgreement.Dependencies.follow` | `IxCCAiur/IxBackendBinders/Transitive.lean` | The stronger result follows finite paths from the selected theorem through stored types, definition bodies and recursor rules. The VMs reach the same reading or follow the same prefix to a coverage boundary or collision. |
| **Named source statement** | `Ix.Cert.BackendAgreement.named_singleton`, `Ix.Cert.BackendAgreement.named_member`, `Ix.Cert.BackendAgreement.BinderAgreement.named` | `IxCCAiur/IxBackendBinders/Compiler.lean` | Given the compiler transfer and the three-checker comparison at the same host lookup, the renamed quotient statement agrees with all three stored statements after resetting binder metadata, subject to the same collision alternatives. |
| **IxVM-C reference keys** | `IxCCAiur.IxVM.CollectorKeys.annot_refsIn`, `IxCCAiur.IxVM.CollectorKeys.singleton_keys`, `IxCCAiur.IxVM.CollectorKeys.singleton_type_keys`, `IxCCAiur.IxVM.CollectorKeys.singleton_theorem_keys` | `IxCCAiur/IxCCAiur/IxVM/CollectorKeys.lean` | The stored singleton statement and proof draw constant references from the record and role table. The wire decoder has no model-key override. |
| **Root and shard witnesses** | `IxCCAiur.IxVM.ShardCoherence.verifyAudited_sound`, `IxCCAiur.IxVM.ShardCoherence.verifyWitnesses_spec`, `IxCCAiur.IxVM.ShardCoherence.checkTreeRoutes_sound`, `IxCCAiur.IxVM.ShardCoherence.extracted_root`, `IxCCAiur.IxVM.ShardCoherence.prob_manifestFailure_le` | `IxCCAiur/IxCCAiur/IxVM/ShardAudit.lean`, `IxCCAiur/IxCCAiur/IxVM/ShardWitness.lean`, `IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/ShardRoot.lean`, `IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/ShardEvent.lean` | With the replayed frames and checked routes in the extracted tree, the coverage and consistency conclusion uses the existing compiled leaf bound. The aggregate root alone does not give the route witnesses. |
| **Sharded root event** | `Refine.EndToEnd.CompiledIxVMAggrE2E.topoRootFails_implies_leafFails`, `Refine.EndToEnd.CompiledIxVMAggrE2E.prob_topoRootFails_le` | `IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/RootCoverage.lean` | For the stated witnesses and ordering hypotheses the conditional root failure implies a leaf failure in the same experiment. |
| **Kernel theorem lookup** | `Ix.Kernel.theoremAt_of_lookup`, `Ix.Kernel.TheoremAt.reference`, `Ix.Kernel.TheoremAt.not_false` | `IxCK/Kernel/Admission/TheoremAt.lean` | A theorem stored at the reader's key has the declared universe parameters and an annotated statement with a witness in every model. A direct reference retains its key and universe arguments. |
| **IxCK uniform admission** | `Ix.Kernel.Admission.checkUniformWith_theoremAt`, `Ix.Kernel.Admission.checkUniformTieredUsing_theoremAt`, `Ix.Kernel.Admission.checkUniformWith_omittedTheoremAt`, `Ix.Kernel.Admission.checkUniformTieredUsing_omittedTheoremAt` | `IxCK/Kernel/Admission/TheoremConsumer.lean` | Direct kernel results cover the selected theorem, including an omitted member projection reconstructed from its owner. |
| **IxCK and IxVM-A** | `IxVM.Refinement.Endpoint.uniform_singleton_reads`, `IxVM.Refinement.Endpoint.uniform_member_reads` | `IxVM_A_Refinement/Endpoint/HostAgreement.lean`, `IxVM_A_Refinement/Endpoint/HostMemberAgreement.lean` | Under the same binding, standard prelude and compatible blobs, the host supplies IxVM-A’s reading relation for the statement and raw proof. This result alone has no circuit-run premise. A projected member needs the sibling projections in the host input. |
| **IxCK and IxVM-C** | `IxCCAiur.IxVM.RoleAgreement.lookup_of_bytes`, `IxCCAiur.IxVM.RoleAgreement.keyEq_of_bytes`, `IxCCAiur.IxVM.LevelReading.lookup`, `IxCCAiur.IxVM.LevelReading.resolve` | `IxCCAiur/IxCCAiur/IxVM/RoleAgreement.lean`, `IxCCAiur/IxCCAiur/IxVM/LevelReading.lean` | Successful decoding of the same binding and the compiled table check give the same role and key for every 32-byte address. The universe lookups agree with the kernel reader, including lists of universe arguments. |
| **Three checkers on one theorem** | `Ix.Cert.BackendAgreement.check_singleton`, `Ix.Cert.BackendAgreement.check_member` | `IxCCAiur/IxBackendAgreement.lean` | The three results refer to the same canonical theorem, its statement and proof fields, and the same reference keys. For trees of applications, sorts and references, the stored statements agree exactly. |
| **IxVM-A family order** | `IxVM.Refinement.Endpoint.circuit_binding_family_order`, `IxVM.Refinement.Endpoint.ordered_family_same_binding`, `IxVM.Refinement.Endpoint.circuit_replayed_family_order` | `IxVM_A_Refinement/Endpoint/FamilyOrder.lean` | Independent readings of a selected family at a common binding and block agree on the elimination offset and ordered entries unless their hashed bytes collide. |
| **IxVM-C parameter readers** | `IxCC.AiurBackend.ParamsEntry.read_params_sound_N_empty`, `IxCC.AiurBackend.ParamsEntry.read_params_stream_sound_N_empty`, `IxCCAiur.IxVM.ParamsChannels.readParams_channels`, `IxCCAiur.IxVM.ParamsChannels.readParamsStream_channels` | `IxCCAiur/IxCCAiur/ParamsEntrySound.lean`, `IxCCAiur/IxCCAiur/IxVM/ParamsChannels.lean` | Both readers construct an empty reserved field. Their stream reads and count queries omit channel 7. |
| **IxVM-C projected theorem** | `IxCC.AiurBackend.IxVMCertChain.IxVMKernelConclusion.canonicalMemberTheorem`, `IxCC.AiurBackend.IxVMCertChain.definitionProjectionBytes_eq`, `IxCCAiur.IxVM.ProjectionIndex.serWProjConstant7_inj` | `IxCCAiur/IxCCAiur/IxVM/CanonicalMember.lean`, `IxCCAiur/IxCCAiur/IxVM/ProjectionIndex.lean` | For a Check naming a canonical member projection, the owner and index identify the statement and proof slots. The accepted run supplies the index bounds. |
| **IxVM-A reconstruction** | `IxVM.Refinement.NativeReplay.circuit_native_reconstruction` | `IxVM_A_Refinement/Endpoint/NativeReplay.lean` | Structural reconstruction calls in accepted traces replay with the model payload reader disabled, for the same arguments and initial heap. |
| **IxVM-C recursor selection** | `IxCCAiur.IxVM.verify_advice_irrelevant`, `IxCCAiur.IxVM.RecursorIndex.candidate_of_parse`, `IxCCAiur.IxVM.RecursorIndex.authenticated`, `IxCCAiur.IxVM.RecursorIndex.load_authenticated` | `IxCCAiur/IxCCAiur/IxVM/PureVerify.lean`, `IxCCAiur/IxCCAiur/IxVM/RecursorIndex.lean` | Updating the reserved advice field cannot change the verdict. The index derives the selected recursor from a record and an inductive projection whose bytes match their addresses. |
| **IxCK selected theorem** | `Ix.HostAdmission.Checked.theoremAt` | `Ix/HostAdmission/TheoremConsumer.lean` | A theorem opened in a checked artifact by its own hash or a member projection belongs to the logical check. The proof retains the actual type inference, comparison and lookup. |
| **IxVM-A selected theorem** | `IxVM.Refinement.Endpoint.displayedConsumer_theorem` | `IxVM_A_Refinement/Endpoint/TheoremConsumer.lean` | With the displayed two-run conclusion and a matching caller view, a covered theorem has the caller's reading, a stored annotated statement and proof, and a model, or the run exhibits a hash collision. |
| **IxVM-C selected theorem** | `IxCC.AiurBackend.IxVMCertChain.IxVMKernelConclusion.theoremAt`, `IxCC.AiurBackend.IxVMCertChain.IxVMKernelConclusion.canonicalTheorem` | `IxCCAiur/IxCCAiur/IxVM/TheoremConsumer.lean` | A self-contained Check with a non-basis target gives the actual kernel run, proof typing and the kernel lookup for a singleton theorem or a projected theorem at any parsed member index, subject to the stated collision alternatives. |
| **IxVM-A wrapper bindings** | `IxVM.Refinement.Endpoint.bindingClaim_wrappers` | `IxVM_A_Refinement/Endpoint/Companions.lean` | For a decoded binding claim and its observed verification run, each wrapper is tied to a hashed record and the identity check at its expected arity, or the run exposes a hash collision. |
| **IxVM-C wrapper bindings** | `IxCCAiur.IxVM.verifyBindingStore_wrappers` | `IxCCAiur/IxCCAiur/IxVM/BindingWrappers.lean` | An accepted binding includes each wrapper role. Its installed definition takes one universe parameter and returns the first argument at the role’s arity. |
| **IxVM-A two-run consequence** | `Ix.Cert.IxVMBridge.Consumer2.recursorFidelity` | `IxVM_A_Refinement/Endpoint/RecursorConsumer.lean` | For matching binding and typing claims in scope, the two observed runs in the STARK consumer give recursor fidelity on the claimed environment or a hash collision. |
| **IxVM-C binding consequence** | `IxCC.AiurBackend.IxVMCertChain.IxVMKernelConclusion.bindingWrappers` | `IxCCAiur/IxCCAiur/IxVM/BindingConsumer.lean` | For a binding claim, the compiled verifier’s conclusion gives the installed wrapper definitions from the store selected by the public digest. |
| **Guarded compiled IxVM-C** | `Refine.EndToEnd.CompiledIxVMGuarded.compiledIxVM_guarded_withCap_133` | `IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/CompiledIxVMGuarded.lean` | The linked fused driver and pinned per-chip certificate yield the compiled conclusion under the fixed-trace shape, weighted cap, degree and row checks. The byte-ROM round term has denominator $2^{133}$. Collision and simulation terms remain separate. |
| **Multi-STARK Batch (Inner `v6`)** | `Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_pinned_keyed_field_tight`, `Ix.Cert.Security.guardedField_soundness_133`, `Ix.Cert.Security.guardedMemo_soundness_133`, `Ix.Cert.Security.guardedTrimmed_soundness_133`, `Ix.Cert.Security.guardedArity_soundness_133`, `Ix.Cert.Security.guardedPerChannel_soundness_133` | `Ix/Cert/MultiStark/PinnedSoundness.lean`, `Ix/Cert/Security/GuardedField.lean`, `Ix/Cert/Security/GuardedCounts.lean`, `Ix/Cert/Security/GuardedArity.lean`, `Ix/Cert/Security/GuardedPerChannel.lean` | Full-cap field balance has $\varepsilon_{\text{rbr}} \le \tfrac{3}{4}\cdot 2^{-128}$ ($\theta = 569/1024, L=5$). Under the fixed-trace inner shape, degree, shard and row gates the round term tightens to $\tfrac{3}{4}\cdot 2^{-133}$ ($\theta = 553/1024, L=7$). Ix's message and row policy yields the integer memo check. Under the guarded sender weight cap the same witness balances integer counts after trimming trailing zeroes. With checked lookup and public widths it also preserves raw counts for messages whose trimmed length exceeds the short-width cutoff, and via `GuardedPerChannel` for any tag-determined channel subset or ungrouped `keyPrefixArityOk 2` key (on both shipped grouped keys, all static 2-prefix channels have unique width, while grouped dynamic lookups retain the mixed-width obstruction). See [the key-specific limits](security.md). |
| **Outer STARK (`IXSTARK6` v3, 1..8 hops)** | `Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict`, `Ix.Cert.MultiStark.OuterCompact.outerVerify_sound`, `Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_bits_123_7`, `Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_pinnedVk_bits_123_7`, `Ix.Cert.ProgramBridge.outerVerify_tiling2Single_sound_of_outerVerify`, `Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_sound_of_outerCompactStrict`, `Ix.Cert.MultiStark.OuterCompiled.verifyEp1CompactPinned_sound_bits_124_ep1`, `Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedPinned_sound_bits_124_ep1` | `Ix/Cert/MultiStark/OuterCompact.lean`, `Ix/Cert/MultiStark/OuterSound.lean`, `Ix/Cert/MultiStark/OuterZkSound.lean`, `Ix/Cert/MultiStark/OuterCompiledPinned.lean`, `Ix/Cert/MultiStark/OuterCompiledPinnedSound.lean`, `Ix/Cert/ProgramBridge/OuterTiling2Sound.lean` | Strict native Lean verification and classical byte-ROM soundness (bits of hashing work) for transparent `--mode stark` (124b; defaults to `--profile compact` `ULTRA_COMPACT_400KB_ZK` + 1-hop `compiled-trace-v1`; pass `--profile balanced` for `COMPACT_400KB_BALANCED`, `--profile fast` for `COMPACT_400KB_FAST`, and `--hops 4` / `--tiling2-bundle` for `lean-tiling2-v1` with `lb=5` presets), hiding `--mode stark-zk` (123.7b/123b, including pinned-VK `fixed.isEmpty`), 1..8-hop `LeanTiling2V1` (`outerClaimOkTiling2Checked`), and standalone key-pinning compiled EP1 verifier ELFs `verifyEp1CompactPinned` (CLI default `"compact"`) and `verifyEp1BalancedPinned` (`"balanced"`), both verified end-to-end by Route D (`Scripts/VerifyEp1Elf.lean`). The shipped 4-hop `lean-tiling2-v1` ladder (`tools/ep1-tiling2/manifest.json`) is not covered by a multi-hop composition theorem: these theorems bound the one outer (hop-4) verifier. The composition theorems for a ladder whose first hop has the 18-word `CompressWrap` claim (`IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/WideFirstHopMultiHopE2E.lean`, `ShippedWideFirstHopE2E.lean` and `ShippedWideFirstHopLiveClaimE2E.lean` there, not rows of this table) have no instance at the shipped ladder: their wide pinned first hop is the unsegmented one-shard lowering with no batch messages, while the shipped first hop is a segmented batch whose proofs carry memory-segment boundary messages, and the link and key hypotheses of the tiling2 hops are not discharged for the pinned keys ([security.md](security.md), shipped-ladder item). |
| **Post-Quantum QROM** | `Ix.Cert.Security.innerV6_keyOk_stdQro61_5`, `Ix.Cert.Security.ixVm2p23_4096sh_fixedKeygenBase_stdQro64_uncond`, `CertiFri.P3.GoldilocksExt3.stdQro64_verifyBatchTensorPinned_v6_concrete_uncond_checked`, `CertiFri.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1_concrete_uncond_checked`, `Refine.EndToEnd.CompiledIxVMOuterQrom`, `Refine.EndToEnd.CompiledIxVMFullQrom` | `Ix/Cert/Security/SecurityAudit.lean`, `IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/CompiledIxVMOuterQrom.lean`, `IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/CompiledIxVMFullQrom.lean` | Single-verifier compressed-oracle and Zhandry standard-QRO bounds (in quantum oracle queries) in the ideal-sponge model, per verifier call. **About 61.5 bits** for any inner key that passes `keyOk`, at the full cap. **64.0 bits** needs tighter shape and height caps. Of the theorems named here, the `ixvm-2p23` one also needs `balanceKeyOk`, which both pinned compiled keys fail, so it does not apply to the default backend; the theorem for the pinned IxVM-C key shape is named under "Applying these results to a proof" and is reached only through `ix verify --qrom64` on a direct batch. No verifier check enforces the 64.0-bit caps for aggregation, recursion or Endpoint 1 proofs. The eight-hop union figures (about 60.0 and 62.5 bits) are for an explicit chain in which every hop's proof is output and checked; that is not what a compact proof contains. **Single-outer QRO composition for narrow recursion assumes local `ChildKnowledge`**. |
| **Aggregation (19 Shapes `0..18`)** | `Ix.Cert.Aggr.aggregated_root_sound`, `Ix.Cert.Aggr.aggregated_root_checkEnv_sound`, `Ix.Cert.Aggr.aggregated_root_linked_checkEnv_sound`, `Ix.Cert.Aggr.aggregated_root_catalog_sound`, `Ix.Cert.Aggr.aggregated_root_dynamicLink_sound` | `Ix/Cert/Aggr/EndToEnd.lean` | Deterministic composition across all 19 aggregation shapes (`0..18`), Mode 2 (`10→14`/`11→15`) vs Mode 3a (`12`/`13`) isolation, and `A7` axiom preservation. Each takes an `AcceptedAggrTree` as an explicit witness, with a well-founded dependency relation (`hWf`) and a per-node step (`hStep`) as hypotheses. No theorem extracts that tree from an accepted aggregate proof, and the CLI does not reconstruct it. |
| **Probabilistic Recursive Composition** | `Ix.Cert.Aggr.RecursionPcdDepth.ix_aggregation_consumer_sound_pcd_depth` | `Ix/Cert/Aggr/RecursionPcdDepth.lean` | Probabilistic classical byte-ROM composition over arbitrary-depth aggregation trees down to leaf consumer statements. The bound is conditional on `ChildKnowledgeAfter` with loss `κ` chosen by the caller, and takes the key checks and `L : IxVMLink` as hypotheses. `ChildKnowledgeAfter` is an assumption: no theorem proves it for the shipped aggregation verifier, and the model verifier these statements use does not check the batch policy before relying on it. |
| **Certified x86-64 Compiler (`IxCC`)** | `IxCC.Correct.Ep1Bridge.verify_sound` (Route D; `IxMP` `mulFast`) | `IxCC/IxCCCorrect/Ep1Bridge/Shipped.lean`, `IxCC/IxCCGrounding/`, `IxCC/IxMP/` | Verified compilation from Ixon to x86-64 ELF / object files with embedded certificates and **0** native externs (`IxCC/docs/trusted-externs.json`, `check-build-graph`). `ixcc verify-exe` rechecks an executable against its embedded certificate. `ixcc check-cert` replays a certificate against the closure only: it reads no executable and reports the level `replay-only`. `verify_sound` is the theorem of the Route D checker, which takes a successful run of that checker as its hypothesis; it is not a theorem about either command. The [Route D checker](../IxCC/docs/ep1-bridge.md) applies a stored theorem to grounded stdin traces. The [EP1 check](../Scripts/VerifyEp1Elf.lean) pins the expected program and theorem. |

### Theorem inputs

The [binder inventory](claim-binders.md) gives the inputs and status for
each theorem in this table, each CLI theorem citation, and each theorem
in the compiled IxVM manifest. The inventory includes conditions inside
quantified results. CI compares the index with the built Lean declarations.

**What a host receipt establishes about decoded records.** [`Checked.fidelity`](../Ix/HostAdmission/Fidelity.lean)
ties the checked statement's binding and content root to a permutation of all
the original constant records with their exact bytes and to the artifact's
blob table. It supplies the decoding in that order and the corresponding
logical reading, checked prefixes and model. The typing tier has its own
reading over the full stream.

- [Definition values](../IxCK/Kernel/Admission/ValueFidelity.lean) cover
  singletons and each physical position in a definition block. The reader
  may rewrite a projection before checking. Denotation is proved for the
  installed annotated definition body. A theorem stores the effective proof
  before annotation. An opaque exposes its checked header, except for the
  compiler-trust case that installs nothing.
- [Inductive members](../IxCK/Kernel/Admission/BlockFidelity.lean) cover
  primary inductive records, including the permutation between physical
  positions and motive order. Basis hits install the canonical declarations.
  Other blocks retain their actual former checks, including telescope
  normalization, constructor order and types, and the final recursor lookups.
  At each rule position, the installer checks the reader's constructor key
  against the generated major and preserves the field count and the annotated
  right-hand side. This includes rules for outside container types.
- [Recursor coverage](../Ix/HostAdmission/Fidelity.lean) ties every physical
  recursor in the logical stream to its own record and position in a checked
  family, even when the records have different owners. The final lookup
  retains both indices and the ordered constructor keys and field counts,
  including for basis pins. The host selects its
  [prelude from the artifact](../Ix/HostAdmission/FamilyRecords.lean).
  For a caller-supplied prelude the generic result guarantees a primary
  index entry. A fallback copy can refer to a family outside the input.
  [Twin-only declarations](../IxCK/Kernel/Admission/TwinFidelity.lean) lack
  a type former and cannot pass uniform installation, including twins
  grouped by family or appended to an inductive block.
- [Binder data](../IxCK/Kernel/Verify/BinderFidelity.lean) are certified on
  the inference paths of the checked terms. For non-basis recursors,
  the type and every installed rule body preserve the generated binders’
  codomain zero-ness predicates under the [wrapper relation](../IxCK/Kernel/Semantics/Inductives/WrapRel.lean).
  These results do not assert that unused wire metadata was checked or that the annotations of a
  constant assumed by another shard agree with its owner's annotations.

**What a claim covers.** A `Check` claim names one constant by its hash.
A `CheckEnv` claim names a tree of selected addresses by its root. The file
carrying those records can contain unrelated declarations. Neither claim
requires a host receipt. For a selected theorem, the soundness argument must
connect its address to the statement the checker validated. For example, a
projection into a mutual block identifies both the block and the position
of the member. A model of an environment alone does not identify that member.

**Following one theorem hash.** The public digest in a VM proof commits to a
claim. In a `Check` claim, the subject field is the hash of the requested
constant. To identify a theorem, supply the bytes for that hash. For a member
projection, also supply the referenced block. Comparing display names cannot
identify the theorem. The reader interprets references under the claim's
binding and the definitions in its dependencies.

- [IxCK](../IxCK/Kernel/Admission/TheoremConsumer.lean) can start from a
  successful uniform kernel call and the selected bytes. If a projection
  record is absent, the reader reconstructs its address from the block and
  member index. The [host receipt result](../Ix/HostAdmission/TheoremConsumer.lean)
  and its omitted-projection corollary reuse this proof. The host resolves the member in the original block order
  and shows how the reader formed the statement and effective proof,
  including a possible projection rewrite. It gives the type check in the
  actual preceding environment, even when the artifact has a separate typing tier.
- [IxVM-A](../IxVM_A_Refinement/Endpoint/TheoremConsumer.lean) starts from
  the [displayed two-run result](../Ix/Cert/IxVMBridge/Displayed.lean).
  Given an in-scope claim, its matching binding, and the caller's self-hashed
  view and theorem reading, it identifies the bytes hashed by the typing run.
  It covers singletons, projections and theorem members of block seeds.
  The stored statement and proof agree with that reading up to the VM's
  annotation relation, unless there is a hash collision.
- [IxVM-C](../IxCCAiur/IxCCAiur/IxVM/TheoremConsumer.lean) starts from the
  [compiled kernel conclusion](../IxCCAiur/IxCCAiur/IxVMCertChain.lean)
  and the caller's serialized claim and role table. A self-contained `Check`
  for an ordinary key gives the exact collector and kernel calls. The
  [typing derivation](../IxCK/Kernel/Model/StoreCompanions.lean) checks the
  stored proof against its stored statement. The caller's theorem bytes
  determine the type and proof slots for a singleton or a
  [canonical member projection](../IxCCAiur/IxCCAiur/IxVM/CanonicalMember.lean).
  Both results use IxCK's canonical decoder. For projections, the member
  theorem derives the index bounds from the parsed block and projection.
  The [wire refinement](../IxCCAiur/IxCCAiur/IxVM/WireLift.lean)
  and the successful lookup identify the same Ixon declaration, including
  its statement and proof fields. A byte mismatch at a committed address yields a
  collision involving the run. The collector cannot override reference keys.
  The context's axiom and binding policy still matters.

IxCK and IxVM-C use the [same kernel lookup theorem](../IxCK/Kernel/Admission/TheoremAt.lean).
It permits the host to retain the proof before annotation and the trie to
retain it after annotation. Each path separately establishes its stronger
storage rule. This common result concerns the statement **after decoding**.

The [three-way theorems](../IxCCAiur/IxBackendAgreement.lean) compare a
successful uniform call with IxVM-A's displayed two-run conclusion and
IxVM-C's compiled conclusion. All three must cover the same ordinary theorem,
with the same admitted binding, standard host prelude and compatible literal
blobs. For a mutual block the comparison uses the selected projection and the
host's copies of the sibling projections. A reference to another member uses
its physical index even if the host installed the declarations in another order.

The [role proof](../IxCCAiur/IxCCAiur/IxVM/RoleAgreement.lean) shows that
the same binding bytes determine the same key for every address. The
[statement and proof comparison](../IxCCAiur/IxBackendBinders.lean)
covers all twelve expression forms. It preserves variable indices, binder
domains and bodies, projection keys and field indices, constant keys and
universe arguments. It follows each shared subterm back to the earlier
entries available when the reader converted it.

The host stores the proof it read. Both VMs store annotations of it.
All three store annotations of the same statement. The
[annotation theorem](../IxCK/Kernel/Verify/Rules/AnnotOf.lean) makes this
precise. Inlining lets by capture-avoiding substitution and resetting binder
metadata on the raw expression yields the stored expression with its binder
metadata reset. For [application trees](../IxVM_A_Refinement/Endpoint/ApplicationReading.lean)
whose leaves are sorts and references, the stored statements agree exactly.
Each model interprets its own stored statement. The binder's
`PropWhen` data affect the [interpretation of functions and dependent
types](../IxCK/Kernel/Denotes.lean). Agreement after resetting this data
is a syntactic result. It does not identify the denotations in different
models or justify interpreting an unannotated binder as written.

The comparison retains the claim, role-table and constant collision
alternatives. A disagreement on a literal blob requires distinct bytes in
the native view and the compiled run that both hash to the same address
in the owner's reference table. The [named statement result](../IxCCAiur/IxBackendBinders/Compiler.lean)
also requires the compiler transfer for the same theorem. It compares the
renamed quotient statement with the checker results, leaving the reference
reader's own proof rewrite separate.

The [definition comparison](../IxCCAiur/IxBackendBinders/Dependencies.lean)
uses one pair of VM environments for every common definition. It requires a
canonical record in the accepted host stream, matching records in the native
view and a definition lookup in each VM. A mutual member also requires the
host's sibling projections. Its position is the physical index in the block.
The two VMs may load different sets of dependencies. This result does not
compare opaque bodies, inductive installation or reducibility hints.

The [transitive result](../IxCCAiur/IxBackendBinders/Transitive.lean)
starts at the selected theorem’s stored type. A path follows constant
references and projection keys in stored types and definition bodies.
It can also follow a recursor rule’s constructor key or a reference in
its right-hand side. Proof bodies and opaque bodies are outside this walk.

`Agreement.transitiveValues` uses the accepted uniform host run, the
admitted table, the canonical theorem opening and agreement on blobs
available to the host. It fixes one pair of VM environments for the
entire walk. The [header comparison](../IxCCAiur/IxBackendBinders/Headers.lean)
extends the common definition conditions to theorem and opaque records
that pass the reader’s safety policy. Both VMs must store an entry of the
expected kind. Mutual members require the physical slot and sibling
projections. Compiler-trust opaques install no header. For the
[standard axioms](../IxCCAiur/IxBackendBinders/AxiomHeaders.lean),
the canonical singleton must have the `propext` or `Classical.choice`
key and both VMs must store an axiom at that key.

The native binding table supplies all 19 kernel basis declarations.
For every reserved key present in both the host and compiled checker,
the three stored declarations are exactly equal, including constructor
data and recursor rules.

For [user-defined families](../IxCCAiur/IxBackendBinders/Families.lean),
a non-reserved, non-auxiliary key must have an inductive or constructor
entry in both VMs. The compiled lookup supplies the physical owner.
The accepted host stream must open that block, every member projection
and every constructor projection. The native view must hold the same
block in Lean’s logic and the corresponding inductive and constructor
projections. The host proof accounts for motive reordering and the flat
constructor array. The comparison covers types and universe parameters.
If the initial annotation hides the former’s telescope, a separate case
identifies the stored slot and the check after weak-head reduction.

For any finite host path the VMs reach the same reading or a common
prefix where the next key lacks coverage, requires a telescope recheck,
or exposes a record or blob collision. User recursors still end the
three-way walk. The [compiled checker’s result](../IxCCAiur/IxCCAiur/IxVM/FamilyReading.lean)
separately traces them to the authenticated standalone or mutual recursor
record and the conversion of each rule. The
[expression result](../IxCCAiur/IxBackendBinders/RecursorReading.lean)
uses a byte-valued compiled run, an admitted table, matching address keys,
a self-hashed native view and authenticated compiled blobs. Opening the
same recursor owner in an accepted host stream fixes the input record
unless there is a record collision. Absent a blob collision, successful
reads under the recursor’s own parameter order agree with the installed
type and right-hand sides up to annotation. This leaves open whether
every backend selected that owner, read each slot and installed the same
rule metadata. Arbitrary user axioms remain outside the comparison.

The VM results
retain their respective proof-system, program and key hypotheses. A compressed
proof also needs the link from its root to the selected claim and, for a
partitioned check, agreement on the dependencies assumed by each shard.

The host kernel's model-existence and no-`False` statements at `checkBytes`,
`checkBytesWith` and `checkUniformWith` are also stated in a
[specification module](../Tests/Ix/Kernel/StatementSpec.lean) that takes the
entry as a parameter. The [statement lock](../Tests/Ix/Kernel/StatementLock.lean)
proves each specification at the shipped entries from the shipped theorems,
fences the specification's imports, and pins a digest of every definition
the specification reaches, so a change to what these six statements say is a
change to a pinned output. The specification's imports still include the
checker's term language (`Core`, `Env`, `Expr` and 19 more modules) and the
level semantics of `Verify.Level`; the lock pins that list. No other theorem
in this table is locked this way yet.

### Closure manifests

Ten manifests list, for a set of root theorems, every constant in their
definitional closure. Each is a fixture under `Tests/Fixtures/` whose first
lines give the roots, the Lean version and the constant count, and whose
SHA-256 is the `pinnedDigest` of the Lean module in the third column. Building
that module recomputes the manifest and fails if the digest differs. The
fixture and the module are the authority for these numbers. The table records
them at the commit that last edited this section, and other documents refer
here instead of repeating them.

| Fixture (`Tests/Fixtures/…`) | Roots | Constants | Pin (`pinnedDigest`) | SHA-256 prefix | Write variable |
|---|---:|---:|---|---|---|
| `release-05-closure-manifest.txt` | 121 | 11,418 | `Ix/Cert/Security/ClosureManifest.lean` | `7fd737d8` | `IX_RELEASE05_CLOSURE_MANIFEST_WRITE` |
| `compiled-ixvm-e2e-closure-manifest.txt` | 483 | 62,519 | `IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/CompiledIxVMClosureManifest.lean` | `009c14dc` | `IX_COMPILED_IXVM_E2E_CLOSURE_MANIFEST_WRITE` |
| `ixvm-c-closure-manifest.txt` | 90 | 45,314 | `IxCCAiur/IxCCAiur/ClosureManifest.lean` | `105c14ee` | `IXVM_C_CLOSURE_MANIFEST_WRITE` |
| `pipeline-closure-manifest.txt` | 29 | 20,992 | `IxCCAiur/IxCCAiur/Compression/PipelineClosureManifest.lean` | `21d4679b` | `IX_PIPELINE_CLOSURE_MANIFEST_WRITE` |
| `statement-closure-manifest.txt` | 652 | 19,376 | `Ix/Cert/StatementClosureManifest.lean` | `db06bd14` | `IX_STATEMENT_CLOSURE_MANIFEST_WRITE` |
| `security-128-closure-manifest.txt` | 90 | 12,096 | `Ix/Cert/Security128ClosureManifest.lean` | `d1984c32` | `IX_SECURITY128_CLOSURE_MANIFEST_WRITE` |
| `aiur-compression-closure-manifest.txt` | 46 | 9,493 | `Ix/Cert/AiurCompressionClosureManifest.lean` | `79c59fc2` | `IX_AIUR_COMPRESSION_CLOSURE_MANIFEST_WRITE` |
| `compile-correct-closure-manifest.txt` | 1 | 11,487 | `Ix/Cert/ClosureManifest.lean` | `e579c20b` | `IX_CERT_CLOSURE_MANIFEST_WRITE` |
| `circuit-composed-closure-manifest.txt` | 1 | 9,069 | `IxVM_A_Refinement/Endpoint/ClosureManifest.lean` | `53e8651a` | `IXVM_CLOSURE_MANIFEST_WRITE` |
| `check-bytes-closure-manifest.txt` | 16 | 9,436 | `IxCK/Kernel/Admission/ClosureManifest.lean` | `ff7c32ea` | `IXC_CLOSURE_MANIFEST_WRITE` |

To regenerate one, build its module with the write variable set to the
fixture's path, for example
`IX_RELEASE05_CLOSURE_MANIFEST_WRITE=Tests/Fixtures/release-05-closure-manifest.txt lake build Ix.Cert.Security.ClosureManifest`
(for the three modules under `IxCCAiur/`, `lake -d IxCCAiur build <module>`
with an absolute fixture path; each module's docstring states its command),
then copy the reported digest into `pinnedDigest` and commit both files.
`Scripts/CheckCiFilters.lean` checks that the CI path filters cover every
project module of all ten. A manifest fixes which constants a theorem depends
on. It says nothing about whether the theorem's hypotheses hold for a shipped
artifact.

### Applying these results to a proof

Classical byte-ROM levels count bits of hashing work, including transcript payload words.
Counting oracle queries instead gives about 111.5 bits for one inner proof at
2^16 shards and 122.4–123.8 bits for Endpoint 1, depending on the preset.
Post-quantum levels count quantum queries to the typed ideal sponge.
A single verifier call for an aggregate or compact proof covers its circuit
statement. Deriving the root claim requires separate recursion hypotheses.
The explicit-chain bounds (about 60.0 bits at the full cap and 62.5 bits
under the tighter caps, for a model chain of eight hops) require every hop's
proof to be output and checked. A compact proof contains only the last one,
and the shipped ladders have one and four hops, so these figures describe no
shipped proof. Extraction from a single narrow outer proof assumes local
`ChildKnowledge` and incurs the additional extractor error.

The default full-cap bound is 61.5 bits per verifier call
(`innerV6_keyOk_stdQro61_5`; the 61.7 sometimes quoted is the leading term
alone).
`ix verify --qrom64` accepts only direct, nonrecursive batches meeting the
key shape, 4,096-shard limit, weighted row budget and 2^23 active and
preprocessed height caps. The pinned compiled key has 560 circuits
(`Tests/Fixtures/fri-security/ixvm-c-2p23.json`, whose `artifact_blake3` is the
`ixvm-c` identity in `tools/formal-aiur.keys`), under the 910-circuit cap of
that shape (`ixVmC2p23MaxCircuits`). The tighter theorem still requires the
other checks on each proof. The flag refuses aggregate and compact proofs.

The following preconditions matter even for proofs that pass policy.

| Route | Evidence checked or supplied | Remaining assumptions |
|---|---|---|
| Direct handwritten typing | Accepted check and matching binding claim with default literal support | The singleton refinement needs the specified axiom-free, assumption-free claim form. The two-run bound uses the same binding, the pure claim digest and the program-to-key link. Shards require a closed, ordered partition and `NoBlockAssumedRef`. |
| Direct compiled typing | The release gate must replay the per-chip compiler, package and key digests, fixed trace, eight-field root, depth and fuel checks on the same artifact. The consumer must pin those same artifacts. | The fused stream driver derives the binding simulation from `checkLinked`, the matching cutover and clock limits. The theorem still needs `hFrontDrv`, `hLinkDrv`, `hStrict`, `hBind` and `hRunTrans` for that same program. Standalone verification does not replay the compiler and translation evidence. The CLI reports `theorem: none`. |
| Aggregate | The CLI checks the proof, public claim and pinned key. With a manifest it also checks coverage and the dependency graph. | Deterministic composition takes an `AcceptedAggrTree`. The extraction result needs a checked execution graph, local root and child knowledge, `hLeafWf`, `hBatchWf`, `hStep`, the allowed shape and batch restrictions, and the collision exclusions. The [local parent proof](../Ix/Cert/Aggr/Recursion.lean) recovers the selected controller and its checks from an observed execution with program, key and trace bounds. The CLI does not reconstruct that graph. The sharded bound needs a witness that the selected claims are leaves under the verified root and agreement between each assumed declaration and its owner. These obligations remain even under `ChildKnowledgeAfter`. |
| Compact | Strict outer verification checks the selected public statement. For the 1-hop shrinker the outer key check runs at verify time against the fixed traces. For the 4-hop `lean-tiling2-v1` ladder the verifier compares the outer key and metadata with pinned digests. It does not evaluate the fixed-root and layout-link hypotheses of the outer theorem for those keys, and neither does CI. The six keys cannot yet be regenerated from committed inputs: the per-hop caps came from a sample root that is not recorded. | The proved statement is the bound on the one outer verifier: an accepted outer proof implies its outer circuit statement, up to the stated probability. Inner validity requires local extraction or explicit witnesses, the matching child keys, statement linkage and the applicable direct and aggregate assumptions above. Where the statement takes `LO : OuterLink`, the caller must connect the actual outer key to the modeled circuit. No multi-hop composition theorem has an instance at the pinned 4-hop keys: every hop constructor of the capstones requires a tiling2 link, the shipped first hop is a wide lowering with no tiling2 claim shape (`hop_pins[0]` of `tools/ep1-tiling2/outer-meta.json`), and no declaration constructs a tiling2 link structure for the later hops. |
| Inner field and memo | Stage-1 pinning and key checks give field balance. The 133-bit per-round result requires the guarded shape, row, shard, fixed-trace and degree checks. | Integer memo counts use the demand-slot budget. Neither deployed compiled key passes the generic raw-message `balanceKeyOk` check. The separate unit-weight result also requires unit messages. |

**Backend coverage.** The two backends can disagree on the same input.
[Binding reuse](../Tests/AggrBindingReuse.lean) exercises `id` and
`Nat.add_zero` with an assumed role binding. Adding `String` and
`String.ofList` to their synthesized dependency lists makes IxVM-C reject
the final shard of each fixture. IxVM-A executes all shards. The proof
reuse tests omit those two additional roots and retain the expanded
fixtures as execution controls. A rejection alone does not establish
that a declaration is ill-typed.

Aiur execution is existential over well-typed hint values and `ptr_eq`
results. Pointer equality may return zero for equal values. Returning one
requires equal heap values. Program assertions must suffice for every
permitted choice.

The honest-verifier zero-knowledge result uses fixed challenges and the
Lean-model prover. The Rust prover derives salts with keyed BLAKE3 from
a 32-byte seed and has no proved hiding guarantee.

### Scope limits

Each of the following is a property a reader might expect and that no theorem
in this tree states. The identifiers are those of the December 2026 audit.

**An IxCK accept is a statement about Ix's rules, not about Lean's kernel (IX-46).**
An accepted environment has a model under the Ix rules. Whether Lean's kernel
accepts the same declarations is a separate question, and no theorem relates
the two. IxCK's conversion is wider than Lean's in three places
([the rules](../IxCK/Kernel/Rules/Rel.lean)): `DefEq.proofIrrel` relates two
proofs without comparing their propositions, `DefEq.proofFast` decides on head
information, and `DefEq.unitLike` relates unit-like inhabitants without
comparing universe levels. Each of these rules is sound in the model. IxCK is
narrower elsewhere: theorems, opaque constants and typing-tier declarations do
not unfold. The [CI comparison](../Scripts/CheckIxckDifferential.lean) runs Lean
and `ixck` on four small sources, all of which Lean accepts, and compares
recorded verdicts. It contains no source that Lean rejects and gives no general
equivalence result. One recorded difference is in the
[must-reject corpus](../Tests/Ix/IxVM/MustReject.lean): IxCK and IxVM-C accept
the `eta/iPos` equality by `rfl`, which Lean 4.34.1 rejects. That an accepted
environment is the one a Lean source meant is the subject of the compiler
theorem and of the address comparison in section 3. The kernel theorems do not
state it.

**The host kernel and IxVM-C decide conversion by different strategies.**
The host kernel ([`Core.lean`](../IxCK/Kernel/Core.lean) and its cached twin,
which `ix check kernel`, the certified entry and the binder annotator run)
follows Lean's `is_def_eq_core`: head normalisation leaves a projection of an
unreduced structure stuck (Lean's `cheap_proj`), two projections at the same
index compare their structures by lazy delta before either is normalised, and
when both sides are proofs the comparison of their propositions is the final
answer (Lean's `is_def_eq_proof_irrel`). Its loop budgets are finite (100,000
lazy-delta and `whnf` steps, 1,000,000 `whnfCore` steps), where Lean's loops
have none and IxVM-C's are `2^62 - 1`. A computation the host cannot
accelerate, such as a literal power past the acceleration's size cap
evaluated by its definition, is declined within a minute instead of running
without end; a chain longer than a budget is declined where Lean accepts it.
So is a proof with no weak-head normal form that Lean never has to compare:
the host head-normalises it before the proof-irrelevance test, as Lean's
order does, and declines on the `whnfCore` budget (upstream's `omega_kloop`,
the entry case `proof-irrelevance-unreduced`). IxVM-C's cores ([`CoreFast.lean`](../IxCK/Kernel/Checker/CoreFast.lean),
[`CoreFinal.lean`](../IxCK/Kernel/Checker/CoreFinal.lean)) also try
the cheaper projection comparison first. A failed comparison of two proofs'
propositions in these cores falls through to their later checks. Each is sound against the same rules, and no
theorem relates their verdicts, so an input one accepts the other may decline
on resources. The strategies differ in cost, not in the rules. Content
addressing can also make the host decline what Lean accepts: two α-equivalent
definitions share one address, so where Lean compares two constants by
unfolding them, IxCK sees one constant and first compares its arguments, as
Lean does for a constant against itself. Upstream's `proj_lazy_struct` is such
a case: the argument comparison exhausts the lazy-delta budget, which Lean
does not have, and the host declines it
(`projection-lazy-struct-same-address` in the
[entry cases](../Tests/Ix/Kernel/EntryCases.lean)).

**IxCK accepts declarations that Lean 4.34.1 rejects.** Each case below has a
fixture in the [Lean-divergence fixtures](../Tests/Ix/Kernel/LeanDivergence.lean),
which pin Lean's verdict by replaying the fixture into Lean's kernel. The verdicts
of `ixck check` and of native IxVM-C on the same compiled environment are recorded
by the [fixture runner](../IxCCAiur/tests/LeanDivergenceVerdicts.lean), which is
report-only. Each case is sound in IxCK's model; none is in Lean's theory.

These fixtures were run at `71c04a35` through the host's installer entry
(`Ix.Kernel.checkDeclU`), on each fixture's Lean constants, with every inductive block
they reach installed by that entry and every `let` stored as declared. The host accepted
two of them:

- the `And` rescue: a stuck proof of a conjunction is η-expanded, so
  `And.rec` on it reduces (`and-rescue`);
- a level comparison Lean's kernel does not decide, decided by the complete
  comparison (`level-complete`).

In the same run, the host refused every other fixture that Lean rejects (`nat-size` was not
run):
- `uniform-redex-param`, `uniform-let`, `uniform-redex-level`;
- `eta-isrec-beta`, `eta-isrec-delta`;
- `defhead-params`;
- `rectype-defeq-mutual`, `selfref-rules-mutual`;
- `large-elim-sort-u`;
- `erased-nest-one-motive`, `erased-nest-prop-large`, `nest-after-delta`;
- `extra-aux-recursor`, `phantom-nest`, `prop-nest-type-aux-large`;
- the forgeries below.

It accepted every control that Lean accepts. `ixck check` and IxVM-C were not part of that
run.

Accepted by `ixck` with no size bound on `Nat` literals, where Lean refuses a
numeral over 128 MiB (`nat-size`; not run on IxVM-C). On a single inductive type,
the producer refuses a recursor that is not the one it generates, so the corresponding forgeries
(`rectype-defeq-native`, `selfref-rules-native`, `small-for-large`, `k-flag`,
`minor-count`) never reach a verifier. The host refused each of them in the run at `71c04a35`.

The [conformance battery](../Tests/Ix/Kernel/LeanConformance.lean) compares
con-leche's fixtures with Lean 4.34.1's kernel. Of 683 fixtures, 511 load.
The `--ix` comparison enforces the [pinned results](../Tests/Fixtures/con-leche-e2e/ix-verdicts.tsv)
for those 511. It checks the fixture hashes, reference outcomes, compiler or
checker stage, verdicts and diagnostic classes. Most successful checks cover
the export's selected names and dependencies. A partial unbound check also
counts as an accept in this comparison. Neither issues a whole-artifact receipt.

The `--check-pins` gate compares the two committed tables without running
the checker. Both this gate and the live `--ix` run reject any undocumented
acceptance of a Lean rejection, including during baseline regeneration.
The three exceptions are tied to fixture hashes and Lean diagnostics.

- `level_complete_equiv` and `level_complete_leq` exercise universe comparisons
  that the complete comparison decides.
- `nested_aux_clash` declares a name that collides with a generated nested
  auxiliary in Lean. The content-addressed checker uses distinct keys.

In `restrict_m2_defeq_levels` the compiler refuses a nonuniform reference
before canonicalization. In `corner_tshadow_aux_nonfield_bad` the host rejects
the stored recursor. The host also rejects `irrel_commit`. IxVM-C's first-order
checker accepted the corresponding `irrelCommit` statement in the
[installer-divergence fixture](../Tests/Ix/Kernel/InstallerDivergence.lean)
at `71c04a35`. The conformance table does not measure either circuit.

The same table records fixtures that Lean accepts and ix refuses. Some of these
refusals are restrictions by design:

- names the checker reserves: `Eq` declared in a mutual block other than the
  pinned basis block, which Lean accepts in a `prelude` file
  (`basis_eq_mixed_block`), and a definition or theorem at a compiler-trust
  name (`reduce_name_def`, `reduce_name_thm`);
- a bound role whose declaration is not the one its specification or pin
  fixes, though Lean accepts it: `Nat.mod` with `Nat.modCore`'s body
  (`nat_mod_perturbed`), `Nat.mul` over a `Nat.add` the input does not
  declare (`natop_dep_absent`), a `sorryAx` of another shape
  (`sorry_unused`), and a prelude `Eq` whose stored index count differs
  from the pinned record (`ind_numparams_indices`);
- an inductive block without every recursor Lean generates for it: no
  recursor (`block_no_rec`), or a nested block without one of its auxiliary
  recursors (`corner_recpos_missing_rec_1`, `corner_recpos_missing_rec_2`,
  `corner_recpos_missing_unreached`,
  `corner_recpos_mutual_missing_unreached`). Lean's kernel always declares
  them, so only an edited export lacks one;
- a nested occurrence whose container argument names one of the block's own
  constructors (`ind_nest_key_own_ctor`), which Lean's kernel accepts and
  Lean's elaborator does not produce.

String literals and the `Nat` fast paths need the export's `String`, `Char`
and `Nat` operations bound as roles. The binding of an export from another
toolchain needs that toolchain's certificate theorems
(`ix compile-export --certificates`). Without the binding, `ixck` declines a
string literal and evaluates a `Nat` operation by its definition
(`oflist_lits` and the `cmp_*_c` fixtures, exported by Lean 4.35.0 and
4.36.0).

**The host kernel judges stored structure data differently from Lean in four places.**
The host's inductive installer ([`Ix.Kernel.checkDeclU`](../IxCK/Kernel/CheckDecl.lean)) and
its reduction ([`Core.lean`](../IxCK/Kernel/Core.lean)) depart from Lean 4.34.1 in four places.
The first three are declines or agreements. The fourth accepts stored bytes that Lean's
`replay` refuses. The
[installer-divergence fixture](../Tests/Ix/Kernel/InstallerDivergence.lean) runs each of the
first three cases through Lean's kernel and the host, and pins both verdicts. The
[installer cases](../Tests/Ix/Kernel/InductiveGateInstall.lean) cover the fourth. Both files
are run by hand and are not in CI.

- *Structure-η rescue of a stuck major premise.* In ι-reduction, Lean η-expands the major
  premise of a non-recursive structure's recursor. It skips the expansion only when the major
  premise's type is a proposition, that is, when its sort normalizes to zero
  (`to_cnstr_when_structure`, `src/kernel/inductive.h:63-74`). The host expands only when that
  sort, at the major premise's levels, is never zero (`capsNeverZero`). Take
  `W.{u} : Sort u | mk : True → W` with `u` a level parameter: Lean reduces `W.rec` on a
  variable and the host does not. The host therefore declines an equation that Lean accepts
  (`wRescue`). At `W.{u+1}` both accept (`wRescue1`). A reduction left stuck can only make the
  host decline.
- *Projections out of indexed families.* Lean types a projection out of any inductive type
  with one constructor, indices included (`infer_proj`, `src/kernel/type_checker.cpp:247-275`).
  The host installs a projection table only for a one-constructor type with no indices
  (`checkBlockTables`, [`BlockTail.lean`](../IxCK/Kernel/Inductives/BlockTail.lean)). It
  declines a projection out of `IX : Nat → Type` (`projIX`).
- *No η for propositional structures.* Lean's structure η in conversion also applies to
  propositions (`try_eta_struct_core`, `type_checker.cpp:889-903`). The host gives no η
  capability to a structure whose sort is `Prop` (`blockCapsAt`,
  [`BlockInstall.lean`](../IxCK/Kernel/Inductives/BlockInstall.lean)). This changes no verdict:
  every equation such η would prove relates two proofs of one proposition, and proof
  irrelevance proves it. The fixture pins this with `∀ x : PE, x = PE.mk x.1` at `PE : Prop`:
  both kernels accept it, the host through proof irrelevance (`etaPE`).
- *Stored recursors compared up to level equivalence.* Lean's kernel never reads a stored
  recursor: it generates its own. `Lean.Environment.replay` (`src/Lean/Replay.lean:156-164`)
  compares a stored recursor with the generated one structurally, universe levels included.
  The host compares the two node by node, levels by `Level.isEquiv`
  ([`leanRecEq`](../IxCK/Kernel/Inductives/LeanRecEq.lean)). It cannot demand Lean's exact
  spelling: the Lean-to-Ixon compiler stores every level through `canonUniv`, the generator
  builds levels by substitution, and two spellings of one level can differ.

  The host installs the stored terms, so the stored spelling is the one installed. A stored
  recursor whose levels are respelt equivalently (`u` written `max u u`) therefore passes the
  host and fails `replay` in three places:
  - its rules (`recursor/level_respelled_in_rules`);
  - its parameter's domain (`recursor/level_respelled_in_param`);
  - its minor premises' domains (`recursor/level_respelled_in_minors`).

  All three use `O.{u} (α : Sort u) | none | some : α → O α` and are in the installer cases.
  The same respelling in the motive's domain (`recursor/level_respelled_in_motive`) or in the
  whole type (`G6/polymorphic/level_respelled`) is refused at the recursor stage, as `replay`
  refuses it.

  No accepted theorem changes:
  - the two spellings have the same value at every instantiation;
  - the model interprets a level by its value;
  - conversion compares levels up to this equivalence, in Lean and in the host.

**Auxiliary recursors carry no K, as in Lean.** Lean gives a recursor K only when its block has
exactly one inductive type after nested inductives are translated to mutual ones
(`init_K_target`, `src/kernel/inductive.cpp:594`). So no recursor of a nested block has K,
auxiliary recursors included. The host stores every rule of a recursor whose major premise is
an outside inductive without the K bit (`tgtStoredRules`,
[`RecCheck.lean`](../IxCK/Kernel/Inductives/RecCheck.lean)). It refuses a stored recursor that
has a rule stored with K that is not under exactly one motive and one minor premise
(`kShapeOk`, [`BlockTail.lean`](../IxCK/Kernel/Inductives/BlockTail.lean)).

In the [auxiliary-K fixture](../Tests/Ix/Kernel/AuxRecK.lean), `T : Prop | mk : Foo T → T`
nests `T` in the K-like `Foo`. With K at `T.rec_1`, a large eliminator would fire on a
variable. Both kernels reject that equation and accept its control. The installed K bits are
`Foo.rec` with K, `T.rec` and `T.rec_1` without. The fixture also checks the first-order
checker over an installed environment and over the whole declaration chain. All four
checks accept `auxIota` at a constructor and reject `auxK` at a variable. The fixture
is run by hand outside CI.

**A theorem as the major premise can block reduction in IxCK.** In the auxiliary-K fixture,
Lean accepts `thmMajor` by unfolding `viaThm` to a constructor
(`src/kernel/type_checker.cpp:555-562`, `src/kernel/declaration.h:466-468`).
IxCK's `unfoldDefinition` keeps the theorem opaque. The installer entry and both
first-order checks refuse the reflexivity proof.

**IxVM-C rejects some constructor parameter domains that Lean accepts.**
In the [parameter fixtures](../Tests/Ix/IxVM/ClaimSafety.lean), a constructor of
`T : Type → Type` uses `(fun _ : Type → Type => Type) (fun x => T x)` as a
parameter domain. Lean v4.34.1 checks the argument of `T` against the binder
depth (`src/kernel/inductive.cpp:144–160,1248`). The inner lambda binds the
required variable. Lean accepts both variants, with and without a field.
The uniform installer requires the parameter domain to contain no occurrence
of `T` (`nestUniformOk`, `nestUniformOkFO`), so both variants fail.

The separate unit-like case needs two inhabitants of the family under
declaration to be definitionally equal. Lean refuses the application while
checking the constructor type (`src/kernel/inductive.cpp:469–476`). IxVM-C
also rejects it. The IxVM-A fixture expects acceptance of all three cases.

**The installer refuses an inductive block that arrives without its stored records.** Gate G1
([`BlockGateLean.lean`](../IxCK/Kernel/Inductives/BlockGateLean.lean)) ties the stored
inductive, constructor and recursor record fields to the values Lean computes:
- with no records, it refuses (`invalid`);
- with no recursor at all, the installer declines (`notImplemented`).

Lean's kernel always declares a block's recursors, so it accepts these blocks. Fixtures:
- `records/missing` in the installer cases: `B | t | f : Nat → B`, records withheld;
- refused by G1 when a record is forged: `records/rec_level_count` (two extra recursor level
  parameters) and [`RecursorLevelCount.lean`](../Tests/Ix/Kernel/RecursorLevelCount.lean) (a
  forged index count).

For inputs, this means a claim's input must carry every recursor of every safe inductive block
it reaches, including recursors that no constant names. That cost was measured on the 106
fixture environments under `IxCC/fixtures` and `crates/ixon/tests/fixtures` (1,206 claims). With
the recursors added, the scopes grow by:
- 20,278 constants on 812,862 (2.49%);
- 6.26 MB on 492.4 MB (1.27%);
- 3.08% per environment at the median, 12.24% at most;
- 43.4% for the largest single claim (a 132 KB scope);
- about 17.1 KB per claim in the largest environments (1.1%), mostly the recursors of the
  prelude inductives every scope holds.

**A stored former's constructor list is read as authoritative.** Each stored inductive type
carries Lean's `all`, `nparams` and constructor list (`IndCaps.all`, `nparams`, `ctors`).
Positivity, gate G3 and the class pre-pass of a later block read them when that block nests
through the type. The fields are vouched for by construction, not checked at the read:
- the installer writes them (`blockCapsAt`);
- the model's cover invariant (`LfpCover`,
  [`Model/Cover.lean`](../IxCK/Kernel/Model/Cover.lean)) carries them from the empty
  environment (`model_existsU`).

The [record fixture](../Tests/Ix/Kernel/CapsTrust.lean) (run by hand, not in CI) hands the
installer a non-positive block that nests through a container whose stored record has been
edited. Lean rejects the block.
- A constructor name that does not resolve, or that belongs to another type, is refused. So is
  a wrong `nparams` or `all`, and so is the empty record.
- An empty constructor list alone is accepted: the container is then read as having no
  constructors.

An environment must therefore be built by the installer.

The reference closure that role evidence uses (`ConstantInfo.refKeys`,
[`Roles.lean`](../IxCK/Kernel/Roles.lean)) does not follow `all` or the constructor list. Its
users only decline on a miss.

**The remaining installer declines.** On the [installer cases](../Tests/Ix/Kernel/InductiveGateInstall.lean)
(262 fixtures and 56 further cases, run by hand), the installer declines these blocks, which
Lean accepts:
- *a `let` whose recursor counterpart is not compared with Lean's.* This is a `let` in a nested
  block, in an auxiliary type, in a former outside the first former's parameter domains, in a
  constructor's result type, or in a constructor whose field domains name a member.
  Fixtures: `G2/uniform_let_value`, `raw_rec/let_value_domain/*`, `let_occ/head_let`,
  `let_occ/codomain_let`, `let/nested`. These are listed in `installerDiffers`. A `let` in the
  first former's parameter domains or in a constructor's parameter and field domains is
  accepted (`gateLetsPlaced`).
- *two nested occurrences that agree only up to level equivalence* (`G3/level_spelling_keys`).
  The stored levels do not determine whether Lean identifies the two auxiliary types.
- *two equivalent member sorts* that `Level.isEquiv` does not decide alike for `Prop` (the
  check in `checkBlockAgree`). No fixture triggers it.

The installer accepted all 6,128 Mathlib inductive blocks at both `cda414c1` and
`c60eee81`. The latter includes the auxiliary-K check. This measurement
covers block installation in a harness and predates the rule-key check. Host artifact receipts
use `Admission.checkUniformWith` or `checkUniformTieredUsing`. The artifact layer
checks level bounds and prelude pins. The logical fold pairs each declaration
with its stored records, checks basis families against the basis, and runs the
uniform installer for other inductives. The conditional entries report the
user axioms they admit. Promotion to a strict receipt requires an empty list.
The reader rejects a mutual block with no members, even when its wire encoding
is canonical. Each member of a recursor-only record must resolve to a
primary family entry. An unused reference slot by itself establishes no dependency
on the referenced record. The receipt covers the checker’s reads and does not
certify closure under every unused reference in a bundle.

The certified part of `Ix.Typing.typeCheck` uses the tiered uniform entry.
At compile time `checkSourceOccurrenceLevels` compares every constructor's
references to its family with the declared universe parameters before universe
normalization. A record alone cannot distinguish the original spelling
`max u u` from `u`. The compiler rejects the former in a recursive occurrence
where the declaration expects `u`, as Lean does in
`src/kernel/inductive.cpp:124–164,1248`.

The separate `Admission.checkBytes` and `checkBytesWith` APIs still use
`Cached.checkDeclC`. IxVM-A still reads model advice. Its
[reconstruction proof](../IxVM_A_Refinement/Endpoint/NativeReplay.lean)
covers structural checks for fixed inputs. It does not remove the surrounding
model-dependent checks. IxVM-C builds a [recursor index](../IxCCAiur/IxCCAiur/IxVM/RecursorIndex.lean)
from ordinary constant records. The Lean and Rust witness builders send no
channel 7 entries to IxVM-C. The [compiled readers](../IxCCAiur/IxCCAiur/ParamsEntrySound.lean)
construct the reserved field as an empty list without reading channel 7.
Any value of that field gives the same pure verifier verdict. IxVM-C decodes
both owned and assumed projection definitions from their wire bodies.
The role table determines the names of bound constants. The original
addresses identify other input constants. These results
do not establish full agreement with Lean.

The host's budgets also decline what Lean accepts:
- upstream's `omega_kloop`: `fuel exhausted: whnfCore loop`;
- `strict_succ_counter`: `fuel exhausted: defeq loop`.

Both are in the conformance table.

**Lean's type-annotation wrappers in stored recursors.** Lean's recursor construction removes
`optParam`, `outParam`, `semiOutParam` and `autoParam`. It removes them repeatedly from the
head of the domain of each parameter, index, constructor field and inductive-hypothesis binder,
in the recursor's type and in every rule (`consume_type_annotations`,
`src/kernel/inductive.cpp:222-227`). The host's generated recursors keep the wrappers. At those
positions, [`leanRecEq`](../IxCK/Kernel/Inductives/LeanRecEq.lean) lets the stored recursor
consume them. It requires each position to be decided the same way in the type and in every
rule, and it does this at member and auxiliary recursors alike.

- *Source mode* recognizes a wrapper by name and requires Lean's full consumption, so it
  accepts exactly Lean's recursor.
- *Address modes* look up the wrapper in the authenticated role table.
  `outParam` and `semiOutParam` share role 108 because they have identical
  content. A publication with both spellings must give them the same address.
  `optParam` and `autoParam` use roles 109 and 110. The first role takes one
  argument and the other two take two.
- The checker only consumes a bound definition when its stored value returns
  the first argument at the specified arity. An unbound identity cannot
  authorize consumption. The type and rule bodies must agree on each
  consumption depth.
- Content addressing cannot distinguish constants with identical content.
  `Lean.Order.FlatOrder` shares `optParam`'s address. Lean keeps the former,
  while the address modes allow either keeping or consuming a bound layer.
  In either case unfolding the identity yields the same type.

Fixtures, in the installer cases and the [unit cases](../Tests/Ix/Kernel/LeanRecEq.lean):
- refused, as Lean refuses them: `wrap/below_head`, `wrap/user_identity_consumed`,
  `wrap/rule_mismatch`, `wrap/kept_where_consumed`, `wrap/aux_kept_where_consumed`,
  `wrap/aux_below_head`, `wrap/nested_aux_control`;
- accepted, as Lean accepts them: `wrap/param_out`, `wrap/param_semiout`, `wrap/index_opt`,
  `wrap/field_opt`, `wrap/field_auto`, `wrap/reflexive_binder`, `wrap/nested_layers`,
  `wrap/mutual_params`, `wrap/flatorder_kept`, `wrap/nested_aux`, `wrap/aux_auto_nested`,
  `wrap/ih_whnf`;
- declined, where Lean rejects: `wrap/aux_major_level_respelled`.

**Proof irrelevance: IxVM-C's checker accepts what Lean and the host refuse.** When both sides
are proofs, the host ends a comparison with the comparison of their propositions
(`propIrrelCommit`, [`Core.lean`](../IxCK/Kernel/Core.lean)), as Lean does
(`is_def_eq_proof_irrel`, `type_checker.cpp:932-939, 1202`). The first-order checker that
IxVM-C's verifier runs ([`CoreFinal.lean`](../IxCK/Kernel/Checker/CoreFinal.lean)) goes on to
argument congruence after a failed test. On `irrelCommit` in the
[installer-divergence fixture](../Tests/Ix/Kernel/InstallerDivergence.lean) (upstream's
`irrel_commit`), Lean and the host refuse and that checker accepts. The circuit itself was not
run on it. The accept is sound under `DefEq.proofIrrel` and is not in Lean's theory. The entry
case `proof-irrelevance-commit` ([entry cases](../Tests/Ix/Kernel/EntryCases.lean), in CI)
pins the host's refusal.

One difference remains in the host. Lean applies the test whenever the left side is a proof,
while the host needs both sides to be proofs. A proof compared with a non-proof goes on to the
later checks, which never equate them, so no fixture separates the two.

**The single installer route costs more in the circuit.** On 855 inductive blocks of `Init` and
`Std`, the first-order checker's kernel-call rows (one per distinct call of a counted
function) are:
- 339,226 with per-shape installer routes;
- 441,572 with the single route opening only the rule prefix (1.30×);
- 390,377 with the current rule check opening every λ of each rule (1.15×).

The sizes of term walks are not included.

**What a sharded proof covers.** A shard checks its own constants and
assumes constants installed by other shards. The composition theorem needs
agreement with the owner after erasing theorem bodies and vacuous guards
(`CoherentAssumed` in [PartitionCoherence](../IxCK/Kernel/Model/PartitionCoherence.lean)).
The [frame replay](../IxCCAiur/IxCCAiur/IxVM/ShardFrames.lean) checks this
agreement, including projection tables. The [manifest verifier](../IxCCAiur/IxCCAiur/IxVM/ShardManifest.lean)
checks that the owned subjects cover the expected addresses.

For a full replay, `verifyEnvironment` also checks the count against the
entire constant map. It rejects exclusions. For each theorem it identifies
the serialized proof that the owning shard checked. The common model may
discard that proof body. The statement remains at the same key.

The ordinary `ix verify` command checks the public coverage when supplied
with the environment. It does not run the frame replay. A bare aggregate
does not supply these inputs, so coherence remains a premise on that route.

The [builder comparison](../IxCCAiur/tests/AssumedDifferential.lean) found agreement
under `canonCoherent` for all 269 constants built across two test closures. It also
checked projection tables. The isolated builder refused standalone basis recursors
when the test removed them from the trie. Seven `CheckEnv` claims with assumed
dependencies passed. In particular, mutual and nested blocks reached through a
projection or recursor can remain assumed, so the coherence hypothesis applies to
them too.

The [auxiliary recursor cases](../Scripts/IxCCAiur/AssumedAuxRecK.lean) exercise both
owned and assumed blocks through IxVM-C. Both paths reject `auxK` and accept
`auxIota` with the constructor visible. These results cover the fixtures only.

**Wrapper addresses across toolchains.** The encoding of `autoParam` refers
to `Lean.Syntax`, which can change independently of the wrapper's behavior.
For example, the `autoParam` address starts with `6d0b06e6` in Lean 4.34.1
and `71ebe544` in Lean 4.35.0. The [wrapper fixtures](../Tests/Ix/Kernel/LeanRecEq.lean)
recompute both addresses, admit a table for each, and check that the same
wrapper can be consumed under either binding. These checks concern the
annotation role alone. Literal support and trust anchors have separate
binding policies.

**IxVM-C has separate no-`False` statements for singletons and mutual definition members.**
The semantic conclusion of the compiled route, `CheckSelfContainedSemantic`
([compiled verifier semantics](../IxCCAiur/IxCCAiur/IxVM/VerifySemantics.lean)),
says that the claimed constant is stored in the loaded environment and that
the environment has a model. That part holds for every target. For a constant
that stands alone, `DeclMatchesSingleton` also ties the type and value the
kernel checked to the stored record. For a member of a mutual definition
block, `DeclFromLoaded` fixes the member's name and kind and leaves its type
and value unconstrained. For members of inductive blocks,
`IndBlockMemberOrigin` is a condition on names. The corollary a consumer would
use, `verify_check_no_False_runHashed_anyAdvice`
([its statement](../IxCCAiur/IxCCAiur/IxVM/AxiomsTreeSemantics.lean)), takes
`IsRefFalseConst`: the target is a single definition or axiom whose stored
type is a reference to `False`.

For a mutual definition, the [member theorems](../IxCCAiur/IxCCAiur/IxVM/MutualMemberSemantics.lean)
use `IsRefFalseMutMember`. Given the reference bytes and the other hypotheses,
acceptance of a self-contained `Check` targeting the member projection or its
block implies a collision in the claim, role table, projection or block bytes.
The `CheckEnv` theorem requires the member or block address in every authenticated
seed list for the root. The selected-theorem results in
section 2 separately use the stronger typed origins and preserve the actual
kernel call. The canonical member proof covers the full parsed index range. The pinned
direct proof's singleton corollary still has its original scope.

**Two bidirectional-claim results carry a hypothesis that nothing discharges (IX-62).**
In [the bidirectional claim module](../IxCCAiur/IxCCAiur/BidirectionalClaim.lean),
`fib_bidirectional_typedCert_goldilocks` and
`fib_5_bidirectional_typedCert_goldilocks` take
`hRefRefl : ∀ r : Modules.Ref, (r == r) = true`. `Modules.Ref` is a nested
inductive that derives `BEq` and no lawfulness instance
([its definition](../Aiur/Aiur/Modules/AST.lean)), Lean compiles the derived
comparison to an opaque function ([note](../IxCCAiur/IxCCAiur/FibCert.lean)),
and no declaration in the tree proves the hypothesis. These two theorems
therefore do not witness non-vacuity of the typed-certificate statement. The
results that do not take `hRefRefl` are stated for the source program and not
for `CompiledCert.TypedCert`: `fib_5_unconditional_forward_and_backward` has no
hypothesis, while `fib_bidirectional_source_goldilocks` and
`fib_5_bidirectional_goldilocks` take `htrace`, a bound of `2^39` on the node
count of a derivation.

## 3. Consumer Trust Boundary & 5-Step Self-Compile / Audit Guide

The handwritten two-run bound
[`ixvm_two_run_soundness_displayed`](../Ix/Cert/IxVMBridge/Displayed.lean)
uses `Ix.Claim.de_ser` on well-formed claims. Both direct verifier paths
[build the claim frame](../Ix/Cli/PureStarkVerifier.lean) with pure Lean
BLAKE3. The bound retains the program-to-key link, key checks, random-oracle
model and collision alternative. Host admission uses the Rust implementation
of the separately stated admission hash. Its agreement with pure Lean
remains a runtime assumption. `CircuitComposedLiftToConditionalAxioms`
covers axiom-free claims only. For evaluation, see the
[handwritten definitional equality theorem](../Ix/IxEval.lean).

Concrete no-`False` statements over `VSet` assume `VSet.OmegaUniverses`.
`carneiro_implies_vset_omegaUniverses` derives it from
`OmegaInaccessibles`, an additional assumption stronger than Lean's standard
axioms. The bridge proves only this direction.

A verifier consumer must be clear about what cryptographic proofs authenticate and what remains unauthenticated metadata:

- **Human-readable Lean constant names are unauthenticated display names:** `.ixe` files carry a name-to-address metadata table (`Ixon.Env.names`) for convenience, but `Ix.Kernel`, `IxVM`, and all STARK proofs bind **only content-addressed anonymous Ixon hashes**. A malicious `.ixe` file can attach an arbitrary Lean display name (such as `MyModule.myTheorem`) to a different anonymous constant (for example, one whose type is `True`). To know that a verified anonymous address corresponds to the Lean declaration you care about, you must either self-compile the Lean source yourself or audit the anonymous constant's body and type against your specification.
- **User-axiom listings collapse to the axiom tree root digest:** In `Ix.ClaimContext`, `axioms = none` proves strictly the standard three Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). When `--allow-axioms` is passed, `Ix.ClaimContext.axioms = some root` binds only the single 32-byte `Ix.AssumptionTree` root digest of the axiom set — the proof itself does not enumerate human-readable axiom names, so an auditor must open and inspect the committed preimage leaves against that root digest.

### 5-Step Self-Compile & Audit Workflow

If you require end-to-end theorem coverage, use `--require-theorem`.
Expect this to reject the default compiled route, aggregates, compact
proofs, and handwritten typing without binding evidence. A binding proof
does not establish that a custom table assigns the intended literal meaning.

```sh
# 1. Self-compile the Lean source file (a path inside a Lake project, not a module name)
#    to canonical content-addressed Ixon and record the anonymous address
ix compile MyModule.lean --out mymod.ixe
ADDR=$(ix env addr MyModule.myTheorem --ixe mymod.ixe)

# 2. Independently check the compiled .ixe with the standalone certified kernel (no prover, no CUDA)
ixck check mymod.ixe

# 3. Create a Check or CheckEnv claim and generate its Multi-STARK proof
CLAIM=$(ix claim check "$ADDR")
ix prove claim --claim "$CLAIM" --ixe mymod.ixe > proof.log
PROOF=$(tail -n 1 proof.log)

# 4. Check the proof and read the printed scope. The compiled route has open assumptions.
ix verify "$PROOF"

# 5. Bind the proof to your self-compiled environment:
#    - For a single Check claim, compare the subject address `ix verify` printed with ADDR above.
#    - For a CheckEnv aggregate or IXSTARK6 compressed proof, pass `--ixe` (and `--ixes` for a
#      multi-shard structural aggregate, since `defaultStructuralAbove = 0` builds structural roots
#      that depend on the manifest):
#        ix verify --aggregate --ixe mymod.ixe --ixes mymod.ixes "$AGG_PROOF"
#      `ix verify` recomputes the expected root from your environment/manifest, refuses any mismatch,
#      and prints how many constants are covered vs. excluded (constants that transitively use
#      `sorryAx`, `Lean.ofReduceBool`, `trustCompiler`, or are unsafe/partial are excluded from
#      the claimable set). Use --list-excluded to print their hashes or
#      --require-all to reject an aggregate with any exclusions.
#    (`ix check vm --ixe mymod.ixe MyModule.myTheorem` re-executes IxVM on the constant. It verifies no proof.)
```

## 4. Explicit Named Assumptions and Scope Boundaries

These notes explain selected assumptions from the [binder inventory](claim-binders.md).

1. **Recursive composition.** The depth bound
   `Ix.Cert.Aggr.RecursionPcdDepth.ix_aggregation_consumer_sound_pcd_depth`
   takes `L : IxVMLink` and conditions the probability bound on
   `ChildKnowledgeAfter` for the stated adversary class and loss `κ`.
   For a sharded conclusion, the proof also requires evidence connecting
   the requested root to its leaves and coherence of assumed constants
   with their owners. The rooted fixed-key theorems require the root trace
   and coverage of the corresponding tree up to collision. They still
   require a closed, witnessed tree. The execution-specific bridge needs
   `ChildArgsDecode` and
   `AggregateExecution`. The transparent and hiding `outerVerify` theorems
   bound one outer verifier. The single-final-proof crossing, for example
   `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip`,
   requires outer-level child knowledge to recover the inner statement.
   `ChildKnowledgeAfter` is an assumption in every one of these statements.
   No theorem proves it for the shipped aggregation or outer verifier, and
   the model verifier the statements use does not check the batch policy
   before relying on it.
   See [recursion soundness](../Ix/Cert/Aggr/Recursion.lean) for the precise class,
   witness and key requirements.
2. **Post-quantum QROM explicit-witness & ideal-sponge boundaries:** The machine-checked post-quantum bounds model BLAKE3-256 as a concrete finite ideal sponge + Merkle standard QRO (not multi-block byte-level BLAKE3 squeezing, which is post-0.5) and report **quantum oracle queries** (61.5 bits per verifier call at the full cap; 64.0 bits under tighter caps that only `ix verify --qrom64` enforces, and only for a direct IxVM-C batch; about 60.0 and 62.5 bits for an explicit chain of eight hops, a model ladder that is not the shipped one). [Single-outer QRO composition](../Ix/Cert/Aggr/Recursion.lean) for narrow recursion assumes local `ChildKnowledge` and adds the extractor losses. The explicit-chain theorems prove claim-chained parallel shared-oracle verification where every hop/subtree proof is explicitly output and checked against one shared QRO (no quantum rewinding or hidden-inner `ChildKnowledgeAfter` extraction).
3. **Integer counts and security units.** The linked program obtains integer memo counts from field balance and the checked demand-slot budget. The separate raw-message integer statement requires `Model.balanceKeyOk` and statement checks, while the guarded trailing-zero counting corollary uses a sender weight at most 32,768 and unit messages. The CI key and shape checks imply the weight cap by `guarded_weight_le_of_keyedWeight`. Neither route supplies the memo theorem. Throughout Ix documentation, **bits of hashing work** (classical ROM: 124b/123b byte-ROM, 127.71b ideal-sponge ceiling), **quantum oracle queries** (standard QRO: 61.5 bits per verifier call, 64.0 under the tighter caps; about 60.0 and 62.5 for the eight-hop model chain), and **Johnson query-phase estimates** (FRI query term alone, e.g., 142.24b classical) are distinct units and are never conflated.
4. **Acyclicity of conditional assumption discharge:** Composing conditional shards (`CheckEnv(S, A)`) across an aggregation DAG assumes acyclicity of the assumption-discharge dependency relation (`WellFounded Dep` / DAG-closed graph).
5. **Set-theoretic universes (`ZF⁻ + ω` / Grothendieck universes):** `Ix.Kernel.model_exists` produces a model in any `Ix.Kernel.SetTheory V`, i.e., a set theory supplying an infinite hierarchy of Grothendieck universes (matching standard type-theoretic consistency assumptions for Lean 4).
6. **Offline pinned-VK `FixedKeygen.fixedRoot`:** Verifying keys and fixed-trace commitments for deployed programs (IxVM, recursion, aggregation, and shrinker profiles) are generated offline and pinned in [`tools/formal-aiur.keys`](../tools/formal-aiur.keys). `Scripts/CheckFormalKeys.lean --check` compares the keys it derives with that file, and for the 4-hop ladder recomputes the six digests from the committed key files; it cannot regenerate those six keys, whose per-hop caps came from an unrecorded sample root. Both 1-hop `compiled-trace-v1` (CLI default with `ULTRA_COMPACT_400KB_ZK`; pass `--profile balanced` for `COMPACT_400KB_BALANCED`) and a 4-hop `lean-tiling2-v1` ladder (`tools/ep1-tiling2/manifest.json` with `"hops": 4`, six `outer-*.vk` files and `outer-meta.json`; built by `Scripts/BuildEp1Tiling2Bundle.sh` from an exported aggregate root, and used by `--hops 4` / `--tiling2-bundle`) are pinned across all 6 `{stark, stark-zk} × {balanced, fast, compact}` profiles. The prover bundle for the ladder is not shipped, and verification of a pinned 4-hop proof without `--outer-vk` flags has not been exercised for this release. Passing `--dev-keys` disables key pinning and is not production-secure.
7. **x86-64 ISA, Linux syscall model, and EP1 ELF G8 boundary (`IxCC`):** `IxCC` certification proves preservation down to its formal x86-64 machine-code semantics and Linux ELF/syscall model; hardware microarchitecture, OS kernel, and ELF loader remain outside the formal model. `IxCC.Correct.Ep1Bridge.verify_sound` connects the shipped stdin verifier to an IxCK-accepted theorem environment. [The EP1 ELF check](../Scripts/VerifyEp1Elf.lean) (`--profile compact` default / `--profile balanced`) pins and verifies both key-pinning strict verifiers (`Ix.Cert.MultiStark.OuterCompiled.verifyEp1CompactPinned_sound_bits_124_ep1` and `Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedPinned_sound_bits_124_ep1`), enforcing inside the binary that `Blake3.Pure.hash vkBytes` equals the BLAKE3 digest of the 1-hop `compiled-trace-v1` outer key bytes whose `shrinker_vk_digest` `tools/formal-aiur.keys` pins (`lake exe ep1-pinned-keys` re-derives those keys, compares both digests and evaluates the theorems' `outerKeyCheck` hypothesis on them). The ELF itself binds only the outer verifying key and verifies the outer STARK for the claim bytes in its input frame; it does **not** bind the inner aggregation verifying key (`innerVk = BLAKE3(aggr_vk_bytes)`), the Ix statement digest (`claimDigest = BLAKE3(MultiStark.serializeClaims #[Aiur.buildClaim aggrEntry (Aggr.pubInput allowed (Ix.Claim.ser claim)) #[]])`), or `ClaimPolicy`. Use `Scripts/Ep1/MakeEp1Frame.lean` / `MakeEp1Tiling2Frame.lean` (which enforce the pinned `aggregation-c` inner key by default and check `--expected-claim-digest`) plus `ClaimPolicy`, or run `ix verify`.
8. **Stage-isolated proofs, compiler finalization, hand-bound chips, and Rust prover:**
   - `Ix.Cert.CompileCorrect` covers the pure `Ix.Cert.compileReport` function; `Ix.RoleBinding.Compile.finalize` additions, display metadata, and mutual-block `DeclMatches` alignment are stage-isolated / outside the theorem in 0.5.
   - `Ix.Cert.Aggr.aggregated_root_sound` is stage-isolated: `AcceptedAggrTree` is an explicit witness parameter rather than mechanically extracted from `ObsFn ixAggrEntry`.
   - The [clocked FIR simulations](../IxCCAiur/IxCCAiur.lean) cover all 31 linked functions under the executable program check, including the UTF-8 caller invariant. CI evaluates the check on the pinned closure.
   - The 31 substituted `ixvm-c` functions are Lean-level substitutions with kernel-checked backward contracts and digest-pinned bodies (not unverified Rust/AIR chips); the Aiur wrapper bodies, library checks, package/key pins, and driver hypotheses rest on the native Lean link gate (`ShippedLinkGate.ok` / `Scripts/CheckIxvmFir.lean`).
   - Anonymous content addressing collapses **alias fibers**: two distinct Lean `opaque`s, `partial def`s, axioms, inductives, or structures with identical content share one Ixon address, making them definitionally equal (`Eq.refl`) under IxCK and IxVM-C. Self-compiled Lean-checked theorems remain consistent, but a relying party auditing a prover-supplied record against an independent specification must account for alias-fiber identification.
   - Zero-knowledge hiding (`--stark-zk`) is proved as an ROM HVZK theorem on CertiFRI's Lean `v6-zk` model; **no hiding property is proved for the shipped Rust prover**.
   - On default `ix verify`, the Lean verifier and Rust verifier must agree; passing `--ixvm-vk` / `--aggr-vk` removes the Rust verifier from batch verification entirely, leaving only Lean 4's compiler/runtime and OS/hardware in the verifier TCB.
9. **Host caches default off:** Key-check caching (`IX_KEY_CHECK_CACHE=1`) and kernel table-admission caching (`IX_TABLE_ADMISSION_CACHE=1`) are **off by default** so verification always re-validates inputs unless the operator explicitly opts in.
