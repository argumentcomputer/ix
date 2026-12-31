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
| Dynamic linking (Tier-1 `DynamicLinkStatement` `0xE8 0x0D` / Mode-3a `LinkedClaim` validators `12`/`13`; confined to `ix dev verify`) | External circuit execution or Mode-3a eval bridge (prover-chosen keys; host-validated `--dynamic-vk` required) | **Refused** by `ix verify` | `ix dev verify` + `--allow-dynamic-circuit` / `--allow-linked-circuit` + `--dynamic-vk` |
| Legacy Protocol `v6` STARK proofs (`IXSTARK6\0`, `IXAIUR2\0`, `IXAGGR2\0`, `F8 00 00 06`, `Fp^3` + 32 B BLAKE3, `mla=1`) | Retired Ix 0.5.0 STARK envelopes superseded by Pure Protocol `v7` (`Fp^5` + `BLAKE2b-512` 128-bit PQ QROM, `mla=4, lfp=8` + bound Option D2 `CertiWHIR` `v2` `< 512,000 B` Trans / `< 560,000 B` `m=23` ZK) | **Refused fail-closed** everywhere | None — re-prove with Pure `v7` (`ix prove`, `ix aggregate`, `ix compress`, `ix-prover`) |
| Legacy pairing proofs (`IXL3BL1`, `--aiur-gl`, `--aiur-chain`; confined to `ix legacy`; BN254/`IXL3BN1` removed in 0.6.0) | BLS12-381 (~113.4b Cheon) KZG/PLONK demonstration (0b PQ); `IXL3BN1` rejected fail-closed everywhere | **Refused** by `ix verify` | `ix legacy verify --backend ixvm-a` |

The compiler's role table is untrusted input. `roleBindingError` checks
internal agreement with the published names. A partial table gets its own
binding digest even if every included role agrees with the default. IxCK
checks the binding, prelude pins, literal-support pins and role evidence in
artifact admission. For circuit claims, `ix verify` compares the context
digest to the default or checks an explicit binding proof for a custom table
under the selected policy.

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

Separate non-STARK or auxiliary claim tools in Ix 0.6.0:

- **Host admission receipts (`IXHC` v2 by default, `--host-v1` / `--v1` for legacy v1):** produced by standalone `ixck check --host-out` (or `ix check kernel --host-out`) and replayed by `ixck verify-host`; see [Ix/HostAdmission.lean](../Ix/HostAdmission.lean). Role-pinning admission (`R63`/`R67`, `--allow-custom-literal-support`) pins all trust-anchor roles against `Reader.defaultTable` (`Ix.HostAdmission.certify_pinned_trustAnchors`, `Ix.HostAdmission.V2.verifyAddressed_trustAnchors_sound`) and `ixck verify-host` exit-0 replay is certified by `Ix.HostAdmission.VerifyHostSound.replayPure_zero_sound`.
- **Frontend elaboration commitments** use `Ixon.ElabClaim` (`0xE8 0x0B`). `ix elab --verify-claim` reruns Ix's native frontend (`commitments-match`) for `parseOnly`, `alphaEnv`, `ixonEnv` or `singleConst`. A match establishes no typing judgment or agreement with Lean. The four certified frontend circuits in `IxCCAiur/IxCCAiur/Frontend/CompiledEndToEnd.lean` are separate. Standalone and paired `ElabClaim` verification routes (`R24` `--allow-elab-claim`, `R26` `--elab-proof`, rejecting `fullCompiler = true`) are classified as non-release (`.dev`) in [`Ix/Ledger/AcceptPaths.lean`](../Ix/Ledger/AcceptPaths.lean) and documented under `ix dev verify`; the pure-Lean library entrypoints `Ix.Frontend.VerifyElabV1.verifyStandaloneElabV1`, `Ix.Frontend.VerifyElabV1.verifyPairedElabV1`, and `Ix.Frontend.VerifyElabV1.verifyPairedElabV1Pinned` enforce Pollack Defenses 1–5 (including Defense 1 strict auto-implicit rejection, Defense 3 witnessed external TC/coercion binding over `ImportManifestV1`, and Defense 4 module-syntax and surface-match checking) and are proved by `Ix.Cert.Frontend.verifyStandaloneElabV1_sound`, `Ix.Cert.Frontend.verifyElabProof_e2e_sound`, and `Ix.Cert.Frontend.verifyPairedElabV1Pinned_sound` (certifying elaboration linkage and strict target-claim context gates, not STARK or kernel typing verification).
- **Margin inclusion proofs (`ix margin <export|prove|verify>`):** **513-byte `B2M16` (`BLAKE2b-512`)** Merkle inclusion proofs over tables of at most 256 constants (`≤ 524` bytes; `--embed-leaf` supports up to 128 constants in `513` bytes). `ix margin export --proof` and `ix margin verify --proof` cryptographically verify the backing `CheckEnv` proof and require its root to equal the table root. Checking an unauthenticated `--root` or `--table` without `--proof` reports `inclusion-only (UNAUTHENTICATED ROOT)` and exits `6` ([quickstart, section 7](quickstart.md)).
- **84-accept-path theorem ledger:** [Ix/Ledger/AcceptPaths.lean](../Ix/Ledger/AcceptPaths.lean) inventories all 84 accept paths (`R01`–`R84`) across `ix`, `ixck`, `ixcc`, EP1 ELFs, and standalone tools, recording exact release/dev/relabel/remove dispositions, proved vs partial-proof theorem slots, and the ZK in-progress notice (`BatchVerifier.zkInProgressNotice`). `Scripts/CheckClaimTheorems.lean` and `Scripts/CheckDocs.lean` enforce ledger completeness, theorem resolution, and fail-closed CLI guards in CI.
- **Content-addressing naming note (`blake3*` transition aliases):** Ix 0.6.0 uses universal 64-byte `B2M16` (`BLAKE2b-512` 16 KiB Merkle tree) for all active Ixon content addresses, claims, and Pure `v7` / Option D2 digests. Several historical Lean identifiers — notably `Address.blake3Pure` (`Ix/Address/Pure.lean`, definitionally `Address.b2m16Pure`) and `IxCC.Ixon.Address.blake3Pure` — retain their `blake3*` names as transition aliases while computing **64-byte `B2M16`**; read-only 32-byte BLAKE3 is isolated to `AddressV05.blake3Pure` for legacy `v0.5` migration and `v6` key pins.

> **0.6 RC integration status.** The candidate includes results for the v7 verifier and CertiWHIR v2. Qualification of the full-width VM claim, paired keys, observed recursive execution and deployed terminal modes is still in progress. Read each result with its stated hypotheses. No unconditional end-to-end 128-bit QROM claim is made for this build.

> **TL;DR — Unconditional vs. conditional results:** Unconditional theorems over checked bytes hold for `CFK1` standalone kernel runs and `IxCC` Mode `0x03` / Mode `0x04` shipped ELFs (`IxCC.Correct.cellsGrounded_shipped_sound_unconditional`, `IxCC.Correct.cellsGroundedV4_shipped_sound_unconditional`, `IxCC.Correct.cellsGroundedV4WithExterns_shipped_sound_unconditional`, `IxCC.Correct.correctCellsGroundedShippedStdin_unconditional`, `IxCC.Correct.correctCellsGroundedShippedStdinV4_unconditional`, still quantified over set theories). Concrete `VSet` `no-False` statements assume `VSet.OmegaUniverses`. Multi-hop zkSTARK, recursive aggregation, and frontend theorems carry explicit hypotheses (random-oracle/extraction models, fixed-root or link witnesses, or `CertifiedFrontendLinked`) as detailed below.

## 2. Machine-Checked Theorems

The release checks require Lean's standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), the full binder inventory and the definitional closure checks. The full-width migration still has unresolved legacy aggregation links and stale release pins. Treat the affected entries as conditional results until their dependencies and witnesses have been rebuilt. The last column describes each result's scope. See “Applying these results to a proof” for the evidence a particular run must supply.

| Layer | Headline Theorem(s) | Module | What it proves |
|---|---|---|---|
| **Certified Kernel (`IxCK`) & Host Admission** | `Ix.Kernel.model_exists`, `Ix.Kernel.model_exists_cfg`, `Ix.Kernel.Admission.checkBytesWith_no_empty_type`, `Ix.Kernel.Admission.checkBytesStrict_no_empty_type`, `Ix.HostAdmission.Checked.no_empty_type`, `Ix.HostAdmission.Checked.tierTyped_readTier`, `Ix.HostAdmission.certify_pinned_trustAnchors`, `Ix.HostAdmission.V2.verifyAddressed_trustAnchors_sound`, `Ix.HostAdmission.VerifyHostSound.replayPure_zero_sound` | `IxCK/Kernel/MainTheorem.lean`, `IxCK/Kernel/Admission/Theorems.lean`, `Ix/HostAdmission/Theorems.lean`, `Ix/HostAdmission/VerifyHostSound.lean` | For each `Ix.Kernel.SetTheory V` the logical environment has a model in which every denoted stored type is nonempty (`Consistent` alone excludes literal `False`), and the separate typing tier is typed against its decoded declarations. `certify_pinned_trustAnchors` and `V2.verifyAddressed_trustAnchors_sound` (`R63`/`R67`) pin trust-anchor roles against `Reader.defaultTable` even under `--allow-custom-literal-support`, and `replayPure_zero_sound` certifies exit-0 `ixck verify-host` replay. |
| **Lean-to-Ixon Compiler** | `Ix.Cert.ReaderStreamsTrace.compileCorrect` (`Ix.Cert.CompileCorrect`), `Ix.Cert.compileWritten_sound_live` | `Ix/Cert/CompileCorrect.lean`, `Ix/Cert/CompileCorrectProof.lean`, `Ix/Cert/CompileWritten.lean` | Partial correctness of pure `Ix.Cert.compileReport`: quotient-Source acceptance (Lean with **alias fibers** collapsed: distinct constants with identical content—such as two `opaque`s, `partial def`s, axioms, inductives, or structures—compile to the same anonymous address, so their equality holds by `Eq.refl` under IxCK and IxVM-C even though Lean treats them as distinct) and clean compile imply reference Ixon acceptance (`IxonAcceptsRef`), injective name renaming on the quotient (`RenamesSource`), and value-model preservation (`CommutesStrong`). `compileWritten_sound_live` extends this to the default `ix compile` path (`compileAndFinalize` with `allowPartial = false`, `defaultRoles = true`, `binderData = .inline`), unifying post-compile, post-strip, `WrittenBytesSpecAt`, and wire-decoded `EnvWireEq` closure; non-default modes (`ix compile-export`, `ix validate-lean`, `BinderDataMode.post`, `--binder-data off`, `--allow-partial`) and `RuntimeAudit` `unsafe` diagnostic/annotation helpers remain outside the proved path (see §4). |
| **IxVM-A (Independent-TCB Aiur-Authored, `--backend ixvm-a`)** | `IxVM.Refinement.Endpoint.circuitComposed` | `IxVM_A_Refinement/Endpoint/ComposedResidual.lean` | Two accepted IxVM-A runs, a typing run for an axiom-free, assumption-free `Check` / `CheckEnv` claim and a `Binding` run for the same role table, give a model of the claimed records' environment or a BLAKE3 collision among the hashed inputs. A default `ix verify --backend ixvm-a` checks one run and no binding proof is pinned, so it prints `theorem: none` unless a matching `--binding-proof` is supplied. |
| **IxVM-C (default compiled backend), with the aggregation, outer and frontend theorems stated over it** | `Refine.EndToEnd.CompiledIxVMClosureManifest` (**466 roots**; constant count and digest under "Closure manifests" below; across `Refine.EndToEnd.CompiledIxVM128`, `Refine.EndToEnd.CompiledIxVMAggrE2E`, `Refine.EndToEnd.CompiledIxVMFixedAggrE2E`, `Refine.EndToEnd.StreamDriverFixedE2E`, `Refine.EndToEnd.CompiledIxVMOuterE2E`, `Refine.EndToEnd.CompiledIxVMOuterExtract`, `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E`, `Refine.EndToEnd.FrontendMultiHopE2E`, `Refine.EndToEnd.CompiledIxVMDlcOuterE2E`, `Refine.EndToEnd.CompiledIxVMDlcWitness`, `Refine.EndToEnd.CompressWrapMultiHopE2E`, `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E`, `Refine.EndToEnd.CompiledIxVMOuterQrom`, `Refine.EndToEnd.CompiledIxVMFullQrom`, `Refine.EndToEnd.CompiledIxVMShippedOuterQrom`, `Refine.EndToEnd.CompiledIxVMRecursiveBounds`, `IxCCAiur.Frontend.CompiledEndToEnd`) | `IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/CompiledIxVMClosureManifest.lean`, `IxCCAiur/IxCCAiur/Frontend/CompiledEndToEnd.lean` | The roots of the compiled-IxVM manifest. They are conditional statements, and how much of each is discharged differs. **Direct IxVM-C proof:** the pinned single-run bound of `StreamDriverFixedE2E` (124 bits of hashing work at row cap `2^39`; the two-run bound is 123 bits and needs a binding proof, and none is pinned). Its Boolean hypotheses are evaluated on the pinned package by a CI gate, and `ix verify` checks that the package and key are the pinned ones; it assumes `VSet.OmegaUniverses`, and its consumer-level no-`False` corollary covers singleton constants ("Scope limits" below). **Aggregation:** in these legacy manifest roots, conditional on `ChildKnowledgeAfter`, the 123-bit figure (124b single-run, 123b two-run) bounds the **outermost verifier call only**. Separately (outside the manifest pending the final pin rotation), the post-setup `RelativizedAfter` stack ([RelativizedRomSetup.lean](../Ix/Cert/Aggr/RelativizedRomSetup.lean), [FixedCheckM.lean](../Ix/Cert/Aggr/FixedCheckM.lean), `RelativizedAggrCapstone`, `Oracle.RelativizedAggr`) eliminates `ChildKnowledgeAfter` and proves arbitrary-depth 123-bit PCD bounds for oracle-gated generic `MultiStark::ix_aggr^O` (leaving concrete `keyedDigest` instantiation of the 3 in-circuit `v6` oracle gates, `OracleGateExtract`, fixed-key `hExec`, outer-hop `outerStays` / `midStays` / `finalStays`, and explicit per-execution bounds; see section 4 and [security.md](security.md)). **Outer and multi-hop capstones** (`MAX_AIUR_HOPS = 8` is the envelope limit): stated for chains of hops that each carry a tiling2 link structure. No declaration in the tree constructs one, so no capstone is instantiated at a pinned key; for the shipped 1-hop and 4-hop shrinkers the statement that applies is the bound on the one outer verifier in the Outer STARK row. **Post-quantum:** ideal-sponge standard-QRO bounds in quantum oracle queries, about 61.5 bits per verifier call at the full cap; the multi-circuit and multi-hop results verify explicit witnesses and proofs for every layer, and the eight-hop figures are for a model ladder that is not the shipped one. **Frontend:** the four circuit theorems of `CompiledEndToEnd` take `CertifiedFrontendLinked` or `CertifiedFrontendLinkedBelow` as a hypothesis, nothing in the tree constructs either, and no shipped verifier uses a frontend circuit. |
| **Guarded compiled IxVM-C** | `Refine.EndToEnd.CompiledIxVMGuarded.compiledIxVM_guarded_withCap_133` | `IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/CompiledIxVMGuarded.lean` | The linked fused driver and pinned per-chip certificate yield the compiled conclusion under the fixed-trace shape, weighted cap, degree and row checks. The byte-ROM round term has denominator $2^{133}$. Collision and simulation terms remain separate. |
| **v7 public input binding** | `Ix.Cert.IxVMBridge.V7Envelope.accepted_parts`, `Ix.Cert.IxVMBridge.V7Envelope.leaf_binding`, `Ix.Cert.IxVMBridge.V7Envelope.root_binding`, `Ix.Cert.IxVMBridge.V7Envelope.leaf_not_root`, `Ix.Cert.IxVMBridge.V7Envelope.leaf_root_agree` | `Ix/Cert/IxVMBridge/V7Envelope.lean` | The installed Lean backend binds a verified envelope to its exact public rows. A leaf has 18 words and an aggregate has 34. Each B2M16 commitment uses all 64 bytes. For a separately verified leaf and wrapper over one statement, both preambles carry the same sixteen statement words. This does not extract a child from a parent or establish an end-to-end QROM bound. |
| **Additional v7 parameter and model checks** | `Ix.Cert.Aggr.RelativizedQrom.v7_adaptive_multihop_qrom_128`, `Ix.Cert.Aggr.RelativizedQrom.verifyEp1ClaimTiling2_v7_qrom128_conditional` | `Ix/Cert/Aggr/RelativizedQrom.lean`, `Ix/Cert/Aggr/V7OuterQromCapstone.lean` | Both results are conditional. The accepted proofs, execution links and model assumptions required by the theorem statements must be supplied for the deployed route. |
| **Observed v7 wrapper** | `Ix.Cert.Aggr.V7Child.leafWrap`, `Ix.Cert.Aggr.V7Child.recursiveWrap`, `IxCCAiur.IxVM.V7VerifiedWrap.unpack`, `IxCCAiur.IxVM.V7VerifiedWrap.compiled_leaf_wrap` | `Ix/Cert/Aggr/V7Child.lean`, `IxCCAiur/IxCCAiur/IxVM/V7VerifiedWrap.lean` | For a checked wrapper program and a bounded observed run, the checked child row and independently verified envelopes force equality of the full output digests. The compiled case transfers the VM semantics given a certified program and its bounded evaluation. Verifying a root alone does not supply these witnesses. |
| **Observed v7 wrapper chain** | `Ix.Cert.Aggr.V7Child.ObservedEntry.wrap`, `Ix.Cert.Aggr.V7Child.WrapTrace.leafObservation`, `Ix.Cert.Aggr.V7Child.WrapTrace.binding`, `Ix.Cert.Aggr.V7Child.terminalBinding`, `IxCCAiur.IxVM.V7VerifiedChain.compiled_wrap_chain` | `Ix/Cert/Aggr/V7ChildChain.lean`, `IxCCAiur/IxCCAiur/IxVM/V7VerifiedChain.lean` | A bounded certified VM execution, the observed public wrap entries with their child rows, and the corresponding verifier checks transfer the VM result through a leaf wrap and any finite number of recursive wraps. The terminal mode, canonical index and both digest values agree on re-verification. Execution traces and child proofs remain explicit inputs. |
| **Observed v7 binary joins** | `Ix.Cert.Aggr.V7Child.pairDispatch`, `Ix.Cert.Aggr.V7Child.pairSlotRows`, `Ix.Cert.Aggr.V7Child.pairSlots`, `Ix.Cert.Aggr.V7Child.pairInputs`, `Ix.Cert.Aggr.V7Child.pairChildrenBinding`, `Ix.Cert.Aggr.V7Child.verifiedPair` | `Ix/Cert/Aggr/V7PairEntry.lean` | For shapes 2 through 9, the observed dispatcher and its two ordered decoder rows bind the two independently verified children and the terminal statement. A second checked pair on that trace preserves the full address and kind in each slot. These results require the observed execution, key and row comparisons and three verifier acceptances. |
| **Observed v7 four-child joins** | `Ix.Cert.Aggr.V7Child.decoderWords_sound`, `Ix.Cert.Aggr.V7Child.boundSlot`, `Ix.Cert.Aggr.V7Child.quadSlots`, `Ix.Cert.Aggr.V7Child.verifiedQuad` | `Ix/Cert/Aggr/V7QuadRows.lean`, `Ix/Cert/Aggr/V7Quad.lean`, `Ix/Cert/Aggr/V7QuadEntry.lean` | Given an observed public execution matching the checked flat or structural controller and canonical decoder rows, the four slots verify separate singleton batches and use the corresponding full digests for the claim loads. The output argument matches the separately verified envelope. The result covers the slot and output bindings. Proving the full set operation and obtaining the execution from a root remain separate obligations. |
| **v7 receipts at each path** | `Ix.Cert.Aggr.V7Child.wrapDispatch`, `Ix.Cert.Aggr.V7Child.quadDispatch`, `Ix.Cert.Aggr.V7Child.quadSlotRows`, `Ix.Cert.Aggr.V7Child.quadChildrenBinding`, `Ix.Cert.Aggr.V7Child.verifiedQuadChildren`, `Ix.Cert.Aggr.V7Child.ReceiptTree.boundAt`, `Ix.Cert.Aggr.V7Child.ReceiptTree.wire_at` | `Ix/Cert/Aggr/V7WrapDispatch.lean`, `Ix/Cert/Aggr/V7QuadDispatch.lean`, `Ix/Cert/Aggr/V7QuadOrdered.lean`, `Ix/Cert/Aggr/V7QuadBodyRows.lean`, `Ix/Cert/Aggr/V7QuadChildren.lean`, `Ix/Cert/Aggr/V7ReceiptTree.lean`, `Ix/Cert/Aggr/V7ReceiptLinks.lean` | For supplied observations of wraps and two- and four-child joins, the public dispatcher binds each numbered slot to its child. The envelope checks alone ensure that at any path, another acceptance of the same envelope preserves the mode and exact public bytes, including row boundaries. This last result needs no execution trace. Only the terminal aggregation proof may use hiding. |
| **Full-width compiled v7 leaf** | `IxCCAiur.IxVM.V7VerifiedLeaf.wire_unique`, `IxCCAiur.IxVM.V7VerifiedLeaf.accepted_row`, `IxCCAiur.IxVM.V7VerifiedLeaf.compiled`, `IxCCAiur.IxVM.V7LeafMemo.matchesRoot_iff`, `IxCCAiur.IxVM.V7LeafMemo.replayed_iff`, `IxCCAiur.IxVM.V7LeafMemo.Replayed.applied`, `IxCCAiur.IxVM.V7VectorRun.run_of_checkMemo`, `IxCCAiur.IxVM.V7VectorRun.run_of_lowered` | `IxCCAiur/IxCCAiur/IxVM/V7VerifiedLeaf.lean`, `IxCCAiur/IxCCAiur/IxVM/V7LeafMemo.lean`, `IxCCAiur/IxCCAiur/IxVM/V7VectorRun.lean` | The transparent verifier and host agree on a single 18-word VM row. The index and all 16 digest words are unique in that encoding. Given the root check, replay of an accepted envelope is equivalent to a bounded vectorized memo at the full host digest with a valid width ROM. The certified program and cap bound then give the compiled conclusion for that digest. |
| **Compiled v7 receipt tree** | `Refine.EndToEnd.CompiledIxVMV7Tree.at_leaf`, `Refine.EndToEnd.CompiledIxVMV7Tree.compiled_at_leaf`, `Refine.EndToEnd.CompiledIxVMV7Tree.compiled_tree` | `IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/CompiledIxVMV7Tree.lean` | Given the checked source, observed executions and VM evidence above, every ordered leaf has the full VSet conclusion under the stated universe assumption. The two-run conclusion applies to any two occurrences subject to its binding and typing conditions. Extracting executions from a root proof, establishing key provenance and proving join semantics remain open. |
| **CertiWHIR v2 dispatch and Hop 2.5** | `Ix.Cert.Whir.BoundVerifier.accepted_v2_dispatch`, `Ix.Cert.IxVMBridge.WhirDispatch.accepted_root`, `Ix.Cert.IxVMBridge.WhirDispatch.accepted_narrow_root`, `Ix.Cert.IxVMBridge.WhirDispatch.narrow_digest_eq` | `Ix/Cert/Whir/BoundDispatch.lean`, `Ix/Cert/IxVMBridge/WhirDispatch.lean` | The installed verifier checks the key, header and claim digest against the selected production schedule. On the fixed route a successful bus-1 conversion preserves all 64 bytes of the inner digest. These results cover the executable checks and leave the model-to-implementation link open. |
| **CertiWHIR model results for corresponding presets** | `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_1sh_b8_128`, `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_5sh_128`, `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_8sh_128`, `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_m24_transparent_128`, `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_m24_transparent_128` | `Cryptix/Proofs/CryptixProofs/CertiWHIR/P3/WhirExt5Sound.lean` | Hop 3 uses the one-shard `b0=8` and five- or eight-shard `b0=5` profiles. Transparent Hop 4 and 4a have `m=24` specializations. Each result concerns the event and hypotheses in its declaration. A matching profile alone does not prove a bound for verifier acceptance. |
| **Additional CertiWHIR model results** | `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_1sh_128`, `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_5sh_b4_128`, `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_8sh_b4_128`, `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_transparent_128`, `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_zk_128`, `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_transparent_128`, `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_zk_128`, `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_hvzk_hop4_cdhz25`, `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_hvzk_hop4_v7J` | `Cryptix/Proofs/CryptixProofs/CertiWHIR/P3/WhirExt5Sound.lean` | These declarations cover other presets, including `m=22` Hop 4 and the corresponding hiding models. The separate m=23 results below need their own checks against the release path. The Hop 3 ROM refinement and end-to-end v7 QROM link remain open. |
| **Historical aggregation key loads** | `Refine.Aggr.FixedLoader.authenticated_read`, `Refine.Aggr.children_accepted`, `Refine.Aggr.children_weakAccepted`, `Refine.Aggr.allowedBlob_keys`, `Refine.Aggr.PinnedChild64.hostKeys` | `IxCCAiur/IxCCAiur/Compression/Refine/Aggr/KeyIdentity.lean` | Given the callee refinements and bounded execution, the historical controller reads the 144-byte allowed blob and compares all 64 bytes at each pinned key load. An external dynamic-link child is identified separately. Its public statement still uses the historical eight-word B2M16 projection. |
| **Historical logged child verification** | `RefineG.Combine.ix_aggr_children_acceptedG_closed`, `RefineG.Combine.ix_aggr_children_weakAcceptedG_closed` | `IxCCAiur/IxCCAiur/Compression/Oracle/RefG/CombineG.lean` | On observed executions under the stated sampling and field bounds, each pinned child is checked against a full key address and its verification calls are logged. The external child in shape 17 retains its claim-size condition. Further verifier premises apply to the weak acceptance result. |
| **Historical fixed-key observed slots** | `RefineG.FixedDispatch.fixed_entry_observedGF`, `RefineG.FixedShard.fixed_parent_observedGF_closed`, `Oracle.FixedExecDischarge.fixedChildSlots_of_parent_observedG`, `Oracle.FixedExecDischarge.fixedChildExec_of_parent_observedG`, `Oracle.RelativizedAggr.ordered_slot_count`, `Oracle.RelativizedAggr.FixedParentObservedG.covered`, `Oracle.RelativizedAggr.oracleGatedFixedGood_of_fixedParentObservedG` | `IxCCAiur/IxCCAiur/Compression/Oracle/RefG/FixedObservedG.lean` | Given a bound parent execution and a selection of observed child calls, the recovered list has one child per pinned slot, with ordered calls and logs. A binary join has two. Shape 17 can omit the pinned slot only on the observed no-bridge path. The setup keys, index, size, sampling, coverage of the requested children and their logged calls remain explicit hypotheses. |
| **Historical 64-byte address and tree operations** | `Refine.Aggregation.read_address64_calls`, `Refine.Aggregation.parse_check_env64_refines`, `Refine.Aggregation.load_preimage_addr64_refines`, `Refine.Aggregation.aggrAddressOrder64_eq_one`, `Refine.Aggregation.address_order64_refines`, `Refine.Aggregation.canonical_root64_refines`, `Refine.Aggregation.load_canonical_tree64_refines`, `Refine.Aggregation.assert_axioms_merge64_refines`, `Refine.Aggregation.StructuralMerge64.membership` | `IxCCAiur/IxCCAiur/Compression/Refine/Aggr/ShapesStructural64.lean` | The observed readers, comparison and canonical tree operations use both 32-byte blocks. The structural proof records the checked choice at each visit. Relating them to a single keyed path table and the full historical traversal remains open. |
| **v7 verifier and aggregation models** | `Ix.Cert.V7.locked_presets_meet_cdhz25_floor`, `Ix.Cert.V7.inner_lb3_high_arity_cdhz25_controls`, `Ix.Cert.V7.legacy_v7_queries_rejected`, `Ix.Cert.V7.batch_shard_bounds`, `Ix.Cert.V7.cdhz25_strict_policy_controls`, `Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7Bytes_qrom128_multi_conditional_uncond`, `Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7ZkBytes_unindexed_hvzk_salt64`, `Ix.Cert.Aggr.aggregationV7_ast_shape_dispatch_ok`, `Ix.Cert.Aggr.quadJoin_sound_19`, `Ix.Cert.Aggr.quadJoin_sound_20`, `Ix.Cert.Aggr.acceptedAggrTreeV7_sound`, `Ix.Cert.Aggr.acceptedAggrTreeV7_checkEnv_sound`, `Ix.Cert.Aggr.acceptedAggrTreeV7_catalog_sound`, `Ix.Cert.Aggr.RelativizedQrom.fixedRootVkOk_true`, `Ix.Cert.Aggr.RelativizedQrom.fixedRootVkOk_specs`, `Ix.Cert.Aggr.RelativizedQrom.verifyV7Envelope_qrom128_capstone`, `Ix.Cert.Aggr.RelativizedQrom.verifyV7ZkEnvelope_hvzk_capstone`, `Ix.Cert.Aggr.RelativizedQrom.v7_adaptive_multihop_qrom_128`, `Ix.Cert.Aggr.RelativizedQrom.verifyEp1ClaimTiling2_v7_qrom128_conditional`, `Ix.Cert.MultiStark.OuterZkCompiled.v7ZkRomHvzkGuarantee_holds`, `Aiur.MultiStarkSpec.CompiledCircuit.v7Admitted`, `Aiur.MultiStarkSpec.lowerFullSystemV7Checked`, `Aiur.MultiStarkBridgeV7.lowerVectorizedFullSystemV7Checked`, `Aiur.Trace.exportVectorization_safety` | `Ix/Cert/V7/Params.lean`, `Ix/Cert/MultiStark/V7PureVerifierSound.lean`, `Ix/Cert/Aggr/AggregationV7Sound.lean`, `Ix/Cert/Aggr/RelativizedQrom.lean`, `Ix/Cert/Aggr/V7OuterQromCapstone.lean`, `Ix/Cert/MultiStark/OuterZkCompiled.lean`, `Ix/Cert/Security/Security128PqAudit.lean`, `Ix/Cert/Release06ClosureManifest.lean`, `Aiur/Aiur/MultiStarkSpec.lean`, `Aiur/Aiur/MultiStarkBridgeV7.lean`, `Aiur/Aiur/Optimized/DegreeBudget.lean`, `Aiur/Aiur/Trace/Export.lean` | These declarations cover checked guards, the indicated proof models and aggregation hypotheses. The release still needs a checked connection to the selected programs, keys, execution traces and terminal proof artifacts. |
| **CertiWHIR v2 verifier and weighted m=23 results** | `Ix.Cert.Aggr.RelativizedQrom.verifyBoundWhirV2_transparent_qrom128_capstone`, `Ix.Cert.Aggr.RelativizedQrom.verifyBoundWhirV2_zk_qrom128_hvzk_capstone`, `Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_transparent_sound`, `Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_zk_sound`, `Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_zk_hvzk`, `Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_hop25_binds_innerClaimDigest`, `Ix.Cert.Whir.BoundVerifierSound.all_prodWhirVerConfigs_dagPushSafe`, `Ix.Cert.Whir.BoundVerifierSound.all_prodWhirVerConfigs_safe256_schedule_sound`, `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_m23_transparent_128`, `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_m23_transparent_128`, `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_m23_zk_with_weight_128`, `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_m23_zk_with_weight_128`, `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_with_weight_unindexed_hvzk_hop4_v7J_m23`, `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_with_weight_unindexed_hvzk_hop4_cdhz25_m23`, `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_1sh_128`, `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_5sh_128`, `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_5sh_b4_128`, `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_8sh_128`, `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_8sh_b4_128` | `Ix/Cert/Whir/BoundVerifierSound.lean`, `Ix/Cert/Aggr/V7OuterQromCapstone.lean`, `Cryptix/Proofs/CryptixProofs/CertiWHIR/P3/WhirExt5Sound.lean`, `Cryptix/Cryptix/CertiWHIR/Params.lean` | These results target the transparent and weighted hiding schedules, including the m=23 profile. Each conclusion depends on the hypotheses in its declaration. They do not establish that release artifacts supply the required extraction, oracle or execution evidence. |
| **Multi-STARK Batch (Historical `v6`)** | `Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_pinned_keyed_field_tight`, `Ix.Cert.Security.guardedField_soundness_133`, `Ix.Cert.Security.guardedMemo_soundness_133`, `Ix.Cert.Security.guardedTrimmed_soundness_133`, `Ix.Cert.Security.guardedArity_soundness_133`, `Ix.Cert.Security.guardedPerChannel_soundness_133` | `Ix/Cert/MultiStark/PinnedSoundness.lean`, `Ix/Cert/Security/GuardedField.lean`, `Ix/Cert/Security/GuardedCounts.lean`, `Ix/Cert/Security/GuardedArity.lean`, `Ix/Cert/Security/GuardedPerChannel.lean` | Full-cap field balance has $\varepsilon_{\text{rbr}} \le \tfrac{3}{4}\cdot 2^{-128}$ ($\theta = 569/1024, L=5$). Under the fixed-trace inner shape, degree, shard and row gates the round term tightens to $\tfrac{3}{4}\cdot 2^{-133}$ ($\theta = 553/1024, L=7$). Ix's message and row policy yields the integer memo check. Under the guarded sender weight cap the same witness balances integer counts after trimming trailing zeroes. With checked lookup and public widths it also preserves raw counts for messages whose trimmed length exceeds the short-width cutoff, and via `GuardedPerChannel` for any tag-determined channel subset or ungrouped `keyPrefixArityOk 2` key (on both shipped grouped keys, all static 2-prefix channels have unique width, while grouped dynamic lookups retain the mixed-width obstruction). See [the key-specific limits](security.md). |
| **Outer STARK (Historical `IXSTARK6` v3, 1..8 hops)** | `Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict`, `Ix.Cert.MultiStark.OuterCompact.outerVerify_sound`, `Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_bits_123_7`, `Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_pinnedVk_bits_123_7`, `Ix.Cert.ProgramBridge.outerVerify_tiling2Single_sound_of_outerVerify`, `Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_sound_of_outerCompactStrict`, `Ix.Cert.MultiStark.OuterCompiled.verifyEp1CompactPinned_sound_bits_124_ep1`, `Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedPinned_sound_bits_124_ep1`, `Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimCompactPinned_sound_bits_124_ep1`, `Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimBalancedPinned_sound_bits_124_ep1`, `Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2CompactPinned_sound_bits_124_ep1`, `Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2BalancedPinned_sound_bits_124_ep1` | `Ix/Cert/MultiStark/OuterCompact.lean`, `Ix/Cert/MultiStark/OuterSound.lean`, `Ix/Cert/MultiStark/OuterZkSound.lean`, `Ix/Cert/MultiStark/OuterCompiledPinned.lean`, `Ix/Cert/MultiStark/OuterCompiledPinnedSound.lean`, `Ix/Cert/MultiStark/OuterTiling2CompiledPinned.lean`, `Ix/Cert/MultiStark/OuterTiling2CompiledPinnedSound.lean`, `Ix/Cert/MultiStark/OuterClaimPinned.lean`, `Ix/Cert/MultiStark/OuterClaimPinnedSound.lean`, `Ix/Cert/MultiStark/OuterClaimTiling2Pinned.lean`, `Ix/Cert/MultiStark/OuterClaimTiling2PinnedSound.lean`, `Ix/Cert/ProgramBridge/OuterTiling2Sound.lean` | Strict native Lean verification and classical byte-ROM soundness (bits of hashing work) for historical Ix 0.5.0 transparent `--mode stark` (124b; `ULTRA_COMPACT_400KB_ZK`, `COMPACT_400KB_BALANCED`, `COMPACT_400KB_FAST`, and `lb=5` 4-hop `lean-tiling2-v1`), hiding `--mode stark-zk` (123.7b/123b, including pinned-VK `fixed.isEmpty`), 1..8-hop `LeanTiling2V1` (`outerClaimOkTiling2Checked`), and all eight Mode `0x03` (`--nat-cells`) standalone compiled EP1 verifier ELFs — four key-pinning (`compact`, `balanced`, `tiling2-compact`, `tiling2-balanced`) and four claim-binding (`claim-compact`, `claim-balanced`, `claim-tiling2-compact`, `claim-tiling2-balanced`, pinning outer VK, `ixvm-c`, `aggregation-c`, hop 2/3 pins on 4-hop, and serialized Ix claims in-binary) — all pinned and verified end-to-end by Route D (`Scripts/VerifyEp1Elf.lean`). Retired in Ix 0.6.0 in favor of Pure `v7` + bound Option D2 `CertiWHIR` `v2` (`F9 04` `< 512,000 B` Trans / `F9 05` `< 560,000 B` `m=23` ZK). The historical 4-hop `lean-tiling2-v1` ladder (`tools/ep1-tiling2/manifest.json`, retired Protocol `v6` ladder) was not covered by a multi-hop composition theorem: these theorems bound the one outer (hop-4) verifier. The composition theorems for the historical Protocol `v6` ladder whose first hop has the 18-word `CompressWrap` claim (`IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/WideFirstHopMultiHopE2E.lean`, `ShippedWideFirstHopE2E.lean` and `ShippedWideFirstHopLiveClaimE2E.lean` there — historical Protocol `v6` ladder only, not active Pure `v7` / Option D2, and not rows of this table) have no instance at that ladder: their wide pinned first hop is the unsegmented one-shard lowering with no batch messages, while the historical first hop is a segmented batch whose proofs carry memory-segment boundary messages, and the link and key hypotheses of the tiling2 hops are not discharged for the pinned keys ([security.md](security.md), shipped-ladder item). |
| **Post-Quantum QROM (Historical `v6` Ideal-Sponge)** | `Ix.Cert.Security.innerV6_keyOk_stdQro61_5`, `Ix.Cert.Security.ixVm2p23_4096sh_fixedKeygenBase_stdQro64_uncond`, `Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorPinned_v6_concrete_uncond_checked`, `Cryptix.CertiFRI.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1_concrete_uncond_checked`, `Refine.EndToEnd.CompiledIxVMOuterQrom`, `Refine.EndToEnd.CompiledIxVMFullQrom` | `Ix/Cert/Security/SecurityAudit.lean`, `IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/CompiledIxVMOuterQrom.lean`, `IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/CompiledIxVMFullQrom.lean` | Single-verifier compressed-oracle and Zhandry standard-QRO bounds (in quantum oracle queries) in the ideal-sponge model for historical `v6`, per verifier call. **About 61.5 bits** for any inner key that passes `keyOk`, at the full cap. **64.0 bits** needs tighter shape and height caps. Of the theorems named here, the `ixvm-2p23` one also needs `balanceKeyOk`, which both pinned compiled keys fail, so it does not apply to the default backend; the theorem for the pinned IxVM-C key shape is named under "Applying these results to a proof" and is reached only through `ix verify --qrom64` on a direct batch. No verifier check enforces the 64.0-bit caps for aggregation, recursion or Endpoint 1 proofs. The eight-hop union figures (about 60.0 and 62.5 bits) are for an explicit chain in which every hop's proof is output and checked; that is not what a compact proof contains. **Single-outer QRO composition for narrow recursion assumes local `ChildKnowledge`**. |
| **Aggregation (`0..18` deterministic; `0..20` in Pure `v7`)** | `Ix.Cert.Aggr.aggregated_root_sound`, `Ix.Cert.Aggr.aggregated_root_checkEnv_sound`, `Ix.Cert.Aggr.aggregated_root_linked_checkEnv_sound`, `Ix.Cert.Aggr.aggregated_root_catalog_sound`, `Ix.Cert.Aggr.aggregated_root_dynamicLink_sound` | `Ix/Cert/Aggr/EndToEnd.lean` | Deterministic composition across the 19 binary/unary aggregation shapes (`0..18`; Pure Protocol `v7` in `MultiStark/MultiStark/Modules/V7/AggregationV7.lean` adds `k=4` QuadJoin Shapes `19` flat & `20` structural for `21` total shapes `0..20`), Mode 2 (`10→14`/`11→15`) vs Mode 3a (`12`/`13`) isolation, and `A7` axiom preservation. Each takes an `AcceptedAggrTree` as an explicit witness, with a well-founded dependency relation (`hWf`) and a per-node step (`hStep`) as hypotheses. No theorem extracts that tree from an accepted aggregate proof, and the CLI does not reconstruct it. |
| **Probabilistic Recursive Composition** | `Ix.Cert.Aggr.RecursionPcdDepth.ix_aggregation_consumer_sound_pcd_depth` | `Ix/Cert/Aggr/RecursionPcdDepth.lean` | Probabilistic classical byte-ROM composition statements over arbitrary-depth aggregation trees down to leaf consumer statements. The bound is conditional on `ChildKnowledgeAfter` with loss `κ` chosen by the caller, and takes the key checks and `L : IxVMLink` as hypotheses. In the legacy `ChildKnowledgeAfter` theorems, the 124-bit single-run / 123-bit two-run figure bounds the **outermost verifier call only**; for the `ChildKnowledgeAfter`-free post-setup `RelativizedAfter` theorems (`Ix.Cert.Aggr.RelativizedRomSetup`, `Ix.Cert.Aggr.FixedCheckM`, `Oracle.RelativizedAggr`, covering oracle-gated generic `MultiStark::ix_aggr^O` at 123 bits across arbitrary depth `d`), see section 4.1 below and [security.md](security.md). The model verifier's gate **does** check Ix's batch policy (the exact theorems are cited in section 4.1 below). |
| **Certified x86-64 Compiler (`IxCC`)** | `IxCC.Correct.cellsGrounded_shipped_sound_unconditional`, `IxCC.Correct.cellsGrounded_shipped_sound_unconditional_extEnv`, `IxCC.Correct.cellsGroundedV4_shipped_sound_unconditional`, `IxCC.Correct.cellsGroundedV4WithExterns_shipped_sound_unconditional`, `IxCC.Correct.correctCellsGroundedShippedStdin_unconditional`, `IxCC.Correct.correctCellsGroundedShippedStdinV4_unconditional`, `IxCC.Correct.Ep1Bridge.Cells.verify_sound` (Route D; `IxMP` `mulFast`) | `IxCC/IxCCCorrect/CellsGroundedSound.lean`, `IxCC/IxCCCorrect/CellsGroundedBytesSound.lean`, `IxCC/IxCCCorrect/Ep1Bridge/CellsShipped.lean`, `IxCC/IxCCGrounding/`, `IxCC/IxMP/` | Verified compilation from Ixon to x86-64 ELF / object files with embedded certificates and **0** native externs (`IxCC/docs/trusted-externs.json`, `check-build-graph`). Unconditional grounded ELF soundness covers Mode `0x03` and Mode `0x04` plain-argv (`cellsGrounded_shipped_sound_unconditional`, `cellsGroundedV4_shipped_sound_unconditional`, `cellsGroundedV4WithExterns_shipped_sound_unconditional`) and `--stdin` executables (`correctCellsGroundedShippedStdin_unconditional`, `correctCellsGroundedShippedStdinV4_unconditional`), quantified over `Ix.Kernel.SetTheory V`. `ixcc verify-exe` fails closed unless `--expect-target` and `--expect-env` are supplied (or explicit `--allow-unpinned`, which prints `self-contained-unpinned`). `ixcc check-cert` replays a certificate against the closure only (`replay-only`), and `ixcc thread-exe verify` checks only `ThreadShell` ELF64 layout, PHDR, W^X, and guard-gap invariants (`Shell.Valid`, NOT `.ix.cert` or worker `.o` payload semantics). `Ep1Bridge.Cells.verify_sound` is the theorem of the [Route D checker](../IxCC/docs/ep1-bridge.md) applying a stored theorem to grounded stdin traces; the [EP1 check](../Scripts/VerifyEp1Elf.lean) pins the expected program and theorem. |
| **Frontend Elaboration (`VerifyElabV1`, non-release `.dev`)** | `Ix.Cert.Frontend.verifyStandaloneElabV1_sound`, `Ix.Cert.Frontend.verifyElabProof_e2e_sound`, `Ix.Cert.Frontend.verifyPairedElabV1Pinned_sound` | `Ix/Frontend/VerifyElabV1.lean`, `Ix/Cert/Frontend/VerifyElabSound.lean` | Pure-Lean library soundness for `R24` (`--allow-elab-claim`) and `R26` (`--elab-proof`, both confined to `ix dev verify`, never wired into release `ix verify`), enforcing Pollack Defenses 1–5 (Defense 1 strict auto-implicit ban, Defense 2 UTF-8 + authenticated parser env, Defense 3 witnessed external TC/coercion binding over `ImportManifestV1`, Defense 4 module-syntax and surface-match checking, Defense 5 no `sorry`/`unsafe`/`partial`), `64 B` `B2M16` `ConstantV6` parity, and strict unconditional target-claim context gates (does not verify STARK proofs or kernel typing of the target claim). |

### Theorem inputs

The [binder inventory](claim-binders.md) gives the inputs and status for
each theorem in this table, each CLI theorem citation, and each theorem
in the compiled IxVM manifest. The inventory includes conditions inside
quantified results. CI compares the index with the built Lean declarations.

### Closure manifests

Eleven manifests list, for a set of root theorems, every constant in their
definitional closure. Each is a fixture under `Tests/Fixtures/` whose first
lines give the roots, the Lean version and the constant count, and whose
SHA-256 is the `pinnedDigest` of the Lean module in the third column. Building
that module recomputes the manifest and fails if the digest differs. The
fixture and the module are the authority for these numbers. The table records
them at the commit that last edited this section, and other documents refer
here instead of repeating them.

| Fixture (`Tests/Fixtures/…`) | Roots | Constants | Pin (`pinnedDigest`) | SHA-256 prefix | Write variable |
|---|---:|---:|---|---|---|
| `release-06-closure-manifest.txt` | 80 | 40,224 | `Ix/Cert/Release06ClosureManifest.lean` | `406c9483` | `IX_RELEASE06_CLOSURE_MANIFEST_WRITE` |
| `release-05-closure-manifest.txt` | 121 | 11,610 | `Ix/Cert/Security/ClosureManifest.lean` | `d79200d3` | `IX_RELEASE05_CLOSURE_MANIFEST_WRITE` |
| `compiled-ixvm-e2e-closure-manifest.txt` | 466 | 67,550 | `IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/CompiledIxVMClosureManifest.lean` | `4474331c` | `IX_COMPILED_IXVM_E2E_CLOSURE_MANIFEST_WRITE` |
| `ixvm-c-closure-manifest.txt` | 55 | 48,206 | `IxCCAiur/IxCCAiur/ClosureManifest.lean` | `37fd5e43` | `IXVM_C_CLOSURE_MANIFEST_WRITE` |
| `pipeline-closure-manifest.txt` | 29 | 21,534 | `IxCCAiur/IxCCAiur/Compression/PipelineClosureManifest.lean` | `68274589` | `IX_PIPELINE_CLOSURE_MANIFEST_WRITE` |
| `statement-closure-manifest.txt` | 652 | 19,891 | `Ix/Cert/StatementClosureManifest.lean` | `857e4ed7` | `IX_STATEMENT_CLOSURE_MANIFEST_WRITE` |
| `security-128-closure-manifest.txt` | 90 | 12,412 | `Ix/Cert/Security128ClosureManifest.lean` | `f583e7e1` | `IX_SECURITY128_CLOSURE_MANIFEST_WRITE` |
| `aiur-compression-closure-manifest.txt` | 33 | 9,583 | `Ix/Cert/AiurCompressionClosureManifest.lean` | `e36bd117` | `IX_AIUR_COMPRESSION_CLOSURE_MANIFEST_WRITE` |
| `compile-correct-closure-manifest.txt` | 1 | 11,456 | `Ix/Cert/ClosureManifest.lean` | `0611f4b8` | `IX_CERT_CLOSURE_MANIFEST_WRITE` |
| `circuit-composed-closure-manifest.txt` | 1 | 9,345 | `IxVM_A_Refinement/Endpoint/ClosureManifest.lean` | `54f41821` | `IXVM_CLOSURE_MANIFEST_WRITE` |
| `check-bytes-closure-manifest.txt` | 4 | 9,557 | `IxCK/Kernel/Admission/ClosureManifest.lean` | `7759b9e2` | `IXC_CLOSURE_MANIFEST_WRITE` |

To regenerate one, build its module with the write variable set to the
fixture's path, for example
`IX_RELEASE05_CLOSURE_MANIFEST_WRITE=Tests/Fixtures/release-05-closure-manifest.txt lake build Ix.Cert.Security.ClosureManifest`
(for the three modules under `IxCCAiur/`, `lake -d IxCCAiur build <module>`
with an absolute fixture path; each module's docstring states its command),
then copy the reported digest into `pinnedDigest` and commit both files.
`Scripts/CheckCiFilters.lean` checks that the CI path filters cover every
project module of all eleven. A manifest fixes which constants a theorem depends
on. It says nothing about whether the theorem's hypotheses hold for a shipped
artifact.

### Applying these results to a proof

An end-to-end 128-bit post-quantum claim for a route would require a theorem
that starts at the deployed verifier on the supplied bytes and reaches the
kernel model for the intended claim. It must bind the approved program and
key, claim kind, framing, domains and every digest word. The statement needs
a named adversary, resource limits and one bound covering the complete route.
It must identify any ideal-oracle, composition and model assumptions. A
theorem about a digest supplied by the caller can miss an encoding error
before that digest was computed. The v7 receipt results above leave execution
evidence explicit and do not establish this end-to-end bound.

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
preprocessed height caps. The pinned compiled key has 315 circuits
(`Tests/Fixtures/fri-security/ixvm-c-2p23.json`, whose `artifact_blake3` is the
`ixvm-c` identity in `tools/formal-aiur.keys`), under the 910-circuit cap of
that shape (`ixVmC2p23MaxCircuits`). The tighter theorem still requires the
other checks on each proof. The flag refuses aggregate and compact proofs.

The following preconditions matter even for proofs that pass policy.

| Route | Evidence checked or supplied | Remaining assumptions |
|---|---|---|
| Direct handwritten typing | Accepted check and matching binding claim with default literal support | The singleton refinement needs the specified axiom-free, assumption-free claim form. The two-run bound requires the same binding and hash agreement. Shards require a closed, ordered partition. |
| Direct compiled typing | CI replays the per-chip compiler, package and key digests, fixed trace, eight-field root, depth and fuel checks. The consumer must pin those same artifacts. | The fused stream driver derives the binding simulation from `checkLinked`, the matching cutover and clock limits. The theorem still needs `hFrontDrv`, `hLinkDrv`, `hStrict`, `hBind` and `hRunTrans` for that same program. Standalone verification does not replay the compiler and translation evidence. The CLI reports `theorem: none`. |
| Aggregate | The CLI checks the proof, public claim and pinned key. With a manifest it also checks coverage and the dependency graph. | Deterministic composition takes an `AcceptedAggrTree`. The extraction result needs a checked execution graph, local root and child knowledge, `hLeafWf`, `hBatchWf`, `hStep`, the allowed shape and batch restrictions, and the collision exclusions. The [local parent proof](../Ix/Cert/Aggr/Recursion.lean) recovers the selected controller and its checks from an observed execution with program, key and trace bounds. The CLI does not reconstruct that graph. In joint compiled bounds the witness tree `tW` and semantic context `ctxNL` occur inside the event. A bound on that event does not extract them. |
| Compact | Strict outer verification checks the selected public statement. For the 1-hop shrinker the outer key check runs at verify time against the fixed traces. For the 4-hop `lean-tiling2-v1` ladder the verifier compares the outer key and metadata with pinned digests; per-hop caps from the recorded 1-trace-shard `aggregation-c` root are committed under `tools/ep1-tiling2-caps/` (`Scripts/KeyDiffTiling2.lean caps` re-derives all six outer keys byte for byte given the predecessor key), and the hop-4 fixed-root hypothesis is evaluated offline for transparent `compact-lb5` and `balanced-lb5` by `tiling2-fixed-root-check` (not re-run at verify time or in PR CI; layout-link hypotheses remain unevaluated). | The proved statement is the bound on the one outer verifier: an accepted outer proof implies its outer circuit statement, up to the stated probability. Inner validity requires local extraction or explicit witnesses, the matching child keys, statement linkage and the applicable direct and aggregate assumptions above. Where the statement takes `LO : OuterLink`, the caller must connect the actual outer key to the modeled circuit. No multi-hop composition theorem has an instance at the pinned 4-hop keys: every hop constructor of the capstones requires a tiling2 link, the shipped first hop is a wide lowering with no tiling2 claim shape (`hop_pins[0]` of `tools/ep1-tiling2/outer-meta.json`), and no declaration constructs a tiling2 link structure for the later hops. |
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
the `eta/iPos` equality by `rfl`, which Lean 4.37.1 rejects. That an accepted
environment is the one a Lean source meant is the subject of the compiler
theorem and of the address comparison in section 3. The kernel theorems do not
state it.

#### Known Lean `v4.37.1` Accept-Supersets (IX-46)

Every entry below is ZFC-sound in IxCK's model (`SetTheory → Consistent`), and each
is pinned to a concrete conformance fixture in `Tests/Conformance/ConLecheBattery.lean`
(or the noted test module):

| # | Superset over Lean `v4.37.1` | IxCK / IxVM Site | Lean `v4.37.1` Behavior | Pinned Fixture(s) | Status in 0.6.0 |
|---|---|---|---|---|---|
| 1 | `DefEq.proofIrrel` (relates proofs of different propositions) & `Bool` fall-through (does not commit on proof-irrel mismatch) | `IxCK/Kernel/Rules/Rel.lean`, `Core.lean`, `Circuit.lean:1037-1046` | Compares propositions; commits `false` on mismatch (`type_checker.cpp:1202-1203`) | `irrel_commit.ndjson` | Documented difference |
| 2 | `DefEq.proofFast` (head-symbol proof classification) & `DefEq.unitLike` (universe-level-free unit-like equality) | `IxCK/Kernel/Rules/Rel.lean`, `FinalEnv.lean:395-468` | Full inference + universe check | `Tests/Ix/IxVM/MustReject.lean` | Documented difference |
| 3 | `And`-only η rescue on a stuck proof major | `Core.lean:845-892`, `CoreC.lean:638`, `CoreFast.lean:721`, `Circuit.lean:949` | `to_cnstr_when_structure` returns immediately on `Prop` (`inductive.h:70-71`) | `eta/iPos` (`Tests/Ix/IxVM/MustReject.lean`), `eta_struct_major_and_no_whnf.ndjson` | Documented for 0.6.0 |
| 4 | Stream recursor type and rules compared by `isDefEq` rather than structural replay | `NativeInstall.lean:497-500`, `NativeInstallF.lean:107` | Replay checks structural equality of generated recursor type & rule RHSs | `mutual_rec_motive_redex.ndjson`, `corner_tshadow_aux_nonfield_bad.ndjson` | Documented for 0.6.0 (planned tightening) |
| 5 | Budgeted Géran complete-level fallback | `Level.lean:438-445`, `LevelGeran.lean` | Heuristic incomplete level comparison (complete check is Lean `v4.38`, `lean4#15198`) | `level_complete_equiv.ndjson`, `level_complete_leq.ndjson` | Documented for 0.6.0 |
| 6 | Large eliminator on a `Sort u` one-constructor family | `IxCK/Kernel/Inductives/NativeInstall.lean:587-590` *(Note: `IxVM-C` added `indBlockLargeElimOk`)* | Per-field `elim_only_at_universe_zero` rule (`inductive.cpp:522-580`) | `Foo.big`, `Foo.atProp` (`IxCCAiur` `ConLecheCases`) | Documented for 0.6.0 (`IxCK` follow-up) |
| 7 | No `Nat` literal size bound (only `2^24` `Nat.pow` exponent cap) | `CoreDefs.lean:810-846`, `IxCK/Experimental/X86/Checker.lean:635,647` | Refuses `Nat` literals above max-size bound (`type_checker.cpp:33-36, 296-301`) | `nat_size_limit_add.ndjson`, `nat_size_limit_mul.ndjson`, `nat_size_limit_shift_big.ndjson` | Documented for 0.6.0 |
| 8 | Self-referential / non-canonical recursor rules on legacy modeled route | `IxCK/Kernel/Inductives/Modeled.lean:68-152` *(Note: `IxVM-C` added `modeledRecInfosCanonicalLoop`)* | Rejects non-canonical recursor rules | `MColor.loop` (`IxCCAiur` `ConLecheCases`) | Documented for 0.6.0 (legacy route removal planned) |
| 9 | Proof-irrelevance-before-`whnf_core` (resource superset if enabled on cheap-projection paths) | Cheap-projection branch in `defeqFinal` / `Core` | Runs `whnf_core(..., cheap_proj=true)` before `is_def_eq_proof_irrel` (`type_checker.cpp:1194-1202`) | `omega_demo2.ndjson` | Conditional on cheap-projection change |
| 10 | Basis-pin member `levelParams` canonicalized independently & unreserved non-basis recursor names | `Canon.lean:79`, `IxCK/Kernel/Ixon/Reader.lean` | Rejects swapped `Eq.rec`/`Eq.refl` level params and arbitrary recursor names | `basis_eq_rec_swapped_names_bad.ndjson`, `basis_eq_refl_other_name_bad.ndjson`, `corner_rec_hoolahoop.ndjson`, `corner_rec_reserved_name.ndjson` | Documented (tracked in `ConLecheBattery.lean`) |
| 11 | Native-installer tightening items: uniform occurrence check, raw `is_rec` η gate, and syntactic params for def-headed formers | `SumInstall.lean`, `NativeInstall.lean`, `NativeFast.lean` | Rejects at `add_inductive` (`inductive.cpp:28-32, 134-169, 306-328, 1138-1155`) | `restrict_a27_m2prime_redex.ndjson`, `uh_let_erase_{type,value}.ndjson`, `uh_param_domain.ndjson`, `uh_root_{beta_param,erase_nonunif}.ndjson`, `ind_defhead_param_bad.ndjson` | Tracked follow-up |
| 12 | `IxVM-A` legacy modeled-route auxiliary-member positivity/universe/uniformity checks | `IxVM_A/IxVM_A/Source/KernelModeled.lean:1214-1562` | `elim_nested_inductive` rejects non-positive aux, mismatched aux universe, and non-uniform occurrences | `aux-gates/B1`–`B4` (`BadNegNestProp`, `EmptyAuxUniv`, `NonEmptyPropAux`, `BadUnifRedex`) in `Tests/Ix/IxVM/MustReject.lean` | **Closed in 0.6.0:** `IxVM-A` rejects `BadNegNestProp`, `EmptyAuxUniv`, `NonEmptyPropAux`, and `BadUnifRedex` (checked & tested in `Tests/Ix/IxVM/MustReject.lean`) |

**IxVM-C mutual and inductive block content fidelity (IX-19 — closed in 0.6.0).**
In Ix 0.5.0, the consumer-level no-`False` corollary covered singleton constants only
(`DeclMatchesSingleton`), leaving mutual definition and inductive block members tied only by
name/kind (`DeclFromLoaded` / `IndBlockMemberOrigin`). In Ix 0.6.0,
[IxCCAiur/IxCCAiur/IxVM/Fidelity.lean](../IxCCAiur/IxCCAiur/IxVM/Fidelity.lean) closes IX-19
via the advice-free single-leaf content-fidelity capstone
`IxCCAiur.IxVM.Fidelity.verify_leaf_fidelity` and its concrete `VSet` corollary
`IxCCAiur.IxVM.Fidelity.verify_leaf_fidelity_no_False_VSet`, establishing full uniform
installation fidelity (`InstallsOwned` / `OwnedStoredFromDecl`) across singletons, mutual
definition blocks, and nested uniform inductive blocks (`checkBlockFast`) across all four
kernel claim kinds (`Check`, `CheckEnv`, `Eval`, `Binding`) with zero channel-7 advice
hypotheses, and wired into the `ixvm-c` headline capstones (concrete `VSet` `no-False`
corollaries still assume `VSet.OmegaUniverses`).

**`Modules.Ref` structural `BEq` lawfulness (IX-62 — closed in 0.6.0).**
In Ix 0.5.0, `fib_bidirectional_typedCert_goldilocks` and
`fib_5_bidirectional_typedCert_goldilocks` in
[the bidirectional claim module](../IxCCAiur/IxCCAiur/BidirectionalClaim.lean)
took an undischarged `hRefRefl : ∀ r : Modules.Ref, (r == r) = true` hypothesis
because `deriving BEq` on the nested inductive `Aiur.Modules.Ref` synthesized an
opaque auxiliary function ([note](../IxCCAiur/IxCCAiur/FibCert.lean)). In Ix 0.6.0,
[its definition](../Aiur/Aiur/Modules/AST.lean) replaces the opaque derived instance
with transparent mutual structural equality (`Aiur.Modules.Ref.beq` /
`Aiur.Modules.Ref.beqList`) and proves `Aiur.Modules.Ref.beq_refl`,
`Aiur.Modules.Ref.eq_of_beq`, `Aiur.Modules.Ref.beq_iff_eq`, and
`LawfulBEq Aiur.Modules.Ref` strictly from `[propext, Classical.choice, Quot.sound]`,
directly discharging `hRefRefl` for `CompiledCert.TypedCert` witnesses alongside the
source-level witnesses (`fib_5_unconditional_forward_and_backward`,
`fib_bidirectional_source_goldilocks`, and `fib_5_bidirectional_goldilocks`).

## 3. Consumer Trust Boundary & 5-Step Self-Compile / Audit Guide

The handwritten two-run bound
[`ixvm_two_run_soundness_displayed`](../Ix/Cert/IxVMBridge/Displayed.lean)
uses `Ix.Claim.de_ser` on well-formed claims. It assumes
`Ix.Cert.IxVMBridge.ClaimHashAgreement`, agreement between Rust and pure Lean
BLAKE3 on those serializations, and retains the key checks, random-oracle
model and collision alternative. `CircuitComposedLiftToConditionalAxioms`
covers axiom-free claims only. For evaluation, see the
[handwritten definitional equality theorem](../Ix/IxEval.lean).

Concrete no-`False` statements over `VSet` assume `VSet.OmegaUniverses`.
`carneiro_implies_vset_omegaUniverses` derives it from
`OmegaInaccessibles`, an additional assumption stronger than Lean's standard
axioms. The bridge proves only this direction.

A verifier consumer must be clear about what cryptographic proofs authenticate and what remains unauthenticated metadata:

- **Human-readable Lean constant names are unauthenticated display names:** `.ixe` files carry a name-to-address metadata table (`Ixon.Env.names`) for convenience, but `Ix.Kernel`, `IxVM`, and all STARK proofs bind **only content-addressed anonymous Ixon hashes**. A malicious `.ixe` file can attach an arbitrary Lean display name (such as `MyModule.myTheorem`) to a different anonymous constant (for example, one whose type is `True`). To know that a verified anonymous address corresponds to the Lean declaration you care about, you must either self-compile the Lean source yourself or audit the anonymous constant's body and type against your specification.
- **User-axiom listings collapse to the axiom tree root digest:** In `Ix.ClaimContext`, `axioms = none` proves strictly the standard three Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). When `--allow-axioms` is passed, `Ix.ClaimContext.axioms = some root` binds only the single 64-byte `B2M16` `Ix.AssumptionTree` root digest of the axiom set — the proof itself does not enumerate human-readable axiom names, so an auditor must open and inspect the committed preimage leaves against that root digest.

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
#    - For a single Check claim, compare the subject 128-hex B2M16 address `ix verify` printed with ADDR above.
#    - For a Pure v7 CheckEnv aggregate root (IXV7AG0 / F9 00 00 06), pass `--ixe` (and `--ixes` for a
#      multi-shard structural aggregate, since `defaultStructuralAbove = 0` builds structural roots
#      that depend on the manifest):
#        ix verify --aggregate --ixe mymod.ixe --ixes mymod.ixes "$AGG_PROOF"
#      `ix verify` recomputes the expected root from your environment/manifest, refuses any mismatch,
#      and prints how many constants are covered vs. excluded (constants that transitively use
#      `sorryAx`, `Lean.ofReduceBool`, `trustCompiler`, or are unsafe/partial are excluded from
#      the claimable set). For bound Option D2 CertiWHIR v2 proofs (F9 04 < 512,000 B Trans /
#      F9 05 < 560,000 B m=23 ZK), compress with `ix compress` and verify zero-FFI with `ix verify`;
#      for standalone m=20 PCS proximity proofs (482–493 KiB), run `ix-prover whir-check --qpow 28`;
#      for zero-FFI pure-Lean F9 00 checking, run
#      `lake -d MultiStark exe stark-export verify-v7 --tamper-test`.
#    (`ix check vm --ixe mymod.ixe MyModule.myTheorem` re-executes IxVM on the constant. It verifies no proof.)
```

## 4. Explicit Named Assumptions and Scope Boundaries

These notes explain selected assumptions from the [binder inventory](claim-binders.md).

1. **Recursive composition.** The depth bound
   `Ix.Cert.Aggr.RecursionPcdDepth.ix_aggregation_consumer_sound_pcd_depth`
   takes `L : IxVMLink` and conditions the probability bound on
   `ChildKnowledgeAfter` for the stated adversary class and loss `κ`.
   The execution-specific bridge separately needs `ChildArgsDecode` and
   `AggregateExecution`. The transparent and hiding `outerVerify` theorems
   bound one outer verifier. The single-final-proof crossing, for example
   `Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip`,
   requires outer-level child knowledge to recover the inner statement.
   `ChildKnowledgeAfter` is an assumption in every one of these legacy statements,
   so in those statements the 124-bit single-run / 123-bit two-run figure bounds the
   **outermost verifier call only**. Separately (outside `CompiledIxVMClosureManifest`
   pending the final rotation), [RelativizedRomSetup.lean](../Ix/Cert/Aggr/RelativizedRomSetup.lean),
   [FixedCheckM.lean](../Ix/Cert/Aggr/FixedCheckM.lean), `RelativizedAggrCapstone`,
   `OuterRelEp1Claim`, and `Oracle.RelativizedAggr` eliminate `ChildKnowledgeAfter` in
   favor of post-setup `RelativizedAfter` over the concrete sequential verifier
   `twoKeyEntryRecSystemWeakM`, proving arbitrary-depth `123`-bit PCD bounds for
   oracle-gated generic `MultiStark::ix_aggr^O` (`relativizedAfter_ixAggr_generic_closed`,
   `ixAggr_oracleGate_pcd_bits_123_closed`, `generic_aggr_capstone_of_oracleGate_closed`).
   Its remaining explicit boundary (detailed in [security.md](security.md)) is the
   instantiation of the 3 in-circuit `v6` oracle gates with concrete `keyedDigest`
   (plus `OracleGateExtract`), per-execution hypotheses (`SampleBoundG G 64`,
   `NoKeyCollision`, `AllowedBlobPins`, `tensorKeyOk`, `< 2^40` buffers,
   `¬ ExternalCheck`, `keyRowWeightsMirrorOk`, `entryClaimOk`, `claimLenOk`), fixed-key
   `hExec` over the remaining per-shape traversal modules (while `ChildWeakBridgeG` and
   `FixedCalleesG` are closed in `Oracle.RelativizedAggr` / `RefineG.FixedShard`), and
   outer shrink-hop `outerStays` / `midStays` / `finalStays` pending the
   `StarkShrinkNarrow*Refines` `ObsFnG` lift (while `WireBridgeG.OuterHopWeak` and
   `Oracle.CallsLogMulti` close the `WireBridge` and multi-arity query-log completeness side).
   In particular, `SampleBoundG`, `NoKeyCollision`, `AllowedBlobPins`, `FieldArgsBounded`, and
   `¬ ExternalCheck` (Shape-17 exclusion) — along with the `< 2^40` key/proof bounds,
   `entryClaimOk`, and `claimLenOk` — are bundled inside the `OracleGateExtract` hypothesis
   (via `OracleGatedAggrWitness` and `OracleGatedChildSideConds`), so
   `ixAggr_oracleGate_pcd_bits_123_closed` adds no separate collision or sampler-failure escape
   terms to its bound.
   The model verifier's gate **does** check Ix's batch policy
   (`Ix.Cert.Aggr.RecursionPinned.batchPolicyOk_of_twoKey_accepts`,
   `Ix.Cert.Aggr.MultiStarkAggrPcd.batchPolicyOk_of_familyGateWeak`).
   See [recursion soundness](../Ix/Cert/Aggr/Recursion.lean) for the precise class,
   witness and key requirements.
2. **Post-quantum QROM explicit-witness & ideal-sponge boundaries:** The machine-checked post-quantum bounds model BLAKE3-256 as a concrete finite ideal sponge + Merkle standard QRO (not multi-block byte-level BLAKE3 squeezing, which is post-0.5) and report **quantum oracle queries** (61.5 bits per verifier call at the full cap; 64.0 bits under tighter caps that only `ix verify --qrom64` enforces, and only for a direct IxVM-C batch; about 60.0 and 62.5 bits for an explicit chain of eight hops, a model ladder that is not the shipped one). [Single-outer QRO composition](../Ix/Cert/Aggr/Recursion.lean) for narrow recursion assumes local `ChildKnowledge` and adds the extractor losses. The explicit-chain theorems prove claim-chained parallel shared-oracle verification where every hop/subtree proof is explicitly output and checked against one shared QRO (no quantum rewinding or hidden-inner `ChildKnowledgeAfter` extraction).
3. **Integer counts and security units.** The linked program obtains integer memo counts from field balance and the checked demand-slot budget. The separate raw-message integer statement requires `Model.balanceKeyOk` and statement checks, while the guarded trailing-zero counting corollary uses a sender weight at most 32,768 and unit messages. The CI key and shape checks imply the weight cap by `guarded_weight_le_of_keyedWeight`. Neither route supplies the memo theorem. Throughout Ix documentation, **bits of hashing work** (classical ROM: 124b/123b byte-ROM, 127.71b ideal-sponge ceiling), **quantum oracle queries** (standard QRO: 61.5 bits per verifier call, 64.0 under the tighter caps; about 60.0 and 62.5 for the eight-hop model chain), and **Johnson query-phase estimates** (FRI query term alone, e.g., 142.24b classical) are distinct units and are never conflated.
4. **Acyclicity of conditional assumption discharge:** Composing conditional shards (`CheckEnv(S, A)`) across an aggregation DAG assumes acyclicity of the assumption-discharge dependency relation (`WellFounded Dep` / DAG-closed graph).
5. **Set-theoretic universes (`ZF⁻ + ω` / Grothendieck universes):** `Ix.Kernel.model_exists` produces a model in any `Ix.Kernel.SetTheory V`, i.e., a set theory supplying an infinite hierarchy of Grothendieck universes (matching standard type-theoretic consistency assumptions for Lean 4).
6. **Offline pinned-VK `FixedKeygen.fixedRoot`:** Verifying keys and fixed-trace commitments for deployed programs (IxVM, recursion, aggregation, and shrinker profiles) are generated offline and pinned in [`tools/formal-aiur.keys`](../tools/formal-aiur.keys). `Scripts/CheckFormalKeys.lean --check` compares the keys it derives with that file and recomputes the six 4-hop digests from the committed key files under `tools/ep1-tiling2/` (`--check-tiling2` checks the 4-hop lines alone). Both 1-hop `compiled-trace-v1` (CLI default with `ULTRA_COMPACT_400KB_ZK`; pass `--profile balanced` for `COMPACT_400KB_BALANCED`) and a 4-hop `lean-tiling2-v1` ladder (`tools/ep1-tiling2/manifest.json` with `"hops": 4`, six `outer-*.vk` files and `outer-meta.json`; built by `Scripts/BuildEp1Tiling2Bundle.sh` from a recorded 1-trace-shard `aggregation-c` root, with per-hop caps committed under `tools/ep1-tiling2-caps/` for re-derivation via `Scripts/KeyDiffTiling2.lean caps` and hop-4 fixed-root checked offline by `tiling2-fixed-root-check` for transparent `compact-lb5` and `balanced-lb5`, and used by `--hops 4` / `--tiling2-bundle`) are pinned across all 6 `{stark, stark-zk} × {balanced, fast, compact}` profiles. The prover bundle for the ladder is not shipped, and runtime verification checks pinned digests rather than re-running fixed-root checks. Passing `--dev-keys` (confined to `ix dev`) disables key pinning and is not production-secure.
7. **x86-64 ISA, Linux syscall model, and EP1 ELF G8 boundary (`IxCC`):** `IxCC` certification proves preservation down to its formal x86-64 machine-code semantics and Linux ELF/syscall model; hardware microarchitecture, OS kernel, and ELF loader remain outside the formal model. `IxCC.Correct.Ep1Bridge.Cells.verify_sound` connects the shipped stdin verifier to an IxCK-accepted theorem environment. [The EP1 ELF check](../Scripts/VerifyEp1Elf.lean) (`--nat-cells` across all eight profiles: key-pinning `compact` / `balanced` / `tiling2-compact` / `tiling2-balanced` and claim-binding `claim-compact` / `claim-balanced` / `claim-tiling2-compact` / `claim-tiling2-balanced`) pins and verifies all eight Mode `0x03` strict verifiers (`Ix.Cert.MultiStark.OuterCompiled.verifyEp1CompactPinned_sound_bits_124_ep1`, `Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedPinned_sound_bits_124_ep1`, `Ix.Cert.MultiStark.OuterCompiled.verifyEp1Tiling2CompactPinned_sound_bits_124_ep1`, `Ix.Cert.MultiStark.OuterCompiled.verifyEp1Tiling2BalancedPinned_sound_bits_124_ep1`, `Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimCompactPinned_sound_bits_124_ep1`, `Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimBalancedPinned_sound_bits_124_ep1`, `Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2CompactPinned_sound_bits_124_ep1`, and `Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2BalancedPinned_sound_bits_124_ep1`). For 1-hop profiles `lake exe ep1-pinned-keys` re-derives the keys, compares digests, and evaluates `outerKeyCheck`; for 4-hop profiles `lake exe ep1-tiling2-pinned-keys` checks digests against `tools/ep1-tiling2/manifest.json` and `tools/formal-aiur.keys` and `Scripts/CheckEp1ClaimPins.lean` verifies all claim-binding pins. The four **claim-binding** ELFs (`claim-*`) enforce inside the binary the outer verifying key, `ixvm-c`, `aggregation-c` (plus hop 2/3 pins on 4-hop), and recompute outer claims directly from `Ix.Claim.ser`; pairing them with [Scripts/Ep1/Accept.lean](../Scripts/Ep1/Accept.lean) enforces `--expected-claim-digest` fail-closed by default (unless explicit dev `--allow-any-claim` is supplied), leaving `ClaimPolicy` evaluation on the frame's `Ix.Claim` to the relying party. The four legacy **key-pinning** ELFs bind only the outer verifying key and require external inner-key, claim-digest, and `ClaimPolicy` checks (e.g., `Scripts/Ep1/MakeEp1Frame.lean` / `MakeEp1Tiling2Frame.lean` or `ix verify`).
8. **Stage-isolated proofs, compiler finalization, `RuntimeAudit`, hand-bound chips, and Rust prover:**
   - `Ix.Cert.CompileCorrect` covers pure `Ix.Cert.compileReport`, and `Ix.Cert.compileWritten_sound_live` covers the default `ix compile` path (`Ix.CompileM.compileAndFinalize` with `allowPartial = false`, `defaultRoles = true`, `binderData = .inline`, proving unified post-compile, post-strip, `WrittenBytesSpecAt`, and wire-decoded `EnvWireEq` closure). Non-default CLI modes (`ix compile-export`, `ix validate-lean`, `BinderDataMode.post`, `--binder-data off`, `--allow-partial`), CLI pre-stage / `writeAtomic`, `prepareCertified` / `canonInput` Lean-kernel refinement, `partial`/`unsafe` declarations outside `logicalRoots`, and the `unsafe` pointer/annotation diagnostic helpers frozen in `Ix/Cert/RuntimeAudit.lean` (`lean*Ptr.unsafe_*`, `KernelAnnotate.*.unsafe_*`) remain outside `compileWritten_sound_live`.
   - `Ix.Cert.Aggr.aggregated_root_sound` and `Ix.Cert.Aggr.acceptedAggrTreeV7_sound` are stage-isolated: `AcceptedAggrTree` / `AcceptedAggrTreeV7` is an explicit witness parameter rather than mechanically extracted from `ObsFn`.
   - The [clocked FIR simulations](../IxCCAiur/IxCCAiur.lean) cover all 31 linked functions under the executable program check, including the UTF-8 caller invariant. CI evaluates the check on the pinned closure.
   - The 31 substituted `ixvm-c` functions are Lean-level substitutions with kernel-checked backward contracts and digest-pinned bodies (not unverified Rust/AIR chips); the Aiur wrapper bodies, library checks, package/key pins, and driver hypotheses rest on the native Lean link gate (`ShippedLinkGate.ok` / `Scripts/CheckIxvmFir.lean`).
   - Anonymous content addressing collapses **alias fibers**: two distinct Lean `opaque`s, `partial def`s, axioms, inductives, or structures with identical content share one Ixon address, making them definitionally equal (`Eq.refl`) under IxCK and IxVM-C. Self-compiled Lean-checked theorems remain consistent, but a relying party auditing a prover-supplied record against an independent specification must account for alias-fiber identification.
   - Historical `blake3*` identifiers (`Address.blake3Pure` in `Ix/Address/Pure.lean` and `IxCC.Ixon.Address.blake3Pure`) compute **64-byte `B2M16`** (`Address.b2m16Pure`) rather than 32-byte BLAKE3; 32-byte BLAKE3 is isolated to `AddressV05.blake3Pure` for read-only `v0.5` migration and historical `v6` key pins.
   - Zero-knowledge hiding is proved on Lean models: unindexed-leaf `Fp5Model + Salt64 (2^512) + Digest64` ROM HVZK on Pure `v7-zk` (`Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7ZkBytes_unindexed_hvzk_salt64`, `Ix.Cert.MultiStark.OuterZkCompiled.v7ZkRomHvzkGuarantee_holds`) and `hwLo`-free shipped unindexed-leaf `verifyWhirZkWithWeightWith` HVZK on Option D2 Hop-4 `m_4 = 23` (`Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_with_weight_unindexed_hvzk_hop4_v7J_m23`, `Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_with_weight_unindexed_hvzk_hop4_cdhz25_m23`; exact `tvDist = 0` on `SuffixKerSurj` and unconditionally at `msbCoord = 0`, `≤ 2^-315` algebraic, `≤ 2^-354` Merkle hiding); **no hiding property is proved for the shipped Rust/CUDA provers**.
   - On default `ix verify`, the Lean verifier and Rust verifier must agree; passing `--ixvm-vk` / `--aggr-vk` removes the Rust verifier from batch verification entirely, leaving only Lean 4's compiler/runtime and OS/hardware in the verifier TCB.
9. **No disk verification caches (`L5`):** Disk key-check caching (`IX_KEY_CHECK_CACHE`) and disk kernel table-admission caching (`IX_TABLE_ADMISSION_CACHE`) have been removed. Verification always validates keys and custom role tables live (with in-process memoization only for repeated batch key checks).
10. **Remaining Option D2 `CertiWHIR v2` & queued Track B proof boundaries:**
    - **`Hop3Rom` Phase 3 refinement:** proving that the compiled `Hop 3` Micro-VM ROM accepts only valid inner `aggregation-v7*` `BatchVerifierV7` proofs (discharging `hProgSound` in `TraceExtract.hop3_qrom_end_to_end_soundness`) remains open.
    - **Adaptive `(outer.zWhir, outer.targets)`:** the QROM forgery probability theorems quantify over fixed `(evalPointArr, targetsArr, em)`, whereas the outer AIR verifier extracts adaptive `(outer.zWhir, outer.targets)` from the transcript.
    - **`Hop 2.5` `FixedHopV7Full::verify_root` circuit refinement:** `Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_hop25_binds_innerClaimDigest` proves exact bit-for-bit `u32`-word binding and digest injectivity from `innerClaimsBytes` into `narrowClaimsBytes` and `hdr.claimDigest64`; proving `FixedHopV7Full::verify_root` circuit-to-inner-`aggregation-v7-{a,c}` refinement remains open.
    - **Concrete-vs-QROM gap & hash collisions:** `BadWhirVerDagHash` / `BadCoreRomHash` are quantified explicitly alongside algebraic `Fp^5` errors (`< 2^-256`), and concrete `blake2bWhirOracle` execution is explicitly separated from the idealized compressed-oracle QROM experiment.
    - **Queued Track B items (post-Option D2 hardening):** in-circuit `PcsFriExt5::assert_cdhz25_params`, framed `v7ClaimDigest64`, 512-bit `[Field; 16]` claim widening, and 16-word `VerifyIxvmTranslateClosure.sh` `hRunTrans` verification.
11. **`IxCC` CLI fail-closed pinning & `thread-exe verify` scope:** `ixcc verify-exe` fails closed unless `--expect-target` and `--expect-env` are passed (or explicit `--allow-unpinned`, which prints `self-contained-unpinned`); `ixcc thread-exe verify` checks only `ThreadShell` ELF64 layout, PHDR, W^X, and guard-gap invariants (`Shell.Valid`) and does **not** verify `.ix.cert` certificates or worker `.o` payload semantics.
