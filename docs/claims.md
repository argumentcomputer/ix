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
| **Certified Kernel (`IxCK`)** | `Ix.Kernel.model_exists`, `Ix.Kernel.model_exists_cfg`, `Ix.Kernel.Admission.checkBytesWith_no_empty_type`, `Ix.HostAdmission.Checked.no_empty_type`, `Ix.HostAdmission.Checked.tierTyped_readTier` | `IxCK/Kernel/MainTheorem.lean`, `IxCK/Kernel/Admission/Theorems.lean`, `Ix/HostAdmission/Theorems.lean` | For each `Ix.Kernel.SetTheory V` the logical environment has a model in which every denoted stored type is nonempty. `Consistent` alone excludes the literal `False` type. The separate tier is typed against its decoded declarations. |
| **Lean-to-Ixon Compiler** | `Ix.Cert.ReaderStreamsTrace.compileCorrect` (`Ix.Cert.CompileCorrect`) | `Ix/Cert/CompileCorrect.lean`, `Ix/Cert/CompileCorrectProof.lean` | Partial correctness of pure `Ix.Cert.compileReport`: quotient-Source acceptance (Lean with **alias fibers** collapsed: distinct constants with identical content—such as two `opaque`s, `partial def`s, axioms, inductives, or structures—compile to the same anonymous address, so their equality holds by `Eq.refl` under IxCK and IxVM-C even though Lean treats them as distinct) and clean compile imply reference Ixon acceptance (`IxonAcceptsRef`), injective name renaming on the quotient (`RenamesSource`), and value-model preservation (`CommutesStrong`). |
| **IxVM-A (Independent-TCB Aiur-Authored, `--backend ixvm-a`)** | `IxVM.Refinement.Endpoint.circuitComposed` | `IxVM_A_Refinement/Endpoint/ComposedResidual.lean` | Two accepted IxVM-A runs, a typing run for an axiom-free, assumption-free `Check` / `CheckEnv` claim and a `Binding` run for the same role table, give a model of the claimed records' environment or a BLAKE3 collision among the hashed inputs. A default `ix verify --backend ixvm-a` checks one run and no binding proof is pinned, so it prints `theorem: none` unless a matching `--binding-proof` is supplied. |
| **IxVM-C (default compiled backend), with the aggregation, outer and frontend theorems stated over it** | `Refine.EndToEnd.CompiledIxVMClosureManifest` (**466 roots**; constant count and digest under "Closure manifests" below; across `Refine.EndToEnd.CompiledIxVM128`, `Refine.EndToEnd.CompiledIxVMAggrE2E`, `Refine.EndToEnd.CompiledIxVMFixedAggrE2E`, `Refine.EndToEnd.StreamDriverFixedE2E`, `Refine.EndToEnd.CompiledIxVMOuterE2E`, `Refine.EndToEnd.CompiledIxVMOuterExtract`, `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E`, `Refine.EndToEnd.FrontendMultiHopE2E`, `Refine.EndToEnd.CompiledIxVMDlcOuterE2E`, `Refine.EndToEnd.CompiledIxVMDlcWitness`, `Refine.EndToEnd.CompressWrapMultiHopE2E`, `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E`, `Refine.EndToEnd.CompiledIxVMOuterQrom`, `Refine.EndToEnd.CompiledIxVMFullQrom`, `Refine.EndToEnd.CompiledIxVMShippedOuterQrom`, `Refine.EndToEnd.CompiledIxVMRecursiveBounds`, `IxCCAiur.Frontend.CompiledEndToEnd`) | `IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/CompiledIxVMClosureManifest.lean`, `IxCCAiur/IxCCAiur/Frontend/CompiledEndToEnd.lean` | The roots of the compiled-IxVM manifest. They are conditional statements, and how much of each is discharged differs. **Direct IxVM-C proof:** the pinned single-run bound of `StreamDriverFixedE2E` (124 bits of hashing work at row cap `2^39`; the two-run bound is 123 bits and needs a binding proof, and none is pinned). Its Boolean hypotheses are evaluated on the pinned package by a CI gate, and `ix verify` checks that the package and key are the pinned ones; it assumes `VSet.OmegaUniverses`, and its consumer-level no-`False` corollary covers singleton constants ("Scope limits" below). **Aggregation:** 123-bit bounds for both aggregators, conditional on `ChildKnowledgeAfter`, which is assumed and not proved for the shipped verifier. **Outer and multi-hop capstones** (`MAX_AIUR_HOPS = 8` is the envelope limit): stated for chains of hops that each carry a tiling2 link structure. No declaration in the tree constructs one, so no capstone is instantiated at a pinned key; for the shipped 1-hop and 4-hop shrinkers the statement that applies is the bound on the one outer verifier in the Outer STARK row. **Post-quantum:** ideal-sponge standard-QRO bounds in quantum oracle queries, about 61.5 bits per verifier call at the full cap; the multi-circuit and multi-hop results verify explicit witnesses and proofs for every layer, and the eight-hop figures are for a model ladder that is not the shipped one. **Frontend:** the four circuit theorems of `CompiledEndToEnd` take `CertifiedFrontendLinked` or `CertifiedFrontendLinkedBelow` as a hypothesis, nothing in the tree constructs either, and no shipped verifier uses a frontend circuit. |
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

The host kernel's model-existence and no-`False` statements at `checkBytes`
and `checkBytesWith` are also stated in a
[specification module](../Tests/Ix/Kernel/StatementSpec.lean) that takes the
entry as a parameter. The [statement lock](../Tests/Ix/Kernel/StatementLock.lean)
proves each specification at the shipped entries from the shipped theorems,
fences the specification's imports, and pins a digest of every definition
the specification reaches, so a change to what these four statements say is a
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
| `compiled-ixvm-e2e-closure-manifest.txt` | 466 | 60,519 | `IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/CompiledIxVMClosureManifest.lean` | `2fdc48a6` | `IX_COMPILED_IXVM_E2E_CLOSURE_MANIFEST_WRITE` |
| `ixvm-c-closure-manifest.txt` | 55 | 43,756 | `IxCCAiur/IxCCAiur/ClosureManifest.lean` | `4fcbfcf7` | `IXVM_C_CLOSURE_MANIFEST_WRITE` |
| `pipeline-closure-manifest.txt` | 29 | 21,035 | `IxCCAiur/IxCCAiur/Compression/PipelineClosureManifest.lean` | `21f31dd3` | `IX_PIPELINE_CLOSURE_MANIFEST_WRITE` |
| `statement-closure-manifest.txt` | 652 | 19,419 | `Ix/Cert/StatementClosureManifest.lean` | `3a49dadb` | `IX_STATEMENT_CLOSURE_MANIFEST_WRITE` |
| `security-128-closure-manifest.txt` | 90 | 12,090 | `Ix/Cert/Security128ClosureManifest.lean` | `feff7933` | `IX_SECURITY128_CLOSURE_MANIFEST_WRITE` |
| `aiur-compression-closure-manifest.txt` | 46 | 9,493 | `Ix/Cert/AiurCompressionClosureManifest.lean` | `79c59fc2` | `IX_AIUR_COMPRESSION_CLOSURE_MANIFEST_WRITE` |
| `compile-correct-closure-manifest.txt` | 1 | 11,388 | `Ix/Cert/ClosureManifest.lean` | `6dc154a5` | `IX_CERT_CLOSURE_MANIFEST_WRITE` |
| `circuit-composed-closure-manifest.txt` | 1 | 9,112 | `IxVM_A_Refinement/Endpoint/ClosureManifest.lean` | `f72ceeae` | `IXVM_CLOSURE_MANIFEST_WRITE` |
| `check-bytes-closure-manifest.txt` | 4 | 7,148 | `IxCK/Kernel/Admission/ClosureManifest.lean` | `50df4b05` | `IXC_CLOSURE_MANIFEST_WRITE` |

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
| Direct handwritten typing | Accepted check and matching binding claim with default literal support | The singleton refinement needs the specified axiom-free, assumption-free claim form. The two-run bound requires the same binding and hash agreement. Shards require a closed, ordered partition and `NoBlockAssumedRef`. |
| Direct compiled typing | CI replays the per-chip compiler, package and key digests, fixed trace, eight-field root, depth and fuel checks. The consumer must pin those same artifacts. | The fused stream driver derives the binding simulation from `checkLinked`, the matching cutover and clock limits. The theorem still needs `hFrontDrv`, `hLinkDrv`, `hStrict`, `hBind` and `hRunTrans` for that same program. Standalone verification does not replay the compiler and translation evidence. The CLI reports `theorem: none`. |
| Aggregate | The CLI checks the proof, public claim and pinned key. With a manifest it also checks coverage and the dependency graph. | Deterministic composition takes an `AcceptedAggrTree`. The extraction result needs a checked execution graph, local root and child knowledge, `hLeafWf`, `hBatchWf`, `hStep`, the allowed shape and batch restrictions, and the collision exclusions. The [local parent proof](../Ix/Cert/Aggr/Recursion.lean) recovers the selected controller and its checks from an observed execution with program, key and trace bounds. The CLI does not reconstruct that graph. In joint compiled bounds the witness tree `tW` and semantic context `ctxNL` occur inside the event. A bound on that event does not extract them. |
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
[`CoreFinal.lean`](../IxCK/Kernel/Checker/CoreFinal.lean)) normalise a
projection's structure fully, and a failed comparison of two proofs'
propositions falls through to their later checks. Each is sound against the same rules, and no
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
they reach installed by that entry. The host accepted three of them:

- a constructor field that mentions the type being defined at other parameters
  inside a `let`'s type, which Lean's uniform-occurrence check refuses
  (`uniform-let`);
- the `And` rescue: a stuck proof of a conjunction is η-expanded, so
  `And.rec` on it reduces (`and-rescue`);
- a level comparison Lean's kernel does not decide, decided by the complete
  comparison (`level-complete`).

In the same run, the host refused every other fixture that Lean rejects (`nat-size` was not
run):
- `uniform-redex-param`, `uniform-redex-level`;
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

The [conformance battery](../Tests/Ix/Kernel/LeanConformance.lean) runs
con-leche's end-to-end fixtures through Lean 4.34.1's kernel and, with `--ix`,
through ix's compiler, the export's role binding and `ixck check`; the
[pinned table](../Tests/Fixtures/con-leche-e2e/ix-verdicts.tsv) records both
verdicts and is report-only. Of the 19 fixtures the table records as accepted by
`ixck` and rejected by Lean, 10 are cases of the Lean-divergence fixtures above. The
other 9 are further cases, recorded as accepted by `ixck` (IxVM-C not run):

- a constructor whose parameter's domain mentions the type being defined
  (`uh_param_domain`);
- a member of the block inside a container argument that the container does
  not use, at other universe levels or unapplied
  (`restrict_a28_m2prime_phantom`, `restrict_a29_m3_phantom_unapplied`);
- a member under a projection in a container argument, unapplied or at
  arguments the projection discards (`complete_m3_proj_unapplied`,
  `complete_m3_proj_phantom`);
- a nested occurrence applied to a non-parameter (`nested_nonuniform_param`);
- a recursor rule of a nested auxiliary type that recurses on a β-redex
  definitionally equal to a field (`corner_tshadow_aux_nonfield_bad`);
- a declaration named like the auxiliary type Lean generates for a nested
  block (`nested_aux_clash`), which Lean refuses as already declared;
- a definitional equality where proof irrelevance fails and argument
  congruence succeeds (`irrel_commit`). Lean's kernel stops at the failed
  proof-irrelevance test, and so does the host. Run at `71c04a35` on the same
  statement (`irrelCommit` in the
  [installer-divergence fixture](../Tests/Ix/Kernel/InstallerDivergence.lean)), the host
  refuses it and IxVM-C's first-order checker accepts it. The table records the host's
  verdict from before its current proof-irrelevance rule.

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
`Foo.rec` with K, `T.rec` and `T.rec_1` without. The fixture is run by hand and is not in CI.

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

On Mathlib's 6,128 inductive blocks, the installer accepted all of them, with no rejects or
declines. This was measured at commit `cda414c1`, before the auxiliary-K check and the current
rule check, and has not been re-measured since.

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
- *The address modes* recognize a wrapper by one of three pinned content addresses (`outParam`
  and `semiOutParam` share one). They accept each layer kept or consumed. This is wider than
  Lean: content addressing cannot tell a wrapper from a constant with the same content.
  `Lean.Order.FlatOrder` has `optParam`'s address, Lean keeps it, and the address modes accept
  it kept and consumed. Either recursor has the same type up to δ-unfolding of the identity.
- A consumption is decided only at a key stored as the identity of its arity. Otherwise the
  installer declines.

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
- 441,572 with the single route in this tree (1.30×);
- 390,377 with a rule check that opens every λ of each rule, which is not in this tree (1.15×).

The sizes of term walks are not included.

**Composing shards rests on an unproved hypothesis (open, in progress).** A shard checks its own
constants and assumes constants that other shards own and install. The theorems that compose
shards take as a hypothesis that every constant a shard assumes is coherent with the constant
the owning shard installed: equal once theorem values and vacuous guards are erased
(`CoherentAssumed`, [`PartitionCoherence.lean`](../IxCK/Kernel/Model/PartitionCoherence.lean)).
No theorem proves it, and nothing checks it at run time.

The circuit's builder for assumed inductive blocks does not produce the installer's records:
- the capability records of mutual members;
- projection tables;
- recursor rule bits;
- stored sorts.

Until this is closed, composition across shards is certified only under that hypothesis. The
builder's K bit on a nested block's auxiliary recursor is being tested at circuit level; it has
been read, not run.

**Pinned data that predates these changes and must be regenerated.**
- The [conformance table](../Tests/Fixtures/con-leche-e2e/ix-verdicts.tsv). It predates the
  host's proof-irrelevance rule and the single installer route. Its `irrel_commit` row still
  records an accept.
- The same table's `block_no_rec` message ("no install route … no model"), which names
  routes that no longer exist.

**IxVM-C's consumer-level no-`False` statement covers singleton constants only (IX-19).**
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
type is a reference to `False`. No theorem states the same for a member of a
mutual block. The audit reports no input on which the stored and checked
declarations of a block member differ, and it did not review the functions
that convert stored blocks.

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
#      the claimable set).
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
