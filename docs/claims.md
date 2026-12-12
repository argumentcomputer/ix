# Claims, Proved Theorems, and Named Assumptions

Every proof accepted by `ix verify` prints its claim kind, subject, the theorem (if any) that covers it, and the assumptions under which that theorem applies. This page documents the claim catalog, default fail-closed verification policy, proved theorems, and explicit trust boundaries for Ix 0.5.

## 1. Claim Kinds and Default Policy

`ix verify` is **fail-closed**. Without explicit `--allow-*` opt-in flags, `ix verify` accepts **only**:
- Unconditional `Check` and `CheckEnv` claims (and `Catalog` roots whose members satisfy the same rules),
- Using this build's frozen `Ix.SpecDigest.specDigest`,
- Using only the standard three Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
- Under the default role table, **or** a custom role binding discharged by a verified `--binding-proof` whose pinned literal-support roles match the default role table (running diagnostic `--binding-env` kernel table admission alone does **not** waive `--allow-custom-binding`; moving pinned literal-support roles requires `--allow-custom-literal-support`, matching `ixck check`).

All other claim classes and relaxations require an explicit flag and print a warning naming what is outside the typing theorem:

| Claim / Condition | What it asserts | Default `ix verify` | Opt-in flag |
|---|---|---|---|
| `Check` / `CheckEnv` (unconditional, default table) | Constant or Merkle-rooted env type-checks under Ix kernel rules | **Accepted** | — |
| `Binding` (`ix prove-binding`) | Role table meets this build's `Ix.SpecDigest` | Refused standalone; accepted via `--binding-proof` | `--allow-binding-claim` |
| `Catalog` (`ix aggregate --ixc`) | Multi-toolchain bundle of member claims | Accepted with `--aggregate --ixc` (member policies enforced) | per-member `--allow-*` |
| Custom role binding (without `--binding-proof`) | Non-default role table or custom literal class | **Refused** | `--allow-custom-binding` |
| Extra axioms beyond standard three | Environment relies on additional axioms | **Refused** | `--allow-axioms` |
| Assumed binding (`--assume-binding`) | Binding checked separately, not discharged here | **Refused** | `--allow-assumed-binding` |
| Conditional typing assumptions (`--asm`) | Typing modulo an undischarged assumption tree | **Refused** | `--allow-assumptions` |
| `Eval` (`ix claim eval`) | Reduction / normal-form equality (no typing theorem) | **Refused** | `--allow-eval-claim` |
| `Contains` (`ix claim contains`) | Leaf membership in a Merkle tree (no typing theorem) | **Refused** | `--allow-contains-claim` |
| `Reveal` (`ix claim reveal`) | Field projection of a committed constant (no typing theorem) | **Refused** | `--allow-reveal-claim` |
| Dynamic linking (Tier-1 `DynamicLinkStatement` `0xE8 0x0D` / Mode-3a `LinkedClaim` validators `12`/`13`) | External circuit execution or Mode-3a eval bridge (host-validated `--dynamic-vk` required) | **Refused** | `--allow-dynamic-circuit` / `--allow-linked-circuit` + `--dynamic-vk` |
| Legacy pairing proofs (`IXL3BN1`/`IXL3BL1`, `--aiur-gl`, `--aiur-chain`; grouped under `ix legacy`) | BN254 (~100b exTNFS) / BLS12-381 (~113.4b Cheon) KZG/PLONK demonstrations (0b PQ) | **Refused** | `--allow-legacy` |

Separate non-STARK or auxiliary claim tools in Ix 0.5:

- **Host admission receipts (`IXHC` v1):** produced by standalone `ixck check --host-out` and replayed by `ixck verify-host` (`ix check-lean` / `ix verify-host` remain one-release deprecated aliases); see [host-admission.md](host-admission.md).
- **Frontend elaboration claims (`ix elab`, `ElabClaim` `0xE8 0x0B | 04 03`):** deterministic parsing/elaboration commitments across four kinds (`parseOnly`, `alphaEnv`, `ixonEnv`, `singleConst`), backed by 4/4 certified `VerifyParams` frontend circuits (`IxCCAiur/IxCCAiur/Frontend/CompiledEndToEnd.lean`); logical soundness of elaborated terms comes from composing `outputAddr` into `IxVM` / `IxCK`.
- **Margin inclusion proofs (`ix margin <export|prove|verify>`):** 257-byte BLAKE3 Merkle inclusion proofs over curated 256-constant export tables (≤ 262 bytes) anchored to a verified `CheckEnv` STARK root.

## 2. Machine-Checked Theorems

Every theorem listed below is checked by Lean 4 using **only** the standard three axioms `[propext, Classical.choice, Quot.sound]` — zero `sorry`, zero custom axioms, zero `native_decide`, zero `bv_decide`, guarded by `#print axioms` fences and all 10 SHA-256 definitional closure manifests in CI (`Scripts/CheckCiFilters.lean`, `Scripts/CheckFormal.lean`).

| Layer | Headline Theorem(s) | Module | What it proves |
|---|---|---|---|
| **Certified Kernel (`IxCK`)** | `Ix.Kernel.model_exists`, `Ix.Kernel.model_exists_cfg`, `Ix.Kernel.Admission.checkBytes_has_model`, `Ix.Kernel.Admission.checkBytes_no_proof_of_False`, `Ix.Kernel.Admission.checkBytesTiered_has_model` | `IxCK/Kernel/MainTheorem.lean`, `IxCK/Kernel/Admission/Theorems.lean`, `IxCK/Kernel/Admission/TierTheorems.lean` | Every Ixon environment accepted by `checkBytes` has a set-theoretic model in every `Ix.Kernel.SetTheory V` and contains no constant of `False`'s role key. |
| **Lean-to-Ixon Compiler** | `Ix.Cert.ReaderStreamsTrace.compileCorrect` (`Ix.Cert.CompileCorrect`) | `Ix/Cert/CompileCorrect.lean`, `Ix/Cert/CompileCorrectProof.lean` | Partial correctness of pure `Ix.Cert.compileReport`: quotient-Source acceptance and clean compile imply reference Ixon acceptance (`IxonAcceptsRef`), injective name renaming (`RenamesSource`), and value-model preservation (`CommutesStrong`). |
| **IxVM-A (Independent-TCB Aiur-Authored, `--ixvm-a`)** | `IxVM.Refinement.Endpoint.circuitComposed` | `IxVM_A_Refinement/Endpoint/ComposedResidual.lean` | End-to-end refinement from an accepted IxVM-A circuit trace to `Ix.Kernel.model_exists` (for unconditional `Check` / `CheckEnv` claims paired with a `Binding` claim). |
| **IxVM-C (Default Certified Compiled) & 4/4 Frontend E2E** | `Refine.EndToEnd.CompiledIxVMClosureManifest` (**260 roots**, `57,896` constants, SHA-256 `0147d93f...`, across `Refine.EndToEnd.CompiledIxVM128`, `Refine.EndToEnd.CompiledIxVMAggrE2E`, `Refine.EndToEnd.CompiledIxVMOuterE2E`, `Refine.EndToEnd.CompiledIxVMOuterExtract`, `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E`, `Refine.EndToEnd.FrontendMultiHopE2E`, `Refine.EndToEnd.CompiledIxVMDlcOuterE2E`, `Refine.EndToEnd.CompiledIxVMDlcWitness`, `Refine.EndToEnd.CompressWrapMultiHopE2E`, `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E`, `Refine.EndToEnd.CompiledIxVMOuterQrom`, `Refine.EndToEnd.CompiledIxVMFullQrom`, `Refine.EndToEnd.CompiledIxVMShippedOuterQrom`, `IxCCAiur.Frontend.CompiledEndToEnd`) | `IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/CompiledIxVMClosureManifest.lean`, `IxCCAiur/IxCCAiur/Frontend/CompiledEndToEnd.lean` | Zero-`hDepth` 124b/123b classical byte-ROM (bits of hashing work) and ideal-sponge standard-QRO (~61.5b full-cap / 64.0b concrete `ixvm-2p23` single-proof; ~60.0b/62.5b 8-hop explicit-chain union, in quantum oracle queries) soundness across all 4/4 Frontend circuits, compiled `IxVM-C`, both production aggregators, concrete `FibCert` Shape-17 DLC witness, and 1..8-hop (`MAX_AIUR_HOPS = 8`) constructive `LeanTiling2V1` / `CompressWrap` / `FixedHop` outer STARKs (`VSet.{u}` `no-False`). |
| **Multi-STARK Batch (Inner `v6`)** | `Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_pinned_keyed_field_tight`, `Ix.Cert.Security.guardedField_soundness_133`, `Ix.Cert.Security.guardedMemo_soundness_133` | `Ix/Cert/MultiStark/PinnedSoundness.lean`, `Ix/Cert/Security/GuardedField.lean` | Full-cap field balance has $\varepsilon_{\text{rbr}} \le \tfrac{3}{4}\cdot 2^{-128}$ ($\theta = 569/1024, L=5$). Under the fixed-trace inner shape, degree, shard and row gates the round term tightens to $\tfrac{3}{4}\cdot 2^{-133}$ ($\theta = 553/1024, L=7$). The linked program's integer memo check follows under Ix's message and row policy. |
| **Outer STARK (`IXSTARK6` v3, 1..8 hops)** | `Ix.Cert.MultiStark.OuterCompact.outerAcceptsStrict`, `Ix.Cert.MultiStark.OuterCompact.outerVerify_sound`, `Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_bits_123_7`, `Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_pinnedVk_bits_123_7`, `Ix.Cert.ProgramBridge.outerVerify_tiling2Single_sound_of_outerVerify`, `Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_sound_of_outerCompactStrict`, `Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled_sound_bits_124_ep1` | `Ix/Cert/MultiStark/OuterCompact.lean`, `Ix/Cert/MultiStark/OuterSound.lean`, `Ix/Cert/MultiStark/OuterZkSound.lean`, `Ix/Cert/MultiStark/OuterCompiledSound.lean`, `Ix/Cert/ProgramBridge/OuterTiling2Sound.lean` | Strict native Lean verification and classical byte-ROM soundness (bits of hashing work) for transparent `--stark` (124b; defaults to `ULTRA_COMPACT_400KB_ZK` + 1-hop `compiled-trace-v1`; pass `--balanced` for `COMPACT_400KB_BALANCED` and `--multihop` for `lean-tiling2-v1`), hiding `--stark-zk` (123.7b/123b, including pinned-VK `fixed.isEmpty`), 1..8-hop `LeanTiling2V1` (`outerClaimOkTiling2Checked`), and compiled EP1 verifier spec `verifyEp1BalancedCompiled` (ELF instantiation absent). |
| **Post-Quantum QROM** | `Ix.Cert.Security.innerV6_keyOk_stdQro61_5`, `Ix.Cert.Security.ixVm2p23_4096sh_fixedKeygenBase_stdQro64_uncond`, `CertiFri.P3.GoldilocksExt3.stdQro64_verifyBatchTensorPinned_v6_concrete_uncond_checked`, `CertiFri.P3.GoldilocksExt3.stdQro64_verifyBatchTensorMultiArityPinned_ep1_concrete_uncond_checked`, `Refine.EndToEnd.CompiledIxVMOuterQrom`, `Refine.EndToEnd.CompiledIxVMFullQrom` | `Ix/Cert/Security/SecurityAudit.lean`, `IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/CompiledIxVMOuterQrom.lean`, `IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/CompiledIxVMFullQrom.lean` | Unconditional compressed-oracle and Zhandry standard-QRO bounds (in quantum oracle queries) in the ideal-sponge model: **~61.5b** full-cap / **64.0b** concrete (`ixvm-2p23`, `aggr-2p22`, `rec-2p22`, `Ep1V6Hop4`) single-proof, and **~60.0b** full-cap / **~62.5b** concrete for 8-hop explicit-chain union (`Frontend + IxVM + Aggr + EP1`, zero-loss `ShardedTopo`). **Single-outer QRO composition for narrow recursion assumes local `ChildKnowledge`**. |
| **Aggregation (19 Shapes `0..18`)** | `Ix.Cert.Aggr.aggregated_root_sound`, `Ix.Cert.Aggr.aggregated_root_checkEnv_sound`, `Ix.Cert.Aggr.aggregated_root_linked_checkEnv_sound`, `Ix.Cert.Aggr.aggregated_root_catalog_sound`, `Ix.Cert.Aggr.aggregated_root_dynamicLink_sound` | `Ix/Cert/Aggr/EndToEnd.lean` | Stage-isolated deterministic composition across all 19 aggregation shapes (`0..18`), Mode 2 (`10→14`/`11→15`) vs Mode 3a (`12`/`13`) isolation, and `A7` axiom preservation. |
| **Probabilistic Recursive Composition** | `Ix.Cert.Aggr.RecursionPcdDepth.ix_aggregation_consumer_sound_pcd_depth` | `Ix/Cert/Aggr/RecursionPcdDepth.lean` | Probabilistic classical byte-ROM composition over arbitrary-depth aggregation trees down to leaf consumer statements, explicitly parameterized by `ChildKnowledgeAfter`. |
| **Certified x86-64 Compiler (`IxCC`)** | `IxCC.Correct.Ep1Bridge` (`ixcc verify-exe`, `ixcc check-cert [--stdin]`, `IxMP` `mulFast`) | `IxCC/IxCCCorrect/Ep1Bridge.lean`, `IxCC/IxCCGrounding/`, `IxCC/IxMP/` | Verified compilation from Lean IR to x86-64 ELF / object files with embedded certificates and **0** native externs (`IxCC/docs/trusted-externs.json`, `check-build-graph`). The [Route D checker](../IxCC/docs/ep1-bridge.md) applies a stored theorem to grounded stdin traces. The [EP1 check](../Scripts/VerifyEp1Elf.sh) pins the expected program and theorem. |

## 3. Consumer Trust Boundary & 5-Step Self-Compile / Audit Guide

A verifier consumer must be clear about what cryptographic proofs authenticate and what remains unauthenticated metadata:

- **Human-readable Lean constant names are unauthenticated display names:** `.ixe` files carry a name-to-address metadata table (`Ixon.Env.names`) for convenience, but `Ix.Kernel`, `IxVM`, and all STARK proofs bind **only content-addressed anonymous Ixon hashes**. A malicious `.ixe` file can attach an arbitrary Lean display name (such as `MyModule.myTheorem`) to a different anonymous constant (for example, one whose type is `True`). To know that a verified anonymous address corresponds to the Lean declaration you care about, you must either self-compile the Lean source yourself or audit the anonymous constant's body and type against your specification.
- **User-axiom listings collapse to the axiom tree root digest:** In `Ix.ClaimContext`, `axioms = none` proves strictly the standard three Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). When `--allow-axioms` is passed, `Ix.ClaimContext.axioms = some root` binds only the single 32-byte `Ix.AssumptionTree` root digest of the axiom set — the proof itself does not enumerate human-readable axiom names, so an auditor must open and inspect the committed preimage leaves against that root digest.

### 5-Step Self-Compile & Audit Workflow

```sh
# 1. Self-compile the Lean source to canonical content-addressed Ixon and record the anonymous address
ix compile MyModule --out mymod.ixe
ADDR=$(ix addr-of MyModule.myTheorem --ixe mymod.ixe)

# 2. Independently check the compiled .ixe with the standalone certified kernel (no prover, no CUDA)
ixck check mymod.ixe

# 3. Create a Check or CheckEnv claim and generate its Multi-STARK proof
CLAIM=$(ix claim check "$ADDR")
PROOF=$(ix prove "$CLAIM" --ixe mymod.ixe)

# 4. Verify fail-closed, refusing any route with `theorem: none` (add --ixvm-vk / --aggr-vk for pure-Lean zero-FFI)
ix verify --require-theorem "$PROOF"

# 5. Cross-check environment closure and confirm the committed CheckEnv root matches the self-compiled .ixe
ix check --ixe mymod.ixe MyModule.myTheorem
# (For a full CheckEnv root proof, compare the printed subject root with `ix tree env mymod.ixe` / `ix claim check-env`.)
```

## 4. Explicit Named Assumptions and Scope Boundaries

No security claim extends past these explicit boundaries:

1. **Recursive-composition assumption (`ChildKnowledgeAfter` + blowup factor `κ`):** CertiFRI's random-oracle theorems apply to a verifier querying a random oracle, whereas a recursive STARK circuit evaluates concrete BLAKE3 over its witness. Crossing every recursion hop in the classical byte-ROM (inner aggregation trees in `Ix.Cert.Aggr.RecursionPcdDepth.ix_aggregation_consumer_sound_pcd_depth` and the outer STARK shrinker in `Ix.Cert.MultiStark.OuterCompact.outerVerify_sound` / `outerVerify_zk_sound_bits_123_7`) relies on the explicit `ChildKnowledgeAfter` heuristic assumption. See [recursion-soundness.md](recursion-soundness.md).
2. **Post-quantum QROM explicit-witness & ideal-sponge boundaries:** The machine-checked post-quantum bounds model BLAKE3-256 as a concrete finite ideal sponge + Merkle standard QRO (not multi-block byte-level BLAKE3 squeezing, which is post-0.5) and report **quantum oracle queries** (~61.5b full-cap / 64.0b concrete `ixvm-2p23` single-proof; ~60.0b full-cap / ~62.5b concrete for 8-hop explicit-chain union). [Single-outer QRO composition](recursion-soundness.md) for narrow recursion assumes local `ChildKnowledge` and adds the extractor losses. The explicit-chain theorems prove claim-chained parallel shared-oracle verification where every hop/subtree proof is explicitly output and checked against one shared QRO (no quantum rewinding or hidden-inner `ChildKnowledgeAfter` extraction).
3. **Integer counts and security units.** The linked program obtains integer memo counts from field balance and the checked demand-slot budget. The separate raw-message integer statement requires `Model.balanceKeyOk` and statement checks, while the trailing-zero counting corollary requires `keyedWeightOk` and unit messages. Neither route supplies the memo theorem. Throughout Ix documentation, **bits of hashing work** (classical ROM: 124b/123b byte-ROM, 127.71b ideal-sponge ceiling), **quantum oracle queries** (standard QRO: ~61.5b/64.0b single-proof, ~60.0b/62.5b 8-hop union), and **Johnson query-phase estimates** (FRI query term alone, e.g., 142.24b classical) are distinct units and are never conflated.
4. **Acyclicity of conditional assumption discharge:** Composing conditional shards (`CheckEnv(S, A)`) across an aggregation DAG assumes acyclicity of the assumption-discharge dependency relation (`WellFounded Dep` / DAG-closed graph).
5. **Set-theoretic universes (`ZF⁻ + ω` / Grothendieck universes):** `Ix.Kernel.model_exists` produces a model in any `Ix.Kernel.SetTheory V`, i.e., a set theory supplying an infinite hierarchy of Grothendieck universes (matching standard type-theoretic consistency assumptions for Lean 4).
6. **Offline pinned-VK `FixedKeygen.fixedRoot`:** Verifying keys and fixed-trace commitments for deployed programs (IxVM, recursion, aggregation, and shrinker profiles) are generated offline and pinned in [`tools/formal-aiur.keys`](../tools/formal-aiur.keys), audited by `Scripts/CheckFormalKeys.lean`. No `lean-tiling2-v1` multi-hop ladder is pinned in `tools/formal-aiur.keys` yet (`tools/ep1-tiling2/manifest.json` has `"hops": 0`), so `ix compress --stark` / `--stark-zk` defaults to 1-hop `compiled-trace-v1` with `ULTRA_COMPACT_400KB_ZK` (pass `--balanced` for `COMPACT_400KB_BALANCED` and `--multihop` / `--tiling2-bundle` for `lean-tiling2-v1`, which requires explicit `--outer-vk-digest` / `--outer-meta-digest` pins or `--dev-keys`). Passing `--dev-keys` disables key pinning and is not production-secure.
7. **x86-64 ISA, Linux syscall model, and EP1 ELF G8 boundary (`IxCC`):** `IxCC` certification proves preservation down to its formal x86-64 machine-code semantics and Linux ELF/syscall model; hardware microarchitecture, OS kernel, and ELF loader remain outside the formal model. `IxCC.Correct.Ep1Bridge.verify_sound` connects the shipped stdin verifier to an IxCK-accepted theorem environment. The [balanced EP1 instance](../Scripts/VerifyEp1Elf.sh) checks `Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled_sound_bits_124_ep1`. The consumer must bind the key and claims independently.
8. **Stage-isolated proofs, compiler finalization, hand-bound chips, and Rust prover:**
   - `Ix.Cert.CompileCorrect` covers the pure `Ix.Cert.compileReport` function; `Ix.RoleBinding.Compile.finalize` additions, display metadata, and mutual-block `DeclMatches` alignment are stage-isolated / outside the theorem in 0.5.
   - `Ix.Cert.Aggr.aggregated_root_sound` is stage-isolated: `AcceptedAggrTree` is an explicit witness parameter rather than mechanically extracted from `ObsFn ixAggrEntry`.
   - The [clocked FIR simulations](ixcc-aiur-compiler.md#clocked-simulation-for-the-31-bindings) require linked layout and adapter evidence. The raw UTF-8 wrapper needs a caller-side scalar invariant before the driver result can apply to the pinned build.
   - The 31 hand-bound Rust/AIR chip specifications in `crates/aiur` / `multi-stark` are covered by CI differential and mirror-parity tests in 0.5 rather than extracted mechanically from Lean.
   - Zero-knowledge hiding (`--stark-zk`) is proved as an ROM HVZK theorem on CertiFRI's Lean `v6-zk` model; **no hiding property is proved for the shipped Rust prover**.
   - On default `ix verify`, the Lean verifier and Rust verifier must agree; passing `--ixvm-vk` / `--aggr-vk` removes the Rust verifier from batch verification entirely, leaving only Lean 4's compiler/runtime and OS/hardware in the verifier TCB.
9. **Host caches default off:** Key-check caching (`IX_KEY_CHECK_CACHE=1`) and kernel table-admission caching (`IX_TABLE_ADMISSION_CACHE=1`) are **off by default** so verification always re-validates inputs unless the operator explicitly opts in.
