# Claims, Proved Theorems, and Named Assumptions

Every proof accepted by `ix verify` prints its claim kind, subject, the theorem (if any) that covers it, and the assumptions under which that theorem applies. This page documents the claim catalog, default fail-closed verification policy, proved theorems, and explicit trust boundaries for Ix 0.5.

## 1. Claim Kinds and Default Policy

`ix verify` is **fail-closed**. Without explicit `--allow-*` opt-in flags, `ix verify` accepts **only**:
- Unconditional `Check` and `CheckEnv` claims (and `Catalog` roots whose members satisfy the same rules),
- Using this build's frozen `Ix.SpecDigest.specDigest`,
- Using only the standard three Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
- Under the default role table, **or** a custom role binding discharged by a verified `--binding-proof` (running diagnostic `--binding-env` kernel table admission alone does **not** waive `--allow-custom-binding`).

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
| **Certified Kernel (`IxCK`)** | `Ix.Kernel.model_exists`, `Ix.Kernel.model_exists_cfg`, `Ix.Kernel.Admission.checkBytes_has_model`, `checkBytes_no_proof_of_False`, `checkBytesTiered_has_model` | `IxCK/Kernel/MainTheorem.lean`, `IxCK/Kernel/Admission/Theorems.lean` | Every Ixon environment accepted by `checkBytes` has a set-theoretic model in every `Ix.Kernel.SetTheory V` and contains no constant of `False`'s role key. |
| **Lean-to-Ixon Compiler** | `Ix.Cert.ReaderStreamsTrace.compileCorrect` (`Ix.Cert.CompileCorrect`) | `Ix/Cert/CompileCorrect.lean`, `Ix/Cert/CompileCorrectProof.lean` | Partial correctness of `Ix.Cert.compileReport`: quotient-Source acceptance and clean compile imply reference Ixon acceptance (`IxonAcceptsRef`), injective name renaming (`RenamesSource`), and value-model preservation (`CommutesStrong`). |
| **IxVM (Handwritten)** | `IxVM.Refinement.Endpoint.circuitComposed` | `IxVMRefinement/` | End-to-end refinement from an accepted IxVM circuit trace to `Ix.Kernel.model_exists` (for unconditional `Check` / `CheckEnv` claims). |
| **IxVM (Certified Compiled) & 4/4 Frontend E2E** | `CompiledIxVMClosureManifest` (**202 roots** across `CompiledIxVM128`, `CompiledIxVMAggrE2E`, `CompiledIxVMOuterE2E`, `CompiledIxVMOuterExtract`, `ConstructiveMultiHopAllShapesE2E`, `FrontendMultiHopE2E`, `CompiledIxVMDlcOuterE2E`, `CompiledIxVMDlcWitness`, `CompressWrapMultiHopE2E`, `ShippedCompressWrapMultiHopE2E`, `CompiledIxVMOuterQrom`, `CompiledIxVMFullQrom`, `CompiledIxVMShippedOuterQrom`, `Frontend.CompiledEndToEnd`) | `IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/CompiledIxVMClosureManifest.lean`, `IxCCAiur/IxCCAiur/Frontend/CompiledEndToEnd.lean` | Zero-`hDepth` 124b/123b classical byte-ROM and ~61.5b/64.0b ideal-sponge standard-QRO soundness across all 4/4 Frontend circuits, compiled `IxVM`, both production aggregators, concrete `FibCert` Shape-17 DLC witness, and 1..8-hop (`MAX_AIUR_HOPS = 8`) constructive `LeanTiling2V1` / `CompressWrap` / `FixedHop` outer STARKs (`VSet.{u}` `no-False`). |
| **Multi-STARK Batch (Inner `v6`)** | `Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_pinned_keyed_field`, `CertiFri.P3.GoldilocksExt3.verifyBytesPinned_soundness_v6_553_keyed_133` | `Ix/Cert/MultiStark/Pinned.lean`, `Ix/Cert/Security/SecurityAudit.lean` | Keyed byte-level ROM soundness for the shipped Protocol `v6` (`Fp^3`, BLAKE3-256, `stage_1_pinning = 1`) batch verifier directly executed by `ix verify`. |
| **Outer STARK (`IXSTARK6` v3, 1..8 hops)** | `OuterCompact.outerAcceptsStrict`, `outerVerify_sound`, `outerVerify_zk_sound{,_pinnedVk}_bits_123_7`, `OuterTiling2Sound`, `OuterCompiledSound.verifyEp1BalancedCompiled_sound_bits_124_ep1` | `Ix/Cert/MultiStark/{OuterCompact,OuterSound,OuterZkSound,OuterCompiledSound}.lean`, `Ix/Cert/ProgramBridge/OuterTiling2Sound.lean` | Strict native Lean verification and byte-level ROM soundness for transparent `--stark` (124b), hiding `--stark-zk` (123.7b/123b, including pinned-VK `fixed.isEmpty`), 1..8-hop `LeanTiling2V1` (`outerClaimOkTiling2Checked`), and Route D standalone compiled EP1 verifier ELF. |
| **Post-Quantum QROM** | `stdQro64_verifyBatchTensorPinned_v6_uncond_checked`, `stdQro64_verifyBatchTensorMultiArityPinned_ep1_uncond_checked`, `Refine.EndToEnd.{CompiledIxVMOuterQrom,CompiledIxVMFullQrom}` | `Ix/Cert/Security/SecurityAudit.lean`, `IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/CompiledIxVMFullQrom.lean` | Unconditional compressed-oracle and Zhandry standard-QRO bounds (~61.5b full-cap / 64.0b concrete `ixvm-2p23`, `aggr-2p22`, `rec-2p22`, `Ep1V6Hop4`, 4-circuit `Frontend + IxVM + Aggr + EP1`, zero-loss `ShardedTopo`, explicit `k`/8-hop) in the ideal-sponge model. |
| **Aggregation (19 Shapes `0..18`)** | `Ix.Cert.Aggr.EndToEnd.aggregated_root_sound`, `aggregated_root_checkEnv_sound`, `aggregated_root_catalog_sound`, `aggregated_root_dynamicLink_sound` | `Ix/Cert/Aggr/EndToEnd.lean` | Stage-isolated deterministic composition across all 19 aggregation shapes (`0..18`), Mode 2 (`10→14`/`11→15`) vs Mode 3a (`12`/`13`) isolation, and `A7` axiom preservation. |
| **Probabilistic Recursive Composition** | `Ix.Cert.Aggr.RecursionPcdDepth.ix_aggregation_consumer_sound_pcd_depth` | `Ix/Cert/Aggr/RecursionPcdDepth.lean` | Probabilistic composition over arbitrary-depth aggregation trees down to leaf consumer statements, explicitly parameterized by `ChildKnowledgeAfter`. |
| **Certified x86-64 Compiler (`IxCC`)** | `IxCC` verification & grounding stack (`ixcc verify-exe`, `ixcc check-cert [--stdin]`, `IxCCCorrect.Ep1Bridge`, `IxMP` `mulFast`, `202/202` `RootUse`) | `IxCC/IxCCCorrect/`, `IxCC/IxCCGrounding/`, `IxCC/IxMP/` | Verified compilation from Lean IR to x86-64 ELF / object files (including standalone `--exe --stdin` certified EP1 STARK verifier ELF) with embedded certificates and **0** native externs (`docs/trusted-externs.json`, `check-build-graph`). |

## 3. Explicit Named Assumptions and Scope Boundaries

No security claim extends past these explicit boundaries:

1. **Recursive-composition assumption (`ChildKnowledgeAfter` + blowup factor `κ`):** CertiFRI's random-oracle theorems apply to a verifier querying a random oracle, whereas a recursive STARK circuit evaluates concrete BLAKE3 over its witness. Crossing every recursion hop (inner aggregation trees in `ix_aggregation_consumer_sound_pcd_depth` and the outer STARK shrinker in `outerVerify_sound` / `outerVerify_zk_sound`) relies on the explicit `ChildKnowledgeAfter` heuristic assumption. See [recursion-soundness.md](recursion-soundness.md).
2. **Acyclicity of conditional assumption discharge:** Composing conditional shards (`CheckEnv(S, A)`) across an aggregation DAG assumes acyclicity of the assumption-discharge dependency relation (`WellFounded Dep` / DAG-closed graph).
3. **Set-theoretic universes (`ZF⁻ + ω` / Grothendieck universes):** `Ix.Kernel.model_exists` produces a model in any `Ix.Kernel.SetTheory V`, i.e., a set theory supplying an infinite hierarchy of Grothendieck universes (matching standard type-theoretic consistency assumptions for Lean 4).
4. **Offline pinned-VK `FixedKeygen.fixedRoot`:** Verifying keys and fixed-trace commitments for deployed programs (IxVM, recursion, aggregation, and shrinker profiles) are generated offline and pinned in [`tools/formal-aiur.keys`](../tools/formal-aiur.keys), audited by `Scripts/CheckFormalKeys.lean`. No `lean-tiling2-v1` multi-hop ladder is pinned in `tools/formal-aiur.keys` yet (`tools/ep1-tiling2/manifest.json` has `"hops": 0`), so `lean-tiling2-v1` verification currently requires explicit `--outer-vk-digest` / `--outer-meta-digest` pins or `--dev-keys`. Passing `--dev-keys` disables key pinning and is not production-secure.
5. **Ideal-sponge QROM scope:** The machine-checked post-quantum bounds model BLAKE3-256 as an ideal sponge / standard quantum random oracle. A byte-level multi-block BLAKE3 squeeze QROM reduction is post-0.5 work.
6. **x86-64 ISA and Linux syscall model (`IxCC`):** `IxCC` certification proves preservation down to its formal x86-64 machine-code semantics and Linux ELF/syscall model; hardware microarchitecture, OS kernel, and ELF loader remain outside the formal model.
7. **Host execution, compiler finalization, and Rust prover:**
   - `Ix.Cert.CompileCorrect` covers the pure `Ix.Cert.compileReport` function; `Ix.RoleBinding.Compile.finalize` additions and display metadata are outside the theorem.
   - `Ix.Cert.Aggr.EndToEnd.aggregated_root_sound` is stage-isolated: `AcceptedAggrTree` is an explicit witness parameter rather than mechanically extracted from `ObsFn ixAggrEntry`.
   - Zero-knowledge hiding (`--stark-zk`) is proved as an ROM HVZK theorem on CertiFRI's Lean `v6-zk` model; **no hiding property is proved for the shipped Rust prover**.
   - On default `ix verify`, the Lean verifier and Rust verifier must agree; passing `--ixvm-vk` / `--aggr-vk` removes the Rust verifier from batch verification entirely, leaving only Lean 4's compiler/runtime and OS/hardware in the verifier TCB.
8. **Host caches default off:** Key-check caching (`IX_KEY_CHECK_CACHE=1`) and kernel table-admission caching (`IX_TABLE_ADMISSION_CACHE=1`) are **off by default** so verification always re-validates inputs unless the operator explicitly opts in.
