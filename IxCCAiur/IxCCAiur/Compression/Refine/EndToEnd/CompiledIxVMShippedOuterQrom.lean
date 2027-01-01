import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMShippedOuterQrom.CompositionInfra
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMShippedOuterQrom.TransEngine
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ZkEngine
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMShippedOuterQrom.SingleHopTrans
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMShippedOuterQrom.SingleHopZk
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMShippedOuterQrom.MultiHop
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMShippedOuterQrom.AntiVacuityAndPerChip

/-!
# Post-Quantum Standard-QRO Composition of `CompiledIxVM` & `Frontend` with Shipped 1-Shard
Transparent `OuterCompact` and Hiding `--stark-zk` `OuterZkCompact`
(`Refine.EndToEnd.CompiledIxVMShippedOuterQrom`)

Closes Whole-Repo Audit **P1-4**: composes `CompiledIxVM` (both full-cap `61.5b` and tightened
`IxVm2p23` `64.0b`, single-run, two-run `Binding + {Check,CheckEnv}`, `no-False` in `VSet.{u}`,
and 3-circuit `Frontend → IxonLite → Compiled IxVM`) in **Standard-QRO** over ONE shared finite
ideal-sponge + Merkle quantum random oracle `H : SharedSpongeQuery stepMax chunkMax rowMax →
PinnedSpongeAns fslots slots width` with joint pre-adversary honest classical keygen
(`permOracleV pinnedOpY`) against **BOTH shipped 1-shard outer verifiers**:

1. **Transparent shipped 1-shard `OuterCompact`** (`verifyCompactSingleSpongeAccepts`,
   `outerKeyCheckPinnedVk` / `outerTiling2KeyCheckPinnedVk`, `CompressWrap::verify_root` &
   `FixedHop::verify_root`, Option C `SingleCircuit` & Option B `MixedStrict`, full-cap `61.5b`
   and tightened `64.0b` balanced/fast/ultraZk); AND
2. **Hiding `--stark-zk` shipped 1-shard `OuterZkCompact`** (`verifyCompactZkSpongeAccepts`,
   `outerZkKeyCheckPinnedVk`, `CompressWrap::verify_root` & `FixedHop::verify_root`, Option C
   `SingleCircuit` & Option B `MixedStrict`, full-cap `61.5b` and tightened `64.0b`
   balanced/fast/ultra); AND
3. **Explicit-witness `(m + 1)`-hop shipped `CompressWrap`/`FixedHop` QROM composition**
   (arbitrary `k` hops, `compactFourHops = 4`, and RC2 `maxAiurHops = 8`) freely mixing transparent
   `OuterCompact` and hiding `--stark-zk` `OuterZkCompact` hops with exact `(k + 1)`-term
   Standard-QRO union bounds (ZERO `ChildKnowledgeAfter`, ZERO `MirrorBridge`, ZERO `balanceKeyOk`,
   ZERO `statementOk`).
4. **Shipped Per-Chip Fused + Stream-Eliminated (`IxVM-C`) Shipped-Outer Standard-QRO Capstones
   (`_withCap_fused_stream_fromExport_perChip`):** lifts the shipped per-chip driver pipeline
   (`buildFromExportPerChip`, `formalKeyOfCertPerChip`, `checkCompiledIxVMKeyPinPerChip`,
   `CertifiedIxVMLinkedBelowStream`) across transparent 1-shard `OuterCompact`, hiding `--stark-zk`
   1-shard `OuterZkCompact`, arbitrary `(m + 1)`-hop heterogeneous chains, production pinned-prefix
   + terminal unpinned/ZK chains, concrete `4`-hop / `8`-hop chains, and explicit `CheckEnv`
   `no-False` in `VSet.{u}` at tightened `64.0b`/`63.5b` (`IxVm2p23_4096ShShape`).

## Honest Cryptographic Scope Boundary (`IX-8`)

All single-hop and multi-hop theorems in this module hold strictly within the **single-shared-QRO,
explicit-attempt boundary**: every inner `IxVM` / `Frontend` proof and every shipped outer
`OuterCompact` / `OuterZkCompact` / pinned-hop proof checked in the theorem statement is explicitly
output by the quantum adversary and verified against ONE shared finite ideal-sponge + Merkle
quantum random oracle `H` after joint pre-adversary honest classical keygen
(`permOracleV pinnedOpY`). This file makes **no** claim of recursive QROM extraction, hidden-inner
`ChildKnowledgeAfter`, or quantum rewinding.

## Submodule Architecture

Barrel module re-exporting seven submodules in `Refine.EndToEnd.CompiledIxVMShippedOuterQrom`:
- `CompositionInfra`: shared runtime-capped verifier helpers, deterministic QRO semantic lifts,
  and single-hop composition / keygen infrastructure (DAG root);
- `TransEngine`: transparent 1-shard `OuterCompact` dominating-domain `FieldPlainBase` QRO engine;
- `ZkEngine`: hiding `--stark-zk` 1-shard `OuterZkCompact` dominating-domain `FieldPlainFixedBaseZk`
  QRO engine (parallel with `TransEngine`);
- `SingleHopTrans`: single-hop `CompiledIxVM` & 3-circuit `Frontend` composition with transparent
  `OuterCompact`;
- `SingleHopZk`: single-hop `CompiledIxVM` & 3-circuit `Frontend` composition with hiding
  `OuterZkCompact` (parallel with `SingleHopTrans` and `MultiHop`);
- `MultiHop`: explicit-witness `(m + 1)`-hop heterogeneous `OuterCompact` / `OuterZkCompact`
  infrastructure and composition capstones (`4`-hop, `8`-hop, pinned-prefix, `CheckEnv` `no-False`);
- `AntiVacuityAndPerChip`: kernel-checked `OuterCompact64Shape` / `OuterZkCompact64Shape` / 2-hop
  pinned-chain anti-vacuity witnesses and shipped per-chip fused + stream-eliminated (`IxVM-C`)
  capstones (`_withCap_fused_stream_fromExport_perChip`).

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`, zero warnings;
every public theorem is locked to `[propext, Classical.choice, Quot.sound]`.
-/
