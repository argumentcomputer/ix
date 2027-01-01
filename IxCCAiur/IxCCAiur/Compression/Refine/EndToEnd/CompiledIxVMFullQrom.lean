import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMFullQrom.MultiCircuitEngine
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMFullQrom.ShardedTopo
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuit
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMFullQrom.NoFalse
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMFullQrom.MultiHopAndPerChip

/-!
# Full-Stack Post-Quantum Standard-QRO E2E Soundness: 4-Circuit (`Frontend + IxVM + Aggr + EP1`),
Zero-Loss `ShardedTopo`, Explicit `no-False`, & Explicit-Chain `k`-Hop (`4`-Hop / `8`-Hop)
(`Refine.EndToEnd.CompiledIxVMFullQrom`)

Extends `Refine.EndToEnd.CompiledIxVMQrom` and `Refine.EndToEnd.CompiledIxVMOuterQrom` to full-stack standard-QRO
completeness over ONE shared finite ideal-sponge + Merkle quantum random
oracle `H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width`
with joint pre-adversary honest classical keygen (`permOracleV pinnedOpY`), **ZERO `balanceKeyOk`**,
**ZERO `statementOk`**, **ZERO `OuterTiling2*MirrorBridge`**, and **ZERO `ChildKnowledgeAfter`
quantum-rewinding overclaiming**:

## Architecture & Honest Cryptographic Boundary

1. **Section 1 — Arbitrary-Arity Dominating-Domain QRO Infrastructure & Public Zero-Loss
   `m`-Attempt Same-Circuit Engines (`*_shared_many`):**
   - `FourCircuitSpongeQuery` (`fourCircuitStepMax/ChunkMax/RowMax`, `fourKeygenComp`,
     `four_circuit_combine_qrom`) for simultaneous 4-circuit shared-QRO composition.
   - `MultiCircuitSpongeQuery`, `MultiHopWithInnerSpongeQuery`, and
     `MultiHopWithTwoInnerSpongeQuery` (`multiKeygenComp`, `multiHopInnerKeygenComp`,
     `multiHopTwoInnerKeygenComp`) for arbitrary `k`-hop explicit-chain shared-QRO composition.
   - Public `stdQro_verifyBatchPinned_fixedKeygenFieldBase_dom_list_aux` and zero-factor-of-`m`-loss
     same-circuit multi-attempt engines:
     * `innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared_many` (`61.5b` full-cap, arbitrary `m`),
     * `ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared_many` (`64.0b` `IxVm2p23_4096ShShape`,
       `BatchLogDegLE 23`, arbitrary `m`),
     * `ep1Balanced_fixedKeygenFieldBase_stdQro61_5_shared_many` (`61.5b` multi-arity EP1, arbitrary `m`),
     * `ep1Balanced_fixedKeygenFieldBase_stdQro64_shared_many`,
       `ep1Tiling2Single_fixedKeygenFieldBase_stdQro64_shared_many`, and
       `ep1Tiling2Mixed_fixedKeygenFieldBase_stdQro64_shared_many` (`64.0b` honest shipped
       `Ep1V6Tiling2{Single,Mixed}Shape`, `BatchLogDegLE 23`, ZERO static `hk` via `Kmax = 32`,
       arbitrary `m`).

2. **Section 2 — Zero-Loss `ShardedTopo` Multi-Shard Standard-QRO (`PartitionGlue` +
   `TopoShardOrdered`):**
   - Pure deterministic bridge `shardedPartitionGluedOutcome_of_compiledConclusions_topoOrdered`
     (ZERO classical `ByteAns` oracle!) lifting `1` binding leaf + `m` shard leaf
     `IxVMCompiledConclusion VSet.{u}` witnesses directly to `ShardedPartitionGluedOutcome`
     (`Ix.Kernel.Consistent X_final`, no `Empty`, `EnvModelT VSet.{u} .verified X_final`,
     `Nonempty (Model W X_final)`, `PartitionScheduleFrom`, `SeedSingletonByteTied`, and
     `gluePartition_no_False_seed`).
   - 6 zero-factor-of-`(m + 1)`-loss `ShardedTopo` standard-QRO headlines via `*_shared_many`:
     single-circuit `kV` (`61.5b` & `64.0b`), 2-key `kA + kV` (`~61.0b` & `~63.5b`), and 3-key
     `kA + kV + Constructive EP1 LeanTiling2V1` (`~61.5b` & `~64.0b`).

3. **Section 3 — 4-Circuit Full-Stack Single-Shared-QRO (`Frontend + IxVM + Compiled Aggregator +
   Constructive EP1 LeanTiling2V1`):**
   - 8 full-stack 4-circuit headlines over ONE shared `FourCircuitSpongeQuery` covering ALL FOUR
     root shapes (`Catalog`, `DynamicLink`, `LinkedCheckEnv`, and zero-loss `(m + 1)`-leaf
     `ShardedTopo`) at both full-cap (`~61.5b`-per-term) and concrete (`~64.0b`-per-term:
     `IxVm2p23` Frontend + `IxVm2p23` IxVM + `Aggr2p22` + `Ep1V6Tiling2SingleShape`).

4. **Section 4 — Explicit `no-False` Corollaries (`IxVMNoFalse*Collision`) Across All
   Multi-Circuit QRO Families:**
   - 11 crisp `no-False` headlines covering `IxVM + EP1` (single-run `Check`/`CheckEnv` &
     two-run `Binding + {Check,CheckEnv}`), `Aggr + IxVM` (`Catalog`/`DynamicLink`/`LinkedCheckEnv`),
     `IxVM + Aggr + EP1`, and 4-circuit `Frontend + IxVM + Aggr + EP1`.

5. **Section 5 — Explicit-Chain `k`-Hop (`compactFourHops = 4` & `maxAiurHops = 8`)
   Single-Shared-QRO Headlines (ZERO `ChildKnowledgeAfter`, ZERO `MirrorBridge`):**
   - 10 multi-hop QRO headlines (`IxVM + k/4/8-hop EP1` at `61.5b` & `64.0b`, plus
     `Aggr + IxVM + k/8-hop EP1` at `64.0b` across `Catalog`/`DynamicLink`/`LinkedCheckEnv`)
     discharging `ConstructiveMultiHopE2E.MultiHopNarrowMirrorHolds` with exact uninflated
     `(k + 1)`-term / `(k + 2)`-term sums.
   - **Honest QRO Scope Boundary:** Every hop proof `attemptO ds a j` (`j : Fin k`) is explicitly
     output by the quantum adversary and verified against ONE shared standard QRO `H` (honest
     explicit-witness boundary; NO quantum rewinding or hidden-inner `ChildKnowledgeAfter`).

6. **Section 5B — Shipped Per-Chip Fused + Stream-Eliminated (`IxVM-C`) Full-Stack, `ShardedTopo`,
   Explicit `no-False`, & Explicit-Chain Multi-Hop Capstones (`_withCap_fused_stream_fromExport_perChip`):**
   - Public `DriverIxVMSetupPerChipFull` / `exists_driverIxVMSetupPerChipFull` (reused downstream
     by `CompiledIxVMShippedOuterQrom`).
   - 10 concrete `64.0b`/`63.5b` (`IxVm2p23_4096ShShape`) shipped per-chip capstones covering
     single-circuit & 3-key zero-loss `ShardedTopo`, explicit `no-False` lifts of
     `CompiledIxVMOuterQrom` Section 4D, arbitrary `k`-hop / `8`-hop `IxVM-C + EP1`, and `8`-hop
     `Aggr + IxVM-C + EP1` across `Catalog`, `DynamicLink`, and `LinkedCheckEnv`.

7. **Section 6 — Mechanical `#guard_msgs (whitespace := lax) in #print axioms` Audit Fences**
   locking every public theorem strictly to `[propext, Classical.choice, Quot.sound]`.

## Honest Cryptographic Scope Boundary (`IX-8`)

All multi-circuit, sharded, and multi-hop theorems in this module hold strictly within the
**single-shared-QRO, explicit-attempt boundary**: every inner `IxVM`, `Frontend`, `Aggr`, and outer
`EP1` hop proof verified in the theorem statement is explicitly output by the quantum adversary and
checked against ONE shared finite ideal-sponge + Merkle quantum random oracle `H` after joint
pre-adversary honest classical keygen (`permOracleV pinnedOpY`). This file makes **no** claim of
recursive QROM extraction, hidden-inner `ChildKnowledgeAfter`, or quantum rewinding.

All theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/
