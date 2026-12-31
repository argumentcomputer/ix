import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterExtract

/-!
# Explicit-Binder, Dead-Binder-Free, `frontAutoCertified` Siblings for `CompiledIxVMAggrE2E` and `CompiledIxVMOuterExtract`
(`Refine.EndToEnd.CompiledIxVMOuterExtractAuto`)

Provides clean, self-contained sibling theorems for the shipped per-chip fused + stream-eliminated
(`checkLinked`, zero `CertifiedBindings23Cert`) aggregation and single-final-proof outer-extraction
capstones in `Refine.EndToEnd.CompiledIxVMAggrE2E` and `Refine.EndToEnd.CompiledIxVMOuterExtract`:

1. **`Driver.frontAutoCertified` (auto-discovered hints, zero sidecar JSON):** replaces
   `Driver.frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr` with
   `Driver.frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr`, delegating
   directly through `Driver.frontAutoCertified_runFir` into the front-agnostic core
   `Refine.EndToEnd.CompiledIxVM128.verifiedFields16_of_checkLinked_runFir` and
   `Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_leaf_sound_withCap_fromExport_perChip`.
2. **Zero dead binders on `Catalog`, `DynamicLink`, and `LinkedCheckEnv`:** drops the unused
   `hWf`, `hStep`, and `hDLTrace` hypotheses carried by
   `CompiledIxVMAggrE2E.not_pcdCatalogVSetFails_of_not_fullFails`,
   `CompiledIxVMAggrE2E.not_pcdDynamicLinkVSetFails_of_not_fullFails`, and
   `CompiledIxVMAggrE2E.not_pcdLinkedCheckEnvVSetFails_of_not_fullFails` (and by every `catalog`,
   `dynamicLink`, and `linkedCheckEnv` theorem in `CompiledIxVMOuterExtract`).
3. **Zero section `variable`s:** every theorem parameter—including `(profileRows : Std.HashMap String Nat)`—is
   declared directly in the theorem signature itself.
4. **Live `ixvm-c` pin constant discharge (`by decide`):** provides standalone `by decide` discharge
   lemmas and `_pinned_..._auto` specializations at the live `Translate.s6PureVerifyCertManifest`
   constants (`rowCap = 2^39`, `inlinedFnCount = 2335`, `maxExpandDepth = 5`,
   `fuelEraseMin = 4611686018427387903 = 2^62 - 1`, `constFold = true`, `inlineFuse = true`,
   `bindSlope = 63`, `bindSlack = 256`, `ptrSlope = 1`, `ptrSlack = 54`,
   `romDepth = 29279994647674880`, `u32SpecDepth = 16`), discharging `hClock`, `hDepthCap`, and
   `hHfuel` by kernel `decide` without modifying any canonical file or pin.

## Retained Assumptions (Unchanged from Upstream Modules)
- **Recursive knowledge extractor (`ChildKnowledgeAfter`):** every aggregation and outer-extraction
  conclusion still quantifies over `Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter` (via
  `AggrPcdPerChipConclusion`, `SingleHopTransparentExtractConclusion`, `SingleHopZkExtractConclusion`,
  and `MultiHopExtractConclusion`); removing `ChildKnowledgeAfter` is scoped separately.
- **`TopoShardOrdered` and unused positional parameters inside `Pcd*VSetFails`:**
  `PcdCatalogVSetFails`, `PcdDynamicLinkVSetFails`, and `PcdLinkedCheckEnvVSetFails` still carry
  `IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered` inside their sharded-partition disjunct
  (scoped separately) as well as their unused positional parameters `(_sem, _batchClaim, _ValidElem)`,
  `(_accepts, _sem, _batchClaim)`, and `(_sem, _batchClaim, _ValidLinked)` (preserved in
  `CompiledIxVMAggrE2E` for compatibility with the original failure-event definitions).
  Their proofs do not depend on `hWf`, `hStep`, or `hDLTrace`, so those hypotheses are dropped cleanly
  without weakening any statement.

## Pairing with Original Theorems
- **Section 1 (Deterministic VSet failure lemmas):**
  - `CompiledIxVMAggrE2E.not_pcdCatalogVSetFails_of_{not_fullFails,valid}` →
    `not_pcdCatalogVSetFails_of_{not_fullFails,valid}_noDead` (drops `hWf`, `hStep`)
  - `CompiledIxVMAggrE2E.not_pcdDynamicLinkVSetFails_of_{not_fullFails,valid}` →
    `not_pcdDynamicLinkVSetFails_of_{not_fullFails,valid}_noDead` (drops `hDLTrace`)
  - `CompiledIxVMAggrE2E.not_pcdLinkedCheckEnvVSetFails_of_{not_fullFails,valid}` →
    `not_pcdLinkedCheckEnvVSetFails_of_{not_fullFails,valid}_noDead` (drops `hWf`, `hStep`)
- **Section 2 (Live-pin arithmetic & leaf soundness):**
  - `CompiledIxVMAggrE2E.compiled_ixvm_leaf_sound_driver_withCap_fused_stream_fromExport_perChip` →
    `..._runFir`, `..._auto`, and `..._pinned_fused_stream_fromExport_perChip_auto`
- **Section 3 (`CompiledIxVMAggrE2E` shipped per-chip aggregation PCD capstones):**
  - Generic parametric-`Fails` combinators `{handwritten,fixed_ixvm}_aggr_fullVSet_core_perChip_auto`
    and live-pin `{handwritten,fixed_ixvm}_aggr_fullVSet_core_pinned_perChip_auto` (covering all six
    shapes including `VSet`, `catalog_VSet`, `dynamicLink`, and `linkedCheckEnv`; note that
    `CompiledIxVMAggrE2E`'s shipped per-chip `catalog`, `dynamicLink`, and `linkedCheckEnv` capstones
    already omit `hWf`, `hStep`, and `hDLTrace`)
  - `CompiledIxVMAggrE2E.compiled_ixvm_driver_{handwritten,fixed_ixvm}_aggr_{full_VSet,sharded_topoOrdered_VSet}_bits_123_withCap_fused_stream_fromExport_perChip` →
    matching `..._auto` siblings, plus `..._pinned_fused_stream_fromExport_perChip_auto` for both
    `sharded_topoOrdered_VSet` headlines
- **Section 4 (Shared outer-extraction combinators):**
  - `CompiledIxVMOuterExtract.outerCompact_{transparent,zk,zk_pinnedVk}_extract_innerFails_core_withCap_fused_stream_fromExport_perChip` →
    matching `..._auto` and `..._pinned_fused_stream_fromExport_perChip_auto`
  - `CompiledIxVMOuterExtract.shipped_multihop_extract_innerFails_core_withCap_fused_stream_fromExport_perChip` →
    matching `..._auto` and `..._pinned_fused_stream_fromExport_perChip_auto`
- **Section 5 (Single-hop `OuterCompact`, transparent & pinned-VK ZK):**
  - All 20 `CompiledIxVMOuterExtract.compiled_ixvm_outer_{compact,zk_pinnedVk}_extract_{handwritten,fixed_ixvm}_aggr_{vset_no_False,sharded_topoOrdered_vset,catalog_vset,dynamicLink_vset,linkedCheckEnv_vset}_e2e_withCap_fused_stream_fromExport_perChip` →
    matching `..._auto` siblings (dropping `hWf`, `hStep`, `hDLTrace`), plus live-pin
    `..._pinned_fused_stream_fromExport_perChip_auto` specializations for the headline capstones
- **Section 6 (Multi-hop `CompressWrap`/`FixedHop`, `m + 1`, `1`-hop, `4`-hop, & `8`-hop):**
  - All 10 `CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_{handwritten,fixed_ixvm}_aggr_{vset_no_False,sharded_topoOrdered_vset,catalog_vset,dynamicLink_vset,linkedCheckEnv_vset}_e2e_withCap_fused_stream_fromExport_perChip` →
    matching `..._auto` siblings (dropping `hWf`, `hStep`, `hDLTrace`)
  - Dedicated shipped per-chip `1hop`, `4hop` (`compactFourHops = 4`), and `8hop` (`maxAiurHops = 8`)
    `_auto` siblings for both `handwritten_aggr` and `fixed_ixvm_aggr` (`vset_no_False` and
    `sharded_topoOrdered_vset`), replacing the legacy non-per-chip `4hop`/`8hop` `vset_no_False`
    specializations with `checkLinked` per-chip versions (while `1hop`/`4hop`/`8hop` `catalog`,
    `dynamicLink`, and `linkedCheckEnv` follow immediately from the `multihop` siblings at
    `m = 0, 3, 7`, and pure-ZK `WO`-free versions follow via
    `CompiledIxVMOuterExtract.shipped_multihop_zk_extract_of_conclusion`), plus live-pin
    `..._pinned_fused_stream_fromExport_perChip_auto` specializations
- **Section 7 (Axiom fences):** `#guard_msgs (whitespace := lax) in #print axioms` strictly within
  `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Refine.EndToEnd.CompiledIxVMOuterExtractAuto

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.VerifyBytesCompactSingle
open Cryptix.CertiFRI.P3.VerifyBytesZkKeyed Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed Cryptix.CertiFRI.P3.CompactZkTransfer
open Cryptix.CertiFRI.P3.TranscriptSim Cryptix.CertiFRI.P3.TightBound
open Cryptix.CertiFRI.P3.Wire
  (Key ZkKey decodeKey encodeKey decodeZkKey encodeZkKey PinnedBatch compactSingleOf)
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.Pinned (aiurProfile)
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge (Digest8 Digest16 callableIndexFast)
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdIx
open Ix.Cert.Aggr.RecursionPinnedTight Ix.Cert.Aggr.RecursionPcdDepth
open IxCC.AiurBackend.StructuredEntry (functionsOnly)
open IxCC.AiurBackend.CertifiedBuild
  (evaluateCertifiedCutoverChecks activePtrEqSlope activePtrEqSlack checkStaticHfuelParametric)
open IxCC.AiurBackend.BoundHookBelow (groupedCallDepth)
open IxCC.AiurBackend.Driver
  (Front FrontOptions TypedLinked CompressionOptions frontAutoCertified frontAutoCertified_runFir
   linkTypedWithEnv)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Translate
  (PureVerifyCIds checkTranslatorBinding encVerifyParams s6PureVerifyCertManifest)
open IxCCAiur.IxVM.CompiledVerifyBridge (effectiveRomDepthBound)
open IxCCAiur.IxVM.CompiledChain (rootChecksFields16B IxVMCompiledConclusion)
open Refine.Outer
  (OuterMirrorLenientHolds outerVerify_source_sound_closed
   outerVerify_zk_source_sound_bits_123_7_closed)
open Refine.EndToEnd.CompiledIxVM128 (verifiedFields16_of_checkLinked_runFir)
open Refine.EndToEnd.CompiledIxVMAggrE2E
open Refine.EndToEnd.CompiledIxVMOuterE2E
open Refine.EndToEnd.CompiledIxVMOuterExtract
open Refine.EndToEnd.ConstructiveMultiHopE2E (compactFourHops maxAiurHops)
open Refine.EndToEnd.CompressWrapMultiHopE2E
open Refine.EndToEnd.ShippedCompressWrapMultiHopE2E

universe u w

/-! ## Section 1: Dead-Binder-Free Deterministic `VSet` Failure Lemmas -/

/-- Dead-binder-free counterpart to `CompiledIxVMAggrE2E.not_pcdCatalogVSetFails_of_not_fullFails`,
dropping the unused `hWf` and `hStep` hypotheses. `PcdCatalogVSetFails` retains its unused positional
parameters `(_sem, _batchClaim, _ValidElem)` and `TopoShardOrdered` inside its sharded disjunct. -/
theorem not_pcdCatalogVSetFails_of_not_fullFails_noDead
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    {kA kV : Key} {idxV : ℕ}
    {ch : Log ByteAns → ByteNode → List ByteNode} {n₀ : ByteNode} {d : ℕ} {l : Log ByteAns}
    (hNotFails : ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l) :
    ¬ PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch n₀ d l := by
  rintro (hFull | ⟨_, _, _, hPart, hTopo, hNotGlue⟩)
  · exact hNotFails hFull
  · exact hNotGlue (shardedPartitionGluedOutcome_of_not_fullFails_topoOrdered hΩ hNotFails hPart hTopo)

/-- Dead-binder-free counterpart to `CompiledIxVMAggrE2E.not_pcdCatalogVSetFails_of_valid`,
dropping the unused `hWf` and `hStep` hypotheses. -/
theorem not_pcdCatalogVSetFails_of_valid_noDead
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    {kA kV : Key} {idxV : ℕ}
    {Valid : Log ByteAns → ByteNode → Prop} {ch : Log ByteAns → ByteNode → List ByteNode}
    {l : Log ByteAns} {n₀ : ByteNode} {d : ℕ}
    (hall : ∀ p n, p.length ≤ d → nodeAt ch l n₀ p = some n → Valid l n)
    (hleaf : ∀ l' n, Valid l' n → IsVmNode kA kV n → CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n) :
    ¬ PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch n₀ d l :=
  not_pcdCatalogVSetFails_of_not_fullFails_noDead hΩ
    (not_compiledIxVMVSetFullConsumerFails_of_valid hΩ hall hleaf)

/-- Dead-binder-free counterpart to `CompiledIxVMAggrE2E.not_pcdDynamicLinkVSetFails_of_not_fullFails`,
dropping the unused `hDLTrace` hypothesis. `PcdDynamicLinkVSetFails` retains its unused positional
parameters `(_accepts, _sem, _batchClaim)` and `TopoShardOrdered` inside its sharded disjunct. -/
theorem not_pcdDynamicLinkVSetFails_of_not_fullFails_noDead
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {accepts : Ix.DynamicLink.TraceRelation}
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {kA kV : Key} {idxV : ℕ}
    {ch : Log ByteAns → ByteNode → List ByteNode} {n₀ : ByteNode} {d : ℕ} {l : Log ByteAns}
    (hNotFails : ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l) :
    ¬ PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV ch n₀ d l := by
  rintro (hFull | ⟨_, _, _, hPart, hTopo, hNotGlue⟩)
  · exact hNotFails hFull
  · exact hNotGlue (shardedPartitionGluedOutcome_of_not_fullFails_topoOrdered hΩ hNotFails hPart hTopo)

/-- Dead-binder-free counterpart to `CompiledIxVMAggrE2E.not_pcdDynamicLinkVSetFails_of_valid`,
dropping the unused `hDLTrace` hypothesis. -/
theorem not_pcdDynamicLinkVSetFails_of_valid_noDead
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {accepts : Ix.DynamicLink.TraceRelation}
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {kA kV : Key} {idxV : ℕ}
    {Valid : Log ByteAns → ByteNode → Prop} {ch : Log ByteAns → ByteNode → List ByteNode}
    {l : Log ByteAns} {n₀ : ByteNode} {d : ℕ}
    (hall : ∀ p n, p.length ≤ d → nodeAt ch l n₀ p = some n → Valid l n)
    (hleaf : ∀ l' n, Valid l' n → IsVmNode kA kV n → CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n) :
    ¬ PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV ch n₀ d l :=
  not_pcdDynamicLinkVSetFails_of_not_fullFails_noDead hΩ
    (not_compiledIxVMVSetFullConsumerFails_of_valid hΩ hall hleaf)

/-- Dead-binder-free counterpart to `CompiledIxVMAggrE2E.not_pcdLinkedCheckEnvVSetFails_of_not_fullFails`,
dropping the unused `hWf` and `hStep` hypotheses. `PcdLinkedCheckEnvVSetFails` retains its unused
positional parameters `(_sem, _batchClaim, _ValidLinked)` and `TopoShardOrdered` inside its sharded
disjunct. -/
theorem not_pcdLinkedCheckEnvVSetFails_of_not_fullFails_noDead
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidLinked : _root_.Address → (_root_.Address → Prop) →
      (Ix.DynamicLink.LinkedCircuitEntry → Prop) → _root_.Address → Prop}
    {kA kV : Key} {idxV : ℕ}
    {ch : Log ByteAns → ByteNode → List ByteNode} {n₀ : ByteNode} {d : ℕ} {l : Log ByteAns}
    (hNotFails : ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l) :
    ¬ PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV ch n₀ d l := by
  rintro (hFull | ⟨_, _, _, hPart, hTopo, hNotGlue⟩)
  · exact hNotFails hFull
  · exact hNotGlue (shardedPartitionGluedOutcome_of_not_fullFails_topoOrdered hΩ hNotFails hPart hTopo)

/-- Dead-binder-free counterpart to `CompiledIxVMAggrE2E.not_pcdLinkedCheckEnvVSetFails_of_valid`,
dropping the unused `hWf` and `hStep` hypotheses. -/
theorem not_pcdLinkedCheckEnvVSetFails_of_valid_noDead
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidLinked : _root_.Address → (_root_.Address → Prop) →
      (Ix.DynamicLink.LinkedCircuitEntry → Prop) → _root_.Address → Prop}
    {kA kV : Key} {idxV : ℕ}
    {Valid : Log ByteAns → ByteNode → Prop} {ch : Log ByteAns → ByteNode → List ByteNode}
    {l : Log ByteAns} {n₀ : ByteNode} {d : ℕ}
    (hall : ∀ p n, p.length ≤ d → nodeAt ch l n₀ p = some n → Valid l n)
    (hleaf : ∀ l' n, Valid l' n → IsVmNode kA kV n → CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n) :
    ¬ PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV ch n₀ d l :=
  not_pcdLinkedCheckEnvVSetFails_of_not_fullFails_noDead hΩ
    (not_compiledIxVMVSetFullConsumerFails_of_valid hΩ hall hleaf)

/-! ## Section 2: Live `ixvm-c` Pin Arithmetic Discharge & `frontAutoCertified` Leaf Soundness -/

/-- Confirms by `decide` that the pinned numeric constants used in this module's `_pinned_..._auto`
theorems equal the live `Translate.s6PureVerifyCertManifest` fields (and `u32SpecDepth = 16`). -/
theorem s6Pinned_matches_manifest :
    s6PureVerifyCertManifest.rowCap? = some (2 ^ 39) ∧
    s6PureVerifyCertManifest.inlinedFnCount = 1706 ∧
    s6PureVerifyCertManifest.maxExpandDepth = 5 ∧
    s6PureVerifyCertManifest.fuelEraseMin = 4611686018427387903 ∧
    s6PureVerifyCertManifest.constFold = true ∧
    s6PureVerifyCertManifest.inlineFuse = true ∧
    s6PureVerifyCertManifest.bindSlope? = some 63 ∧
    s6PureVerifyCertManifest.bindSlack? = some 256 ∧
    s6PureVerifyCertManifest.ptrSlope? = some 1 ∧
    s6PureVerifyCertManifest.ptrSlack? = some 54 ∧
    s6PureVerifyCertManifest.romDepth? = some 29279994647674880 ∧
    s6PureVerifyCertManifest.u32D? = some 16 ∧
    IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth = 16 := by
  decide

/-- Discharges `hClock` at the live `ixvm-c` pin (`bindSlope = 63`, `bindSlack = 256`,
`maxDepth = natLimit`) by `decide`. -/
theorem s6Pinned_hClock :
    63 ≤ 63 ∧ 139 ≤ 256 ∧ IxCC.AiurBackend.Lower.natLimit ≤ IxCC.AiurBackend.Lower.natLimit := by
  decide

/-- Discharges `hDepthCap` at the live `ixvm-c` pin (`rowCap = 2^39`, `2335` inlined functions,
`maxExpandDepth = 5`, `u32SpecDepth = 16`, `maxDepth = natLimit`) by `decide`. -/
theorem s6Pinned_hDepthCap :
    IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth (2 ^ 39) 1706 5) ≤ IxCC.AiurBackend.Lower.natLimit := by
  decide

/-- Discharges `hHfuel` at the live `ixvm-c` pin (`rowCap = 2^39`,
`fuelEraseMin = 4611686018427387903`, `2335` inlined functions, `maxExpandDepth = 5`,
`bindSlope = 63`, `bindSlack = 256`, `ptrSlope = 1`, `ptrSlack = 54`,
`romDepth = 29279994647674880`, `u32SpecDepth = 16`, `constFold = true`) by `decide`. -/
theorem s6Pinned_hHfuel :
    checkStaticHfuelParametric true (2 ^ 39) 4611686018427387903 1706 5 63 256 1 54
      29279994647674880 IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth true = true := by
  decide

/-- Discharges `hDepthCap` and `hHfuel` for any linked artifact whose dimensions match the live
`ixvm-c` pin constants. -/
theorem s6Pinned_bounds_of_eq
    {fnCount maxExpand fuelEraseMin ptrSlope ptrSlack : Nat} {constFold : Bool}
    {romDepthOf : Nat → Nat}
    (hCount : fnCount = 1706) (hExpand : maxExpand = 5)
    (hFuel : fuelEraseMin = 4611686018427387903) (hFold : constFold = true)
    (hPtrSlope : ptrSlope = 1) (hPtrSlack : ptrSlack = 54)
    (hRom : romDepthOf 1 = 29279994647674880) :
    IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth (2 ^ 39) fnCount maxExpand) ≤ IxCC.AiurBackend.Lower.natLimit ∧
    checkStaticHfuelParametric true (2 ^ 39) fuelEraseMin fnCount maxExpand 63 256
      ptrSlope ptrSlack (romDepthOf ptrSlope)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true := by
  subst hCount; subst hExpand; subst hFuel; subst hFold; subst hPtrSlope; subst hPtrSlack
  rw [hRom]
  exact ⟨s6Pinned_hDepthCap, s6Pinned_hHfuel⟩

/-- Front-agnostic (`Recheck.runFir`) per-chip fused + stream-eliminated compiled-IxVM leaf
soundness, with explicit `profileRows` and zero section `variable`s. -/
theorem compiled_ixvm_leaf_sound_driver_withCap_fused_stream_fromExport_perChip_runFir
    (V : Type w) [Ix.Kernel.SetTheory V]
    {rowCap : Nat} {fr : Front}
    (hFrontRun : IxCC.Recheck.runFir fr.cfg fr.input.program fr.cert = .ok fr.levels)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pcV.cert.compiled.inlined.program.functions.length
          pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    (∀ {pre : BatchPreamble Goldilocks Digest} {d : Digest16},
      LeafFactsWithCap rowCap kV sysV TV idxV d pre → IxVMCompiledConclusion V d) := by
  obtain ⟨hentries, hProgV⟩ := verifiedFields16_of_checkLinked_runFir
    hFrontRun hLinkDrv hStrict hBind hRunTrans hLinked hClock pcV hDepthCap hHfuel
  exact ⟨⟨pcV.cert.toModulesArtifact l.prepared hentries⟩,
    compiled_ixvm_leaf_sound_withCap_fromExport_perChip V hProgV
      hbV hkV hsV hdecV hfixedV hrootV hpinV⟩

/-- `frontAutoCertified` sibling of
`CompiledIxVMAggrE2E.compiled_ixvm_leaf_sound_driver_withCap_fused_stream_fromExport_perChip`. -/
theorem compiled_ixvm_leaf_sound_driver_withCap_fused_stream_fromExport_perChip_auto
    (V : Type w) [Ix.Kernel.SetTheory V]
    {rowCap : Nat}
    {bytes : ByteArray} {roots : List String}
    {limits : Ix.Kernel.Admission.Limits} {noInlineAddrs : List IxCC.Ixon.Address}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pcV.cert.compiled.inlined.program.functions.length
          pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    (∀ {pre : BatchPreamble Goldilocks Digest} {d : Digest16},
      LeafFactsWithCap rowCap kV sysV TV idxV d pre → IxVMCompiledConclusion V d) :=
  compiled_ixvm_leaf_sound_driver_withCap_fused_stream_fromExport_perChip_runFir V
    (frontAutoCertified_runFir hFrontDrv) profileRows hLinkDrv hStrict hBind hRunTrans
    hLinked hClock hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel

/-- Live-pin (`rowCap = 2^39`) `frontAutoCertified` leaf soundness discharging `hClock`,
`hDepthCap`, and `hHfuel` by `decide` at the `s6PureVerifyCertManifest` dimensions. -/
theorem compiled_ixvm_leaf_sound_driver_pinned_fused_stream_fromExport_perChip_auto
    (V : Type w) [Ix.Kernel.SetTheory V]
    {bytes : ByteArray} {roots : List String}
    {limits : Ix.Kernel.Admission.Limits} {noInlineAddrs : List IxCC.Ixon.Address}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903)
    (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    (∀ {pre : BatchPreamble Goldilocks Digest} {d : Digest16},
      LeafFactsWithCap (2 ^ 39) kV sysV TV idxV d pre → IxVMCompiledConclusion V d) := by
  obtain ⟨hDepthCap, hHfuel⟩ := s6Pinned_bounds_of_eq
    (romDepthOf := fun s =>
      effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums s (2 ^ 39))
    hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
  exact compiled_ixvm_leaf_sound_driver_withCap_fused_stream_fromExport_perChip_auto V
    hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked s6Pinned_hClock
    hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel

/-! ## Section 3: `CompiledIxVMAggrE2E` `frontAutoCertified` & Live-Pin Aggregation PCD Siblings -/

/-- Transparent abbreviation for the exact 123-bit depth-`d` PCD conclusion of the shipped per-chip
`CompiledIxVMAggrE2E` capstones (definitionally identical to their expanded return types). -/
abbrev AggrPcdPerChipConclusion
    (progA : Aiur.Modules.Program Fp) (AstPin : Prop)
    (vkA : ByteArray) (kA : Key) (TA : FixedTrace Goldilocks) (sysA : System Goldilocks Digest)
    (rowCap : Nat) (l : TypedLinked)
    {idV : String → Except String Nat}
    (pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV)
    (exV : Aiur.Execution.Export Fp) (idxV : Nat)
    (vkV : ByteArray) (kV : Key) (sysV : System Goldilocks Digest)
    (pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray)
    (AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop)
    (Fails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop) : Prop :=
  Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
  AstPin ∧
  Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
  IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
  ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
  (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
  (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
    Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
      (aiurProfile kA).verifyBytesPinnedOf Cryptix.CertiFRI.P3.Encoding.keyedDigest (encodeKey kA)
        claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
  (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
    Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true →
      (aiurProfile kV).verifyBytesPinnedOf Cryptix.CertiFRI.P3.Encoding.keyedDigest (encodeKey kV)
        claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
  ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
      (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
    (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
      (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
    ∀ (preparedA : Aiur.Modules.Prepared progA)
      (argsOf : ByteArray → List (Aiur.SourceValue Fp))
      (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
      (children : Log ByteAns → ByteNode → List ByteNode)
      (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
      let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
        hvA hvV children calls
      ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
      ChildKnowledgeAfter
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
        Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
        (AggrRel preparedA argsOf execChildren) κ →
      ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
        (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
        Class A adv root →
        ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
        ∀ d : ℕ,
        let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
          fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
        let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
        ∃ (Valid : Log ByteAns → ByteNode → Prop)
          (ch : Log ByteAns → ByteNode → List ByteNode),
          (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
            AggrRel preparedA argsOf execChildren n (ch l n)) ∧
          (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n →
            ch l n = R.children l n) ∧
          (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
          prob (fun r l => r.2 = true ∧ Fails ch (root r.1) d l)
            (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
              (sysV.withFixedCommit default) TV) adv) root) [] ≤
            work / 2 ^ 123 + ∑ k : Fin d, κ k Q

/-- Parametric-`Fails` `frontAutoCertified` combinator for the shipped per-chip handwritten
aggregator (`MultiStark.aggregateProgram`) 123-bit depth-`d` PCD capstones. -/
theorem handwritten_aggr_fullVSet_core_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {rowCap : Nat}
    {bytes : ByteArray} {roots : List String}
    {limits : Ix.Kernel.Admission.Limits} {noInlineAddrs : List IxCC.Ixon.Address}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pcV.cert.compiled.inlined.program.functions.length
          pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    (s₀ : Digest)
    (Fails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (hImp : ∀ ch n₀ d l',
      ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l' → ¬ Fails ch n₀ d l') :
    AggrPcdPerChipConclusion _root_.MultiStark.aggregateProgram
      (Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true)
      vkA kA TA sysA rowCap l pcV exV idxV vkV kV sysV pkgBytesV srcBytesV pinnedPkgV pinnedVkV
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      Fails := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hMod, hpinF, hclV, hchkV, hLeafFn⟩ :=
    compiled_ixvm_leaf_sound_driver_withCap_fused_stream_fromExport_perChip_auto.{u + 1}
      Ix.Kernel.VSet.{u} hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
      hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
  obtain ⟨_, _, hpinV1, -, -, -, hcongV, -, -⟩ := deployed_family hdecV hchkV
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
  have hLeaf : ∀ n, IsVmNode kA kV n →
      VmChildStatementWithCap rowCap kA kV sysV TV idxV n →
      CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n :=
    fun _ _ hStmt =>
      compiledIxVMLeafValidFullVSet_of_valid hΩ (fun hVm dd hcl => hLeafFn (hStmt hVm dd hcl))
  obtain ⟨hAstA, hAstRec, hvbA, vA, hvA, vV, hvV, hmain⟩ :=
    Ix.Cert.Aggr.MultiStarkAggrPcd.handwritten_aggr_parametric_pcd_depth_bits_123
      hdecA hchkA hsA hdecV hchkV hsV s₀
  refine ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, hvbA,
    fun c p m h => (hcongV _ _ c _ p).symm.trans (Pinned.verifyBatchBytes_pinnedOf hdecV hpinV1 h),
    vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R Class κ hK A adv Q hQ root hcl W hW d NS work
  exact hmain preparedA argsOf execChildren children calls Class
    (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
    (CompiledIxVMLeafValidFullVSet hΩ kA kV idxV) κ hK hLeaf Fails d
    (fun _ ch l' n₀ hall hleaf _ _ =>
      hImp ch n₀ d l' (not_compiledIxVMVSetFullConsumerFails_of_valid hΩ hall hleaf))
    A adv Q hQ root hcl W hW

/-- Parametric-`Fails` `frontAutoCertified` combinator for the shipped per-chip fixed-leaf-VK
aggregator (`aggregation-c`, `FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) 123-bit depth-`d`
PCD capstones. -/
theorem fixed_ixvm_aggr_fullVSet_core_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {progA : Aiur.Modules.Program Fp}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {rowCap : Nat}
    {bytes : ByteArray} {roots : List String}
    {limits : Ix.Kernel.Admission.Limits} {noInlineAddrs : List IxCC.Ixon.Address}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pcV.cert.compiled.inlined.program.functions.length
          pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    (s₀ : Digest)
    (Fails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (hImp : ∀ ch n₀ d l',
      ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l' → ¬ Fails ch n₀ d l') :
    AggrPcdPerChipConclusion progA
      (Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true)
      vkA kA TA sysA rowCap l pcV exV idxV vkV kV sysV pkgBytesV srcBytesV pinnedPkgV pinnedVkV
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      Fails := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hMod, hpinF, hclV, hchkV, hLeafFn⟩ :=
    compiled_ixvm_leaf_sound_driver_withCap_fused_stream_fromExport_perChip_auto.{u + 1}
      Ix.Kernel.VSet.{u} hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
      hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
  obtain ⟨_, _, hpinV1, -, -, -, hcongV, -, -⟩ := deployed_family hdecV hchkV
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
  have hLeaf : ∀ n, IsVmNode kA kV n →
      VmChildStatementWithCap rowCap kA kV sysV TV idxV n →
      CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n :=
    fun _ _ hStmt =>
      compiledIxVMLeafValidFullVSet_of_valid hΩ (fun hVm dd hcl => hLeafFn (hStmt hVm dd hcl))
  obtain ⟨hAstA, hAstRec, hvbA, vA, hvA, vV, hvV, hmain⟩ :=
    Ix.Cert.Aggr.MultiStarkAggrPcd.fixed_ixvm_aggr_parametric_pcd_depth_bits_123
      hprog hdecA hchkA hsA hdecV hchkV hsV s₀
  refine ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, hvbA,
    fun c p m h => (hcongV _ _ c _ p).symm.trans (Pinned.verifyBatchBytes_pinnedOf hdecV hpinV1 h),
    vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R Class κ hK A adv Q hQ root hcl W hW d NS work
  exact hmain preparedA argsOf execChildren children calls Class
    (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
    (CompiledIxVMLeafValidFullVSet hΩ kA kV idxV) κ hK hLeaf Fails d
    (fun _ ch l' n₀ hall hleaf _ _ =>
      hImp ch n₀ d l' (not_compiledIxVMVSetFullConsumerFails_of_valid hΩ hall hleaf))
    A adv Q hQ root hcl W hW

/-- Live-pin (`rowCap = 2^39`) parametric-`Fails` `frontAutoCertified` combinator for the shipped
per-chip handwritten aggregator, discharging `hClock`, `hDepthCap`, and `hHfuel` by `decide`. -/
theorem handwritten_aggr_fullVSet_core_pinned_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV) (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903) (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    (s₀ : Digest)
    (Fails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (hImp : ∀ ch n₀ d l',
      ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l' → ¬ Fails ch n₀ d l') :
    AggrPcdPerChipConclusion _root_.MultiStark.aggregateProgram
      (Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true)
      vkA kA TA sysA (2 ^ 39) l pcV exV idxV vkV kV sysV pkgBytesV srcBytesV pinnedPkgV pinnedVkV
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      Fails := by
  obtain ⟨hDepthCap, hHfuel⟩ := s6Pinned_bounds_of_eq
    (romDepthOf := fun s =>
      effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums s (2 ^ 39))
    hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
  exact handwritten_aggr_fullVSet_core_perChip_auto hΩ hdecA hchkA hsA
    hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked s6Pinned_hClock
    hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀ Fails hImp

/-- Live-pin (`rowCap = 2^39`) parametric-`Fails` `frontAutoCertified` combinator for the shipped
per-chip fixed-leaf-VK aggregator, discharging `hClock`, `hDepthCap`, and `hHfuel` by `decide`. -/
theorem fixed_ixvm_aggr_fullVSet_core_pinned_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {progA : Aiur.Modules.Program Fp}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV) (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903) (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    (s₀ : Digest)
    (Fails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (hImp : ∀ ch n₀ d l',
      ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l' → ¬ Fails ch n₀ d l') :
    AggrPcdPerChipConclusion progA
      (Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true)
      vkA kA TA sysA (2 ^ 39) l pcV exV idxV vkV kV sysV pkgBytesV srcBytesV pinnedPkgV pinnedVkV
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      Fails := by
  obtain ⟨hDepthCap, hHfuel⟩ := s6Pinned_bounds_of_eq
    (romDepthOf := fun s =>
      effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums s (2 ^ 39))
    hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
  exact fixed_ixvm_aggr_fullVSet_core_perChip_auto hΩ hdecA hchkA hsA
    hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked s6Pinned_hClock
    hprog hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀ Fails hImp

/-- `frontAutoCertified` sibling of
`CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_full_VSet_bits_123_withCap_fused_stream_fromExport_perChip`. -/
theorem compiled_ixvm_driver_handwritten_aggr_full_VSet_bits_123_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA) {rowCap : Nat}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel : checkStaticHfuelParametric true rowCap fuelEraseMin
      pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    (s₀ : Digest) :
    AggrPcdPerChipConclusion _root_.MultiStark.aggregateProgram
      (Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true)
      vkA kA TA sysA rowCap l pcV exV idxV vkV kV sysV pkgBytesV srcBytesV pinnedPkgV pinnedVkV
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) :=
  handwritten_aggr_fullVSet_core_perChip_auto hΩ hdecA hchkA hsA
    hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
    hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) (fun _ _ _ _ h => h)

/-- `frontAutoCertified` sibling of
`CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_full_VSet_bits_123_withCap_fused_stream_fromExport_perChip`. -/
theorem compiled_ixvm_driver_fixed_ixvm_aggr_full_VSet_bits_123_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {progA : Aiur.Modules.Program Fp}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA) {rowCap : Nat}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel : checkStaticHfuelParametric true rowCap fuelEraseMin
      pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    (s₀ : Digest) :
    AggrPcdPerChipConclusion progA
      (Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true)
      vkA kA TA sysA rowCap l pcV exV idxV vkV kV sysV pkgBytesV srcBytesV pinnedPkgV pinnedVkV
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) :=
  fixed_ixvm_aggr_fullVSet_core_perChip_auto hΩ hdecA hchkA hsA
    hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
    hprog hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) (fun _ _ _ _ h => h)

/-- `frontAutoCertified` sibling of
`CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_withCap_fused_stream_fromExport_perChip`. -/
theorem compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA) {rowCap : Nat}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel : checkStaticHfuelParametric true rowCap fuelEraseMin
      pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    (s₀ : Digest)
    (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop) :
    AggrPcdPerChipConclusion _root_.MultiStark.aggregateProgram
      (Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true)
      vkA kA TA sysA rowCap l pcV exV idxV vkV kV sysV pkgBytesV srcBytesV pinnedPkgV pinnedVkV
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  handwritten_aggr_fullVSet_core_perChip_auto hΩ hdecA hchkA hsA
    hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
    hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV)
    (fun _ _ _ _ h => not_pcdCompiledLeafShardedTopoFails_of_not_fullFails hΩ h)

/-- `frontAutoCertified` sibling of
`CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_withCap_fused_stream_fromExport_perChip`. -/
theorem compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {progA : Aiur.Modules.Program Fp}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA) {rowCap : Nat}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel : checkStaticHfuelParametric true rowCap fuelEraseMin
      pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    (s₀ : Digest)
    (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop) :
    AggrPcdPerChipConclusion progA
      (Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true)
      vkA kA TA sysA rowCap l pcV exV idxV vkV kV sysV pkgBytesV srcBytesV pinnedPkgV pinnedVkV
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  fixed_ixvm_aggr_fullVSet_core_perChip_auto hΩ hdecA hchkA hsA
    hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
    hprog hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV)
    (fun _ _ _ _ h => not_pcdCompiledLeafShardedTopoFails_of_not_fullFails hΩ h)

/-- Live-pin (`rowCap = 2^39`) `frontAutoCertified` sibling of
`CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_withCap_fused_stream_fromExport_perChip`. -/
theorem compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_pinned_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903) (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    (s₀ : Digest)
    (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop) :
    AggrPcdPerChipConclusion _root_.MultiStark.aggregateProgram
      (Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true)
      vkA kA TA sysA (2 ^ 39) l pcV exV idxV vkV kV sysV pkgBytesV srcBytesV pinnedPkgV pinnedVkV
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  handwritten_aggr_fullVSet_core_pinned_perChip_auto hΩ hdecA hchkA hsA
    hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
    hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom s₀
    (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV)
    (fun _ _ _ _ h => not_pcdCompiledLeafShardedTopoFails_of_not_fullFails hΩ h)

/-- Live-pin (`rowCap = 2^39`) `frontAutoCertified` sibling of
`CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_withCap_fused_stream_fromExport_perChip`. -/
theorem compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_pinned_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {progA : Aiur.Modules.Program Fp}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903) (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    (s₀ : Digest)
    (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop) :
    AggrPcdPerChipConclusion progA
      (Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true)
      vkA kA TA sysA (2 ^ 39) l pcV exV idxV vkV kV sysV pkgBytesV srcBytesV pinnedPkgV pinnedVkV
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  fixed_ixvm_aggr_fullVSet_core_pinned_perChip_auto hΩ hdecA hchkA hsA
    hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
    hprog hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom s₀
    (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV)
    (fun _ _ _ _ h => not_pcdCompiledLeafShardedTopoFails_of_not_fullFails hΩ h)

/-! ## Section 4: Shared `frontAutoCertified` & Live-Pin Outer-Extraction Combinators -/

private theorem keyWith_check_of_root_auto {k : Key} {r : Digest}
    (hroot : k.preprocessedCommit = some #[r]) (hck : k.check = true) (d : Digest) :
    (keyWith k d).check = true := by
  have h1 : (keyWith k d).check = (keyWith k r).check := rfl
  rw [h1, VerifyBytesUnpinnedBase.keyWith_eq_self hroot]
  exact hck

private theorem zkKeyWith_check_of_root_auto {k : ZkKey} {r : Digest}
    (hroot : k.key.preprocessedCommit = some #[r]) (hck : k.check = true) (d : Digest) :
    (KeygenZk.zkKeyWith k d).check = true := by
  have h1 : (KeygenZk.zkKeyWith k d).check = (KeygenZk.zkKeyWith k r).check := rfl
  rw [h1, VerifyBytesZkSingleImported.zkKeyWith_eq_self hroot]
  exact hck

private theorem outerCompact_transparent_extract_innerFails_of_leaf_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    {progA : Aiur.Modules.Program Fp} {kA kV : Key}
    (hAggrKey : InnerAggrKeyBound progA kA)
    {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks} {idxV rowCap : Nat}
    (hLeafSound : ∀ bn, IsVmNode kA kV bn →
      VmChildStatementWithCap rowCap kA kV sysV TV idxV bn →
      CompiledIxVMLeafValidFullVSet hΩ kA kV idxV bn)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (hImp : ∀ chI n₀ d l,
      ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV chI n₀ d l →
      ¬ InnerFails chI n₀ d l) :
    SingleHopTransparentExtractConclusion Pf keyO sysO TO progA kA kV sysV TV idxV rowCap InnerFails := by
  unfold SingleHopTransparentExtractConclusion
  intro NTO NO preambleOf
  obtain ⟨hS1, hFT⟩ := outerLink_fixedTraceOk_of_check hP hsysO hckO hwO hkcO
  obtain ⟨vO, hvO, hSound⟩ :=
    outerVerify_source_sound_closed hP hpre LO hret hsysO hckO hwO hrootO hkcO
  refine ⟨hAggrKey, vO, hvO, ?_⟩
  intro specO preparedA argsOf execChildren children calls R Class κ hCK A adv Q WO hQ hWO output hCl d workO
  have hdecO : ∀ e, decodeKey (encodeKey (keyWith keyO e)) = some (keyWith keyO e) :=
    VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hwO)
      (keyWith_check_of_root_auto hrootO hckO default)
  have hsysO' : ∀ e, (keyWith keyO e).toSystem = some (sysO.withFixedCommit e) :=
    VerifyBytesUnpinnedBase.toSystem_keyWith hsysO hrootO
  have hOuter124 :
      prob (fun out l =>
          specO.OuterAccepts out.1.1 (output out.1.2) l ∧
          ¬ R.Good l (.outer out.1.1 (output out.1.2)))
        (experiment R.verifier (afterSetup specO.setupO (fun ko => adv (specO.vkBytesO ko)))
          (fun p => .outer p.1 (output p.2))) [] ≤ workO / 2 ^ 124 := by
    have hraw := hSound A adv Q WO hQ hWO output
    have hcap : prob (fun out l =>
        specO.OuterAccepts out.1.1 (output out.1.2) l ∧
        ¬ specO.OuterStmt out.1.1 (output out.1.2))
      (byteExperiment specO.verifyO
        (specO.setupO.bind fun ko => (adv (specO.vkBytesO ko)).bind fun a => .pure (ko, a))
        (fun p => specO.attemptO p.1 (output p.2))) [] ≤
      min 1 (tightBound 1 NTO NO
        (Pf.bounds.shards * shardQueriesPrunedSponge sysO Pf.bounds.toBounds 32) Q WO) :=
      le_min (prob_le_one _ _ _) hraw
    exact hcap.trans (outerImported_tightBound_bits_124 hS1 hsysO hwO hFT Q WO)
  have hLeafValid : ∀ n, OuterExtractLeaf kA kV n →
      OuterExtractHoldsWithCap rowCap kA kV sysV TV idxV n →
      OuterExtractLeafValidFullVSet hΩ kA kV idxV n := by
    intro n hL hH
    cases n with
    | outer _ _ => exact False.elim hL
    | inner bn => exact hLeafSound bn hL hH
  have hAccTrue : ∀ r l,
      Outcome (experiment R.verifier (afterSetup specO.setupO (fun ko => adv (specO.vkBytesO ko)))
        (fun p => .outer p.1 (output p.2))) [] r l →
      specO.OuterAccepts r.1.1 (output r.1.2) l → r.2 = true :=
    fun _ _ hout hAcc => outerTransparent_outcome_accepts_implies_true hdecO hsysO' hvO adv output hout hAcc
  obtain ⟨Valid, ch, hW, hG, hL, hProb⟩ :=
    outer_extract_depth_core hCK hLeafValid
      (fun Valid' ch' n₀ _ l => OuterExtractedInnerFails preambleOf preparedA argsOf execChildren
        kA kV InnerFails Valid' ch' n₀ d l)
      (1 + d)
      (fun Valid' ch' l n₀ hall hleafV hwit hprune => by
        cases n₀ with
        | outer _ _ =>
          exact not_outerExtractedInnerFails_of_valid hΩ hAggrKey hImp hall hleafV hwit hprune
        | inner _ => exact id)
      (fun ko => adv (specO.vkBytesO ko)) (fun ko => hQ (specO.vkBytesO ko))
      (fun p => .outer p.1 (output p.2)) hCl
      (fun r l => specO.OuterAccepts r.1.1 (output r.1.2) l)
      hOuter124 hAccTrue
  obtain ⟨h123_7, h123, h122⟩ := outer_div_bits_chain (Nat.cast_nonneg ((NTO + Q) + (NTO + NO) + WO))
  have h124_123 : workO / 2 ^ 124 ≤ workO / 2 ^ 123 := h123_7.trans h123
  exact ⟨Valid, ch, hW, hG, hL, hProb,
    hProb.trans (add_le_add h124_123 le_rfl),
    hProb.trans (add_le_add (h124_123.trans h122) le_rfl)⟩

private theorem outerCompact_zk_extract_innerFails_of_leaf_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {profile : String} {Pf : Profile} {pre : HidingPreset}
    (hP : outerProfile true profile = some Pf) (hpre : outerHidingPreset profile = some pre)
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.key.wireOk = true)
    (hrwO : keyO.randomizerWidth < 65536) (hmlO : keyO.minLogDegree < 65536)
    (hrootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (hkcO : Pf.zkKeyChecksSingleImported pre (encodeZkKey keyO) TO false true = true)
    {progA : Aiur.Modules.Program Fp} {kA kV : Key}
    (hAggrKey : InnerAggrKeyBound progA kA)
    {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks} {idxV rowCap : Nat}
    (hLeafSound : ∀ bn, IsVmNode kA kV bn →
      VmChildStatementWithCap rowCap kA kV sysV TV idxV bn →
      CompiledIxVMLeafValidFullVSet hΩ kA kV idxV bn)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (hImp : ∀ chI n₀ d l,
      ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV chI n₀ d l →
      ¬ InnerFails chI n₀ d l) :
    SingleHopZkExtractConclusion Pf keyO sysO TO progA kA kV sysV TV idxV rowCap InnerFails := by
  unfold SingleHopZkExtractConclusion
  intro NTO NO preambleOf
  obtain ⟨vO, hvO, hSound⟩ :=
    outerVerify_zk_source_sound_bits_123_7_closed
      hP hpre LO hret hsysO hckO hwO hrwO hmlO hrootO hkcO
  refine ⟨hAggrKey, vO, hvO, ?_⟩
  intro specO preparedA argsOf execChildren children calls R Class κ hCK A adv Q hQ output hCl d workO
  have hckDef : (KeygenZk.zkKeyWith keyO default).check = true :=
    zkKeyWith_check_of_root_auto hrootO hckO default
  have hsysO' : ∀ e, (KeygenZk.zkKeyWith keyO e).toSystem = some (sysO.withFixedCommit e) :=
    VerifyBytesZkSingleImported.toSystem_zkKeyWith hsysO hrootO
  have hOuter1237 :
      prob (fun out l =>
          specO.OuterAccepts out.1.1 (output out.1.2) l ∧
          ¬ R.Good l (.outer out.1.1 (output out.1.2)))
        (experiment R.verifier (afterSetup specO.setupO (fun ko => adv (specO.vkBytesO ko)))
          (fun p => .outer p.1 (output p.2))) [] ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) :=
    hSound A adv Q hQ output
  have hLeafValid : ∀ n, OuterExtractLeaf kA kV n →
      OuterExtractHoldsWithCap rowCap kA kV sysV TV idxV n →
      OuterExtractLeafValidFullVSet hΩ kA kV idxV n := by
    intro n hL hH
    cases n with
    | outer _ _ => exact False.elim hL
    | inner bn => exact hLeafSound bn hL hH
  have hAccTrue : ∀ r l,
      Outcome (experiment R.verifier (afterSetup specO.setupO (fun ko => adv (specO.vkBytesO ko)))
        (fun p => .outer p.1 (output p.2))) [] r l →
      specO.OuterAccepts r.1.1 (output r.1.2) l → r.2 = true :=
    fun _ _ hout hAcc => outerZk_outcome_accepts_implies_true hwO hrwO hmlO hckDef hsysO' hvO adv output hout hAcc
  obtain ⟨Valid, ch, hW, hG, hL, hProb⟩ :=
    outer_extract_depth_core hCK hLeafValid
      (fun Valid' ch' n₀ _ l => OuterExtractedInnerFails preambleOf preparedA argsOf execChildren
        kA kV InnerFails Valid' ch' n₀ d l)
      (1 + d)
      (fun Valid' ch' l n₀ hall hleafV hwit hprune => by
        cases n₀ with
        | outer _ _ =>
          exact not_outerExtractedInnerFails_of_valid hΩ hAggrKey hImp hall hleafV hwit hprune
        | inner _ => exact id)
      (fun ko => adv (specO.vkBytesO ko)) (fun ko => hQ (specO.vkBytesO ko))
      (fun p => .outer p.1 (output p.2)) hCl
      (fun r l => specO.OuterAccepts r.1.1 (output r.1.2) l)
      hOuter1237 hAccTrue
  obtain ⟨_, h123, h122⟩ := outer_div_bits_chain (Nat.cast_nonneg ((NTO + Q) + (NTO + NO)))
  exact ⟨Valid, ch, hW, hG, hL, hProb,
    hProb.trans (add_le_add h123 le_rfl),
    hProb.trans (add_le_add (h123.trans h122) le_rfl)⟩

private theorem shipped_multihop_extract_innerFails_of_leaf_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {m : ℕ} (hops : Fin (m + 1) → ShippedNarrowHop) (pins : Fin m → OuterHopPin)
    {progA : Aiur.Modules.Program Fp} {kA kV : Key}
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hHopsPins : ShippedHopsBindPins kA hops pins)
    {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks} {idxV rowCap : Nat}
    (hLeafSound : ∀ bn, IsVmNode kA kV bn →
      VmChildStatementWithCap rowCap kA kV sysV TV idxV bn →
      CompiledIxVMLeafValidFullVSet hΩ kA kV idxV bn)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (hImp : ∀ chI n₀ d l,
      ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV chI n₀ d l →
      ¬ InnerFails chI n₀ d l) :
    MultiHopExtractConclusion hops pins progA kA kV sysV TV idxV rowCap InnerFails := by
  let hLast := hops (Fin.last m)
  obtain ⟨pkg⟩ := shippedNarrowHop_toExtractPackage hLast
  refine ⟨hAggrKey, hHopsPins, pkg.spec, pkg.V, pkg.hv, pkg.setupQ_eq, pkg.verifyQ_eq, pkg.stmt_eq, ?_⟩
  intro preparedA argsOf execChildren children calls R Class κ hCK A adv Q WO hQ hWO
    output hCl vkDig cb R_final d workFinal
  have hLeafValid : ∀ n, MultiHopExtractLeaf m kA kV n →
      MultiHopExtractHoldsWithCap m rowCap kA kV sysV TV idxV n →
      MultiHopExtractLeafValidFullVSet m hΩ kA kV idxV n := by
    intro n hL hH
    cases n with
    | finalHop _ _ => exact False.elim hL
    | midHop _ _ => exact False.elim hL
    | inner bn => exact hLeafSound bn hL hH
  have hNotFails :
      ∀ (Valid' : Log ByteAns → MultiHopExtractNode m → Prop)
        (ch' : Log ByteAns → MultiHopExtractNode m → List (MultiHopExtractNode m))
        (l' : Log ByteAns) (n₀ : MultiHopExtractNode m),
        (∀ p n, p.length ≤ (m + 1) + d → nodeAt ch' l' n₀ p = some n → Valid' l' n) →
        (∀ l'' n, Valid' l'' n → MultiHopExtractLeaf m kA kV n →
          MultiHopExtractLeafValidFullVSet m hΩ kA kV idxV n) →
        (∀ l'' n, Valid' l'' n → ¬ MultiHopExtractLeaf m kA kV n →
          MultiHopWitnessedRel hLast pins preparedA argsOf execChildren kA kV n (ch' l'' n)) →
        (∀ l'' n, MultiHopExtractLeaf m kA kV n → ch' l'' n = []) →
        ¬ MultiHopExtractedFails hops pins preparedA argsOf execChildren kA kV
            vkDig cb R_final InnerFails Valid' ch' n₀ d l' := by
    intro Valid' ch' l' n₀ hall hleafV hwit hprune
    cases n₀ with
    | finalHop _ _ =>
      exact not_multiHopExtractedFails_of_valid hΩ hAggrKey hHopsPins hImp hall hleafV hwit hprune
    | midHop _ _ => exact id
    | inner _ => exact id
  have hAccTrue : ∀ r l,
      Outcome (experiment R.verifier
        (afterSetup pkg.spec.setupO (fun ko => adv (pkg.spec.vkBytesO ko)))
        (fun p => .finalHop p.1 (output p.2))) [] r l →
      pkg.spec.OuterAccepts r.1.1 (output r.1.2) l → r.2 = true :=
    fun _ _ hout hAcc => pkg.acc_implies_true adv output hout hAcc
  have hOuterErr :
      prob (fun out l =>
          pkg.spec.OuterAccepts out.1.1 (output out.1.2) l ∧
          ¬ R.Good l (.finalHop out.1.1 (output out.1.2)))
        (experiment R.verifier
          (afterSetup pkg.spec.setupO (fun ko => adv (pkg.spec.vkBytesO ko)))
          (fun p => .finalHop p.1 (output p.2))) [] ≤
      (if (hops (Fin.last m)).isTransparent then workFinal / 2 ^ 124
       else workFinal / (2 : ℝ) ^ (123.7 : ℝ)) := by
    by_cases ht : (hops (Fin.last m)).isTransparent = true
    · simp only [ht, ↓reduceIte, workFinal]
      exact pkg.sound_124_of_transparent ht A adv Q WO hQ hWO output
    · have hf : (hops (Fin.last m)).isTransparent = false := Bool.eq_false_iff.mpr ht
      have h := pkg.sound_123_7 A adv Q WO hQ hWO output
      dsimp only [hLast] at h
      simp only [hf, Bool.false_eq_true, ↓reduceIte, workFinal] at h ⊢
      exact h
  obtain ⟨Valid, ch, hW, hG, hL, hProb⟩ :=
    outer_extract_depth_core hCK hLeafValid
      (fun Valid' ch' n₀ _ l => MultiHopExtractedFails hops pins preparedA argsOf execChildren
        kA kV vkDig cb R_final InnerFails Valid' ch' n₀ d l)
      ((m + 1) + d) hNotFails
      (fun ko => adv (pkg.spec.vkBytesO ko)) (fun ko => hQ (pkg.spec.vkBytesO ko))
      (fun p => .finalHop p.1 (output p.2)) hCl
      (fun r l => pkg.spec.OuterAccepts r.1.1 (output r.1.2) l)
      hOuterErr hAccTrue
  obtain ⟨h124_1237, h1237_123, h123_122⟩ := outer_div_bits_chain (Nat.cast_nonneg _)
  have h1237 :
      prob (fun out l =>
          pkg.spec.OuterAccepts out.1.1 (output out.1.2) l ∧
          MultiHopExtractedFails hops pins preparedA argsOf execChildren kA kV
            vkDig cb R_final InnerFails Valid ch
            (.finalHop out.1.1 (output out.1.2)) d l)
        (byteExperiment pkg.spec.verifyO
          (pkg.spec.setupO.bind fun ko => (adv (pkg.spec.vkBytesO ko)).bind fun a => .pure (ko, a))
          (fun p => pkg.spec.attemptO p.1 (output p.2))) [] ≤
      workFinal / (2 : ℝ) ^ (123.7 : ℝ) + ∑ k : Fin ((m + 1) + d), κ k Q := by
    by_cases ht : (hops (Fin.last m)).isTransparent = true
    · simp only [ht, ↓reduceIte] at hProb
      exact hProb.trans (add_le_add h124_1237 le_rfl)
    · simp only [ht] at hProb
      exact hProb
  refine ⟨Valid, ch, hW, hG, hL, fun ht => ?_, h1237,
    h1237.trans (add_le_add h1237_123 le_rfl),
    h1237.trans (add_le_add (h1237_123.trans h123_122) le_rfl)⟩
  simp only [ht, ↓reduceIte] at hProb
  exact hProb

/-- `frontAutoCertified` sibling of
`CompiledIxVMOuterExtract.outerCompact_transparent_extract_innerFails_core_withCap_fused_stream_fromExport_perChip`. -/
theorem outerCompact_transparent_extract_innerFails_core_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    {progA : Aiur.Modules.Program Fp} {kA : Key}
    (hAggrKey : InnerAggrKeyBound progA kA)
    {rowCap : Nat}
    {bytes : ByteArray} {roots : List String}
    {limits : Ix.Kernel.Admission.Limits} {noInlineAddrs : List IxCC.Ixon.Address}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pcV.cert.compiled.inlined.program.functions.length
          pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (hImp : ∀ chI n₀ d l,
      ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV chI n₀ d l →
      ¬ InnerFails chI n₀ d l) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    SingleHopTransparentExtractConclusion Pf keyO sysO TO progA kA kV sysV TV idxV rowCap InnerFails := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hMod, hpinF, hclV, hchkV, hLeafFn⟩ :=
    compiled_ixvm_leaf_sound_driver_withCap_fused_stream_fromExport_perChip_auto.{u + 1}
      Ix.Kernel.VSet.{u} hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
      hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
  exact ⟨hMod, hpinF, hclV, hchkV,
    outerCompact_transparent_extract_innerFails_of_leaf_auto hΩ hP hpre LO hret hsysO hckO hwO
      hrootO hkcO hAggrKey (fun _ _ hH hVm dd hcl =>
        ixvmVSetFullLeafConclusion_of_compiledConclusion hΩ (hLeafFn (hH hVm dd hcl)))
      InnerFails hImp⟩

/-- `frontAutoCertified` sibling of
`CompiledIxVMOuterExtract.outerCompact_zk_extract_innerFails_core_withCap_fused_stream_fromExport_perChip`. -/
theorem outerCompact_zk_extract_innerFails_core_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {profile : String} {Pf : Profile} {pre : HidingPreset}
    (hP : outerProfile true profile = some Pf) (hpre : outerHidingPreset profile = some pre)
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.key.wireOk = true)
    (hrwO : keyO.randomizerWidth < 65536) (hmlO : keyO.minLogDegree < 65536)
    (hrootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (hkcO : Pf.zkKeyChecksSingleImported pre (encodeZkKey keyO) TO false true = true)
    {progA : Aiur.Modules.Program Fp} {kA : Key}
    (hAggrKey : InnerAggrKeyBound progA kA)
    {rowCap : Nat}
    {bytes : ByteArray} {roots : List String}
    {limits : Ix.Kernel.Admission.Limits} {noInlineAddrs : List IxCC.Ixon.Address}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pcV.cert.compiled.inlined.program.functions.length
          pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (hImp : ∀ chI n₀ d l,
      ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV chI n₀ d l →
      ¬ InnerFails chI n₀ d l) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    SingleHopZkExtractConclusion Pf keyO sysO TO progA kA kV sysV TV idxV rowCap InnerFails := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hMod, hpinF, hclV, hchkV, hLeafFn⟩ :=
    compiled_ixvm_leaf_sound_driver_withCap_fused_stream_fromExport_perChip_auto.{u + 1}
      Ix.Kernel.VSet.{u} hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
      hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
  exact ⟨hMod, hpinF, hclV, hchkV,
    outerCompact_zk_extract_innerFails_of_leaf_auto hΩ hP hpre LO hret hsysO hckO hwO hrwO hmlO
      hrootO hkcO hAggrKey (fun _ _ hH hVm dd hcl =>
        ixvmVSetFullLeafConclusion_of_compiledConclusion hΩ (hLeafFn (hH hVm dd hcl)))
      InnerFails hImp⟩

/-- `frontAutoCertified` sibling of
`CompiledIxVMOuterExtract.outerCompact_zk_pinnedVk_extract_innerFails_core_withCap_fused_stream_fromExport_perChip`. -/
theorem outerCompact_zk_pinnedVk_extract_innerFails_core_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO)
    (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    {progA : Aiur.Modules.Program Fp} {kA : Key}
    (hAggrKey : InnerAggrKeyBound progA kA)
    {rowCap : Nat}
    {bytes : ByteArray} {roots : List String}
    {limits : Ix.Kernel.Admission.Limits} {noInlineAddrs : List IxCC.Ixon.Address}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pcV.cert.compiled.inlined.program.functions.length
          pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (hImp : ∀ chI n₀ d l,
      ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV chI n₀ d l →
      ¬ InnerFails chI n₀ d l) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) Pf vkBytesO keyO sysO TO ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
      IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
      (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
      SingleHopZkExtractConclusion Pf keyO sysO TO progA kA kV sysV TV idxV rowCap InnerFails := by
  obtain ⟨Pf, pre, hP, hpre, hv, hbits, hckO, hwO, hrwO, hmlO, hkcEnc⟩ :=
    outerZkPinnedVk_facts hacc hkO hdecO hsysO hTO hRootO
  exact ⟨Pf, hP, hv, hbits,
    outerCompact_zk_extract_innerFails_core_withCap_fused_stream_fromExport_perChip_auto hΩ
      hP hpre LO hret hsysO hckO hwO hrwO hmlO hRootO hkcEnc
      hAggrKey hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
      hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel InnerFails hImp⟩

/-- `frontAutoCertified` sibling of
`CompiledIxVMOuterExtract.shipped_multihop_extract_innerFails_core_withCap_fused_stream_fromExport_perChip`. -/
theorem shipped_multihop_extract_innerFails_core_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {m : ℕ} (hops : Fin (m + 1) → ShippedNarrowHop) (pins : Fin m → OuterHopPin)
    {progA : Aiur.Modules.Program Fp} {kA : Key}
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hHopsPins : ShippedHopsBindPins kA hops pins)
    {rowCap : Nat}
    {bytes : ByteArray} {roots : List String}
    {limits : Ix.Kernel.Admission.Limits} {noInlineAddrs : List IxCC.Ixon.Address}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pcV.cert.compiled.inlined.program.functions.length
          pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (hImp : ∀ chI n₀ d l,
      ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV chI n₀ d l →
      ¬ InnerFails chI n₀ d l) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins progA kA kV sysV TV idxV rowCap InnerFails := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hMod, hpinF, hclV, hchkV, hLeafFn⟩ :=
    compiled_ixvm_leaf_sound_driver_withCap_fused_stream_fromExport_perChip_auto.{u + 1}
      Ix.Kernel.VSet.{u} hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
      hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
  exact ⟨hMod, hpinF, hclV, hchkV,
    shipped_multihop_extract_innerFails_of_leaf_auto hΩ hops pins hAggrKey hHopsPins
      (fun _ _ hH hVm dd hcl =>
        ixvmVSetFullLeafConclusion_of_compiledConclusion hΩ (hLeafFn (hH hVm dd hcl)))
      InnerFails hImp⟩

/-- Live-pin (`rowCap = 2^39`) `frontAutoCertified` transparent `OuterCompact` extraction core,
discharging `hClock`, `hDepthCap`, and `hHfuel` by `decide` at `s6PureVerifyCertManifest`. -/
theorem outerCompact_transparent_extract_innerFails_core_pinned_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    {progA : Aiur.Modules.Program Fp} {kA : Key} (hAggrKey : InnerAggrKeyBound progA kA)
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903) (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (hImp : ∀ chI n₀ d l,
      ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV chI n₀ d l → ¬ InnerFails chI n₀ d l) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    SingleHopTransparentExtractConclusion Pf keyO sysO TO progA kA kV sysV TV idxV (2 ^ 39) InnerFails := by
  obtain ⟨hDepthCap, hHfuel⟩ := s6Pinned_bounds_of_eq
    (romDepthOf := fun s =>
      effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums s (2 ^ 39))
    hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
  exact outerCompact_transparent_extract_innerFails_core_withCap_fused_stream_fromExport_perChip_auto hΩ
    hP hpre LO hret hsysO hckO hwO hrootO hkcO hAggrKey
    hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked s6Pinned_hClock
    hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel InnerFails hImp

/-- Live-pin (`rowCap = 2^39`) `frontAutoCertified` hiding (`--stark-zk`) `OuterCompact` extraction
core, discharging `hClock`, `hDepthCap`, and `hHfuel` by `decide` at `s6PureVerifyCertManifest`. -/
theorem outerCompact_zk_extract_innerFails_core_pinned_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {profile : String} {Pf : Profile} {pre : HidingPreset}
    (hP : outerProfile true profile = some Pf) (hpre : outerHidingPreset profile = some pre)
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.key.wireOk = true)
    (hrwO : keyO.randomizerWidth < 65536) (hmlO : keyO.minLogDegree < 65536)
    (hrootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (hkcO : Pf.zkKeyChecksSingleImported pre (encodeZkKey keyO) TO false true = true)
    {progA : Aiur.Modules.Program Fp} {kA : Key} (hAggrKey : InnerAggrKeyBound progA kA)
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903) (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (hImp : ∀ chI n₀ d l,
      ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV chI n₀ d l → ¬ InnerFails chI n₀ d l) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    SingleHopZkExtractConclusion Pf keyO sysO TO progA kA kV sysV TV idxV (2 ^ 39) InnerFails := by
  obtain ⟨hDepthCap, hHfuel⟩ := s6Pinned_bounds_of_eq
    (romDepthOf := fun s =>
      effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums s (2 ^ 39))
    hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
  exact outerCompact_zk_extract_innerFails_core_withCap_fused_stream_fromExport_perChip_auto hΩ
    hP hpre LO hret hsysO hckO hwO hrwO hmlO hrootO hkcO hAggrKey
    hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked s6Pinned_hClock
    hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel InnerFails hImp

/-- Live-pin (`rowCap = 2^39`) `frontAutoCertified` pinned-VK hiding (`--stark-zk`) `OuterCompact`
extraction core, discharging `hClock`, `hDepthCap`, and `hHfuel` by `decide` at
`s6PureVerifyCertManifest`. -/
theorem outerCompact_zk_pinnedVk_extract_innerFails_core_pinned_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    {progA : Aiur.Modules.Program Fp} {kA : Key} (hAggrKey : InnerAggrKeyBound progA kA)
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903) (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (hImp : ∀ chI n₀ d l,
      ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV chI n₀ d l → ¬ InnerFails chI n₀ d l) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) Pf vkBytesO keyO sysO TO ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
      IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
      (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
      SingleHopZkExtractConclusion Pf keyO sysO TO progA kA kV sysV TV idxV (2 ^ 39) InnerFails := by
  obtain ⟨hDepthCap, hHfuel⟩ := s6Pinned_bounds_of_eq
    (romDepthOf := fun s =>
      effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums s (2 ^ 39))
    hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
  exact outerCompact_zk_pinnedVk_extract_innerFails_core_withCap_fused_stream_fromExport_perChip_auto hΩ
    LO hret hacc hkO hdecO hsysO hTO hRootO hAggrKey
    hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked s6Pinned_hClock
    hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel InnerFails hImp

/-- Live-pin (`rowCap = 2^39`) `frontAutoCertified` arbitrary-`(m + 1)`-hop
`CompressWrap`/`FixedHop` extraction core, discharging `hClock`, `hDepthCap`, and `hHfuel` by
`decide` at `s6PureVerifyCertManifest`. -/
theorem shipped_multihop_extract_innerFails_core_pinned_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {m : ℕ} (hops : Fin (m + 1) → ShippedNarrowHop) (pins : Fin m → OuterHopPin)
    {progA : Aiur.Modules.Program Fp} {kA : Key}
    (hAggrKey : InnerAggrKeyBound progA kA) (hHopsPins : ShippedHopsBindPins kA hops pins)
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903) (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (hImp : ∀ chI n₀ d l,
      ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV chI n₀ d l → ¬ InnerFails chI n₀ d l) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins progA kA kV sysV TV idxV (2 ^ 39) InnerFails := by
  obtain ⟨hDepthCap, hHfuel⟩ := s6Pinned_bounds_of_eq
    (romDepthOf := fun s =>
      effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums s (2 ^ 39))
    hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
  exact shipped_multihop_extract_innerFails_core_withCap_fused_stream_fromExport_perChip_auto hΩ
    hops pins hAggrKey hHopsPins
    hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked s6Pinned_hClock
    hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel InnerFails hImp


/-! ## Section 5: Single-Hop `OuterCompact` (Transparent & Pinned-VK ZK) Dead-Binder-Free `_auto` Siblings -/

/-- `frontAutoCertified` sibling of
`CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_handwritten_aggr_vset_no_False_e2e_withCap_fused_stream_fromExport_perChip`. -/
theorem compiled_ixvm_outer_compact_extract_handwritten_aggr_vset_no_False_e2e_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key} {rowCap : Nat}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel : checkStaticHfuelParametric true rowCap fuelEraseMin
      pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    (hAggrKey : InnerAggrKeyBound _root_.MultiStark.aggregateProgram kA) :
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    SingleHopTransparentExtractConclusion Pf keyO sysO TO _root_.MultiStark.aggregateProgram
      kA kV sysV TV idxV rowCap (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgram_ast_pinned, Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   outerCompact_transparent_extract_innerFails_core_withCap_fused_stream_fromExport_perChip_auto hΩ
     hP hpre LO hret hsysO hckO hwO hrootO hkcO hAggrKey
     hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
     hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
     (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) (fun _ _ _ _ h => h)⟩

/-- `frontAutoCertified` sibling of
`CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_vset_no_False_e2e_withCap_fused_stream_fromExport_perChip`. -/
theorem compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_vset_no_False_e2e_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key} {rowCap : Nat}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel : checkStaticHfuelParametric true rowCap fuelEraseMin
      pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    SingleHopTransparentExtractConclusion Pf keyO sysO TO progA
      kA kV sysV TV idxV rowCap (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgramWithIxvmKeyPure_ast_pinned hprog,
   Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   outerCompact_transparent_extract_innerFails_core_withCap_fused_stream_fromExport_perChip_auto hΩ
     hP hpre LO hret hsysO hckO hwO hrootO hkcO hAggrKey
     hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
     hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
     (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) (fun _ _ _ _ h => h)⟩

/-- `frontAutoCertified` sibling of
`CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip`. -/
theorem compiled_ixvm_outer_compact_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key} {rowCap : Nat}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel : checkStaticHfuelParametric true rowCap fuelEraseMin
      pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    {cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig}
    {view : IxVM.Refinement.View} {hashedBlobs refs : List ByteArray}
    {b₀ : _root_.Address} {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry}
    {Dep : _root_.Address → _root_.Address → Prop}
    (hAggrKey : InnerAggrKeyBound _root_.MultiStark.aggregateProgram kA) :
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    SingleHopTransparentExtractConclusion Pf keyO sysO TO _root_.MultiStark.aggregateProgram
      kA kV sysV TV idxV rowCap
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgram_ast_pinned, Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   outerCompact_transparent_extract_innerFails_core_withCap_fused_stream_fromExport_perChip_auto hΩ
     hP hpre LO hret hsysO hckO hwO hrootO hkcO hAggrKey
     hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
     hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
     (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV)
     (fun _ _ _ _ h => not_pcdCompiledLeafShardedTopoFails_of_not_fullFails hΩ h)⟩

/-- `frontAutoCertified` sibling of
`CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip`. -/
theorem compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key} {rowCap : Nat}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel : checkStaticHfuelParametric true rowCap fuelEraseMin
      pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    {cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig}
    {view : IxVM.Refinement.View} {hashedBlobs refs : List ByteArray}
    {b₀ : _root_.Address} {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry}
    {Dep : _root_.Address → _root_.Address → Prop}
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    SingleHopTransparentExtractConclusion Pf keyO sysO TO progA
      kA kV sysV TV idxV rowCap
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgramWithIxvmKeyPure_ast_pinned hprog,
   Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   outerCompact_transparent_extract_innerFails_core_withCap_fused_stream_fromExport_perChip_auto hΩ
     hP hpre LO hret hsysO hckO hwO hrootO hkcO hAggrKey
     hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
     hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
     (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV)
     (fun _ _ _ _ h => not_pcdCompiledLeafShardedTopoFails_of_not_fullFails hΩ h)⟩

/-- Dead-binder-free (drops `hWf`, `hStep`) `frontAutoCertified` sibling of
`CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip`. -/
theorem compiled_ixvm_outer_compact_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key} {rowCap : Nat}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel : checkStaticHfuelParametric true rowCap fuelEraseMin
      pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    (hAggrKey : InnerAggrKeyBound _root_.MultiStark.aggregateProgram kA) :
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    SingleHopTransparentExtractConclusion Pf keyO sysO TO _root_.MultiStark.aggregateProgram
      kA kV sysV TV idxV rowCap (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgram_ast_pinned, Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   outerCompact_transparent_extract_innerFails_core_withCap_fused_stream_fromExport_perChip_auto hΩ
     hP hpre LO hret hsysO hckO hwO hrootO hkcO hAggrKey
     hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
     hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
     (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV)
     (fun _ _ _ _ h => not_pcdCatalogVSetFails_of_not_fullFails_noDead hΩ h)⟩

/-- Dead-binder-free (drops `hWf`, `hStep`) `frontAutoCertified` sibling of
`CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip`. -/
theorem compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key} {rowCap : Nat}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel : checkStaticHfuelParametric true rowCap fuelEraseMin
      pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    SingleHopTransparentExtractConclusion Pf keyO sysO TO progA
      kA kV sysV TV idxV rowCap (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgramWithIxvmKeyPure_ast_pinned hprog,
   Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   outerCompact_transparent_extract_innerFails_core_withCap_fused_stream_fromExport_perChip_auto hΩ
     hP hpre LO hret hsysO hckO hwO hrootO hkcO hAggrKey
     hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
     hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
     (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV)
     (fun _ _ _ _ h => not_pcdCatalogVSetFails_of_not_fullFails_noDead hΩ h)⟩

/-- Dead-binder-free (drops `hDLTrace`) `frontAutoCertified` sibling of
`CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_handwritten_aggr_dynamicLink_vset_e2e_withCap_fused_stream_fromExport_perChip`. -/
theorem compiled_ixvm_outer_compact_extract_handwritten_aggr_dynamicLink_vset_e2e_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key} {rowCap : Nat}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel : checkStaticHfuelParametric true rowCap fuelEraseMin
      pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    {accepts : Ix.DynamicLink.TraceRelation}
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    (hAggrKey : InnerAggrKeyBound _root_.MultiStark.aggregateProgram kA) :
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    SingleHopTransparentExtractConclusion Pf keyO sysO TO _root_.MultiStark.aggregateProgram
      kA kV sysV TV idxV rowCap (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgram_ast_pinned, Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   outerCompact_transparent_extract_innerFails_core_withCap_fused_stream_fromExport_perChip_auto hΩ
     hP hpre LO hret hsysO hckO hwO hrootO hkcO hAggrKey
     hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
     hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
     (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV)
     (fun _ _ _ _ h => not_pcdDynamicLinkVSetFails_of_not_fullFails_noDead hΩ h)⟩

/-- Dead-binder-free (drops `hDLTrace`) `frontAutoCertified` sibling of
`CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_dynamicLink_vset_e2e_withCap_fused_stream_fromExport_perChip`. -/
theorem compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_dynamicLink_vset_e2e_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key} {rowCap : Nat}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel : checkStaticHfuelParametric true rowCap fuelEraseMin
      pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    {accepts : Ix.DynamicLink.TraceRelation}
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    SingleHopTransparentExtractConclusion Pf keyO sysO TO progA
      kA kV sysV TV idxV rowCap (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgramWithIxvmKeyPure_ast_pinned hprog,
   Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   outerCompact_transparent_extract_innerFails_core_withCap_fused_stream_fromExport_perChip_auto hΩ
     hP hpre LO hret hsysO hckO hwO hrootO hkcO hAggrKey
     hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
     hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
     (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV)
     (fun _ _ _ _ h => not_pcdDynamicLinkVSetFails_of_not_fullFails_noDead hΩ h)⟩

/-- Dead-binder-free (drops `hWf`, `hStep`) `frontAutoCertified` sibling of
`CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_handwritten_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip`. -/
theorem compiled_ixvm_outer_compact_extract_handwritten_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key} {rowCap : Nat}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel : checkStaticHfuelParametric true rowCap fuelEraseMin
      pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidLinked : _root_.Address → (_root_.Address → Prop) →
      (Ix.DynamicLink.LinkedCircuitEntry → Prop) → _root_.Address → Prop}
    (hAggrKey : InnerAggrKeyBound _root_.MultiStark.aggregateProgram kA) :
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    SingleHopTransparentExtractConclusion Pf keyO sysO TO _root_.MultiStark.aggregateProgram
      kA kV sysV TV idxV rowCap (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgram_ast_pinned, Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   outerCompact_transparent_extract_innerFails_core_withCap_fused_stream_fromExport_perChip_auto hΩ
     hP hpre LO hret hsysO hckO hwO hrootO hkcO hAggrKey
     hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
     hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
     (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV)
     (fun _ _ _ _ h => not_pcdLinkedCheckEnvVSetFails_of_not_fullFails_noDead hΩ h)⟩

/-- Dead-binder-free (drops `hWf`, `hStep`) `frontAutoCertified` sibling of
`CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip`. -/
theorem compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key} {rowCap : Nat}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel : checkStaticHfuelParametric true rowCap fuelEraseMin
      pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidLinked : _root_.Address → (_root_.Address → Prop) →
      (Ix.DynamicLink.LinkedCircuitEntry → Prop) → _root_.Address → Prop}
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    SingleHopTransparentExtractConclusion Pf keyO sysO TO progA
      kA kV sysV TV idxV rowCap (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgramWithIxvmKeyPure_ast_pinned hprog,
   Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   outerCompact_transparent_extract_innerFails_core_withCap_fused_stream_fromExport_perChip_auto hΩ
     hP hpre LO hret hsysO hckO hwO hrootO hkcO hAggrKey
     hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
     hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
     (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV)
     (fun _ _ _ _ h => not_pcdLinkedCheckEnvVSetFails_of_not_fullFails_noDead hΩ h)⟩

/-- Live-pin (`rowCap = 2^39`) `frontAutoCertified` sibling for transparent `OuterCompact` →
handwritten aggregator → `TopoShardOrdered` sharded `CheckEnv`. -/
theorem compiled_ixvm_outer_compact_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_pinned_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903) (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    {cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig}
    {view : IxVM.Refinement.View} {hashedBlobs refs : List ByteArray}
    {b₀ : _root_.Address} {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry}
    {Dep : _root_.Address → _root_.Address → Prop}
    (hAggrKey : InnerAggrKeyBound _root_.MultiStark.aggregateProgram kA) :
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    SingleHopTransparentExtractConclusion Pf keyO sysO TO _root_.MultiStark.aggregateProgram
      kA kV sysV TV idxV (2 ^ 39)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgram_ast_pinned, Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   outerCompact_transparent_extract_innerFails_core_pinned_fused_stream_fromExport_perChip_auto hΩ
     hP hpre LO hret hsysO hckO hwO hrootO hkcO hAggrKey
     hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
     hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
     (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV)
     (fun _ _ _ _ h => not_pcdCompiledLeafShardedTopoFails_of_not_fullFails hΩ h)⟩

/-- Live-pin (`rowCap = 2^39`) `frontAutoCertified` sibling for transparent `OuterCompact` →
`fixed_ixvm_aggr` → `TopoShardOrdered` sharded `CheckEnv`. -/
theorem compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_pinned_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903) (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    {cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig}
    {view : IxVM.Refinement.View} {hashedBlobs refs : List ByteArray}
    {b₀ : _root_.Address} {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry}
    {Dep : _root_.Address → _root_.Address → Prop}
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    SingleHopTransparentExtractConclusion Pf keyO sysO TO progA
      kA kV sysV TV idxV (2 ^ 39)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgramWithIxvmKeyPure_ast_pinned hprog,
   Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   outerCompact_transparent_extract_innerFails_core_pinned_fused_stream_fromExport_perChip_auto hΩ
     hP hpre LO hret hsysO hckO hwO hrootO hkcO hAggrKey
     hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
     hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
     (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV)
     (fun _ _ _ _ h => not_pcdCompiledLeafShardedTopoFails_of_not_fullFails hΩ h)⟩

/-- Live-pin (`rowCap = 2^39`) `frontAutoCertified` sibling for transparent `OuterCompact` →
`fixed_ixvm_aggr` → `VSet.{u}` `no-False`. -/
theorem compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_vset_no_False_e2e_pinned_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903) (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    SingleHopTransparentExtractConclusion Pf keyO sysO TO progA
      kA kV sysV TV idxV (2 ^ 39) (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgramWithIxvmKeyPure_ast_pinned hprog,
   Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   outerCompact_transparent_extract_innerFails_core_pinned_fused_stream_fromExport_perChip_auto hΩ
     hP hpre LO hret hsysO hckO hwO hrootO hkcO hAggrKey
     hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
     hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
     (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) (fun _ _ _ _ h => h)⟩

/-- Live-pin (`rowCap = 2^39`) dead-binder-free (drops `hWf`, `hStep`) `frontAutoCertified` sibling
for transparent `OuterCompact` → `fixed_ixvm_aggr` → Shape-16 `Catalog`. -/
theorem compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_catalog_vset_e2e_pinned_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903) (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    SingleHopTransparentExtractConclusion Pf keyO sysO TO progA
      kA kV sysV TV idxV (2 ^ 39) (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgramWithIxvmKeyPure_ast_pinned hprog,
   Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   outerCompact_transparent_extract_innerFails_core_pinned_fused_stream_fromExport_perChip_auto hΩ
     hP hpre LO hret hsysO hckO hwO hrootO hkcO hAggrKey
     hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
     hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
     (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV)
     (fun _ _ _ _ h => not_pcdCatalogVSetFails_of_not_fullFails_noDead hΩ h)⟩

/-- `frontAutoCertified` sibling of
`CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_handwritten_aggr_vset_no_False_e2e_withCap_fused_stream_fromExport_perChip`. -/
theorem compiled_ixvm_outer_zk_pinnedVk_extract_handwritten_aggr_vset_no_False_e2e_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key} {rowCap : Nat}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel : checkStaticHfuelParametric true rowCap fuelEraseMin
      pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (hAggrKey : InnerAggrKeyBound _root_.MultiStark.aggregateProgram kA) :
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) Pf vkBytesO keyO sysO TO ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
      IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
      (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
      SingleHopZkExtractConclusion Pf keyO sysO TO _root_.MultiStark.aggregateProgram
        kA kV sysV TV idxV rowCap (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgram_ast_pinned, Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   outerCompact_zk_pinnedVk_extract_innerFails_core_withCap_fused_stream_fromExport_perChip_auto hΩ
     LO hret hacc hkO hdecO hsysO hTO hRootO hAggrKey
     hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
     hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
     (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) (fun _ _ _ _ h => h)⟩

/-- `frontAutoCertified` sibling of
`CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_vset_no_False_e2e_withCap_fused_stream_fromExport_perChip`. -/
theorem compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_vset_no_False_e2e_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key} {rowCap : Nat}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel : checkStaticHfuelParametric true rowCap fuelEraseMin
      pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) Pf vkBytesO keyO sysO TO ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
      IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
      (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
      SingleHopZkExtractConclusion Pf keyO sysO TO progA
        kA kV sysV TV idxV rowCap (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgramWithIxvmKeyPure_ast_pinned hprog,
   Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   outerCompact_zk_pinnedVk_extract_innerFails_core_withCap_fused_stream_fromExport_perChip_auto hΩ
     LO hret hacc hkO hdecO hsysO hTO hRootO hAggrKey
     hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
     hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
     (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) (fun _ _ _ _ h => h)⟩

/-- `frontAutoCertified` sibling of
`CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip`. -/
theorem compiled_ixvm_outer_zk_pinnedVk_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key} {rowCap : Nat}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel : checkStaticHfuelParametric true rowCap fuelEraseMin
      pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    {cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig}
    {view : IxVM.Refinement.View} {hashedBlobs refs : List ByteArray}
    {b₀ : _root_.Address} {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry}
    {Dep : _root_.Address → _root_.Address → Prop}
    (hAggrKey : InnerAggrKeyBound _root_.MultiStark.aggregateProgram kA) :
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) Pf vkBytesO keyO sysO TO ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
      IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
      (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
      SingleHopZkExtractConclusion Pf keyO sysO TO _root_.MultiStark.aggregateProgram
        kA kV sysV TV idxV rowCap
        (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgram_ast_pinned, Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   outerCompact_zk_pinnedVk_extract_innerFails_core_withCap_fused_stream_fromExport_perChip_auto hΩ
     LO hret hacc hkO hdecO hsysO hTO hRootO hAggrKey
     hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
     hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
     (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV)
     (fun _ _ _ _ h => not_pcdCompiledLeafShardedTopoFails_of_not_fullFails hΩ h)⟩

/-- `frontAutoCertified` sibling of
`CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip`. -/
theorem compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key} {rowCap : Nat}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel : checkStaticHfuelParametric true rowCap fuelEraseMin
      pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    {cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig}
    {view : IxVM.Refinement.View} {hashedBlobs refs : List ByteArray}
    {b₀ : _root_.Address} {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry}
    {Dep : _root_.Address → _root_.Address → Prop}
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) Pf vkBytesO keyO sysO TO ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
      IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
      (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
      SingleHopZkExtractConclusion Pf keyO sysO TO progA
        kA kV sysV TV idxV rowCap
        (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgramWithIxvmKeyPure_ast_pinned hprog,
   Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   outerCompact_zk_pinnedVk_extract_innerFails_core_withCap_fused_stream_fromExport_perChip_auto hΩ
     LO hret hacc hkO hdecO hsysO hTO hRootO hAggrKey
     hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
     hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
     (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV)
     (fun _ _ _ _ h => not_pcdCompiledLeafShardedTopoFails_of_not_fullFails hΩ h)⟩

/-- Dead-binder-free (drops `hWf`, `hStep`) `frontAutoCertified` sibling of
`CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip`. -/
theorem compiled_ixvm_outer_zk_pinnedVk_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key} {rowCap : Nat}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel : checkStaticHfuelParametric true rowCap fuelEraseMin
      pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    (hAggrKey : InnerAggrKeyBound _root_.MultiStark.aggregateProgram kA) :
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) Pf vkBytesO keyO sysO TO ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
      IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
      (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
      SingleHopZkExtractConclusion Pf keyO sysO TO _root_.MultiStark.aggregateProgram
        kA kV sysV TV idxV rowCap (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgram_ast_pinned, Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   outerCompact_zk_pinnedVk_extract_innerFails_core_withCap_fused_stream_fromExport_perChip_auto hΩ
     LO hret hacc hkO hdecO hsysO hTO hRootO hAggrKey
     hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
     hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
     (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV)
     (fun _ _ _ _ h => not_pcdCatalogVSetFails_of_not_fullFails_noDead hΩ h)⟩

/-- Dead-binder-free (drops `hWf`, `hStep`) `frontAutoCertified` sibling of
`CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip`. -/
theorem compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key} {rowCap : Nat}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel : checkStaticHfuelParametric true rowCap fuelEraseMin
      pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) Pf vkBytesO keyO sysO TO ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
      IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
      (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
      SingleHopZkExtractConclusion Pf keyO sysO TO progA
        kA kV sysV TV idxV rowCap (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgramWithIxvmKeyPure_ast_pinned hprog,
   Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   outerCompact_zk_pinnedVk_extract_innerFails_core_withCap_fused_stream_fromExport_perChip_auto hΩ
     LO hret hacc hkO hdecO hsysO hTO hRootO hAggrKey
     hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
     hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
     (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV)
     (fun _ _ _ _ h => not_pcdCatalogVSetFails_of_not_fullFails_noDead hΩ h)⟩

/-- Dead-binder-free (drops `hDLTrace`) `frontAutoCertified` sibling of
`CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_handwritten_aggr_dynamicLink_vset_e2e_withCap_fused_stream_fromExport_perChip`. -/
theorem compiled_ixvm_outer_zk_pinnedVk_extract_handwritten_aggr_dynamicLink_vset_e2e_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key} {rowCap : Nat}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel : checkStaticHfuelParametric true rowCap fuelEraseMin
      pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    {accepts : Ix.DynamicLink.TraceRelation}
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    (hAggrKey : InnerAggrKeyBound _root_.MultiStark.aggregateProgram kA) :
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) Pf vkBytesO keyO sysO TO ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
      IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
      (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
      SingleHopZkExtractConclusion Pf keyO sysO TO _root_.MultiStark.aggregateProgram
        kA kV sysV TV idxV rowCap (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgram_ast_pinned, Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   outerCompact_zk_pinnedVk_extract_innerFails_core_withCap_fused_stream_fromExport_perChip_auto hΩ
     LO hret hacc hkO hdecO hsysO hTO hRootO hAggrKey
     hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
     hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
     (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV)
     (fun _ _ _ _ h => not_pcdDynamicLinkVSetFails_of_not_fullFails_noDead hΩ h)⟩

/-- Dead-binder-free (drops `hDLTrace`) `frontAutoCertified` sibling of
`CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_dynamicLink_vset_e2e_withCap_fused_stream_fromExport_perChip`. -/
theorem compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_dynamicLink_vset_e2e_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key} {rowCap : Nat}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel : checkStaticHfuelParametric true rowCap fuelEraseMin
      pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    {accepts : Ix.DynamicLink.TraceRelation}
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) Pf vkBytesO keyO sysO TO ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
      IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
      (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
      SingleHopZkExtractConclusion Pf keyO sysO TO progA
        kA kV sysV TV idxV rowCap (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgramWithIxvmKeyPure_ast_pinned hprog,
   Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   outerCompact_zk_pinnedVk_extract_innerFails_core_withCap_fused_stream_fromExport_perChip_auto hΩ
     LO hret hacc hkO hdecO hsysO hTO hRootO hAggrKey
     hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
     hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
     (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV)
     (fun _ _ _ _ h => not_pcdDynamicLinkVSetFails_of_not_fullFails_noDead hΩ h)⟩

/-- Dead-binder-free (drops `hWf`, `hStep`) `frontAutoCertified` sibling of
`CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_handwritten_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip`. -/
theorem compiled_ixvm_outer_zk_pinnedVk_extract_handwritten_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key} {rowCap : Nat}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel : checkStaticHfuelParametric true rowCap fuelEraseMin
      pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidLinked : _root_.Address → (_root_.Address → Prop) →
      (Ix.DynamicLink.LinkedCircuitEntry → Prop) → _root_.Address → Prop}
    (hAggrKey : InnerAggrKeyBound _root_.MultiStark.aggregateProgram kA) :
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) Pf vkBytesO keyO sysO TO ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
      IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
      (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
      SingleHopZkExtractConclusion Pf keyO sysO TO _root_.MultiStark.aggregateProgram
        kA kV sysV TV idxV rowCap (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgram_ast_pinned, Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   outerCompact_zk_pinnedVk_extract_innerFails_core_withCap_fused_stream_fromExport_perChip_auto hΩ
     LO hret hacc hkO hdecO hsysO hTO hRootO hAggrKey
     hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
     hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
     (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV)
     (fun _ _ _ _ h => not_pcdLinkedCheckEnvVSetFails_of_not_fullFails_noDead hΩ h)⟩

/-- Dead-binder-free (drops `hWf`, `hStep`) `frontAutoCertified` sibling of
`CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip`. -/
theorem compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key} {rowCap : Nat}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel : checkStaticHfuelParametric true rowCap fuelEraseMin
      pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidLinked : _root_.Address → (_root_.Address → Prop) →
      (Ix.DynamicLink.LinkedCircuitEntry → Prop) → _root_.Address → Prop}
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) Pf vkBytesO keyO sysO TO ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
      IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
      (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
      SingleHopZkExtractConclusion Pf keyO sysO TO progA
        kA kV sysV TV idxV rowCap (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgramWithIxvmKeyPure_ast_pinned hprog,
   Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   outerCompact_zk_pinnedVk_extract_innerFails_core_withCap_fused_stream_fromExport_perChip_auto hΩ
     LO hret hacc hkO hdecO hsysO hTO hRootO hAggrKey
     hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
     hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
     (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV)
     (fun _ _ _ _ h => not_pcdLinkedCheckEnvVSetFails_of_not_fullFails_noDead hΩ h)⟩

/-- Live-pin (`rowCap = 2^39`) `frontAutoCertified` sibling for pinned-VK hiding (`--stark-zk`)
`OuterCompact` → handwritten aggregator → `TopoShardOrdered` sharded `CheckEnv`. -/
theorem compiled_ixvm_outer_zk_pinnedVk_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_pinned_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903) (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    {cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig}
    {view : IxVM.Refinement.View} {hashedBlobs refs : List ByteArray}
    {b₀ : _root_.Address} {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry}
    {Dep : _root_.Address → _root_.Address → Prop}
    (hAggrKey : InnerAggrKeyBound _root_.MultiStark.aggregateProgram kA) :
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) Pf vkBytesO keyO sysO TO ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
      IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
      (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
      SingleHopZkExtractConclusion Pf keyO sysO TO _root_.MultiStark.aggregateProgram
        kA kV sysV TV idxV (2 ^ 39)
        (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgram_ast_pinned, Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   outerCompact_zk_pinnedVk_extract_innerFails_core_pinned_fused_stream_fromExport_perChip_auto hΩ
     LO hret hacc hkO hdecO hsysO hTO hRootO hAggrKey
     hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
     hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
     (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV)
     (fun _ _ _ _ h => not_pcdCompiledLeafShardedTopoFails_of_not_fullFails hΩ h)⟩

/-- Live-pin (`rowCap = 2^39`) `frontAutoCertified` sibling for pinned-VK hiding (`--stark-zk`)
`OuterCompact` → `fixed_ixvm_aggr` → `TopoShardOrdered` sharded `CheckEnv`. -/
theorem compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_pinned_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903) (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    {cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig}
    {view : IxVM.Refinement.View} {hashedBlobs refs : List ByteArray}
    {b₀ : _root_.Address} {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry}
    {Dep : _root_.Address → _root_.Address → Prop}
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) Pf vkBytesO keyO sysO TO ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
      IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
      (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
      SingleHopZkExtractConclusion Pf keyO sysO TO progA
        kA kV sysV TV idxV (2 ^ 39)
        (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgramWithIxvmKeyPure_ast_pinned hprog,
   Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   outerCompact_zk_pinnedVk_extract_innerFails_core_pinned_fused_stream_fromExport_perChip_auto hΩ
     LO hret hacc hkO hdecO hsysO hTO hRootO hAggrKey
     hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
     hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
     (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV)
     (fun _ _ _ _ h => not_pcdCompiledLeafShardedTopoFails_of_not_fullFails hΩ h)⟩

/-- Live-pin (`rowCap = 2^39`) `frontAutoCertified` sibling for pinned-VK hiding (`--stark-zk`)
`OuterCompact` → `fixed_ixvm_aggr` → `VSet.{u}` `no-False`. -/
theorem compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_vset_no_False_e2e_pinned_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903) (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) Pf vkBytesO keyO sysO TO ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
      IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
      (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
      SingleHopZkExtractConclusion Pf keyO sysO TO progA
        kA kV sysV TV idxV (2 ^ 39) (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgramWithIxvmKeyPure_ast_pinned hprog,
   Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   outerCompact_zk_pinnedVk_extract_innerFails_core_pinned_fused_stream_fromExport_perChip_auto hΩ
     LO hret hacc hkO hdecO hsysO hTO hRootO hAggrKey
     hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
     hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
     (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) (fun _ _ _ _ h => h)⟩

/-- Live-pin (`rowCap = 2^39`) dead-binder-free (drops `hWf`, `hStep`) `frontAutoCertified` sibling
for pinned-VK hiding (`--stark-zk`) `OuterCompact` → `fixed_ixvm_aggr` → Shape-16 `Catalog`. -/
theorem compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_catalog_vset_e2e_pinned_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903) (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) Pf vkBytesO keyO sysO TO ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
      IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
      (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
      SingleHopZkExtractConclusion Pf keyO sysO TO progA
        kA kV sysV TV idxV (2 ^ 39) (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgramWithIxvmKeyPure_ast_pinned hprog,
   Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   outerCompact_zk_pinnedVk_extract_innerFails_core_pinned_fused_stream_fromExport_perChip_auto hΩ
     LO hret hacc hkO hdecO hsysO hTO hRootO hAggrKey
     hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
     hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
     (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV)
     (fun _ _ _ _ h => not_pcdCatalogVSetFails_of_not_fullFails_noDead hΩ h)⟩

/-! ## Section 6: Multi-Hop (`m + 1`, `1`-Hop, `4`-Hop, & `8`-Hop) `CompressWrap`/`FixedHop` Dead-Binder-Free `_auto` Siblings -/

/-- `frontAutoCertified` sibling of
`CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_handwritten_aggr_vset_no_False_e2e_withCap_fused_stream_fromExport_perChip`. -/
theorem compiled_ixvm_shipped_multihop_extract_handwritten_aggr_vset_no_False_e2e_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key} {rowCap : Nat}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel : checkStaticHfuelParametric true rowCap fuelEraseMin
      pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    (hAggrKey : InnerAggrKeyBound _root_.MultiStark.aggregateProgram kA)
    {m : ℕ} (hops : Fin (m + 1) → ShippedNarrowHop) (pins : Fin m → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins _root_.MultiStark.aggregateProgram
      kA kV sysV TV idxV rowCap (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgram_ast_pinned, Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   shipped_multihop_extract_innerFails_core_withCap_fused_stream_fromExport_perChip_auto hΩ hops pins
     (progA := _root_.MultiStark.aggregateProgram) (kA := kA) hAggrKey hHopsPins
     hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
     hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
     (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) (fun _ _ _ _ h => h)⟩

/-- `frontAutoCertified` sibling of
`CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_vset_no_False_e2e_withCap_fused_stream_fromExport_perChip`. -/
theorem compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_vset_no_False_e2e_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key} {rowCap : Nat}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel : checkStaticHfuelParametric true rowCap fuelEraseMin
      pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    {m : ℕ} (hops : Fin (m + 1) → ShippedNarrowHop) (pins : Fin m → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins progA
      kA kV sysV TV idxV rowCap (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgramWithIxvmKeyPure_ast_pinned hprog,
   Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   shipped_multihop_extract_innerFails_core_withCap_fused_stream_fromExport_perChip_auto hΩ hops pins
     (progA := progA) (kA := kA) hAggrKey hHopsPins
     hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
     hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
     (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) (fun _ _ _ _ h => h)⟩

/-- `frontAutoCertified` sibling of
`CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip`. -/
theorem compiled_ixvm_shipped_multihop_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key} {rowCap : Nat}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel : checkStaticHfuelParametric true rowCap fuelEraseMin
      pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig}
    {view : IxVM.Refinement.View} {hashedBlobs refs : List ByteArray}
    {b₀ : _root_.Address} {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry}
    {Dep : _root_.Address → _root_.Address → Prop}
    (hAggrKey : InnerAggrKeyBound _root_.MultiStark.aggregateProgram kA)
    {m : ℕ} (hops : Fin (m + 1) → ShippedNarrowHop) (pins : Fin m → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins _root_.MultiStark.aggregateProgram
      kA kV sysV TV idxV rowCap
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgram_ast_pinned, Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   shipped_multihop_extract_innerFails_core_withCap_fused_stream_fromExport_perChip_auto hΩ hops pins
     (progA := _root_.MultiStark.aggregateProgram) (kA := kA) hAggrKey hHopsPins
     hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
     hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
     (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV)
     (fun _ _ _ _ h => not_pcdCompiledLeafShardedTopoFails_of_not_fullFails hΩ h)⟩

/-- `frontAutoCertified` sibling of
`CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip`. -/
theorem compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key} {rowCap : Nat}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel : checkStaticHfuelParametric true rowCap fuelEraseMin
      pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig}
    {view : IxVM.Refinement.View} {hashedBlobs refs : List ByteArray}
    {b₀ : _root_.Address} {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry}
    {Dep : _root_.Address → _root_.Address → Prop}
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    {m : ℕ} (hops : Fin (m + 1) → ShippedNarrowHop) (pins : Fin m → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins progA
      kA kV sysV TV idxV rowCap
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgramWithIxvmKeyPure_ast_pinned hprog,
   Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   shipped_multihop_extract_innerFails_core_withCap_fused_stream_fromExport_perChip_auto hΩ hops pins
     (progA := progA) (kA := kA) hAggrKey hHopsPins
     hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
     hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
     (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV)
     (fun _ _ _ _ h => not_pcdCompiledLeafShardedTopoFails_of_not_fullFails hΩ h)⟩

/-- Dead-binder-free (drops `hWf`, `hStep`) `frontAutoCertified` sibling of
`CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip`. -/
theorem compiled_ixvm_shipped_multihop_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key} {rowCap : Nat}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel : checkStaticHfuelParametric true rowCap fuelEraseMin
      pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    (hAggrKey : InnerAggrKeyBound _root_.MultiStark.aggregateProgram kA)
    {m : ℕ} (hops : Fin (m + 1) → ShippedNarrowHop) (pins : Fin m → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins _root_.MultiStark.aggregateProgram
      kA kV sysV TV idxV rowCap (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgram_ast_pinned, Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   shipped_multihop_extract_innerFails_core_withCap_fused_stream_fromExport_perChip_auto hΩ hops pins
     (progA := _root_.MultiStark.aggregateProgram) (kA := kA) hAggrKey hHopsPins
     hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
     hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
     (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV)
     (fun _ _ _ _ h => not_pcdCatalogVSetFails_of_not_fullFails_noDead hΩ h)⟩

/-- Dead-binder-free (drops `hWf`, `hStep`) `frontAutoCertified` sibling of
`CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip`. -/
theorem compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key} {rowCap : Nat}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel : checkStaticHfuelParametric true rowCap fuelEraseMin
      pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    {m : ℕ} (hops : Fin (m + 1) → ShippedNarrowHop) (pins : Fin m → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins progA
      kA kV sysV TV idxV rowCap (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgramWithIxvmKeyPure_ast_pinned hprog,
   Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   shipped_multihop_extract_innerFails_core_withCap_fused_stream_fromExport_perChip_auto hΩ hops pins
     (progA := progA) (kA := kA) hAggrKey hHopsPins
     hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
     hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
     (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV)
     (fun _ _ _ _ h => not_pcdCatalogVSetFails_of_not_fullFails_noDead hΩ h)⟩

/-- Dead-binder-free (drops `hDLTrace`) `frontAutoCertified` sibling of
`CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_handwritten_aggr_dynamicLink_vset_e2e_withCap_fused_stream_fromExport_perChip`. -/
theorem compiled_ixvm_shipped_multihop_extract_handwritten_aggr_dynamicLink_vset_e2e_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key} {rowCap : Nat}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel : checkStaticHfuelParametric true rowCap fuelEraseMin
      pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {accepts : Ix.DynamicLink.TraceRelation}
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    (hAggrKey : InnerAggrKeyBound _root_.MultiStark.aggregateProgram kA)
    {m : ℕ} (hops : Fin (m + 1) → ShippedNarrowHop) (pins : Fin m → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins _root_.MultiStark.aggregateProgram
      kA kV sysV TV idxV rowCap (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgram_ast_pinned, Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   shipped_multihop_extract_innerFails_core_withCap_fused_stream_fromExport_perChip_auto hΩ hops pins
     (progA := _root_.MultiStark.aggregateProgram) (kA := kA) hAggrKey hHopsPins
     hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
     hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
     (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV)
     (fun _ _ _ _ h => not_pcdDynamicLinkVSetFails_of_not_fullFails_noDead hΩ h)⟩

/-- Dead-binder-free (drops `hDLTrace`) `frontAutoCertified` sibling of
`CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_dynamicLink_vset_e2e_withCap_fused_stream_fromExport_perChip`. -/
theorem compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_dynamicLink_vset_e2e_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key} {rowCap : Nat}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel : checkStaticHfuelParametric true rowCap fuelEraseMin
      pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {accepts : Ix.DynamicLink.TraceRelation}
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    {m : ℕ} (hops : Fin (m + 1) → ShippedNarrowHop) (pins : Fin m → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins progA
      kA kV sysV TV idxV rowCap (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgramWithIxvmKeyPure_ast_pinned hprog,
   Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   shipped_multihop_extract_innerFails_core_withCap_fused_stream_fromExport_perChip_auto hΩ hops pins
     (progA := progA) (kA := kA) hAggrKey hHopsPins
     hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
     hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
     (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV)
     (fun _ _ _ _ h => not_pcdDynamicLinkVSetFails_of_not_fullFails_noDead hΩ h)⟩

/-- Dead-binder-free (drops `hWf`, `hStep`) `frontAutoCertified` sibling of
`CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_handwritten_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip`. -/
theorem compiled_ixvm_shipped_multihop_extract_handwritten_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key} {rowCap : Nat}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel : checkStaticHfuelParametric true rowCap fuelEraseMin
      pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidLinked : _root_.Address → (_root_.Address → Prop) →
      (Ix.DynamicLink.LinkedCircuitEntry → Prop) → _root_.Address → Prop}
    (hAggrKey : InnerAggrKeyBound _root_.MultiStark.aggregateProgram kA)
    {m : ℕ} (hops : Fin (m + 1) → ShippedNarrowHop) (pins : Fin m → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins _root_.MultiStark.aggregateProgram
      kA kV sysV TV idxV rowCap (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgram_ast_pinned, Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   shipped_multihop_extract_innerFails_core_withCap_fused_stream_fromExport_perChip_auto hΩ hops pins
     (progA := _root_.MultiStark.aggregateProgram) (kA := kA) hAggrKey hHopsPins
     hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
     hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
     (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV)
     (fun _ _ _ _ h => not_pcdLinkedCheckEnvVSetFails_of_not_fullFails_noDead hΩ h)⟩

/-- Dead-binder-free (drops `hWf`, `hStep`) `frontAutoCertified` sibling of
`CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip`. -/
theorem compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key} {rowCap : Nat}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel : checkStaticHfuelParametric true rowCap fuelEraseMin
      pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidLinked : _root_.Address → (_root_.Address → Prop) →
      (Ix.DynamicLink.LinkedCircuitEntry → Prop) → _root_.Address → Prop}
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    {m : ℕ} (hops : Fin (m + 1) → ShippedNarrowHop) (pins : Fin m → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins progA
      kA kV sysV TV idxV rowCap (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgramWithIxvmKeyPure_ast_pinned hprog,
   Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   shipped_multihop_extract_innerFails_core_withCap_fused_stream_fromExport_perChip_auto hΩ hops pins
     (progA := progA) (kA := kA) hAggrKey hHopsPins
     hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
     hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
     (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV)
     (fun _ _ _ _ h => not_pcdLinkedCheckEnvVSetFails_of_not_fullFails_noDead hΩ h)⟩

/-- `1`-hop (`Fin 1` / `Fin 0`) `frontAutoCertified` sibling for shipped per-chip handwritten aggregator
→ `VSet.{u}` `no-False`. -/
theorem compiled_ixvm_shipped_1hop_extract_handwritten_aggr_vset_no_False_e2e_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key} {rowCap : Nat}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel : checkStaticHfuelParametric true rowCap fuelEraseMin
      pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    (hAggrKey : InnerAggrKeyBound _root_.MultiStark.aggregateProgram kA)
    (hops : Fin 1 → ShippedNarrowHop) (pins : Fin 0 → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins _root_.MultiStark.aggregateProgram
      kA kV sysV TV idxV rowCap (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) :=
  compiled_ixvm_shipped_multihop_extract_handwritten_aggr_vset_no_False_e2e_withCap_fused_stream_fromExport_perChip_auto hΩ
    hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
    hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel hAggrKey hops pins hHopsPins

/-- `1`-hop (`Fin 1` / `Fin 0`) `frontAutoCertified` sibling for shipped per-chip `fixed_ixvm_aggr`
→ `VSet.{u}` `no-False`. -/
theorem compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_vset_no_False_e2e_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key} {rowCap : Nat}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel : checkStaticHfuelParametric true rowCap fuelEraseMin
      pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hops : Fin 1 → ShippedNarrowHop) (pins : Fin 0 → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins progA
      kA kV sysV TV idxV rowCap (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) :=
  compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_vset_no_False_e2e_withCap_fused_stream_fromExport_perChip_auto hΩ
    hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
    hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel hprog hAggrKey hops pins hHopsPins

/-- `1`-hop (`Fin 1` / `Fin 0`) `frontAutoCertified` sibling for shipped per-chip handwritten aggregator
→ `TopoShardOrdered` sharded `CheckEnv`. -/
theorem compiled_ixvm_shipped_1hop_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key} {rowCap : Nat}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel : checkStaticHfuelParametric true rowCap fuelEraseMin
      pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig}
    {view : IxVM.Refinement.View} {hashedBlobs refs : List ByteArray}
    {b₀ : _root_.Address} {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry}
    {Dep : _root_.Address → _root_.Address → Prop}
    (hAggrKey : InnerAggrKeyBound _root_.MultiStark.aggregateProgram kA)
    (hops : Fin 1 → ShippedNarrowHop) (pins : Fin 0 → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins _root_.MultiStark.aggregateProgram
      kA kV sysV TV idxV rowCap
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  compiled_ixvm_shipped_multihop_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip_auto hΩ
    hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
    hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel hAggrKey hops pins hHopsPins

/-- `1`-hop (`Fin 1` / `Fin 0`) `frontAutoCertified` sibling for shipped per-chip `fixed_ixvm_aggr`
→ `TopoShardOrdered` sharded `CheckEnv`. -/
theorem compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key} {rowCap : Nat}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel : checkStaticHfuelParametric true rowCap fuelEraseMin
      pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig}
    {view : IxVM.Refinement.View} {hashedBlobs refs : List ByteArray}
    {b₀ : _root_.Address} {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry}
    {Dep : _root_.Address → _root_.Address → Prop}
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hops : Fin 1 → ShippedNarrowHop) (pins : Fin 0 → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins progA
      kA kV sysV TV idxV rowCap
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip_auto hΩ
    hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
    hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel hprog hAggrKey hops pins hHopsPins

/-- `4`-hop (`compactFourHops = 4`) `frontAutoCertified` sibling for shipped per-chip handwritten
aggregator → `VSet.{u}` `no-False`. -/
theorem compiled_ixvm_shipped_4hop_extract_handwritten_aggr_vset_no_False_e2e_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key} {rowCap : Nat}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel : checkStaticHfuelParametric true rowCap fuelEraseMin
      pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    (hAggrKey : InnerAggrKeyBound _root_.MultiStark.aggregateProgram kA)
    (hops : Fin compactFourHops → ShippedNarrowHop) (pins : Fin 3 → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins _root_.MultiStark.aggregateProgram
      kA kV sysV TV idxV rowCap (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) :=
  compiled_ixvm_shipped_multihop_extract_handwritten_aggr_vset_no_False_e2e_withCap_fused_stream_fromExport_perChip_auto hΩ
    hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
    hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel hAggrKey hops pins hHopsPins

/-- `4`-hop (`compactFourHops = 4`) `frontAutoCertified` sibling for shipped per-chip
`fixed_ixvm_aggr` → `VSet.{u}` `no-False`. -/
theorem compiled_ixvm_shipped_4hop_extract_fixed_ixvm_aggr_vset_no_False_e2e_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key} {rowCap : Nat}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel : checkStaticHfuelParametric true rowCap fuelEraseMin
      pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hops : Fin compactFourHops → ShippedNarrowHop) (pins : Fin 3 → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins progA
      kA kV sysV TV idxV rowCap (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) :=
  compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_vset_no_False_e2e_withCap_fused_stream_fromExport_perChip_auto hΩ
    hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
    hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel hprog hAggrKey hops pins hHopsPins

/-- `4`-hop (`compactFourHops = 4`) `frontAutoCertified` sibling for shipped per-chip handwritten
aggregator → `TopoShardOrdered` sharded `CheckEnv`. -/
theorem compiled_ixvm_shipped_4hop_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key} {rowCap : Nat}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel : checkStaticHfuelParametric true rowCap fuelEraseMin
      pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig}
    {view : IxVM.Refinement.View} {hashedBlobs refs : List ByteArray}
    {b₀ : _root_.Address} {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry}
    {Dep : _root_.Address → _root_.Address → Prop}
    (hAggrKey : InnerAggrKeyBound _root_.MultiStark.aggregateProgram kA)
    (hops : Fin compactFourHops → ShippedNarrowHop) (pins : Fin 3 → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins _root_.MultiStark.aggregateProgram
      kA kV sysV TV idxV rowCap
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  compiled_ixvm_shipped_multihop_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip_auto hΩ
    hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
    hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel hAggrKey hops pins hHopsPins

/-- `4`-hop (`compactFourHops = 4`) `frontAutoCertified` sibling for shipped per-chip
`fixed_ixvm_aggr` → `TopoShardOrdered` sharded `CheckEnv`. -/
theorem compiled_ixvm_shipped_4hop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key} {rowCap : Nat}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel : checkStaticHfuelParametric true rowCap fuelEraseMin
      pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig}
    {view : IxVM.Refinement.View} {hashedBlobs refs : List ByteArray}
    {b₀ : _root_.Address} {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry}
    {Dep : _root_.Address → _root_.Address → Prop}
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hops : Fin compactFourHops → ShippedNarrowHop) (pins : Fin 3 → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins progA
      kA kV sysV TV idxV rowCap
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip_auto hΩ
    hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
    hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel hprog hAggrKey hops pins hHopsPins

/-- `8`-hop (`maxAiurHops = 8`) `frontAutoCertified` sibling for shipped per-chip handwritten
aggregator → `VSet.{u}` `no-False`. -/
theorem compiled_ixvm_shipped_8hop_extract_handwritten_aggr_vset_no_False_e2e_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key} {rowCap : Nat}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel : checkStaticHfuelParametric true rowCap fuelEraseMin
      pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    (hAggrKey : InnerAggrKeyBound _root_.MultiStark.aggregateProgram kA)
    (hops : Fin maxAiurHops → ShippedNarrowHop) (pins : Fin 7 → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins _root_.MultiStark.aggregateProgram
      kA kV sysV TV idxV rowCap (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) :=
  compiled_ixvm_shipped_multihop_extract_handwritten_aggr_vset_no_False_e2e_withCap_fused_stream_fromExport_perChip_auto hΩ
    hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
    hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel hAggrKey hops pins hHopsPins

/-- `8`-hop (`maxAiurHops = 8`) `frontAutoCertified` sibling for shipped per-chip `fixed_ixvm_aggr`
→ `VSet.{u}` `no-False`. -/
theorem compiled_ixvm_shipped_8hop_extract_fixed_ixvm_aggr_vset_no_False_e2e_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key} {rowCap : Nat}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel : checkStaticHfuelParametric true rowCap fuelEraseMin
      pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hops : Fin maxAiurHops → ShippedNarrowHop) (pins : Fin 7 → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins progA
      kA kV sysV TV idxV rowCap (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) :=
  compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_vset_no_False_e2e_withCap_fused_stream_fromExport_perChip_auto hΩ
    hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
    hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel hprog hAggrKey hops pins hHopsPins

/-- `8`-hop (`maxAiurHops = 8`) `frontAutoCertified` sibling for shipped per-chip handwritten
aggregator → `TopoShardOrdered` sharded `CheckEnv`. -/
theorem compiled_ixvm_shipped_8hop_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key} {rowCap : Nat}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel : checkStaticHfuelParametric true rowCap fuelEraseMin
      pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig}
    {view : IxVM.Refinement.View} {hashedBlobs refs : List ByteArray}
    {b₀ : _root_.Address} {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry}
    {Dep : _root_.Address → _root_.Address → Prop}
    (hAggrKey : InnerAggrKeyBound _root_.MultiStark.aggregateProgram kA)
    (hops : Fin maxAiurHops → ShippedNarrowHop) (pins : Fin 7 → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins _root_.MultiStark.aggregateProgram
      kA kV sysV TV idxV rowCap
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  compiled_ixvm_shipped_multihop_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip_auto hΩ
    hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
    hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel hAggrKey hops pins hHopsPins

/-- `8`-hop (`maxAiurHops = 8`) `frontAutoCertified` sibling for shipped per-chip `fixed_ixvm_aggr`
→ `TopoShardOrdered` sharded `CheckEnv`. -/
theorem compiled_ixvm_shipped_8hop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key} {rowCap : Nat}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap : IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel : checkStaticHfuelParametric true rowCap fuelEraseMin
      pcV.cert.compiled.inlined.program.functions.length pcV.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig}
    {view : IxVM.Refinement.View} {hashedBlobs refs : List ByteArray}
    {b₀ : _root_.Address} {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry}
    {Dep : _root_.Address → _root_.Address → Prop}
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hops : Fin maxAiurHops → ShippedNarrowHop) (pins : Fin 7 → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins progA
      kA kV sysV TV idxV rowCap
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip_auto hΩ
    hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked hClock
    hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel hprog hAggrKey hops pins hHopsPins

/-- Live-pin (`rowCap = 2^39`) `frontAutoCertified` sibling for arbitrary-`(m + 1)`-hop
`CompressWrap`/`FixedHop` → handwritten aggregator → `TopoShardOrdered` sharded `CheckEnv`. -/
theorem compiled_ixvm_shipped_multihop_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_pinned_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903) (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    {cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig}
    {view : IxVM.Refinement.View} {hashedBlobs refs : List ByteArray}
    {b₀ : _root_.Address} {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry}
    {Dep : _root_.Address → _root_.Address → Prop}
    (hAggrKey : InnerAggrKeyBound _root_.MultiStark.aggregateProgram kA)
    {m : ℕ} (hops : Fin (m + 1) → ShippedNarrowHop) (pins : Fin m → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins _root_.MultiStark.aggregateProgram
      kA kV sysV TV idxV (2 ^ 39)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgram_ast_pinned, Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   shipped_multihop_extract_innerFails_core_pinned_fused_stream_fromExport_perChip_auto hΩ hops pins
     (progA := _root_.MultiStark.aggregateProgram) (kA := kA) hAggrKey hHopsPins
     hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
     hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
     (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV)
     (fun _ _ _ _ h => not_pcdCompiledLeafShardedTopoFails_of_not_fullFails hΩ h)⟩

/-- Live-pin (`rowCap = 2^39`) `frontAutoCertified` sibling for arbitrary-`(m + 1)`-hop
`CompressWrap`/`FixedHop` → `fixed_ixvm_aggr` → `TopoShardOrdered` sharded `CheckEnv`. -/
theorem compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_pinned_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903) (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    {cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig}
    {view : IxVM.Refinement.View} {hashedBlobs refs : List ByteArray}
    {b₀ : _root_.Address} {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry}
    {Dep : _root_.Address → _root_.Address → Prop}
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    {m : ℕ} (hops : Fin (m + 1) → ShippedNarrowHop) (pins : Fin m → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins progA
      kA kV sysV TV idxV (2 ^ 39)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgramWithIxvmKeyPure_ast_pinned hprog,
   Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   shipped_multihop_extract_innerFails_core_pinned_fused_stream_fromExport_perChip_auto hΩ hops pins
     (progA := progA) (kA := kA) hAggrKey hHopsPins
     hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
     hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
     (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV)
     (fun _ _ _ _ h => not_pcdCompiledLeafShardedTopoFails_of_not_fullFails hΩ h)⟩

/-- Live-pin (`rowCap = 2^39`) `frontAutoCertified` sibling for arbitrary-`(m + 1)`-hop
`CompressWrap`/`FixedHop` → `fixed_ixvm_aggr` → `VSet.{u}` `no-False`. -/
theorem compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_vset_no_False_e2e_pinned_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903) (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    {m : ℕ} (hops : Fin (m + 1) → ShippedNarrowHop) (pins : Fin m → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins progA
      kA kV sysV TV idxV (2 ^ 39) (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgramWithIxvmKeyPure_ast_pinned hprog,
   Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   shipped_multihop_extract_innerFails_core_pinned_fused_stream_fromExport_perChip_auto hΩ hops pins
     (progA := progA) (kA := kA) hAggrKey hHopsPins
     hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
     hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
     (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) (fun _ _ _ _ h => h)⟩

/-- Live-pin (`rowCap = 2^39`) dead-binder-free (drops `hWf`, `hStep`) `frontAutoCertified` sibling
for arbitrary-`(m + 1)`-hop `CompressWrap`/`FixedHop` → `fixed_ixvm_aggr` → Shape-16 `Catalog`. -/
theorem compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_catalog_vset_e2e_pinned_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903) (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    {m : ℕ} (hops : Fin (m + 1) → ShippedNarrowHop) (pins : Fin m → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins progA
      kA kV sysV TV idxV (2 ^ 39) (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  ⟨Ix.Cert.Aggr.aggregateProgramWithIxvmKeyPure_ast_pinned hprog,
   Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
   shipped_multihop_extract_innerFails_core_pinned_fused_stream_fromExport_perChip_auto hΩ hops pins
     (progA := progA) (kA := kA) hAggrKey hHopsPins
     hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
     hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
     (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV)
     (fun _ _ _ _ h => not_pcdCatalogVSetFails_of_not_fullFails_noDead hΩ h)⟩

/-- Live-pin (`rowCap = 2^39`) `4`-hop `frontAutoCertified` sibling for handwritten aggregator
→ `TopoShardOrdered` sharded `CheckEnv`. -/
theorem compiled_ixvm_shipped_4hop_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_pinned_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903) (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    {cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig}
    {view : IxVM.Refinement.View} {hashedBlobs refs : List ByteArray}
    {b₀ : _root_.Address} {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry}
    {Dep : _root_.Address → _root_.Address → Prop}
    (hAggrKey : InnerAggrKeyBound _root_.MultiStark.aggregateProgram kA)
    (hops : Fin compactFourHops → ShippedNarrowHop) (pins : Fin 3 → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins _root_.MultiStark.aggregateProgram
      kA kV sysV TV idxV (2 ^ 39)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  compiled_ixvm_shipped_multihop_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_pinned_fused_stream_fromExport_perChip_auto hΩ
    hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
    hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
    hAggrKey hops pins hHopsPins

/-- Live-pin (`rowCap = 2^39`) `4`-hop `frontAutoCertified` sibling for `fixed_ixvm_aggr`
→ `TopoShardOrdered` sharded `CheckEnv`. -/
theorem compiled_ixvm_shipped_4hop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_pinned_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903) (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    {cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig}
    {view : IxVM.Refinement.View} {hashedBlobs refs : List ByteArray}
    {b₀ : _root_.Address} {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry}
    {Dep : _root_.Address → _root_.Address → Prop}
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hops : Fin compactFourHops → ShippedNarrowHop) (pins : Fin 3 → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins progA
      kA kV sysV TV idxV (2 ^ 39)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_pinned_fused_stream_fromExport_perChip_auto hΩ
    hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
    hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
    hprog hAggrKey hops pins hHopsPins

/-- Live-pin (`rowCap = 2^39`) `4`-hop `frontAutoCertified` sibling for `fixed_ixvm_aggr`
→ `VSet.{u}` `no-False`. -/
theorem compiled_ixvm_shipped_4hop_extract_fixed_ixvm_aggr_vset_no_False_e2e_pinned_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903) (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hops : Fin compactFourHops → ShippedNarrowHop) (pins : Fin 3 → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins progA
      kA kV sysV TV idxV (2 ^ 39) (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) :=
  compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_vset_no_False_e2e_pinned_fused_stream_fromExport_perChip_auto hΩ
    hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
    hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
    hprog hAggrKey hops pins hHopsPins

/-- Live-pin (`rowCap = 2^39`) `8`-hop `frontAutoCertified` sibling for handwritten aggregator
→ `TopoShardOrdered` sharded `CheckEnv`. -/
theorem compiled_ixvm_shipped_8hop_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_pinned_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903) (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    {cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig}
    {view : IxVM.Refinement.View} {hashedBlobs refs : List ByteArray}
    {b₀ : _root_.Address} {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry}
    {Dep : _root_.Address → _root_.Address → Prop}
    (hAggrKey : InnerAggrKeyBound _root_.MultiStark.aggregateProgram kA)
    (hops : Fin maxAiurHops → ShippedNarrowHop) (pins : Fin 7 → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins _root_.MultiStark.aggregateProgram
      kA kV sysV TV idxV (2 ^ 39)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  compiled_ixvm_shipped_multihop_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_pinned_fused_stream_fromExport_perChip_auto hΩ
    hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
    hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
    hAggrKey hops pins hHopsPins

/-- Live-pin (`rowCap = 2^39`) `8`-hop `frontAutoCertified` sibling for `fixed_ixvm_aggr`
→ `TopoShardOrdered` sharded `CheckEnv`. -/
theorem compiled_ixvm_shipped_8hop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_pinned_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903) (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    {cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig}
    {view : IxVM.Refinement.View} {hashedBlobs refs : List ByteArray}
    {b₀ : _root_.Address} {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry}
    {Dep : _root_.Address → _root_.Address → Prop}
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hops : Fin maxAiurHops → ShippedNarrowHop) (pins : Fin 7 → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins progA
      kA kV sysV TV idxV (2 ^ 39)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_pinned_fused_stream_fromExport_perChip_auto hΩ
    hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
    hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
    hprog hAggrKey hops pins hHopsPins

/-- Live-pin (`rowCap = 2^39`) `8`-hop `frontAutoCertified` sibling for `fixed_ixvm_aggr`
→ `VSet.{u}` `no-False`. -/
theorem compiled_ixvm_shipped_8hop_extract_fixed_ixvm_aggr_vset_no_False_e2e_pinned_fused_stream_fromExport_perChip_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {kA : Key}
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903) (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    {progA : Aiur.Modules.Program Fp}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hops : Fin maxAiurHops → ShippedNarrowHop) (pins : Fin 7 → OuterHopPin)
    (hHopsPins : ShippedHopsBindPins kA hops pins) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopExtractConclusion hops pins progA
      kA kV sysV TV idxV (2 ^ 39) (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) :=
  compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_vset_no_False_e2e_pinned_fused_stream_fromExport_perChip_auto hΩ
    hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
    hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
    hprog hAggrKey hops pins hHopsPins

/-! ## Section 7: Mechanical Axiom Audit Fences -/

section AxiomAuditFences

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtractAuto.s6Pinned_matches_manifest' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms s6Pinned_matches_manifest

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtractAuto.s6Pinned_hClock' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms s6Pinned_hClock

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtractAuto.s6Pinned_hDepthCap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms s6Pinned_hDepthCap

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtractAuto.s6Pinned_hHfuel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms s6Pinned_hHfuel

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtractAuto.not_pcdCatalogVSetFails_of_not_fullFails_noDead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_pcdCatalogVSetFails_of_not_fullFails_noDead

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtractAuto.not_pcdDynamicLinkVSetFails_of_not_fullFails_noDead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_pcdDynamicLinkVSetFails_of_not_fullFails_noDead

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtractAuto.not_pcdLinkedCheckEnvVSetFails_of_not_fullFails_noDead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_pcdLinkedCheckEnvVSetFails_of_not_fullFails_noDead

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtractAuto.compiled_ixvm_leaf_sound_driver_pinned_fused_stream_fromExport_perChip_auto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_leaf_sound_driver_pinned_fused_stream_fromExport_perChip_auto

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtractAuto.compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_pinned_fused_stream_fromExport_perChip_auto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_pinned_fused_stream_fromExport_perChip_auto

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtractAuto.compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_pinned_fused_stream_fromExport_perChip_auto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_pinned_fused_stream_fromExport_perChip_auto

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtractAuto.compiled_ixvm_outer_compact_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_pinned_fused_stream_fromExport_perChip_auto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_compact_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_pinned_fused_stream_fromExport_perChip_auto

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtractAuto.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_pinned_fused_stream_fromExport_perChip_auto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_pinned_fused_stream_fromExport_perChip_auto

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtractAuto.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_catalog_vset_e2e_pinned_fused_stream_fromExport_perChip_auto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_catalog_vset_e2e_pinned_fused_stream_fromExport_perChip_auto

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtractAuto.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_dynamicLink_vset_e2e_withCap_fused_stream_fromExport_perChip_auto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_dynamicLink_vset_e2e_withCap_fused_stream_fromExport_perChip_auto

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtractAuto.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip_auto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip_auto

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtractAuto.compiled_ixvm_outer_zk_pinnedVk_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_pinned_fused_stream_fromExport_perChip_auto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_pinnedVk_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_pinned_fused_stream_fromExport_perChip_auto

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtractAuto.compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_pinned_fused_stream_fromExport_perChip_auto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_pinned_fused_stream_fromExport_perChip_auto

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtractAuto.compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_catalog_vset_e2e_pinned_fused_stream_fromExport_perChip_auto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_catalog_vset_e2e_pinned_fused_stream_fromExport_perChip_auto

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtractAuto.compiled_ixvm_shipped_multihop_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_pinned_fused_stream_fromExport_perChip_auto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shipped_multihop_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_pinned_fused_stream_fromExport_perChip_auto

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtractAuto.compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_pinned_fused_stream_fromExport_perChip_auto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_pinned_fused_stream_fromExport_perChip_auto

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtractAuto.compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_catalog_vset_e2e_pinned_fused_stream_fromExport_perChip_auto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_catalog_vset_e2e_pinned_fused_stream_fromExport_perChip_auto

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtractAuto.compiled_ixvm_shipped_4hop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_pinned_fused_stream_fromExport_perChip_auto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shipped_4hop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_pinned_fused_stream_fromExport_perChip_auto

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtractAuto.compiled_ixvm_shipped_4hop_extract_fixed_ixvm_aggr_vset_no_False_e2e_pinned_fused_stream_fromExport_perChip_auto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shipped_4hop_extract_fixed_ixvm_aggr_vset_no_False_e2e_pinned_fused_stream_fromExport_perChip_auto

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtractAuto.compiled_ixvm_shipped_8hop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_pinned_fused_stream_fromExport_perChip_auto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shipped_8hop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_pinned_fused_stream_fromExport_perChip_auto

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterExtractAuto.compiled_ixvm_shipped_8hop_extract_fixed_ixvm_aggr_vset_no_False_e2e_pinned_fused_stream_fromExport_perChip_auto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shipped_8hop_extract_fixed_ixvm_aggr_vset_no_False_e2e_pinned_fused_stream_fromExport_perChip_auto

end AxiomAuditFences

end Refine.EndToEnd.CompiledIxVMOuterExtractAuto
