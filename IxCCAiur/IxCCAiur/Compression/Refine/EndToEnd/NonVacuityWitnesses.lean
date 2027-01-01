import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMFixedLegacy
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMLegacyLink
import IxCCAiur.Compression.Refine.Aggr.FixedVerifiedNode
import IxCCAiur.Compression.Refine.Aggr.FixedChildBridge
import IxCCAiur.Compression.Refine.Aggr.FixedTraversal
import IxCCAiur.Compression.Refine.Aggr.FixedTraversalRooted
import IxCCAiur.Compression.Refine.Aggr.FixedDynamicBridge
import IxCCAiur.Compression.Refine.Aggr.FixedTraversalControls
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMFixedAggrE2E
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMFixedAggrRootedE2E
import IxCCAiur.Compression.Refine.EndToEnd.StreamDriverFixedE2E
import IxCCAiur.Compression.Refine.EndToEnd.StreamDriverFixedRootedE2E
import IxCCAiur.Compression.Refine.EndToEnd.ShippedLinkGate
import IxCCAiur.Compression.Refine.EndToEnd.ShippedLinkGateSound
import IxCCAiur.Compression.Refine.EndToEnd.FrontendLinkGate
import IxCCAiur.Compression.Refine.EndToEnd.FrontendBindingsSound
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMRecursiveBounds
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMGuarded
import IxCCAiur.Compression.Refine.Aggr.FixedRangeTree
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMFixedGate

import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMAggrExecution
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMRecursiveChoice
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMAggrLocal
import IxCCAiur.Compression.Refine.EndToEnd.StreamDriverChecked
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterAggrExtract
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMRecursiveDecode
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVM128
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMAggrE2E
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterE2E
import IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowRefines
import IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowCompressWrapRefines
import IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowFixedHopRefines
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMQrom
import IxCCAiur.Compression.Refine.EndToEnd.FrontendOuterE2E
import IxCCAiur.Compression.Refine.EndToEnd.ConstructiveMultiHopE2E
import IxCCAiur.Compression.Refine.EndToEnd.FrontendTiling2E2E
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMDlcOuterE2E
import IxCCAiur.Compression.Refine.EndToEnd.FrontendMultiHopE2E
import IxCCAiur.Compression.Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterQrom
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMFullQrom
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMDlcWitness
import IxCCAiur.Compression.Refine.EndToEnd.CompressWrapMultiHopE2E
import IxCCAiur.Compression.Refine.EndToEnd.ShippedCompressWrapMultiHopE2E
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMShippedOuterQrom
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterExtract
import IxCCAiur.Compression.WireBridge.Row11BufferBound
import IxCCAiur.Frontend.CompiledEndToEnd
import IxCCAiur.PartitionCoherence
import IxCCAiur.IxVMCert
import IxCCAiur.ConcreteArtifactWitness
import IxCCAiur.CertifiedBindings23Concrete
import IxCCAiur.BidirectionalClaim
import Ix.Cert.MultiStark.OuterCompiledSound
import Ix.Cert.MultiStark.BatchLogDeg23
import Ix.Cert.ProgramBridge.OuterTiling2Sound
import Ix.Cert.Aggr.MultiStarkAggrPcd
import Ix.Cert.Aggr.AggregationV7Sound
import Ix.Cert.MultiStark.V7PureVerifierSound
import Ix.HostAdmission.VerifyHostSound
import Ix.Cert.CompileWritten

/-! # Kernel-Checked Non-Vacuity & Live-Pin Inhabitation Witnesses (`Refine.EndToEnd.NonVacuityWitnesses`)

Provides concrete, kernel-checked `Nonempty` inhabitation witnesses and tamper-sensitivity controls
covering all closure-manifest headline families in `Refine.EndToEnd.CompiledIxVMClosureManifest`
together with live rotated v0.6 (`B2M16`, Pure Protocol `v7`) artifact pin parity against
`tools/ixvm-c.pin.json`, `tools/ixvm-c.certified-bindings.json` (29 `B2M16` entries, zero
`blake3.*`), and `tools/formal-aiur.keys`:

1. **Section 1 — Live Rotated v0.6 Pin Constants & Parity (`liveIxvmCPinConstants`):**
   Pins all live `tools/ixvm-c.pin.json` fields (including `inline_fuse = true`, `u32_d = 16`,
   `byte_list_elim = true`, `params_stream_entry = true`, `vectorized = true`,
   `vectorized_count = 41`, `inlined_fn_count = 1706`, `rom_depth = 29279994647674880`,
   `rom_depth_per_row = 53260`, `program_bytes = 8472541`, `package_bytes = 17950347`,
   `certified_bindings_allowlist_count = 29`, and 128-hex 64-byte `B2M16` `root_address` and
   `certified_bindings_allowlist_blake3`) plus `s6ReferenceVkDigest` (`ixvm-c` VK, strictly
   distinct from handwritten `ixvm-a` VK) and `s6ReferencePinJsonDigest` (`ixvm-c-pin`), with
   kernel-checked `decide` parity against `Translate.s6PureVerifyCertManifest`,
   `ConcreteArtifactWitness.s6ConcretePin_blake3Slope63`,
   `ConcreteArtifactWitness.s6ConcretePin_fusedPreset`, `matchesRawPinJson`, `matchesKeysPin`,
   and `CompiledDriverBridge.shipped_ixvm_c_driver_opt_ok` / `shipped_ixvm_c_driver_fused_ok`.
2. **Section 2 — Genuine Premise-Instantiating `Nonempty` Inhabitation & Anti-Vacuity Witnesses:**
   Every family is exercised via concrete inhabitation, fail-closed negative controls, or
   direct theorem application (zero `let _ := @` placeholders):
   - Live pin, `ConcreteArtifactWitness`, `IxVMCert`, `ShippedLinkGate.shippedV7LinkGate`,
     `AggregationV7Sound`, `CompileWritten`, and `VerifyHostSound`;
   - Core 22-entry, Stage B 31-entry, and live 29-entry `B2M16` (`StreamBindings.checkLinkedB2M16_29`)
     allowlists, concrete inner binary key `nonvacuousInnerBinaryKey`, and `CompiledIxVM128`;
   - Finding 48 root-linked extraction controls (`not_pcd*RootFails_empty_claims`),
     `CompiledIxVMAggrE2E`, and `MultiStarkAggrPcd`;
   - `CompiledIxVMOuterE2E`, `Refine.Outer` (`NarrowFixedHop.tablesChecked`), `OuterCompiled`, and
     `ProgramBridge`;
   - 4-stage Frontend (`CompiledEndToEnd`, `FrontendOuterE2E`, `FrontendTiling2E2E`,
     `FrontendMultiHopE2E`);
   - Constructive multi-hop (`ConstructiveMultiHopE2E`, `ConstructiveMultiHopAllShapesE2E`);
   - `CompressWrapMultiHopE2E` & `ShippedCompressWrapMultiHopE2E` with `WireBridge.keyRowWeightsMirrorOk`
     proven via `WireBridge.keyRowWeightsMirrorOk_of_lookups_empty`;
   - Shape-17/18 DLC (`CompiledIxVMDlcOuterE2E` & `CompiledIxVMDlcWitness` `K1.fib` concrete
     witnesses + Finding 48 root-linked & forged-root controls);
   - Single-final-proof outer-to-inner extraction (`CompiledIxVMOuterExtract`) with all 6 Finding 49
     `InnerAggrKeyBound` / `ShippedHopsBindPins` / `MultiHopExtractedChainValid` tamper controls;
   - Post-quantum standard-QRO stack (`CompiledIxVMQrom`, `CompiledIxVMOuterQrom`,
     `CompiledIxVMFullQrom`, `CompiledIxVMShippedOuterQrom`, `BatchLogDeg23`);
   - `PartitionCoherence` (`topoExecDAG_one_shard_witness`), `BidirectionalClaim` (concrete
     Goldilocks `fib(5) = 5`), and `WireBridge.Row11` (+ `WireBridge.keyRowWeightsMirrorOk_empty_rfl`);
   - Stream bindings (`Implementations`, `Linked`, `ScalarEncoder`, `GuardedImplementations`,
     `GuardedLinked`), `ChildKnowledge`, `UniformChain`, `OuterAggrExtract.Result`, fixed child/
     loader (`Refine.Aggr.FixedLoader.load_sys_one`), shard, parent, range, and both unrooted &
     rooted fixed-aggregation E2E (`FixedTraversalRooted`, `CompiledIxVMFixedAggrRootedE2E`,
     `StreamDriverFixedRootedE2E`).
3. **Section 3 — Mechanical Axiom Hygiene Locks (`#guard_msgs in #print axioms`):**
   Locks every public witness theorem strictly `⊆ [propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Refine.EndToEnd.NonVacuityWitnesses

open Cryptix.CertiFRI.P3.Wire (Key)
open Ix.Cert.MultiStark
open IxCC.AiurBackend
open IxCC.AiurBackend.ConcreteArtifactWitness
open IxCC.AiurBackend.CertifiedBindings23

/-! ## Section 1: Live Rotated Stage 2 Pin Constants & Kernel-Checked Parity -/

/-- Live rotated `ixvm-c` verifying-key digest from `tools/formal-aiur.keys`
(strictly distinct from the handwritten `ixvm` VK). -/
def s6ReferenceVkDigest : String :=
  "4cd880a84d9885a86ca64f29a5fcdc30a23479d649fc97f3ee45da8e928a433c"

/-- Live rotated raw BLAKE3 digest of `tools/ixvm-c.pin.json` from `tools/formal-aiur.keys`
(`ixvm-c-pin`). -/
def s6ReferencePinJsonDigest : String :=
  "b47584c3c22b18835914144832753206421cdcee60d70a52aeeafb6e30937bf3"

/-- Handwritten `ixvm-a` verifying-key digest from `tools/formal-aiur.keys`, recorded solely for
strict inequality separation against `s6ReferenceVkDigest`. -/
def handwrittenIxvmVkDigest : String :=
  "0b5dc2af8a5119ff5e59a78c91a4e3194de2a84c725fb61d42820dd00f4fafce"

/-- Structured record mirroring all live pinned fields (including horizontal vectorization and
artifact byte sizes) of `tools/ixvm-c.pin.json`. -/
structure LiveIxvmCPinConstants where
  rootAddress : String
  closureBlake3 : String
  equationsBlake3 : Option String
  programBlake3 : String
  packageBlake3 : String
  inlineFuse : Bool
  constFold : Bool
  byteListElim : Bool
  paramsStreamEntry : Bool
  vectorized : Bool
  vectorizedCount : Nat
  u32D : Nat
  inlinedFnCount : Nat
  maxExpandDepth : Nat
  rowCap : Nat
  fuelEraseMin : Nat
  bindSlope : Nat
  bindSlack : Nat
  ptrSlope : Nat
  ptrSlack : Nat
  romDepthPerRow : Nat
  romDepth : Nat
  programBytes : Nat
  packageBytes : Nat
  certifiedBindingsAllowlistCount : Nat
  certifiedBindingsAllowlistBlake3 : String
  vkBlake3? : Option String
  deriving BEq, DecidableEq, Repr

/-- Live rotated v0.6 (`B2M16`) constants matching `tools/ixvm-c.pin.json` verbatim. -/
def liveIxvmCPinConstants : LiveIxvmCPinConstants := {
  rootAddress := "d627660da9b40ceccd165ebc1166b89022579050f7e58fe812875d1b1eca5c2f01b499ffc0a0eb3e84e4b4d4665a3c2b19dfc9751241d1a3df6fb559178129ad"
  closureBlake3 := "7c6ba3c274aa48e3f1d2577aa7925334736bf3b2c00dba216061c09436456a96"
  equationsBlake3 := none
  programBlake3 := "78e69bccbf1d40db9cd7862e701c3d39feea360e57bbf9faa6ded173f2775d5c"
  packageBlake3 := "2db6c72bbee79273be1b3d7202fa952596e718e2254427d6bdb5b727c0c11f31"
  inlineFuse := true
  constFold := true
  byteListElim := true
  paramsStreamEntry := true
  vectorized := true
  vectorizedCount := 41
  u32D := 16
  inlinedFnCount := 1706
  maxExpandDepth := 5
  rowCap := 549755813888
  fuelEraseMin := 4611686018427387903
  bindSlope := 63
  bindSlack := 256
  ptrSlope := 1
  ptrSlack := 54
  romDepthPerRow := 53260
  romDepth := 29279994647674880
  programBytes := 8472541
  packageBytes := 17950347
  certifiedBindingsAllowlistCount := 29
  certifiedBindingsAllowlistBlake3 :=
    "d1f4e8ce82eba4f3319554964f48d8bcb404b9a768bd26311bcfd94462fa9cc66248be5b9c5cf44308e66064f65812e6d64c122e01c59c9e689c105b21ec23bd"
  vkBlake3? := none
}

/-- Raw JSON representation of `liveIxvmCPinConstants` mirroring `tools/ixvm-c.pin.json`
verbatim (including `"vk_blake3": null`, `"vectorized": true`, `"vectorized_count": 41`,
`"inline_fuse": true`, `"u32_d": 16`, `"byte_list_elim": true`, `"params_stream_entry": true`). -/
def liveRawPinJson : Lean.Json :=
  Lean.Json.mkObj [
    ("vk_blake3", .null),
    ("vectorized_count", Lean.Json.num liveIxvmCPinConstants.vectorizedCount),
    ("vectorized", .bool liveIxvmCPinConstants.vectorized),
    ("u32_d", Lean.Json.num liveIxvmCPinConstants.u32D),
    ("static_hfuel_ok", .bool true),
    ("shape_ok", .bool false),
    ("shape_canon_ok", .bool false),
    ("row_cap", Lean.Json.num liveIxvmCPinConstants.rowCap),
    ("roots", .arr #[.str "IxCCAiur.IxVM.verify"]),
    ("root_address", .str liveIxvmCPinConstants.rootAddress),
    ("rom_depth_per_row", Lean.Json.num liveIxvmCPinConstants.romDepthPerRow),
    ("rom_depth", Lean.Json.num liveIxvmCPinConstants.romDepth),
    ("ptr_slope", Lean.Json.num liveIxvmCPinConstants.ptrSlope),
    ("ptr_slack", Lean.Json.num liveIxvmCPinConstants.ptrSlack),
    ("program_bytes", Lean.Json.num liveIxvmCPinConstants.programBytes),
    ("program_blake3", .str liveIxvmCPinConstants.programBlake3),
    ("params_stream_entry", .bool liveIxvmCPinConstants.paramsStreamEntry),
    ("params_entry", .bool true),
    ("package_bytes", Lean.Json.num liveIxvmCPinConstants.packageBytes),
    ("package_blake3", .str liveIxvmCPinConstants.packageBlake3),
    ("max_expand_depth", Lean.Json.num liveIxvmCPinConstants.maxExpandDepth),
    ("inlined_fn_count", Lean.Json.num liveIxvmCPinConstants.inlinedFnCount),
    ("inline_fuse", .bool liveIxvmCPinConstants.inlineFuse),
    ("fuel_erase_min", Lean.Json.num liveIxvmCPinConstants.fuelEraseMin),
    ("format", .str "ixcc-aiur-pin/1"),
    ("export", Lean.Json.num 0),
    ("equations_blake3", match liveIxvmCPinConstants.equationsBlake3 with
      | none => .null | some s => .str s),
    ("entry_index", Lean.Json.num 0),
    ("entry", .str "IxVM::verify_claim"),
    ("const_fold", .bool liveIxvmCPinConstants.constFold),
    ("closure_blake3", .str liveIxvmCPinConstants.closureBlake3),
    ("chosen_max_degree", Lean.Json.num 4),
    ("certified_build", .bool true),
    ("certified_bindings_allowlist_count",
      Lean.Json.num liveIxvmCPinConstants.certifiedBindingsAllowlistCount),
    ("certified_bindings_allowlist_blake3",
      .str liveIxvmCPinConstants.certifiedBindingsAllowlistBlake3),
    ("certified_artifact", .bool true),
    ("byte_list_elim", .bool liveIxvmCPinConstants.byteListElim),
    ("bind_slope", Lean.Json.num liveIxvmCPinConstants.bindSlope),
    ("bind_slack", Lean.Json.num liveIxvmCPinConstants.bindSlack),
    ("artifact_format_version", Lean.Json.num 2),
    ("args", .arr #[])
  ]

/-- Kernel-checked parity of all live rotated v0.6 (`B2M16`, vectorized 41-chip)
`tools/ixvm-c.pin.json` fields and both `tools/formal-aiur.keys` digests against
`Translate.s6PureVerifyCertManifest`, `ConcreteArtifactWitness.s6ConcretePin_blake3Slope63`, and
`ConcreteArtifactWitness.s6ConcretePin_fusedPreset`. -/
theorem liveIxvmCPinConstants_parity_ok :
    Translate.s6PureVerifyCertManifest.rootAddrHex = some liveIxvmCPinConstants.rootAddress ∧
    Translate.s6PureVerifyCertManifest.closureDigestHex = liveIxvmCPinConstants.closureBlake3 ∧
    Translate.s6PureVerifyCertManifest.equationsDigestHex = liveIxvmCPinConstants.equationsBlake3 ∧
    Translate.s6PureVerifyCertManifest.programDigestHex = liveIxvmCPinConstants.programBlake3 ∧
    Translate.s6PureVerifyCertManifest.packageDigestHex = liveIxvmCPinConstants.packageBlake3 ∧
    Translate.s6PureVerifyCertManifest.inlineFuse = liveIxvmCPinConstants.inlineFuse ∧
    Translate.s6PureVerifyCertManifest.constFold = liveIxvmCPinConstants.constFold ∧
    Translate.s6PureVerifyCertManifest.vectorized? = some liveIxvmCPinConstants.vectorized ∧
    Translate.s6PureVerifyCertManifest.u32D? = some liveIxvmCPinConstants.u32D ∧
    Translate.s6PureVerifyCertManifest.inlinedFnCount = liveIxvmCPinConstants.inlinedFnCount ∧
    Translate.s6PureVerifyCertManifest.maxExpandDepth = liveIxvmCPinConstants.maxExpandDepth ∧
    Translate.s6PureVerifyCertManifest.rowCap? = some liveIxvmCPinConstants.rowCap ∧
    Translate.s6PureVerifyCertManifest.fuelEraseMin = liveIxvmCPinConstants.fuelEraseMin ∧
    Translate.s6PureVerifyCertManifest.bindSlope? = some liveIxvmCPinConstants.bindSlope ∧
    Translate.s6PureVerifyCertManifest.bindSlack? = some liveIxvmCPinConstants.bindSlack ∧
    Translate.s6PureVerifyCertManifest.ptrSlope? = some liveIxvmCPinConstants.ptrSlope ∧
    Translate.s6PureVerifyCertManifest.ptrSlack? = some liveIxvmCPinConstants.ptrSlack ∧
    Translate.s6PureVerifyCertManifest.romDepthPerRow? = some liveIxvmCPinConstants.romDepthPerRow ∧
    Translate.s6PureVerifyCertManifest.romDepth? = some liveIxvmCPinConstants.romDepth ∧
    Translate.s6PureVerifyCertManifest.programBytes? = some liveIxvmCPinConstants.programBytes ∧
    Translate.s6PureVerifyCertManifest.packageBytes? = some liveIxvmCPinConstants.packageBytes ∧
    Translate.s6PureVerifyCertManifest.certifiedBindingsAllowlistCount? =
      some liveIxvmCPinConstants.certifiedBindingsAllowlistCount ∧
    Translate.s6PureVerifyCertManifest.certifiedBindingsAllowlistDigestHex? =
      some liveIxvmCPinConstants.certifiedBindingsAllowlistBlake3 ∧
    Translate.s6PureVerifyCertManifest.vkDigestHex? = liveIxvmCPinConstants.vkBlake3? ∧
    ConcreteArtifactWitness.s6ReferenceVkDigest = s6ReferenceVkDigest ∧
    ConcreteArtifactWitness.s6ReferencePinJsonDigest = s6ReferencePinJsonDigest ∧
    s6ReferenceVkDigest ≠ handwrittenIxvmVkDigest ∧
    s6ConcretePin_blake3Slope63 = s6ConcretePin_fusedPreset ∧
    s6ConcretePin_blake3Slope63.inlineFuse = true ∧
    s6ConcretePin_blake3Slope63.u32D = 16 ∧
    s6ConcretePin_blake3Slope63.vectorized = liveIxvmCPinConstants.vectorized ∧
    s6ConcretePin_blake3Slope63.vectorizedCount = liveIxvmCPinConstants.vectorizedCount ∧
    s6ConcretePin_blake3Slope63.matchesRawPinJson liveRawPinJson = true ∧
    s6ConcretePin_blake3Slope63.matchesPinJson liveRawPinJson = false ∧
    s6ConcretePin_fusedPreset.matchesRawPinJson liveRawPinJson = true ∧
    s6ConcretePin_blake3Slope63.matchesKeysPin
      liveIxvmCPinConstants.packageBlake3 s6ReferenceVkDigest s6ReferencePinJsonDigest = true ∧
    s6ConcretePin_blake3Slope63.matchesKeysPin
      liveIxvmCPinConstants.packageBlake3 handwrittenIxvmVkDigest s6ReferencePinJsonDigest = false := by
  decide

#guard Translate.s6PureVerifyCertManifest.checkRawPinJson liveRawPinJson == true

/-! ## Section 2: Concrete `Nonempty` Inhabitation Witnesses Across All Manifest Families -/

/-- Canonical lowercase 128-hex `B2M16` digest of full raw `ShippedLinkGate.sampleV7KeyBytes`
(`StarkKey.sampleValidV7FullVk 187 1`, `ixvm-c` raw `.vk` file hash). -/
def sampleV7FullHex : String :=
  IxCC.AiurBackend.ShippedLinkGate.lowerHexOfBytes
    (_root_.Address.b2m16Pure IxCC.AiurBackend.ShippedLinkGate.sampleV7KeyBytes).hash

/-- Canonical lowercase 128-hex `B2M16` header digest (`k.vkDigest64`, bytes `6..70` of
`ShippedLinkGate.sampleV7KeyBytes`, `ixvm-c-vk64`). -/
def sampleV7Vk64Hex : String :=
  IxCC.AiurBackend.ShippedLinkGate.lowerHexOfBytes
    (IxCC.AiurBackend.ShippedLinkGate.sampleV7KeyBytes.extract 6 70)

#guard IxCC.AiurBackend.ShippedLinkGate.checkV7KeyPin
  IxCC.AiurBackend.ShippedLinkGate.sampleV7KeyBytes
  IxCC.AiurBackend.ShippedLinkGate.sampleV7KeysText "ixvm-c" == true
#guard IxCC.AiurBackend.ShippedLinkGate.checkV7KeyPin
  IxCC.AiurBackend.ShippedLinkGate.sampleV7KeyBytes
  IxCC.AiurBackend.ShippedLinkGate.sampleV7KeysTextConflated "ixvm-c" == false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- **Kernel-Checked Positive & Conflation-Rejecting Pure Protocol `v7` Key-Pin Inhabitation Witness:**
constructively inhabits `FrontendLinkGate.checkV7KeyPin = true`, `FrontendLinkGate.checkV7KeyDecodedPin = true`,
`FrontendLinkGate.checkV7KeyDecodedPin_sound`, `ShippedLinkGate.checkV7KeyPin = true`,
`ShippedLinkGate.checkV7KeyPin_sound`, and `V7PureVerifierSound.decodeV7KeyWith_sound_guards` on the
concrete layout-8 key `StarkKey.sampleValidV7FullVk 187 1` (`ShippedLinkGate.sampleV7KeyBytes`),
proves strict dual-digest separation (`k.vkDigest64.toBytes ≠ (Address.b2m16Pure sampleV7KeyBytes).hash`),
proves fail-closed conflation rejection (both `FrontendLinkGate.checkV7KeyPin` and
`ShippedLinkGate.checkV7KeyPin` reject substituting `sampleV7Vk64Hex` for `sampleV7FullHex`),
proves sub-floor query (`186 < 187`) and empty-key rejection, and proves
`V7PureVerifier.verifyProtocolV7Bytes sampleV7KeyBytes ByteArray.empty ByteArray.empty = false` via
`V7PureVerifierSound.verifyProtocolV7Bytes_sound_guards`. -/
theorem sampleV7KeyBytes_v7KeyPin_nonvacuous :
    IxCC.AiurBackend.FrontendLinkGate.checkV7KeyPin
      IxCC.AiurBackend.ShippedLinkGate.sampleV7KeyBytes sampleV7FullHex sampleV7Vk64Hex = true ∧
    IxCC.AiurBackend.FrontendLinkGate.checkV7KeyPin
      IxCC.AiurBackend.ShippedLinkGate.sampleV7KeyBytes sampleV7Vk64Hex sampleV7Vk64Hex = false ∧
    IxCC.AiurBackend.ShippedLinkGate.checkV7KeyPin
      (Ix.Cert.MultiStark.StarkKey.sampleValidV7FullVk 186 1)
      IxCC.AiurBackend.ShippedLinkGate.sampleV7KeysText "ixvm-c" = false ∧
    IxCC.AiurBackend.ShippedLinkGate.checkV7KeyPin
      ByteArray.empty IxCC.AiurBackend.ShippedLinkGate.sampleV7KeysText "ixvm-c" = false ∧
    Ix.Cert.MultiStark.V7PureVerifier.verifyProtocolV7Bytes
      IxCC.AiurBackend.ShippedLinkGate.sampleV7KeyBytes ByteArray.empty ByteArray.empty = false ∧
    (∃ k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key,
      Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key
        IxCC.AiurBackend.ShippedLinkGate.sampleV7KeyBytes = some k ∧
      IxCC.AiurBackend.ShippedLinkGate.v7KeyNumQueries
        IxCC.AiurBackend.ShippedLinkGate.sampleV7KeyBytes = k.sys.fri.numQueries ∧
      IxCC.AiurBackend.FrontendLinkGate.checkV7KeyDecodedPin
        IxCC.AiurBackend.ShippedLinkGate.sampleV7KeyBytes k sampleV7FullHex sampleV7Vk64Hex = true ∧
      IxCC.AiurBackend.ShippedLinkGate.checkV7FriParams k.sys.fri = true ∧
      Ix.Cert.V7.meetsCdhz25Floor (IxCC.AiurBackend.ShippedLinkGate.friToV7Params k.sys.fri) = true ∧
      187 ≤ k.sys.fri.numQueries ∧
      MultiStark.V7.PureVerifierV7.pinningOkV7 false k.sys = true ∧
      MultiStark.V7.PureVerifierV7.admissibleHeightOkV7 false 0 k.sys = true ∧
      Ix.Cert.MultiStark.V7PureVerifier.ixV7RomPolicy.hasForbiddenMemseg k.sys.circuits = false ∧
      k.sys.maxLogDegree = 25 ∧
      Cryptix.CertiFRI.Stark.Admissible.fixedOk k.sys = true ∧
      k.sys.admissible = true ∧
      k.vkDigest64.toBytes ≠
        (_root_.Address.b2m16Pure IxCC.AiurBackend.ShippedLinkGate.sampleV7KeyBytes).hash ∧
      IxCC.AiurBackend.ShippedLinkGate.digest64Of? (some sampleV7FullHex) =
        some (_root_.Address.b2m16Pure IxCC.AiurBackend.ShippedLinkGate.sampleV7KeyBytes).hash ∧
      IxCC.AiurBackend.ShippedLinkGate.digest64Of? (some sampleV7Vk64Hex) =
        some k.vkDigest64.toBytes ∧
      (∀ keysText,
        IxCC.AiurBackend.ShippedLinkGate.keysVkB2m16 keysText "ixvm-c" = some sampleV7FullHex →
        IxCC.AiurBackend.ShippedLinkGate.keysVkB2m16 keysText "ixvm-c-vk64" = some sampleV7Vk64Hex →
        IxCC.AiurBackend.ShippedLinkGate.checkV7KeyPin
          IxCC.AiurBackend.ShippedLinkGate.sampleV7KeyBytes keysText "ixvm-c" = true ∧
        ∃ k', Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key
            IxCC.AiurBackend.ShippedLinkGate.sampleV7KeyBytes = some k' ∧
          187 ≤ k'.sys.fri.numQueries ∧
          k'.sys.maxLogDegree = 25) ∧
      (∀ keysText,
        IxCC.AiurBackend.ShippedLinkGate.keysVkB2m16 keysText "ixvm-c" = some sampleV7Vk64Hex →
        IxCC.AiurBackend.ShippedLinkGate.checkV7KeyPin
          IxCC.AiurBackend.ShippedLinkGate.sampleV7KeyBytes keysText "ixvm-c" = false)) := by
  have hFePos : IxCC.AiurBackend.FrontendLinkGate.checkV7KeyPin
      IxCC.AiurBackend.ShippedLinkGate.sampleV7KeyBytes sampleV7FullHex sampleV7Vk64Hex = true := by
    decide +kernel
  have hFeNeg : IxCC.AiurBackend.FrontendLinkGate.checkV7KeyPin
      IxCC.AiurBackend.ShippedLinkGate.sampleV7KeyBytes sampleV7Vk64Hex sampleV7Vk64Hex = false := by
    decide +kernel
  have hVerifyEmpty : Ix.Cert.MultiStark.V7PureVerifier.verifyProtocolV7Bytes
      IxCC.AiurBackend.ShippedLinkGate.sampleV7KeyBytes ByteArray.empty ByteArray.empty = false := by
    cases h : Ix.Cert.MultiStark.V7PureVerifier.verifyProtocolV7Bytes
        IxCC.AiurBackend.ShippedLinkGate.sampleV7KeyBytes ByteArray.empty ByteArray.empty
    · rfl
    · obtain ⟨_, _, _, _, _, hcl, _⟩ :=
        Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7Bytes_sound_guards h
      have hnone : Cryptix.CertiFRI.P3.Wire.decodeClaims ByteArray.empty = none := rfl
      rw [hnone] at hcl
      exact nomatch hcl
  have hFePos' := hFePos
  unfold IxCC.AiurBackend.FrontendLinkGate.checkV7KeyPin at hFePos'
  cases hdk : Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key
      IxCC.AiurBackend.ShippedLinkGate.sampleV7KeyBytes with
  | none => rw [hdk] at hFePos'; exact nomatch hFePos'
  | some k =>
    rw [hdk] at hFePos'
    obtain ⟨hFriF, hCdhzF, _, hlb3, hmla4, hlfp8, hq187, hqpow28, hcpow0,
      hPinV7, hAdmH, hNoMemseg, hMaxDegEq, hMaxDeg25, hFullDigF, hVk64DigF⟩ :=
      IxCC.AiurBackend.FrontendLinkGate.checkV7KeyDecodedPin_sound hFePos'
    have hGuards := Ix.Cert.MultiStark.V7PureVerifierSound.decodeV7KeyWith_sound_guards hdk
    have hFriS : IxCC.AiurBackend.ShippedLinkGate.checkV7FriParams k.sys.fri = true := by
      unfold IxCC.AiurBackend.ShippedLinkGate.checkV7FriParams
        IxCC.AiurBackend.ShippedLinkGate.v7LogBlowup
        IxCC.AiurBackend.ShippedLinkGate.v7MaxLogArity
        IxCC.AiurBackend.ShippedLinkGate.v7LogFinalPolyLen
        IxCC.AiurBackend.ShippedLinkGate.v7NumQueries
        IxCC.AiurBackend.ShippedLinkGate.v7QueryPowBits
      simp [hlb3, hmla4, hlfp8, hq187, hqpow28, hcpow0]
    have hNumQ : IxCC.AiurBackend.ShippedLinkGate.v7KeyNumQueries
        IxCC.AiurBackend.ShippedLinkGate.sampleV7KeyBytes = k.sys.fri.numQueries := by
      simp [IxCC.AiurBackend.ShippedLinkGate.v7KeyNumQueries, hdk]
    have hDigEq : ∀ s, IxCC.AiurBackend.ShippedLinkGate.digest64Of? s =
        IxCC.AiurBackend.FrontendLinkGate.digest64Of? s := fun _ => rfl
    have hFullDigS : IxCC.AiurBackend.ShippedLinkGate.digest64Of? (some sampleV7FullHex) =
        some (_root_.Address.b2m16Pure IxCC.AiurBackend.ShippedLinkGate.sampleV7KeyBytes).hash := by
      rw [hDigEq]; exact hFullDigF
    have hVk64DigS : IxCC.AiurBackend.ShippedLinkGate.digest64Of? (some sampleV7Vk64Hex) =
        some k.vkDigest64.toBytes := by
      rw [hDigEq]; exact hVk64DigF
    have hConflNe : IxCC.AiurBackend.ShippedLinkGate.digest64Of? (some sampleV7Vk64Hex) ≠
        some (_root_.Address.b2m16Pure IxCC.AiurBackend.ShippedLinkGate.sampleV7KeyBytes).hash := by
      intro hEq
      have hFeConfl : IxCC.AiurBackend.FrontendLinkGate.checkV7KeyPin
          IxCC.AiurBackend.ShippedLinkGate.sampleV7KeyBytes sampleV7Vk64Hex sampleV7Vk64Hex = true := by
        unfold IxCC.AiurBackend.FrontendLinkGate.checkV7KeyPin
        rw [hdk]
        unfold IxCC.AiurBackend.FrontendLinkGate.checkV7KeyDecodedPin
        have hEqF : IxCC.AiurBackend.FrontendLinkGate.digest64Of? (some sampleV7Vk64Hex) =
            some (_root_.Address.b2m16Pure IxCC.AiurBackend.ShippedLinkGate.sampleV7KeyBytes).hash := by
          rw [← hDigEq]; exact hEq
        simp [hFriF, hPinV7, hAdmH, hNoMemseg, hMaxDegEq]
        exact ⟨hEqF, hVk64DigF⟩
      rw [hFeNeg] at hFeConfl
      exact nomatch hFeConfl
    have hDigDistinct : k.vkDigest64.toBytes ≠
        (_root_.Address.b2m16Pure IxCC.AiurBackend.ShippedLinkGate.sampleV7KeyBytes).hash := by
      intro hEq
      apply hConflNe
      rw [hVk64DigS, hEq]
    refine ⟨hFePos, hFeNeg,
      IxCC.AiurBackend.ShippedLinkGate.checkV7KeyPin_rejects_subfloor_queries,
      IxCC.AiurBackend.ShippedLinkGate.checkV7KeyPin_rejects_empty,
      hVerifyEmpty,
      ⟨k, rfl, hNumQ, hFePos', hFriS, hCdhzF, hq187, hPinV7, hAdmH, hNoMemseg, hMaxDeg25,
        hGuards.2.2.2.2.2.2.1, hGuards.2.2.2.2.2.2.2.2.2.2.2.1, hDigDistinct,
        hFullDigS, hVk64DigS, ?_, ?_⟩⟩
    · intro keysText h1 h2
      have hPinOk : IxCC.AiurBackend.ShippedLinkGate.checkV7KeyPin
          IxCC.AiurBackend.ShippedLinkGate.sampleV7KeyBytes keysText "ixvm-c" = true := by
        unfold IxCC.AiurBackend.ShippedLinkGate.checkV7KeyPin
        rw [hdk]
        unfold IxCC.AiurBackend.ShippedLinkGate.checkV7KeyDecodedPin
        have hStr : toString "ixvm-c" ++ toString "-vk64" = "ixvm-c-vk64" := rfl
        rw [hStr, h1, h2]
        simp [hFriS, hPinV7, hAdmH, hNoMemseg, hMaxDegEq, hFullDigS, hVk64DigS]
      obtain ⟨k', hdk', _, _, _, hq', _, _, _, hmd', _, _⟩ :=
        IxCC.AiurBackend.ShippedLinkGate.checkV7KeyPin_sound hPinOk
      exact ⟨hPinOk, k', hdk.symm.trans hdk', hq', hmd'⟩
    · intro keysText h1
      unfold IxCC.AiurBackend.ShippedLinkGate.checkV7KeyPin
      rw [hdk]
      unfold IxCC.AiurBackend.ShippedLinkGate.checkV7KeyDecodedPin
      simp only [h1, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      exact Or.inl (Or.inr hConflNe)

/-- info: 'Refine.EndToEnd.NonVacuityWitnesses.sampleV7KeyBytes_v7KeyPin_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sampleV7KeyBytes_v7KeyPin_nonvacuous

set_option maxRecDepth 8192 in
/-- **Witness 1 (`IxCC.AiurBackend.ConcreteArtifactWitness`, `IxCC.AiurBackend.IxVMCert`,
`IxCC.AiurBackend.ShippedLinkGate`, `IxCC.AiurBackend.FrontendLinkGate`,
`Ix.Cert.MultiStark.V7PureVerifierSound`, `Ix.Cert.Aggr.AggregationV7Sound`,
`Ix.Cert.CompileWritten`, `Ix.HostAdmission.VerifyHostSound`):**
Inhabits the live rotated v0.6 (`B2M16`, vectorized 41-chip) concrete artifact pin
(`inlineFuse = true`, `u32D = 16`, `vectorized = true`, `vectorizedCount = 41`, `ptrSlope = 1`,
`ptrSlack = 54`, `romDepth = 29279994647674880`, `romDepthPerRow = 53260`, `constFold = true`,
`inlinedFnCount = 1706`, `fuelEraseMin = 2^62 - 1`, `allowlistCount = 29`, `"vk_blake3": null`
bound via `tools/formal-aiur.keys` with strict `ixvm-c ≠ ixvm-a` VK separation), the
`IxVMCert` parametric `hFuel` pins, genuine positive + conflation-rejecting Pure `v7` key-pin
inhabitation on `StarkKey.sampleValidV7FullVk 187 1` (`ShippedLinkGate.checkV7KeyPin_sound`,
`FrontendLinkGate.checkV7KeyDecodedPin_sound`, `V7PureVerifierSound.decodeV7KeyWith_sound_guards`,
`V7PureVerifierSound.verifyProtocolV7Bytes_sound_guards`), full 21-shape QuadJoin constructive
inhabitation (`Ix.Cert.Aggr.acceptedAggrTreeV7_quadJoin_nonvacuous`), `CompileWritten`
`envWireEqB_sound` positive witness on `{}` + §7 framing, and `VerifyHostSound.replayPure_zero_sound`. -/
theorem nonempty_livePinParity_and_sq8ConcreteArtifactWitness :
    Nonempty
      (IxCC.AiurBackend.ConcreteArtifactWitness.checkConcreteIxvmArtifactPin
          IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Slope63 = true ∧
       IxCC.AiurBackend.ConcreteArtifactWitness.checkConcreteIxvmArtifactPinStrictFuelCap
          IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Slope63 = true ∧
       IxCC.AiurBackend.ConcreteArtifactWitness.checkConcreteIxvmArtifactPin
          IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Linear = true ∧
       IxCC.AiurBackend.ConcreteArtifactWitness.checkConcreteIxvmArtifactPin
          IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_fusedPreset = true ∧
       IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Slope63.vectorized = true ∧
       IxCC.AiurBackend.ConcreteArtifactWitness.s6ConcretePin_blake3Slope63.vectorizedCount = 41 ∧
       s6ConcretePin_blake3Slope63.matchesRawPinJson liveRawPinJson = true ∧
       s6ConcretePin_blake3Slope63.matchesKeysPin
         liveIxvmCPinConstants.packageBlake3 s6ReferenceVkDigest s6ReferencePinJsonDigest = true ∧
       s6ConcretePin_blake3Slope63.matchesKeysPin
         liveIxvmCPinConstants.packageBlake3 handwrittenIxvmVkDigest s6ReferencePinJsonDigest = false ∧
       IxCC.AiurBackend.IxVMCert.ixvmParametricHfuelPin_blake3.isValid = true ∧
       IxCC.AiurBackend.IxVMCert.ixvmParametricHfuelPin_headroom500.isValid = true ∧
       2 ^ 39 ≤ Ix.Cert.MultiStark.MAX_BATCH_ROWS ∧
       InlineFuseDriverBridge.inlineFuseDepthBound InlineFuseDriverBridge.u32SpecDepth
         (BoundHookBelow.groupedCallDepth (2 ^ 39) 1706 5) ≤ 2 ^ 56 ∧
       CertifiedBuild.checkGroupedCallDepthCap (2 ^ 39) 1706 5 true 16 = true ∧
       CertifiedBuild.checkRomDepthPerRow (2 ^ 39) 1 29279994647674880 (some 53260) = true ∧
       CertifiedBuild.checkStaticHfuelParametric true (2 ^ 39) (2 ^ 62 - 1) 1706 5 63 256 1 54
         29279994647674880 16 true = true ∧
       CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) (2 ^ 62 - 1) 1706 5 63 256 1 54
         29279994647674880 0 true = true ∧
       (IxCC.AiurBackend.ShippedLinkGate.isLowerHex128 liveIxvmCPinConstants.rootAddress = true ∧
        IxCC.AiurBackend.ShippedLinkGate.isLowerHex128
          liveIxvmCPinConstants.certifiedBindingsAllowlistBlake3 = true ∧
        IxCC.AiurBackend.ShippedLinkGate.checkV7FriParams
          { logBlowup := 3, numQueries := 187, commitPowBits := 0,
            queryPowBits := 28, maxLogArity := 4, logFinalPolyLen := 8 } = true) ∧
       (IxCC.AiurBackend.FrontendLinkGate.checkV7KeyPin
          IxCC.AiurBackend.ShippedLinkGate.sampleV7KeyBytes sampleV7FullHex sampleV7Vk64Hex = true ∧
        IxCC.AiurBackend.FrontendLinkGate.checkV7KeyPin
          IxCC.AiurBackend.ShippedLinkGate.sampleV7KeyBytes sampleV7Vk64Hex sampleV7Vk64Hex = false ∧
        IxCC.AiurBackend.ShippedLinkGate.checkV7KeyPin
          (Ix.Cert.MultiStark.StarkKey.sampleValidV7FullVk 186 1)
          IxCC.AiurBackend.ShippedLinkGate.sampleV7KeysText "ixvm-c" = false ∧
        IxCC.AiurBackend.ShippedLinkGate.checkV7KeyPin
          ByteArray.empty IxCC.AiurBackend.ShippedLinkGate.sampleV7KeysText "ixvm-c" = false ∧
        Ix.Cert.MultiStark.V7PureVerifier.verifyProtocolV7Bytes
          IxCC.AiurBackend.ShippedLinkGate.sampleV7KeyBytes ByteArray.empty ByteArray.empty = false ∧
        ∃ k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key,
          Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key
            IxCC.AiurBackend.ShippedLinkGate.sampleV7KeyBytes = some k ∧
          IxCC.AiurBackend.FrontendLinkGate.checkV7KeyDecodedPin
            IxCC.AiurBackend.ShippedLinkGate.sampleV7KeyBytes k sampleV7FullHex sampleV7Vk64Hex = true ∧
          187 ≤ k.sys.fri.numQueries ∧
          k.sys.maxLogDegree = 25 ∧
          k.vkDigest64.toBytes ≠
            (_root_.Address.b2m16Pure IxCC.AiurBackend.ShippedLinkGate.sampleV7KeyBytes).hash ∧
          (∀ keysText,
            IxCC.AiurBackend.ShippedLinkGate.keysVkB2m16 keysText "ixvm-c" = some sampleV7FullHex →
            IxCC.AiurBackend.ShippedLinkGate.keysVkB2m16 keysText "ixvm-c-vk64" = some sampleV7Vk64Hex →
            IxCC.AiurBackend.ShippedLinkGate.checkV7KeyPin
              IxCC.AiurBackend.ShippedLinkGate.sampleV7KeyBytes keysText "ixvm-c" = true) ∧
          (∀ keysText,
            IxCC.AiurBackend.ShippedLinkGate.keysVkB2m16 keysText "ixvm-c" = some sampleV7Vk64Hex →
            IxCC.AiurBackend.ShippedLinkGate.checkV7KeyPin
              IxCC.AiurBackend.ShippedLinkGate.sampleV7KeyBytes keysText "ixvm-c" = false)) ∧
       (Ix.Cert.Aggr.AggrShapeV7.all.length = 21 ∧
        Ix.Cert.Aggr.AggrShapeV7.all.map Ix.Cert.Aggr.AggrShapeV7.code = List.range 21 ∧
        Ix.Cert.Aggr.AggrShapeV7.quadFlat.code = 19 ∧
        Ix.Cert.Aggr.AggrShapeV7.quadStructural.code = 20 ∧
        (∀ n : Nat, 21 ≤ n → Ix.Cert.Aggr.AggrShapeV7.ofCode? n = none) ∧
        ∃ (S : _root_.Address → Prop)
          (leaves19 leaves20 : List (Ix.Cert.Aggr.HashAcyclicity.OrderedLeaf _root_.Address)),
          leaves19.length = 4 ∧
          Ix.Cert.Aggr.HashAcyclicity.TreeOrderDischarged leaves19 S (fun _ => False) ∧
          leaves20.length = 4 ∧
          Ix.Cert.Aggr.HashAcyclicity.TreeOrderDischarged leaves20 S (fun _ => False)) ∧
       (Ix.CompileM.LiveChecks.envWireEqB ({} : Ixon.Env) ({} : Ixon.Env) = true ∧
        Ix.Cert.EnvWireEq ({} : Ixon.Env) ({} : Ixon.Env) ∧
        (∀ env : Ixon.Env, Ixon.serEnvWithCircuitMeta env none = Ixon.serEnv env) ∧
        ∀ lc, Ix.CompileM.lazyConstantPreserved lc lc = true) ∧
       (∀ (V : Type) [Ix.Kernel.SetTheory V] address bytes raw settings allowCustom checker?,
          (Ix.Cli.VerifyHostCmd.replayPure address bytes raw settings allowCustom checker?).exitCode = 0 →
          ∃ stdout tier?,
            Ix.Cli.VerifyHostCmd.replayPure address bytes raw settings allowCustom checker? =
              .ok stdout tier?)) := by
  have hDrvFused := IxCCAiur.IxVM.CompiledDriverBridge.shipped_ixvm_c_driver_fused_ok
  have hIxvmPin := IxCC.AiurBackend.IxVMCert.ixvm_parametric_hfuel_nonvacuous
  have hAggrDisp := Ix.Cert.Aggr.aggregationV7_ast_shape_dispatch_ok
  have hAggrQuad := Ix.Cert.Aggr.acceptedAggrTreeV7_quadJoin_nonvacuous
  have hV7 := sampleV7KeyBytes_v7KeyPin_nonvacuous
  have hEnvWire : Ix.CompileM.LiveChecks.envWireEqB ({} : Ixon.Env) ({} : Ixon.Env) = true := by
    simp [Ix.CompileM.LiveChecks.envWireEqB]
  obtain ⟨hFePos, hFeNeg, hSub, hEmp, hVerEmp,
    k, hdk, _, hDecPin, _, _, hq187, _, _, _, hmd25, _, _, hDist, _, _, hShipPos, hShipNeg⟩ := hV7
  exact ⟨⟨s6ConcretePin_blake3Slope63_ok, s6ConcretePin_blake3Slope63_strictFuelCap_ok,
    s6ConcretePin_blake3Linear_ok, s6ConcretePin_fusedPreset_ok,
    by decide, by decide, by decide, by decide, by decide,
    hIxvmPin.2.2.1, hIxvmPin.2.2.2.1,
    hDrvFused.1, hDrvFused.2.1, hDrvFused.2.2.1, hDrvFused.2.2.2.1,
    hDrvFused.2.2.2.2.1, hDrvFused.2.2.2.2.2,
    ⟨by decide, by decide, by decide⟩,
    ⟨hFePos, hFeNeg, hSub, hEmp, hVerEmp,
      ⟨k, hdk, hDecPin, hq187, hmd25, hDist, fun kt h1 h2 => (hShipPos kt h1 h2).1, hShipNeg⟩⟩,
    ⟨Ix.Cert.Aggr.AggrShapeV7.all_length, Ix.Cert.Aggr.AggrShapeV7.all_codes,
      rfl, rfl, fun n hn => (hAggrDisp.2.2.2.1 n hn).2,
      _, _, _, hAggrQuad.1.2.2.2.2.1, hAggrQuad.1.2.2.2.2.2.1,
      hAggrQuad.2.1.2.2.2.2.1, hAggrQuad.2.1.2.2.2.2.2.1⟩,
    ⟨hEnvWire, Ix.Cert.envWireEqB_sound hEnvWire,
      Ix.Cert.serEnvWithCircuitMeta_none, Ix.Cert.lazyConstantPreserved_refl⟩,
    fun V _ a b r s ac ck h =>
      (Ix.HostAdmission.VerifyHostSound.replayPure_zero_sound V a b r s ac ck h).1⟩⟩

/-- **Witness 2 (`Refine.EndToEnd.CompiledIxVM128`, `IxCC.AiurBackend.StreamBindings.checkLinkedB2M16_29`):**
Inhabits the core 22-entry (`shipped22CertifiedBindings`), Stage B 31-entry
(`shipped31CertifiedBindings`), and live v0.6 29-entry `B2M16` (`shipped29B2M16Bindings`,
zero `blake3.*`, plus fail-closed length-mismatch control for `checkLinkedB2M16_29`) allowlists,
concrete inner binary key `nonvacuousInnerBinaryKey` discharging `CompiledIxVM128.wireOk_of_pinnedKeyOk`
and `CompiledIxVM128.aiurProfile_shards_le`, and the concrete 124-bit/123-bit query-budget bounds
`CompiledIxVM128.budget_60_of_bits_124` / `CompiledIxVM128.budget_80_of_bits_123`. -/
theorem nonempty_certifiedBindings22_subset_and_compiledIxVM128 :
    Nonempty
      (shipped22CertifiedBindings.length = 22 ∧
       shipped22CertifiedBindings.Nodup ∧
       CertifiedBindingKind.blake3Hash ∉ shipped22CertifiedBindings ∧
       shipped31CertifiedBindings.length = 31 ∧
       shipped31CertifiedBindings.Nodup ∧
       CertifiedBindingKind.blake3Hash ∉ shipped31CertifiedBindings ∧
       IxCC.AiurBackend.StreamBindings.shipped29B2M16Bindings.length = 29 ∧
       IxCC.AiurBackend.StreamBindings.shipped29B2M16Symbols.length = 29 ∧
       (∀ sym ∈ IxCC.AiurBackend.StreamBindings.shipped29B2M16Symbols,
          List.take 7 sym.toList ≠ "blake3.".toList) ∧
       (∀ src l, l.boundFunIds.length ≠ 29 →
          IxCC.AiurBackend.StreamBindings.checkLinkedB2M16_29 src l = false) ∧
       Pinned.keyOk Refine.EndToEnd.CompressWrapMultiHopE2E.nonvacuousInnerBinaryKey = true ∧
       Refine.EndToEnd.CompressWrapMultiHopE2E.nonvacuousInnerBinaryKey.wireOk = true ∧
       (Pinned.aiurProfile Refine.EndToEnd.CompressWrapMultiHopE2E.nonvacuousInnerBinaryKey).bounds.shards ≤ 2 ^ 16 ∧
       ((2 : ℝ) ^ 60) / 2 ^ 124 ≤ 1 / (2 : ℝ) ^ 64 ∧
       ((2 : ℝ) ^ 80) / 2 ^ 123 ≤ 1 / (2 : ℝ) ^ 43 ∧
       Pinned.keyHasUnsegmentedRom Refine.EndToEnd.CompressWrapMultiHopE2E.nonvacuousInnerBinaryKey = false ∧
       WireBridge.keyRowWeightsMirrorOk Refine.EndToEnd.CompressWrapMultiHopE2E.nonvacuousInnerBinaryKey = true ∧
       FixedTables.programKeyBoundsOk
         (Cryptix.CertiFRI.P3.Wire.encodeKey Refine.EndToEnd.CompressWrapMultiHopE2E.nonvacuousInnerBinaryKey) = true) := by
  refine ⟨⟨by decide, shipped22CertifiedBindings_nodup,
    fun h => ((mem_shipped22CertifiedBindings_iff .blake3Hash).mp h).2 rfl,
    by decide, shipped31CertifiedBindings_nodup,
    fun h => ((mem_shipped31CertifiedBindings_iff .blake3Hash).mp h).2 rfl,
    IxCC.AiurBackend.StreamBindings.shipped29B2M16Bindings_length,
    IxCC.AiurBackend.StreamBindings.shipped29B2M16Symbols_length,
    IxCC.AiurBackend.StreamBindings.shipped29B2M16Symbols_no_blake3,
    ?_,
    Refine.EndToEnd.CompressWrapMultiHopE2E.nonvacuousInnerBinaryKey_keyOk,
    Refine.EndToEnd.CompiledIxVM128.wireOk_of_pinnedKeyOk
      Refine.EndToEnd.CompressWrapMultiHopE2E.nonvacuousInnerBinaryKey_keyOk,
    Refine.EndToEnd.CompiledIxVM128.aiurProfile_shards_le
      Refine.EndToEnd.CompressWrapMultiHopE2E.nonvacuousInnerBinaryKey,
    Refine.EndToEnd.CompiledIxVM128.budget_60_of_bits_124 le_rfl le_rfl,
    Refine.EndToEnd.CompiledIxVM128.budget_80_of_bits_123 le_rfl le_rfl,
    Refine.EndToEnd.CompressWrapMultiHopE2E.nonvacuousInnerBinaryKey_hasNoUnsegmentedRom,
    Refine.EndToEnd.CompressWrapMultiHopE2E.nonvacuousInnerBinaryKey_keyRowWeightsMirrorOk,
    Refine.EndToEnd.CompressWrapMultiHopE2E.nonvacuousInnerBinaryKey_programKeyBoundsOk⟩⟩
  intro src l hne
  cases h : IxCC.AiurBackend.StreamBindings.checkLinkedB2M16_29 src l
  · rfl
  · exact absurd (IxCC.AiurBackend.StreamBindings.checkLinkedB2M16_29_sound h).1 hne

/-- **Witness 3 (`Refine.EndToEnd.CompiledIxVMAggrE2E`, `Ix.Cert.Aggr.MultiStarkAggrPcd`):**
Inhabits Finding 48's root-linked extraction empty-claim controls across the PCD root failure
predicates (`PcdRootAggrClaims`, `PcdDynamicLinkRootFails`, `PcdLinkedCheckEnvRootFails`,
`PcdCatalogRootFails`), proving root-linked extraction is genuinely tied to `n₀.2.1`, alongside
`MultiStarkAggrPcd.familyGateWeak_eq_true_iff` and `MultiStarkAggrPcd.not_genericNodeConsumerFails_of_valid`. -/
theorem nonempty_compiledIxVMAggrE2E_rootLinked_and_handwrittenAggrPcd :
    Nonempty
      ((∀ (n₀ : Ix.Cert.Aggr.Recursion.ByteNode) (a o : StarkWire.Digest32Words),
          n₀.2.1 = ByteArray.empty → ¬ Refine.EndToEnd.CompiledIxVMAggrE2E.PcdRootAggrClaims n₀ a o) ∧
       (∀ (hΩ : Ix.Kernel.VSet.OmegaUniverses.{0})
          (accepts : Ix.DynamicLink.TraceRelation)
          (sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
            _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
            Ix.DynamicLink.LinkedCircuitEntry)
          (batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
            (_root_.Address → Prop) → (_root_.Address → Prop) →
            (Ix.DynamicLink.EvalAssumption → Prop) → Prop)
          (kA kV : Key) (idxV : ℕ)
          (ch : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns →
            Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode)
          (n₀ : Ix.Cert.Aggr.Recursion.ByteNode) (d : ℕ)
          (l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns),
          n₀.2.1 = ByteArray.empty →
          ¬ Refine.EndToEnd.CompiledIxVMAggrE2E.PcdDynamicLinkRootFails hΩ accepts sem batchClaim
              kA kV idxV ch n₀ d l) ∧
       (∀ (hΩ : Ix.Kernel.VSet.OmegaUniverses.{0})
          (sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
            _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
            Ix.DynamicLink.LinkedCircuitEntry)
          (batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
            (_root_.Address → Prop) → (_root_.Address → Prop) →
            (Ix.DynamicLink.EvalAssumption → Prop) → Prop)
          (ValidLinked : _root_.Address → (_root_.Address → Prop) →
            (Ix.DynamicLink.LinkedCircuitEntry → Prop) → _root_.Address → Prop)
          (kA kV : Key) (idxV : ℕ)
          (ch : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns →
            Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode)
          (n₀ : Ix.Cert.Aggr.Recursion.ByteNode) (d : ℕ)
          (l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns),
          n₀.2.1 = ByteArray.empty →
          ¬ Refine.EndToEnd.CompiledIxVMAggrE2E.PcdLinkedCheckEnvRootFails hΩ sem batchClaim ValidLinked
              kA kV idxV ch n₀ d l) ∧
       (∀ (hΩ : Ix.Kernel.VSet.OmegaUniverses.{0})
          (sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
            _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
            Ix.DynamicLink.LinkedCircuitEntry)
          (batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
            (_root_.Address → Prop) → (_root_.Address → Prop) →
            (Ix.DynamicLink.EvalAssumption → Prop) → Prop)
          (ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop)
          (kA kV : Key) (idxV : ℕ)
          (ch : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns →
            Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode)
          (n₀ : Ix.Cert.Aggr.Recursion.ByteNode) (d : ℕ)
          (l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns),
          n₀.2.1 = ByteArray.empty →
          ¬ Refine.EndToEnd.CompiledIxVMAggrE2E.PcdCatalogRootFails hΩ sem batchClaim ValidElem
              kA kV idxV ch n₀ d l) ∧
       (∀ (P : Cryptix.CertiFRI.Stark.Profile) (k₀ : Key) (msgsOf : ByteArray → ByteArray)
          (n : Ix.Cert.Aggr.Recursion.ByteNode),
          Ix.Cert.Aggr.MultiStarkAggrPcd.familyGateWeak P k₀ msgsOf n = true →
          (∃ d, n.1 = Cryptix.CertiFRI.P3.Wire.encodeKey
            (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith k₀ d)) ∧
          Ix.Cert.MultiStark.Pinned.batchPolicyOk k₀ (msgsOf n.2.2) n.2.2 = true) ∧
       (∀ (ch : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns →
            Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode)
          (n₀ : Ix.Cert.Aggr.Recursion.ByteNode) (d : ℕ)
          (l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns),
          ¬ Ix.Cert.Aggr.MultiStarkAggrPcd.GenericNodeConsumerFails
              (fun _ => True) (fun _ => True) (fun _ _ => True) ch n₀ d l)) := by
  exact ⟨⟨fun _ _ _ h => Refine.EndToEnd.CompiledIxVMAggrE2E.not_pcdRootAggrClaims_empty h,
    fun hΩ _ _ _ _ _ _ _ _ _ _ h =>
      Refine.EndToEnd.CompiledIxVMAggrE2E.not_pcdDynamicLinkRootFails_empty_claims hΩ h,
    fun hΩ _ _ _ _ _ _ _ _ _ _ h =>
      Refine.EndToEnd.CompiledIxVMAggrE2E.not_pcdLinkedCheckEnvRootFails_empty_claims hΩ h,
    fun hΩ _ _ _ _ _ _ _ _ _ _ h =>
      Refine.EndToEnd.CompiledIxVMAggrE2E.not_pcdCatalogRootFails_empty_claims hΩ h,
    fun _ _ _ _ h =>
      let ⟨h1, _, h3⟩ := Ix.Cert.Aggr.MultiStarkAggrPcd.familyGateWeak_eq_true_iff.mp h
      ⟨h1, h3⟩,
    fun _ _ _ _ =>
      Ix.Cert.Aggr.MultiStarkAggrPcd.not_genericNodeConsumerFails_of_valid
        (Valid := fun _ _ => True)
        (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)⟩⟩

/-- **Witness 4 (`Refine.EndToEnd.CompiledIxVMOuterE2E`, `Refine.Outer`, `Ix.Cert.MultiStark.OuterCompiled`,
`Ix.Cert.ProgramBridge`):**
Inhabits kernel-checked narrow fixed-hop table typing (`NarrowFixedHop.tablesChecked`), concrete
inner-key obligations, `CompiledIxVMOuterE2E.outer124_add_aggr123_le` / `LookupEq.refl`,
fail-closed empty-frame rejection on `OuterCompiled.verifyEp1BalancedCompiled`, and the
`ProgramBridge` single/mixed tiling2 source observation bridges. -/
theorem nonempty_compiledIxVMOuterE2E_and_outerRefinements :
    Nonempty
      (Aiur.typecheck (Refine.Outer.NarrowFixedHop.coreTables ByteArray.empty) = .ok () ∧
       Pinned.keyOk Refine.EndToEnd.CompressWrapMultiHopE2E.nonvacuousInnerBinaryKey = true ∧
       WireBridge.keyRowWeightsMirrorOk Refine.EndToEnd.CompressWrapMultiHopE2E.nonvacuousInnerBinaryKey = true ∧
       (2 : ℝ) ^ 60 / 2 ^ 124 + (2 : ℝ) ^ 60 / 2 ^ 123 ≤ ((2 : ℝ) ^ 60 + (2 : ℝ) ^ 60) / 2 ^ 123 ∧
       Refine.EndToEnd.CompiledIxVMOuterE2E.LookupEq (Y := fun _ : Unit => Unit) [] [] ∧
       Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled ByteArray.empty = false ∧
       (∀ {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
          {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks}
          {L : Ix.Cert.ProgramBridge.OuterTiling2SingleLink sys T} {pre},
          Ix.Cert.ProgramBridge.OuterTiling2SingleSourceObsHolds L pre →
          Ix.Cert.ProgramBridge.OuterTiling2SingleSourceHolds L pre) ∧
       (∀ {sys : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
          {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks}
          {L : Ix.Cert.ProgramBridge.OuterTiling2MixedLink sys T} {pre},
          Ix.Cert.ProgramBridge.OuterTiling2MixedSourceObsHolds L pre →
          Ix.Cert.ProgramBridge.OuterTiling2MixedSourceHolds L pre)) := by
  refine ⟨⟨Refine.Outer.NarrowFixedHop.tablesChecked ByteArray.empty (by decide),
    Refine.EndToEnd.CompressWrapMultiHopE2E.nonvacuousInnerBinaryKey_keyOk,
    Refine.EndToEnd.CompressWrapMultiHopE2E.nonvacuousInnerBinaryKey_keyRowWeightsMirrorOk,
    (Refine.EndToEnd.CompiledIxVMOuterE2E.outer124_add_aggr123_le
      (wO := (2 : ℝ) ^ 60) (wA := (2 : ℝ) ^ 60) (by positivity) (by positivity)).1,
    Refine.EndToEnd.CompiledIxVMOuterE2E.LookupEq.refl (Y := fun _ : Unit => Unit) [],
    ?_,
    fun h => Ix.Cert.ProgramBridge.OuterTiling2SingleSourceObsHolds.toSourceHolds h,
    fun h => Ix.Cert.ProgramBridge.OuterTiling2MixedSourceObsHolds.toSourceHolds h⟩⟩
  cases h : Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled ByteArray.empty
  · rfl
  · obtain ⟨_, _, _, hdec, _⟩ :=
      Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled_sound_bits_124_ep1 ByteArray.empty h
    have hnone : Ix.Cert.MultiStark.OuterCompiled.decodeEp1Frame ByteArray.empty = none := rfl
    cases hnone.symm.trans hdec

/-- **Witness 5 (`IxCCAiur.Frontend.CompiledEndToEnd`, `IxCC.AiurBackend.FrontendLinkGate`,
`IxCC.AiurBackend.FrontendBindings`, `Refine.EndToEnd.FrontendOuterE2E`,
`Refine.EndToEnd.FrontendTiling2E2E`, `Refine.EndToEnd.FrontendMultiHopE2E`):**
Inhabits the live rotated driver bounds, positive & conflation-rejecting `FrontendLinkGate.checkV7KeyPin`
/ `checkV7KeyDecodedPin_sound` on `StarkKey.sampleValidV7FullVk 187 1`, positive & retired-`blake3.*`-rejecting
`FrontendBindings.checkFrontendBindingsB2M16_sound` / `checkFrontendLinkedB2M16`, concrete 2-hop
pinned-to-unpinned VK chain, `VerifiedFrontendProgram.toBounded`, concrete 3-term query-budget
composition `FrontendOuterE2E.front124_outer124_aggr123_le`,
`FrontendTiling2E2E.outerVerify_tiling2Single_narrow_lenient_bits_124`, and the concrete `k = 0`
`FrontendMultiHopE2E.frontendMultiHopFrontAdv_queryBound` instantiation. -/
theorem nonempty_frontendEndToEnd_outer_tiling2_multiHop :
    Nonempty
      (2 ^ 39 ≤ Ix.Cert.MultiStark.MAX_BATCH_ROWS ∧
       CertifiedBuild.checkStaticHfuelParametric
         true (2 ^ 39) (2 ^ 62 - 1) 1706 5 63 256 1 54 29279994647674880 16 true = true ∧
       (IxCC.AiurBackend.FrontendLinkGate.checkV7KeyPin
          IxCC.AiurBackend.ShippedLinkGate.sampleV7KeyBytes sampleV7FullHex sampleV7Vk64Hex = true ∧
        IxCC.AiurBackend.FrontendLinkGate.checkV7KeyPin
          IxCC.AiurBackend.ShippedLinkGate.sampleV7KeyBytes sampleV7Vk64Hex sampleV7Vk64Hex = false) ∧
       (∀ (P : IxCC.Fir.Program) (cert : IxCC.Fir.Shape.ShapeCert)
          (plan : BigNatLower.BigNatPlan)
          (s : Aiur.Generic.Source Ix.Cert.MultiStark.Fp)
          (slope slack maxDepth : Nat),
          1 ≤ slack →
          IxCC.AiurBackend.FrontendBindings.checkFrontendBindingsB2M16 P cert plan s [] [] = true ∧
          CodecBytesBoundSound.BigBoundHookBelow P cert plan s.world []
            (some (slope, slack)) maxDepth) ∧
       (∀ (l : Driver.TypedLinked) (nm : String) (flag : Bool),
          (nm, "blake3.hash_words", flag) ∈ l.linkedBindings →
          IxCC.AiurBackend.FrontendBindings.checkFrontendLinkedB2M16 l = false) ∧
       (∃ (P0 : Cryptix.CertiFRI.Stark.Profile) (pre0 : Cryptix.CertiFRI.Stark.Preset)
          (kb0 kb1 : ByteArray) (k0 k1 : Key)
          (T0 : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks)
          (pins : Fin 1 → Ix.Cert.MultiStark.OuterCompact.OuterHopPin)
          (vkDig : Fin 2 → ByteArray),
          Cryptix.CertiFRI.P3.Wire.decodeKey kb0 = some k0 ∧
          Cryptix.CertiFRI.P3.Wire.decodeKey kb1 = some k1 ∧
          P0.keyChecksPinnedImported pre0 kb0 T0 false true = true ∧
          (_root_.AddressV05.blake3Pure kb0).hash = vkDig 1 ∧
          (pins 0).vkDigest = vkDig 1) ∧
       (∀ {verFn source entry id} (cert : Ix.Cert.ProgramBridge.CompiledCertOf source entry id),
          IxCCAiur.Frontend.CompiledEndToEnd.VerifiedFrontendProgram verFn source entry →
          IxCCAiur.Frontend.CompiledEndToEnd.VerifiedFrontendProgramBoundedArgs verFn source entry
            (fun d => [IxVM.Refinement.digestValue d]) cert) ∧
       ((2 : ℝ) ^ 60 / 2 ^ 124 + (2 : ℝ) ^ 60 / 2 ^ 124 + (2 : ℝ) ^ 60 / 2 ^ 123 ≤
          max (max ((2 : ℝ) ^ 60) ((2 : ℝ) ^ 60)) ((2 : ℝ) ^ 60) / 2 ^ 122) ∧
       (∀ {balance rejectInactive : Bool} {profile : String}
          {Pf : Cryptix.CertiFRI.Stark.Profile} {pre : Cryptix.CertiFRI.Stark.Preset}
          {vkBytesO : ByteArray} {keyO : Key}
          {sysO : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
          {TO : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks}
          (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
          {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
            prepO.environment.assembly.instances},
          Ix.Cert.ProgramBridge.outerTiling2Profile balance rejectInactive profile = some Pf →
          Ix.Cert.MultiStark.OuterCompact.outerPreset profile = some pre →
          ∀ (LO : Ix.Cert.ProgramBridge.OuterTiling2SingleLink sysO TO),
          Refine.Outer.NarrowRec.Matches prepO →
          LO.base.source = prepO.environment.source →
          prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO →
          selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry →
          Ix.Cert.ProgramBridge.tiling2RetainedOkB Ix.Cert.ProgramBridge.retainedNamesRec LO.base = true →
          Cryptix.CertiFRI.P3.Wire.decodeKey vkBytesO = some keyO →
          keyO.toSystem = some sysO →
          Ix.Cert.ProgramBridge.outerTiling2KeyCheckPinnedVk balance rejectInactive profile vkBytesO = true →
          Cryptix.CertiFRI.Exec.Stark.fixedTraceOk sysO TO = true →
          keyO.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sysO TO] →
          ∃ vO, Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
            (Cryptix.CertiFRI.P3.VerifyBytesCompactSingle.fixedSingleCheckOf Pf keyO sysO TO)
            (Cryptix.CertiFRI.Exec.Stark.fixedRootQueries Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel sysO TO +
              Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards)
            vO) ∧
       (Refine.EndToEnd.FrontendMultiHopE2E.frontendMultiHopFrontAdv
         (k := 0) (KAV := Unit) (A := Unit) (AttO := Fin.elim0)
         (pure ()) (fun i => Fin.elim0 i) (fun _ => pure ()) ByteArray.empty).QueryBound 0) := by
  obtain ⟨P0, _, pre0, _, kb0, kb1, k0, k1, _, _, T0, _, pins, vkDig,
    _, _, _, _, _, hdec0, _, _, _, _, hchk0, _, _, _, _, hdec1, _, _, _, _, _, hdig, _, hpin⟩ :=
    Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.nonvacuous_shipped_multihop_2hop_pinned_to_unpinned_vkChain
  have hAdv0 :
      (Refine.EndToEnd.FrontendMultiHopE2E.frontendMultiHopFrontAdv
        (k := 0) (KAV := Unit) (A := Unit) (AttO := Fin.elim0)
        (pure ()) (fun i => Fin.elim0 i) (fun _ => pure ()) ByteArray.empty).QueryBound 0 := by
    simpa using Refine.EndToEnd.FrontendMultiHopE2E.frontendMultiHopFrontAdv_queryBound
      (k := 0) (KAV := Unit) (A := Unit) (AttO := Fin.elim0)
      (setupAV := pure ()) (NSAV := 0) trivial
      (fun i => Fin.elim0 i) (adv := fun _ => pure ()) (Q := 0)
      (fun _ => trivial) ByteArray.empty
  have hFePosB2M : ∀ (P : IxCC.Fir.Program) (cert : IxCC.Fir.Shape.ShapeCert)
      (plan : BigNatLower.BigNatPlan) (s : Aiur.Generic.Source Ix.Cert.MultiStark.Fp)
      (slope slack maxDepth : Nat), 1 ≤ slack →
      IxCC.AiurBackend.FrontendBindings.checkFrontendBindingsB2M16 P cert plan s [] [] = true ∧
      CodecBytesBoundSound.BigBoundHookBelow P cert plan s.world [] (some (slope, slack)) maxDepth := by
    intro P cert plan s slope slack maxDepth hSlack
    have hchk : IxCC.AiurBackend.FrontendBindings.checkFrontendBindingsB2M16 P cert plan s [] [] = true := by
      simp [IxCC.AiurBackend.FrontendBindings.checkFrontendBindingsB2M16]
    exact ⟨hchk, IxCC.AiurBackend.FrontendBindings.checkFrontendBindingsB2M16_sound
      TypedGadgets.fieldCompatible64_goldilocks.toFieldCompatible hchk hSlack (fun _ hc => nomatch hc)⟩
  have hFeNegB3 : ∀ (l : Driver.TypedLinked) (nm : String) (flag : Bool),
      (nm, "blake3.hash_words", flag) ∈ l.linkedBindings →
      IxCC.AiurBackend.FrontendBindings.checkFrontendLinkedB2M16 l = false := by
    intro l nm flag hmem
    unfold IxCC.AiurBackend.FrontendBindings.checkFrontendLinkedB2M16
      IxCC.AiurBackend.FrontendBindings.noRetiredBlake3Bindings
    have hall : (l.linkedBindings.all fun b => !b.2.1.startsWith "blake3.") = false := by
      cases h : (l.linkedBindings.all fun b => !b.2.1.startsWith "blake3.")
      · rfl
      · have h1 := List.all_eq_true.mp h _ hmem
        simp at h1
    simp [hall]
  exact ⟨⟨IxCCAiur.IxVM.CompiledDriverBridge.shipped_ixvm_c_driver_opt_ok.1,
    IxCCAiur.IxVM.CompiledDriverBridge.shipped_ixvm_c_driver_opt_ok.2.2.2.2,
    ⟨sampleV7KeyBytes_v7KeyPin_nonvacuous.1, sampleV7KeyBytes_v7KeyPin_nonvacuous.2.1⟩,
    hFePosB2M, hFeNegB3,
    ⟨P0, pre0, kb0, kb1, k0, k1, T0, pins, vkDig,
      hdec0, hdec1, hchk0, hdig, hpin⟩,
    fun cert h => IxCCAiur.Frontend.CompiledEndToEnd.VerifiedFrontendProgram.toBounded cert h,
    (Refine.EndToEnd.FrontendOuterE2E.front124_outer124_aggr123_le
      (wF := (2 : ℝ) ^ 60) (wO := (2 : ℝ) ^ 60) (wI := (2 : ℝ) ^ 60)
      (by positivity) (by positivity) (by positivity)).2,
    fun prepO _ hP hpre LO hmO hsrcO hfindO hresO hretO hdecO hsysO hkO hTO hRootO =>
      let ⟨vO, hvO, _⟩ :=
        Refine.EndToEnd.FrontendTiling2E2E.outerVerify_tiling2Single_narrow_lenient_bits_124
          hP hpre LO prepO hmO hsrcO hfindO hresO hretO hdecO hsysO hkO hTO hRootO
      ⟨vO, hvO⟩,
    hAdv0⟩⟩

/-- **Witness 6 (`Refine.EndToEnd.ConstructiveMultiHopE2E`, `Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E`):**
Inhabits both concrete balanced (`L = 8`) and `ultraZk` (`L = 10`) 2-hop multi-arity key
non-vacuity witnesses (`demoPinnedBalanced_2hop_key_nonvacuity`, `demoPinnedUltraZk_key_nonvacuity`)
alongside `ConstructiveMultiHopAllShapesE2E.multiHop_transparent_outer_pcd_compose`. -/
theorem nonempty_constructiveMultiHop_and_allShapes :
    Nonempty
      ((∃ (P0 : Cryptix.CertiFRI.Stark.Profile) (vk0 : ByteArray) (k0 : Key)
          (sys0 : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest)
          (vk1 : ByteArray) (k1 : Key)
          (sys1 : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest),
          Cryptix.CertiFRI.P3.Wire.decodeKey vk0 = some k0 ∧
          k0.toPinnedSystem = some sys0 ∧
          Pinned.keyOk k0 = false ∧
          Pinned.keyHasUnsegmentedRom k0 = true ∧
          P0.keyChecksPinnedImported .balanced vk0
            Refine.EndToEnd.ConstructiveMultiHopE2E.demoUnsegRomTrace false true = true ∧
          Cryptix.CertiFRI.P3.Wire.decodeKey vk1 = some k1 ∧
          k1.toSystem = some sys1) ∧
       (∃ (P0 : Cryptix.CertiFRI.Stark.Profile) (vk0 : ByteArray) (k0 : Key)
          (sys0 : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest),
          Cryptix.CertiFRI.P3.Wire.decodeKey vk0 = some k0 ∧
          k0.toPinnedSystem = some sys0 ∧
          Pinned.keyOk k0 = false ∧
          Pinned.keyHasUnsegmentedRom k0 = true ∧
          P0.keyChecksPinnedImported .ultraZk vk0
            Refine.EndToEnd.ConstructiveMultiHopE2E.demoUnsegRomTrace false true = true) ∧
       (∀ {m : ℕ} {progA : Aiur.Modules.Program Ix.Cert.MultiStark.Fp}
          {kA : Key} {TA : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks}
          {sysA : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
          {kV : Key} {TV : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks}
          {sysV : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
          {idxV rowCap : Nat}
          {AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)) →
            (List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → List Ix.Cert.Aggr.Recursion.ByteNode → Prop) →
            Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode → Prop}
          {InnerFails : (Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns →
            Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode) →
            Ix.Cert.Aggr.Recursion.ByteNode → ℕ →
            Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Prop}
          (hops : Fin (m + 1) → Refine.EndToEnd.ConstructiveMultiHopE2E.ConstructiveNarrowHop),
          Refine.EndToEnd.ConstructiveMultiHopE2E.ValidMultiHopSchedule hops →
          (∀ i, (hops i).isTransparent = true) →
          Refine.EndToEnd.CompiledIxVMDlcOuterE2E.InnerPcd123Bound
            kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails →
          Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.MultiHopTransparentOuterPcdConclusion
            hops kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails)) := by
  obtain ⟨P0, vk0, k0, sys0, vk1, k1, sys1, _, _, hdec0, hpin0, _, hnk0, hunseg0, _, _, _, _, _,
    hchk0, hdec1, hsys1, _, _, _, _⟩ :=
    Refine.EndToEnd.ConstructiveMultiHopE2E.demoPinnedBalanced_2hop_key_nonvacuity
  obtain ⟨P0u, vk0u, k0u, sys0u, _, hdec0u, hpin0u, _, hnk0u, hunseg0u, _, _, hchk0u⟩ :=
    Refine.EndToEnd.ConstructiveMultiHopE2E.demoPinnedUltraZk_key_nonvacuity
  exact ⟨⟨⟨P0, vk0, k0, sys0, vk1, k1, sys1, hdec0, hpin0, hnk0, hunseg0, hchk0, hdec1, hsys1⟩,
    ⟨P0u, vk0u, k0u, sys0u, hdec0u, hpin0u, hnk0u, hunseg0u, hchk0u⟩,
    fun hops hSched hTrans hInner =>
      Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.multiHop_transparent_outer_pcd_compose
        hops hSched hTrans hInner⟩⟩

/-- **Witness 7 (`Refine.EndToEnd.CompressWrapMultiHopE2E`, `Refine.EndToEnd.ShippedCompressWrapMultiHopE2E`):**
Inhabits both `k = 2` `CompressWrap` `hClose` key witnesses (`balanced` and `ultraZk`, explicitly
discharging `WireBridge.keyRowWeightsMirrorOk` via `keyRowWeightsMirrorOk_of_lookups_empty`)
and the shipped 2-hop pinned-to-unpinned VK chain witness. -/
theorem nonempty_compressWrap_and_shippedMultiHop_with_keyRowWeightsMirrorOk :
    Nonempty
      ((∃ (kb vkDig : Fin 2 → ByteArray) (key0 : Key) (P1 : Cryptix.CertiFRI.Stark.Profile)
          (pre1 : Cryptix.CertiFRI.Stark.Preset)
          (T1 : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks),
          (∀ i : Fin 2, (_root_.AddressV05.blake3Pure (kb i)).hash = vkDig i) ∧
          Cryptix.CertiFRI.P3.Wire.decodeKey (kb 0) = some key0 ∧
          Pinned.keyOk key0 = true ∧
          Pinned.keyHasUnsegmentedRom key0 = false ∧
          WireBridge.keyRowWeightsMirrorOk key0 = true ∧
          FixedTables.programKeyBoundsOk (kb 0) = true ∧
          pre1 = .balanced ∧
          P1.keyChecksPinnedImported pre1 (kb 1) T1 false true = true) ∧
       (∃ (kb vkDig : Fin 2 → ByteArray) (key0 : Key) (P1 : Cryptix.CertiFRI.Stark.Profile)
          (pre1 : Cryptix.CertiFRI.Stark.Preset)
          (T1 : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks),
          (∀ i : Fin 2, (_root_.AddressV05.blake3Pure (kb i)).hash = vkDig i) ∧
          Cryptix.CertiFRI.P3.Wire.decodeKey (kb 0) = some key0 ∧
          Pinned.keyOk key0 = true ∧
          Pinned.keyHasUnsegmentedRom key0 = false ∧
          WireBridge.keyRowWeightsMirrorOk key0 = true ∧
          FixedTables.programKeyBoundsOk (kb 0) = true ∧
          pre1 = .ultraZk ∧
          P1.keyChecksPinnedImported pre1 (kb 1) T1 false true = true) ∧
       (∃ (kb0 kb1 : ByteArray) (k0 k1 : Key),
          Cryptix.CertiFRI.P3.Wire.decodeKey kb0 = some k0 ∧
          Cryptix.CertiFRI.P3.Wire.decodeKey kb1 = some k1) ∧
       WireBridge.keyRowWeightsMirrorOk
         { WireBridge.emptyLookupWitnessKey with circuits := #[] } = true) := by
  obtain ⟨kbB, vkB, k0B, P1B, pre1B, _, _, T1B, hBdig, hBdec0, hBkey0, hBunseg0, hBwt0,
    hBbnd0, hBpre, _, _, _, _, _, _, _, _, _, _, hBchk1⟩ :=
    Refine.EndToEnd.CompressWrapMultiHopE2E.nonvacuous_compressWrap_k2_hClose_keys_balanced
  obtain ⟨kbU, vkU, k0U, P1U, pre1U, _, _, T1U, hUdig, hUdec0, hUkey0, hUunseg0, hUwt0,
    hUbnd0, hUpre, _, _, _, _, _, _, _, _, _, _, hUchk1⟩ :=
    Refine.EndToEnd.CompressWrapMultiHopE2E.nonvacuous_compressWrap_k2_hClose_keys_ultraZk
  obtain ⟨_, _, _, _, kb0, kb1, k0, k1, _, _, _, _, _, _,
    _, _, _, _, _, hdec0, _, _, _, _, _, _, _, _, _, hdec1, _, _, _, _, _, _, _, _⟩ :=
    Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.nonvacuous_shipped_multihop_2hop_pinned_to_unpinned_vkChain
  exact ⟨⟨⟨kbB, vkB, k0B, P1B, pre1B, T1B,
      hBdig, hBdec0, hBkey0, hBunseg0, hBwt0, hBbnd0, hBpre, hBchk1⟩,
    ⟨kbU, vkU, k0U, P1U, pre1U, T1U,
      hUdig, hUdec0, hUkey0, hUunseg0, hUwt0, hUbnd0, hUpre, hUchk1⟩,
    ⟨kb0, kb1, k0, k1, hdec0, hdec1⟩,
    WireBridge.keyRowWeightsMirrorOk_of_lookups_empty
      (k := { WireBridge.emptyLookupWitnessKey with circuits := #[] }) (by simp)⟩⟩

/-- **Witness 8 (`Refine.EndToEnd.CompiledIxVMDlcOuterE2E`, `Refine.EndToEnd.CompiledIxVMDlcWitness`):**
Inhabits the concrete `FibCert` / `K1.fib` Shape-17 DLC witness suite (`fib(0) = 0`,
`fib(1) = 1`, `fib(5) = 5`, `fib(10) = 55`, plus negative control `fibDlc_no_pinnedTree_5_6`),
Finding 48's root-linked empty-claim control `not_pcdFibDlcRootFails_empty_claims`, and
`CompiledIxVMDlcOuterE2E.OuterTransparent124Bound.mono`. -/
theorem nonempty_dlcOuterE2E_and_fibDlcWitness :
    Nonempty
      (Refine.EndToEnd.CompiledIxVMDlcWitness.FibDlcWitnessFacts
         Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcCanonicalVkDigest ∧
       IsEmpty (AggregateSpec.PinnedAcceptedAggrTree
         (Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcAggrSemantics
           Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcCanonicalVkDigest)
         Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcBatchClaim
         (.dynamicLinkStmt (Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcStmt
           Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlcCanonicalVkDigest 5 6))) ∧
       (∀ (hΩ : Ix.Kernel.VSet.OmegaUniverses.{0})
          (vkFib : _root_.Address) (kA kV : Key) (idxV : ℕ)
          (ch : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns →
            Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode)
          (n₀ : Ix.Cert.Aggr.Recursion.ByteNode) (d : ℕ)
          (l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns),
          n₀.2.1 = ByteArray.empty →
          ¬ Refine.EndToEnd.CompiledIxVMDlcWitness.PcdFibDlcRootFails hΩ vkFib kA kV idxV ch n₀ d l) ∧
       (∀ {Pf : Cryptix.CertiFRI.Stark.Profile} {keyO : Key}
          {sysO : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
          {TO : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks}
          {S₁ S₂ : Cryptix.CertiFRI.Stark.BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest → Prop},
          Refine.EndToEnd.CompiledIxVMDlcOuterE2E.OuterTransparent124Bound Pf keyO sysO TO S₁ →
          (∀ pre, S₁ pre → S₂ pre) →
          Refine.EndToEnd.CompiledIxVMDlcOuterE2E.OuterTransparent124Bound Pf keyO sysO TO S₂)) := by
  have hSum := Refine.EndToEnd.CompiledIxVMDlcWitness.fibDlc_concrete_nonvacuity_summary
  exact ⟨⟨hSum.1, hSum.2.2.2.2.1,
    fun hΩ vkFib _ _ _ _ _ _ _ h =>
      Refine.EndToEnd.CompiledIxVMDlcWitness.not_pcdFibDlcRootFails_empty_claims hΩ vkFib h,
    fun h himp => Refine.EndToEnd.CompiledIxVMDlcOuterE2E.OuterTransparent124Bound.mono h himp⟩⟩

/-- **Witness 9 (`Refine.EndToEnd.CompiledIxVMOuterExtract` — Finding 49 Tamper Sensitivity):**
Inhabits all 6 Finding 49 key- and pin-binding anti-vacuity controls for `InnerAggrKeyBound`
(rejects empty `progA`), `ShippedHopsBindPins` (rejects tampered pin VK digest, tampered wide
entry metadata, tampered hop-0 and hop-`i.succ` `FixedHop` predecessor keys), and
`MultiHopExtractedChainValid` (rejects tampered inner aggregator key `kA`). -/
theorem nonempty_outerExtract_finding49_keyAndPinBinding :
    Nonempty
      ((∀ kA : Key, ¬ Refine.EndToEnd.CompiledIxVMOuterExtract.InnerAggrKeyBound ⟨[], []⟩ kA) ∧
       (∀ {m : ℕ} {kA : Key}
          {hops : Fin (m + 1) → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedNarrowHop}
          {pins : Fin m → Ix.Cert.MultiStark.OuterCompact.OuterHopPin}
          (i : Fin m),
          (_root_.AddressV05.blake3Pure (hops i.castSucc).vkBytes).hash ≠ (pins i).vkDigest →
          ¬ Refine.EndToEnd.CompiledIxVMOuterExtract.ShippedHopsBindPins kA hops pins) ∧
       (∀ {m : ℕ} {kA : Key}
          {hops : Fin (m + 1) → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedNarrowHop}
          {pins : Fin m → Ix.Cert.MultiStark.OuterCompact.OuterHopPin}
          {predKey : ByteArray} {hsz : predKey.size < 2 ^ 64},
          Refine.EndToEnd.CompiledIxVMOuterExtract.shippedNarrowHopOuterProg (hops 0) =
            .fixedHop predKey hsz →
          predKey ≠ Cryptix.CertiFRI.P3.Wire.encodeKey kA →
          ¬ Refine.EndToEnd.CompiledIxVMOuterExtract.ShippedHopsBindPins kA hops pins) ∧
       (∀ {m : ℕ} {kA : Key}
          {hops : Fin (m + 1) → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedNarrowHop}
          {pins : Fin m → Ix.Cert.MultiStark.OuterCompact.OuterHopPin}
          (i : Fin m),
          (pins i).tiling2Spec? = none →
          ((pins i).entryCallChannel ≠ 1 ∨
            (pins i).entryFnIndex ≠
              (hops i.castSucc).toCompressWrapNarrowHop.base.idOf
                (hops i.castSucc).toCompressWrapNarrowHop.extName) →
          ¬ Refine.EndToEnd.CompiledIxVMOuterExtract.ShippedHopsBindPins kA hops pins) ∧
       (∀ {m : ℕ} {kA : Key}
          {hops : Fin (m + 1) → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedNarrowHop}
          {pins : Fin m → Ix.Cert.MultiStark.OuterCompact.OuterHopPin}
          {predKey : ByteArray} {hsz : predKey.size < 2 ^ 64} (i : Fin m),
          Refine.EndToEnd.CompiledIxVMOuterExtract.shippedNarrowHopOuterProg (hops i.succ) =
            .fixedHop predKey hsz →
          predKey ≠ (hops i.castSucc).vkBytes →
          ¬ Refine.EndToEnd.CompiledIxVMOuterExtract.ShippedHopsBindPins kA hops pins) ∧
       (∀ {m : ℕ} {progA : Aiur.Modules.Program Ix.Cert.MultiStark.Fp}
          {hops : Fin (m + 1) → Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.ShippedNarrowHop}
          {pins : Fin m → Ix.Cert.MultiStark.OuterCompact.OuterHopPin}
          {preparedA : Aiur.Modules.Prepared progA}
          {argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)}
          {execChildren : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
            List Ix.Cert.Aggr.Recursion.ByteNode → Prop}
          {kA kV : Key} {vkDig cb : Fin (m + 1) → ByteArray}
          {InnerFails : (Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns →
            Ix.Cert.Aggr.Recursion.ByteNode → List Ix.Cert.Aggr.Recursion.ByteNode) →
            Ix.Cert.Aggr.Recursion.ByteNode → ℕ →
            Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns → Prop}
          {Valid : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns →
            Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m → Prop}
          {ch : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns →
            Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m →
            List (Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m)}
          {n₀ : Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractNode m} {d : ℕ}
          {l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns},
          vkDig 0 ≠ (_root_.AddressV05.blake3Pure (Cryptix.CertiFRI.P3.Wire.encodeKey kA)).hash →
          ¬ Refine.EndToEnd.CompiledIxVMOuterExtract.MultiHopExtractedChainValid
              hops pins preparedA argsOf execChildren kA kV vkDig cb InnerFails Valid ch n₀ d l)) := by
  exact ⟨⟨Refine.EndToEnd.CompiledIxVMOuterExtract.not_innerAggrKeyBound_empty_progA,
    fun i hne => Refine.EndToEnd.CompiledIxVMOuterExtract.not_shippedHopsBindPins_of_tampered_pinDigest i hne,
    fun h0 hne => Refine.EndToEnd.CompiledIxVMOuterExtract.not_shippedHopsBindPins_of_tampered_fixedHop0 h0 hne,
    fun i hnone hne =>
      Refine.EndToEnd.CompiledIxVMOuterExtract.not_shippedHopsBindPins_of_tampered_wideEntry i hnone hne,
    fun i hprogS hne =>
      Refine.EndToEnd.CompiledIxVMOuterExtract.not_shippedHopsBindPins_of_tampered_fixedHopSucc i hprogS hne,
    fun hne => Refine.EndToEnd.CompiledIxVMOuterExtract.not_multiHopExtractedChainValid_of_tampered_kA hne⟩⟩

/-- **Witness 10 (`Refine.EndToEnd.CompiledIxVMQrom`, `Refine.EndToEnd.CompiledIxVMOuterQrom`,
`Refine.EndToEnd.CompiledIxVMFullQrom`, `Refine.EndToEnd.CompiledIxVMShippedOuterQrom`,
`Ix.Cert.MultiStark.BatchLogDeg23`):**
Inhabits both shipped 2-hop QROM (`61.5b` and `64.0b`) pinned-to-unpinned VK chain non-vacuity
witnesses, concrete `BatchLogDeg23.outerCompact64MaxLogDegree` & `logDegreesLeB_iff`, concrete
`twoCircuitStepMax` / `threeCircuitStepMax` / `fourCircuitStepMax` sponge step bounds on the
pinned inner binary key, and live rotated v0.6 `shipped_ixvm_c_driver_opt_ok` bounds. -/
theorem nonempty_qrom_stack_and_batchLogDeg23 :
    Nonempty
      ((∃ (P0 P1 : Cryptix.CertiFRI.Stark.Profile) (kb0 kb1 : ByteArray) (k0 : Key)
          (T0 T1 : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks)
          (vkDig : Fin 2 → ByteArray),
          Cryptix.CertiFRI.P3.Wire.decodeKey kb0 = some k0 ∧
          P0.keyChecksPinnedImported .balanced kb0 T0 false true = true ∧
          P1.keyChecksOneShardImported .balanced kb1 T1 false true = true ∧
          (_root_.AddressV05.blake3Pure kb0).hash = vkDig 1 ∧
          (vkDig 1).size = 32) ∧
       (∃ (k0 k1 : Key)
          (sys0 sys1 : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest)
          (vkDig : Fin 2 → ByteArray),
          k0.toPinnedSystem = some sys0 ∧
          k1.toSystem = some sys1 ∧
          (_root_.AddressV05.blake3Pure (Cryptix.CertiFRI.P3.Wire.encodeKey k0)).hash = vkDig 1 ∧
          (vkDig 1).size = 32) ∧
       (Ix.Cert.MultiStark.BatchLogDeg23.outerCompact64MaxLogDegree false "balanced" = some 22 ∧
        Ix.Cert.MultiStark.BatchLogDeg23.outerCompact64MaxLogDegree true "balanced" = some 21 ∧
        Ix.Cert.MultiStark.BatchLogDeg23.outerCompact64MaxLogDegree false "unknown" = none ∧
        ∀ cap logDegrees,
          Ix.Cert.MultiStark.BatchLogDeg23.logDegreesLeB cap logDegrees = true ↔
            ∀ k ∈ logDegrees, k ≤ cap) ∧
       (let B := (Pinned.aiurProfile Refine.EndToEnd.CompressWrapMultiHopE2E.nonvacuousInnerBinaryKey).bounds
        Refine.EndToEnd.CompiledIxVMQrom.twoCircuitStepMax B B =
          Cryptix.CertiFRI.Exec.Stark.pinnedSpongeMaxSteps B.toBounds 32 ∧
        Refine.EndToEnd.CompiledIxVMOuterQrom.threeCircuitStepMax B B B =
          Cryptix.CertiFRI.Exec.Stark.pinnedSpongeMaxSteps B.toBounds 32 ∧
        Refine.EndToEnd.CompiledIxVMFullQrom.fourCircuitStepMax B B B B =
          Cryptix.CertiFRI.Exec.Stark.pinnedSpongeMaxSteps B.toBounds 32) ∧
       CertifiedBuild.checkStaticHfuelParametric true (2 ^ 39) (2 ^ 62 - 1) 1706 5 63 256 1 54
         29279994647674880 16 true = true) := by
  obtain ⟨P0, P1, kb0, kb1, k0, _, _, _, T0, T1, vkDig,
    hdec0, _, _, _, _, hchk0, _, _, _, hchk1, hdig, hsz⟩ :=
    Refine.EndToEnd.CompiledIxVMShippedOuterQrom.nonvacuous_shippedQrom61_5_2hop_pinned_to_unpinned_vkChain
  obtain ⟨_, _, k0', k1', sys0', sys1', _, _, _, _, vkDig',
    _, _, _, hpin0', _, _, _, _, _, _, _, _, _, hsys1', _, _, _, _, hdig', hsz'⟩ :=
    Refine.EndToEnd.CompiledIxVMShippedOuterQrom.nonvacuous_shippedQrom64_2hop_pinned_to_unpinned_vkChain
  exact ⟨⟨⟨P0, P1, kb0, kb1, k0, T0, T1, vkDig, hdec0, hchk0, hchk1, hdig, hsz⟩,
    ⟨k0', k1', sys0', sys1', vkDig', hpin0', hsys1', hdig', hsz'⟩,
    ⟨by decide, by decide, by decide, Ix.Cert.MultiStark.BatchLogDeg23.logDegreesLeB_iff⟩,
    ⟨max_self _, by simp [Refine.EndToEnd.CompiledIxVMOuterQrom.threeCircuitStepMax],
      by simp [Refine.EndToEnd.CompiledIxVMFullQrom.fourCircuitStepMax]⟩,
    IxCCAiur.IxVM.CompiledDriverBridge.shipped_ixvm_c_driver_opt_ok.2.2.2.2⟩⟩

/-- **Witness 11 (`IxCC.AiurBackend.PartitionCoherence`, `IxCC.AiurBackend.BidirectionalClaim`,
`WireBridge.Row11`):**
Inhabits the concrete 1-shard topological execution DAG witness (`topoExecDAG_one_shard_witness`),
the concrete unconditional Goldilocks `fib(5) = 5` bidirectional witness
(`BidirectionalClaim.fib_5_unconditional_forward_and_backward`), concrete `WireBridge.Row11`
wire-cap & `finalPoly_bytes_le_wire` bounds, and `WireBridge.keyRowWeightsMirrorOk`
(`keyRowWeightsMirrorOk_empty_rfl`, `keyRowWeightsMirrorOk_with_commit`). -/
theorem nonempty_sq8Coherence_bidirectionalClaim_and_row11 :
    Nonempty
      ((∀ (W : Type) [Ix.Kernel.SetTheory W],
          ∃ (st : IxCCAiur.IxVM.ClaimVerify.LoadedEnv)
            (a : IxCCAiur.IxVM.Wire.Addr64)
            (ci : Ix.Kernel.ConstantInfo .anon)
            (res1 : Ix.Kernel.FinalEnv .anon × Ix.Kernel.Env .anon),
            IxCC.AiurBackend.PartitionCoherence.TopoExecDAG default Ix.Kernel.Env.empty
              [(st, [a], res1)] ⟨[ci]⟩ ∧
            Ix.Kernel.Consistent ⟨[ci]⟩) ∧
       (∀ y < IxCC.AiurBackend.Lower.natLimit,
          IxCC.AiurBackend.BidirectionalClaim.CheckMemoAcceptsFibSource 5 y → y = 5) ∧
       (WireBridge.Row11.wireSizeCap = 2 ^ 64 ∧
        WireBridge.Row11.blake3BufferLimit = 1024 * 2 ^ 64 ∧
        8 * Ix.Cert.MultiStark.MAX_BATCH_ROWS + 7 ≤ WireBridge.Row11.wireSizeCap ∧
        ∀ {pb : ByteArray} {a : Cryptix.CertiFRI.P3.Wire.PinnedBatch}
          {P : Cryptix.CertiFRI.P3.Wire.ShardProof},
          Cryptix.CertiFRI.P3.Wire.decodeBatchPinned pb = some a →
          P ∈ a.batch.proofs →
          24 * P.openingProof.finalPoly.size ≤ pb.size) ∧
       WireBridge.keyRowWeightsMirrorOk WireBridge.emptyLookupWitnessKey = true ∧
       WireBridge.keyRowWeightsMirrorOk
         { WireBridge.emptyLookupWitnessKey with preprocessedCommit := none } = true) := by
  exact ⟨⟨fun W _ => by
      obtain ⟨res1, hDAG, _, _, hCons, _⟩ :=
        IxCC.AiurBackend.PartitionCoherence.topoExecDAG_one_shard_witness W
      exact ⟨_, _, _, res1, hDAG, hCons⟩,
    IxCC.AiurBackend.BidirectionalClaim.fib_5_unconditional_forward_and_backward.2,
    ⟨rfl, rfl, by decide, fun ha hP => WireBridge.Row11.finalPoly_bytes_le_wire ha hP⟩,
    WireBridge.keyRowWeightsMirrorOk_empty_rfl,
    (WireBridge.keyRowWeightsMirrorOk_with_commit WireBridge.emptyLookupWitnessKey none).trans
      WireBridge.keyRowWeightsMirrorOk_empty_rfl⟩⟩

set_option maxRecDepth 4096 in
/-- Concrete driver-bound & negative controls (`usesBytesPrimLibrary = false → ¬ GuardedLinked`,
claim uniqueness, duplicate-key / missing-child / empty-claims rejection,
`eight_hop_sub_one`) paired with explicitly labeled conditional theorem-applicability checks for
the legacy `StreamBindings.{Implementations, GuardedImplementations, GuardedLinked, Linked,
ScalarEncoder}`, `OuterAggrExtract.Result`, and `ChildKnowledge` / `UniformChain` manifest
families (whose full linked-program premises are discharged by the live `IxVM-C` build, not
reconstructed as toy instances here). -/
theorem nonempty_stream_and_extraction_controls :
    Nonempty
      (InlineFuseDriverBridge.inlineFuseDepthBound InlineFuseDriverBridge.u32SpecDepth
          (BoundHookBelow.groupedCallDepth (2 ^ 39) 1706 5) ≤ Lower.natLimit ∧
       CertifiedBuild.checkStaticHfuelParametric true (2 ^ 39) (2 ^ 62 - 1)
         1706 5 63 256 1 54 29279994647674880 InlineFuseDriverBridge.u32SpecDepth true = true ∧
       (∀ l : Driver.TypedLinked, BytesPrimLink.usesBytesPrimLibrary l.lowered.program.functions = false →
         ¬ IxCC.AiurBackend.StreamBindings.GuardedLinked l) ∧
       (∀ l, IxCC.AiurBackend.StreamBindings.checkLinked l = true →
         IxCC.AiurBackend.StreamBindings.GuardedLinked l) ∧
       (∀ l, IxCC.AiurBackend.StreamBindings.Linked l →
         IxCC.AiurBackend.StreamBindings.GuardedLinked l) ∧
       (∀ P cert plan s skip lp fns d ids spec? codecs closed extSet sub ret slope slack cap,
         IxCC.AiurBackend.StreamBindings.Implementations (F := Driver.F)
           P cert plan s skip lp fns d ids spec? codecs →
         TypedGadgets.FieldCompatible64 Driver.F →
         InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true →
         KernelPrimSpec.checkKernelPrimWorld s = true →
         BytesPrimSpec.checkBytesPrimWorld s = true →
         Blake3Spec.checkBlake3World s = true →
         StreamElimStageB.checkStreamElimStageABBridge s skip lp fns d
           (ids.map Lower.funName) closed extSet sub ret spec? codecs = true →
         63 ≤ slope → 139 ≤ slack → cap ≤ Lower.natLimit →
         CodecBytesBoundSound.BigBoundHookBelow P cert plan
           (StreamElimStageB.virtualOrigWorldAB
             (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns)
             lp d (ids.map Lower.funName) spec? codecs) ids (some (slope, slack)) cap) ∧
       (∀ encoder P cert plan s skip lp fns d ids spec? codecs closed extSet sub ret slope slack cap,
         IxCC.AiurBackend.StreamBindings.GuardedImplementations (F := Driver.F)
           encoder P cert plan s skip lp fns d ids spec? codecs →
         TypedGadgets.FieldCompatible64 Driver.F →
         InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s = true →
         KernelPrimSpec.checkKernelPrimWorld s = true →
         BytesPrimSpec.checkBytesPrimWorld s = true →
         Blake3Spec.checkBlake3World s = true →
         StreamElimStageB.checkStreamElimStageABBridge s skip lp fns d
           (ids.map Lower.funName) closed extSet sub ret spec? codecs = true →
         63 ≤ slope → 139 ≤ slack → cap ≤ Lower.natLimit →
         IxCC.AiurBackend.StreamBindings.ScalarHook encoder P cert plan
           (StreamElimStageB.virtualOrigWorldAB
             (InlineFuseDriverBridge.unfusedWorldExcept skip s.world fns)
             lp d (ids.map Lower.funName) spec? codecs) ids (some (slope, slack)) cap) ∧
       (∀ l fuel idx slope slack cap front fold,
         IxCC.AiurBackend.StreamBindings.GuardedLinked l →
         CertifiedBuild.CertifiedCutoverFusedStreamHyps l fuel idx front fold →
         63 ≤ slope → 139 ≤ slack → cap ≤ Lower.natLimit →
         ∀ lp run desc, l.loweredRaw? = some lp → l.loweredPreFuse? = some run →
           l.paramsDesc? = some desc → l.bigNatPlan.isEmpty = false →
           let w := StreamElimStageB.computeStageABWitnesses l.prepared.environment.source
             lp run.program.functions desc.byteListDesc (l.boundFunIds.map Lower.funName)
           BigNatWholeProof.GuardedHookBelow (StructuredEntry.functionsOnly l.firWork)
             l.lowered.cert l.bigNatPlan
             (StreamElimStageB.virtualOrigWorldAB
               (InlineFuseDriverBridge.unfusedWorldExcept [l.entry]
                 l.prepared.environment.source.world run.program.functions)
               lp desc.byteListDesc (l.boundFunIds.map Lower.funName) w.2.2.2.2.1 w.2.2.2.2.2)
             l.boundFunIds (some (slope, slack)) cap) ∧
       (∀ P cert plan w g fd n slope slack vs ws h h' r,
         IxCC.AiurBackend.StreamBindings.ScalarEncoder (F := Driver.F) P cert plan w g →
         Gadgets.FieldCompatible Driver.F →
         KernelPrimSpec.KernelPrimWorld w →
         P.fun? g = some fd →
         BigNatWholeProof.BTVRs P cert plan (BigNatWholeProof.bigFast P cert) h
           (BigNatWholeProof.paramBigReps cert plan (BigNatWholeProof.bigFast P cert) g fd) vs ws →
         Backward.EvalFnN w n
           (Lower.qualified (Lower.funName g)) ws h r h' →
         IxCC.AiurBackend.ScalarGuard.Allowed g g vs →
         ∃ k v, BigNatWholeProof.RelClockBound (some (slope, slack)) (n + 1) k ∧
           IxCC.Fir.evalCall P k g vs = .ok v ∧
           BigNatWholeProof.BTVR P cert plan (BigNatWholeProof.bigFast P cert) h'
             (BigNatWholeProof.retBigRep cert plan (BigNatWholeProof.bigFast P cert) g) v r) ∧
       (∀ P cert plan w g, IxCC.AiurBackend.StreamBindings.ScalarEncoder
          (F := Driver.F) P cert plan w g → (P.fun? g).isSome = true) ∧
       (∀ g P cert plan s skip lp fns d ids spec codecs,
         IxCC.AiurBackend.StreamBindings.GuardedImplementations (F := Driver.F)
           g P cert plan s skip lp fns d ids spec codecs → g ∈ ids) ∧
       (∀ i n a b a' b', Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim i n a b →
         Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim i n a' b' → a = a' ∧ b = b') ∧
       (∀ k, Refine.EndToEnd.CompiledIxVMAggrChecks.checkKeys k k = false) ∧
       (∀ kA kV i j blob n, Refine.EndToEnd.CompiledIxVMAggrChecks.checkObserved
         kA kV i j blob (fun _ => none) 1 n = false) ∧
       (∀ kA kV i j blob raw n, Refine.EndToEnd.CompiledIxVMAggrChecks.checkObserved
         kA kV i j blob raw 0 n = false) ∧
       (∀ (LeafConcl : Ix.Cert.IxVMBridge.Digest8 → Prop) pre kA kV i j valid ko cp d l,
         ¬ Refine.EndToEnd.CompiledIxVMOuterAggrExtract.Result LeafConcl pre kA kV i j valid
           (fun _ _ => []) ko cp d l) ∧
       (∀ {LeafConcl : Ix.Cert.IxVMBridge.Digest8 → Prop} {pre kA kV idxA idxV Valid ch ko cp d l rA cb},
         Refine.EndToEnd.CompiledIxVMOuterAggrExtract.Result LeafConcl pre kA kV idxA idxV Valid ch ko cp d l →
         kA.preprocessedCommit = some #[rA] →
         cb.size < 2 ^ 35 →
         Ix.Cert.IxVMBridge.batchClaimsFp (pre cp) =
           [(1 : Ix.Cert.MultiStark.Fp) :: (Ix.Cert.ProgramBridge.recursionEntryIndex : Ix.Cert.MultiStark.Fp) ::
             (List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8V05 (_root_.AddressV05.blake3Pure (Cryptix.CertiFRI.P3.Wire.encodeKey kA))) ++
              List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8V05 (_root_.AddressV05.blake3Pure cb)))] →
         (∃ m, ch l (.outer ko cp) = [.inner m] ∧ m.1 = Cryptix.CertiFRI.P3.Wire.encodeKey kA ∧ m.2.1 = cb ∧
           Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV m ∧
           (∃ ad od, Refine.EndToEnd.CompiledIxVMAggrExtract.BoundClaim idxA m ad od) ∧
           (Refine.EndToEnd.CompiledIxVMAggrExtract.Complete kA kV
             (Refine.EndToEnd.CompiledIxVMOuterExtract.projectInnerCh ch) l m d →
             Refine.EndToEnd.CompiledIxVMAggrExtract.Extracted LeafConcl kA kV idxA idxV
               (Refine.EndToEnd.CompiledIxVMOuterExtract.projectInnerCh ch) l m d)) ∨
         (∃ x, x ≠ Cryptix.CertiFRI.P3.Wire.encodeKey kA ∧
           _root_.AddressV05.blake3Pure x = _root_.AddressV05.blake3Pure (Cryptix.CertiFRI.P3.Wire.encodeKey kA)) ∨
         (∃ x, x ≠ cb ∧ _root_.AddressV05.blake3Pure x = _root_.AddressV05.blake3Pure cb)) ∧
       (∀ ap ad vk proof, ¬ Refine.EndToEnd.CompiledIxVMAggrExecution.ChildResult ap ad
         (vk, ByteArray.empty, proof)) ∧
       (∀ ap ad n (k : Key) root, Refine.EndToEnd.CompiledIxVMAggrExecution.ChildResult ap ad n →
         n.1 = Cryptix.CertiFRI.P3.Wire.encodeKey k → Cryptix.CertiFRI.P3.Wire.decodeKey n.1 = some k →
         k.preprocessedCommit = some #[root] →
         ∃ kind dig, Refine.EndToEnd.CompiledIxVMAggrExecution.ChildClaim ap ad n kind dig ∧
           (Refine.EndToEnd.CompiledIxVMAggrExecution.checkChildKey n.1
             (Refine.EndToEnd.CompiledIxVMAggrExecution.childWidth kind) = true →
             kind = 1 → Refine.EndToEnd.CompiledIxVMAggrExecution.checkEntry ap.aggrIdx n = true)) ∧
       (∀ (G : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Domain)
          (parent child : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G)
          (q q' : ℕ) (δ : ℝ),
          Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge parent child q q' δ →
          ∀ A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q,
            A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild parent child) ≤ δ) ∧
       (∀ (G : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Domain)
          (n budget k q : ℕ) (κ δ ε : ℝ)
          (start child : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement G)
          (c : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Circuit G),
          Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain n κ start budget child q k →
          ∀ (hop : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Hop c)
          (rows : G.D → Refine.EndToEnd.CompiledIxVMRecursiveQrom.Rows),
          (∀ ds, Refine.EndToEnd.CompiledIxVMRecursiveQrom.Edge hop.link.base (child.vk ds) (child.rows ds) (rows ds)) →
          c.total q ≤ n →
          (∀ A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q,
            A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild
              (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap c hop.key rows) child) ≤ δ) →
          (∀ A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q,
            A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Ambiguous
              (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap c hop.key rows) child) ≤ ε) →
          δ + ε ≤ κ →
          Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain n κ start budget
            (Refine.EndToEnd.CompiledIxVMRecursiveQrom.wrap c hop.key rows) q (k + 1)) ∧
       (∀ (G : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Domain) (q : ℕ)
            (A : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine G q) parent child,
          ∃ read, A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.DecodeMiss parent child read) ≤
            A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild parent child) +
            Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor parent child *
              A.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Conflict parent child)) ∧
       (63 / 64 : ℝ) * (((2 ^ 62 : ℕ) : ℝ) ^ 2 / 2 ^ 125) + 8 * (1 / 1024) < 1) := by
  refine ⟨⟨by decide, by decide, ?_, fun _ => IxCC.AiurBackend.StreamBindings.guardedLinked_of_check,
    fun _ h => IxCC.AiurBackend.StreamBindings.Linked.guarded h,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ impl fc lib hk hb h3 stage hs ht hc =>
      IxCC.AiurBackend.StreamBindings.Implementations.sound impl fc lib hk hb h3 stage hs ht hc,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ impl fc lib hk hb h3 stage hs ht hc =>
      IxCC.AiurBackend.StreamBindings.GuardedImplementations.sound impl fc lib hk hb h3 stage hs ht hc,
    fun _ _ _ _ _ _ _ _ impl cut hs ht hc =>
      IxCC.AiurBackend.StreamBindings.GuardedLinked.sound impl cut hs ht hc,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ enc fc kw hf args ev valid =>
      IxCC.AiurBackend.StreamBindings.ScalarEncoder.sound enc fc kw hf args ev valid,
    ?_, fun _ _ _ _ _ _ _ _ _ _ _ _ h => h.1, fun _ _ _ _ _ _ h h' => h.unique h', ?_,
    fun _ _ _ _ _ _ => Refine.EndToEnd.CompiledIxVMAggrChecks.absent_root _ _ _ _ _ _ _ _ rfl,
    Refine.EndToEnd.CompiledIxVMAggrChecks.zero_depth, ?_,
    fun h hkey hlen hcl =>
      Refine.EndToEnd.CompiledIxVMOuterAggrExtract.Result.known_target h hkey hlen hcl,
    ?_, ?_,
    fun _ _ _ _ _ _ h A => Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.noChild_le h A,
    fun _ _ _ _ _ _ _ _ _ _ _ prev hop rows edge cost blocked amb loss =>
      Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain.step_of_public
        prev hop rows edge cost blocked amb loss,
    fun _ _ A => Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine.minimum_cover A,
    Refine.EndToEnd.CompiledIxVMRecursiveQrom.eight_hop_sub_one (n := 2 ^ 62)
      (by norm_num) (by norm_num)⟩⟩
  · intro l h linked
    rcases linked with old | ⟨_, _, _, _, _, used, _⟩
    · cases h.symm.trans old.1
    · cases h.symm.trans used
  · intro P cert plan w g he
    cases he with
    | mk _ _ hfun => simp [hfun]
  · intro k
    simp [Refine.EndToEnd.CompiledIxVMAggrChecks.checkKeys]
  · intro _ _ _ _ _ _ _ _ _ _ _ h
    obtain ⟨_, he, _⟩ := h
    cases he
  · intro ap ad vk proof h
    obtain ⟨_, _, hc, _, _⟩ := h
    have he : Cryptix.CertiFRI.P3.Wire.decodeClaims ByteArray.empty = none := rfl
    rcases hc with ⟨_, _, ⟨_, hd, _⟩, _⟩ | ⟨_, _, _, ⟨_, hd, _⟩, _, _⟩ <;>
      cases he.symm.trans hd
  · intro ap ad n k root h hk hd hr
    obtain ⟨kind, dig, hc, hw⟩ :=
      Refine.EndToEnd.CompiledIxVMAggrExecution.ChildResult.family h hk hd hr
    exact ⟨kind, dig, hc, fun ok => (hw ok).2.2⟩

/-! ## Section 3: Mechanical Axiom Hygiene Locks (`#guard_msgs in #print axioms`) -/

/-- info: 'Refine.EndToEnd.NonVacuityWitnesses.liveIxvmCPinConstants_parity_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms liveIxvmCPinConstants_parity_ok

/-- info: 'Refine.EndToEnd.NonVacuityWitnesses.nonempty_livePinParity_and_sq8ConcreteArtifactWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonempty_livePinParity_and_sq8ConcreteArtifactWitness

/-- info: 'Refine.EndToEnd.NonVacuityWitnesses.nonempty_certifiedBindings22_subset_and_compiledIxVM128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonempty_certifiedBindings22_subset_and_compiledIxVM128

/-- info: 'Refine.EndToEnd.NonVacuityWitnesses.nonempty_compiledIxVMAggrE2E_rootLinked_and_handwrittenAggrPcd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonempty_compiledIxVMAggrE2E_rootLinked_and_handwrittenAggrPcd

/-- info: 'Refine.EndToEnd.NonVacuityWitnesses.nonempty_compiledIxVMOuterE2E_and_outerRefinements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonempty_compiledIxVMOuterE2E_and_outerRefinements

/-- info: 'Refine.EndToEnd.NonVacuityWitnesses.nonempty_frontendEndToEnd_outer_tiling2_multiHop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonempty_frontendEndToEnd_outer_tiling2_multiHop

/-- info: 'Refine.EndToEnd.NonVacuityWitnesses.nonempty_constructiveMultiHop_and_allShapes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonempty_constructiveMultiHop_and_allShapes

/-- info: 'Refine.EndToEnd.NonVacuityWitnesses.nonempty_compressWrap_and_shippedMultiHop_with_keyRowWeightsMirrorOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonempty_compressWrap_and_shippedMultiHop_with_keyRowWeightsMirrorOk

/-- info: 'Refine.EndToEnd.NonVacuityWitnesses.nonempty_dlcOuterE2E_and_fibDlcWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonempty_dlcOuterE2E_and_fibDlcWitness

/-- info: 'Refine.EndToEnd.NonVacuityWitnesses.nonempty_outerExtract_finding49_keyAndPinBinding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonempty_outerExtract_finding49_keyAndPinBinding

/-- info: 'Refine.EndToEnd.NonVacuityWitnesses.nonempty_qrom_stack_and_batchLogDeg23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonempty_qrom_stack_and_batchLogDeg23

/-- info: 'Refine.EndToEnd.NonVacuityWitnesses.nonempty_sq8Coherence_bidirectionalClaim_and_row11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonempty_sq8Coherence_bidirectionalClaim_and_row11

/-- info: 'Refine.EndToEnd.NonVacuityWitnesses.nonempty_stream_and_extraction_controls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonempty_stream_and_extraction_controls

section FixedControls

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure WireBridge
open Refine.Aggr Refine.SysDes

/-- One ten-word claim on channel 1 at entry 7, with an all-zero digest. -/
private def fixedClaimBytes : ByteArray :=
  let word (n : UInt8) := n :: List.replicate 7 (0 : UInt8)
  ⟨(word 1 ++ word 10 ++ word 1 ++ word 7 ++ List.replicate 64 0).toArray⟩

/-- A one-row test table. The varied fields exercise the offset and
field-element bounds independently of the key decoder. -/
private def sampleTable (offset width : Nat) : _root_.MultiStark.FixedIxvmKey.FlatIxvmTables :=
  { (default : _root_.MultiStark.FixedIxvmKey.FlatIxvmTables) with
    lookups := #[⟨offset, 0, 3⟩]
    circuits := #[#[0, 0, 0, 0, 0, 0, 1, 0, width, 0, 0, 0, 0]]
    nodes := #[.const 16, .const 4, .neg 0] }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
/-- Control the claim parser, entry binding, key-digest shape and the
recursive 18-word branch. An actual parent trace is still required to
supply the controller observations. -/
theorem nonempty_fixed_child_controls :
    Nonempty (
      (readClaims (ofBytes fixedClaimBytes.data.toList)).ok = 1 ∧
      Refine.EndToEnd.CompiledIxVMFixedGate.checkClaim 7 fixedClaimBytes = true ∧
      Refine.EndToEnd.CompiledIxVMFixedGate.checkClaim 8 fixedClaimBytes = false ∧
      (∀ (key : Key) cap m p, Pinned.batchPolicyOkWithCap cap key m p = true →
        Pinned.batchRowsOkWithCap cap key
          (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf p).batch.preamble = true) ∧
      (∀ (key : Key) cap, Pinned.batchPolicyOkWithCap cap key ByteArray.empty ByteArray.empty = false) ∧
      (∀ tbl kb pb, WireBridge.FixedChild.checkEntry tbl kb ByteArray.empty pb = false) ∧
      (∀ (dv r : SourceValue _root_.MultiStark.F) h h' cs, FieldArgsBounded cs callBound →
        ¬ ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_load_sys"
          [.field 1, dv, .field 0] h r h' cs) ∧
      (∀ (s : Source _root_.MultiStark.F) h r v m cs,
        Refine.Aggr.FixedClaims.check s = true → RepU64ListList h .nil r →
        ¬ ObsFn s.world "Aggregation::aggr_only_claim" [r] h v m cs) ∧
      (∀ s : Source _root_.MultiStark.F,
        s.program.sourceFunction? "Aggregation::aggr_verify_child_fixed" = none →
        Refine.Aggr.FixedDispatch.check s ≠ true) ∧
      (∀ s : Source _root_.MultiStark.F,
        s.program.sourceFunction? "FixedIxvmKey::verify_batch_fixed" = none →
        Refine.Aggr.FixedBatch.check s ≠ true) ∧
      (∀ (s : Source _root_.MultiStark.F) tbl sys,
        s.program.sourceFunction? "FixedIxvmKey::batch_challenges_fixed" = none →
        Refine.Aggr.FixedExecution.check s tbl sys ≠ true) ∧
      (∀ (s : Source _root_.MultiStark.F) tl,
        s.program.sourceFunction? "FixedIxvmKey::fixed_tlimbs" = none →
        Refine.Aggr.FixedLimbs.check s tl ≠ true) ∧
      (∀ (s : Source _root_.MultiStark.F) cap,
        s.program.sourceFunction? "FixedIxvmKey::fixed_prep_cap" = none →
        Refine.Aggr.FixedPrep.check s cap ≠ true) ∧
      (∀ (s : Source _root_.MultiStark.F) tbl C I,
        s.program.sourceFunction? "FixedIxvmKey::assert_shard_pins_shape_fixed" = none →
        Refine.Aggr.FixedPinRows.check s tbl C I ≠ true) ∧
      (∀ (s : Source _root_.MultiStark.F) C,
        s.program.sourceFunction? "FixedIxvmKey::assert_batch_pins_shape_fixed" = none →
        Refine.Aggr.FixedPinLoop.check s C ≠ true) ∧
      (∀ (s : Source _root_.MultiStark.F),
        s.program.sourceFunction? "FixedIxvmKey::verify_shards_fixed" = none →
        Refine.Aggr.FixedShardLoop.check s ≠ true) ∧
      Refine.Aggr.FixedBudget.countCheck (sampleTable 0 4) 0 .nil = true ∧
      (∀ (s : Source _root_.MultiStark.F) tbl sys,
        s.program.sourceFunction? "FixedIxvmKey::assert_row_budget_fixed" = none →
        Refine.Aggr.FixedBudget.check s tbl sys ≠ true) ∧
      Refine.Aggr.FixedLookup.payload (.const 16) = some 16 ∧
      Refine.Aggr.FixedLookup.payload (.neg 16) = none ∧
      Refine.Aggr.FixedRomPull.bounds (sampleTable 0 4) = true ∧
      Refine.Aggr.FixedRomPull.bounds (sampleTable (2 ^ 32) 4) = false ∧
      Refine.Aggr.FixedInputs.nodeOk (.var 1 0 0) = true ∧
      Refine.Aggr.FixedInputs.nodeOk (.var 1 Refine.p 0) = false ∧
      Refine.Aggr.FixedWeights.bounds (sampleTable 0 4) = true ∧
      Refine.Aggr.FixedWeights.bounds (sampleTable 0 Refine.p) = false ∧
      (∀ (s : Source _root_.MultiStark.F) tbl,
        s.program.sourceFunction? "FixedIxvmKey::verify_batch_fixed" = none →
        Refine.Aggr.FixedPolicy.programChecks s tbl ≠ true) ∧
      (∀ (s : Source _root_.MultiStark.F) (xs : Array Nat),
        (s.program.sourceFunction? "FixedIxvmKey::key_id").isSome = true →
        Refine.Aggr.FixedMaps.checkMap s "FixedIxvmKey::key_id" xs natV ≠ true) ∧
      (∀ (s : Source _root_.MultiStark.F) (d expected : Refine.Aggr.B2M16.Addr64) v h r m cs,
        Refine.Aggr.FixedKeyDigest.check s expected = true →
        Refine.Aggr.B2M16.RepAddr64 h d v → d ≠ expected →
        ¬ ObsFn s.world "FixedIxvmKey::assert_vk_digest" [v] h r m cs) ∧
      (∀ fuel kb h r, Refine.Aggr.ChildObserved fuel kb h r →
        ∃ cb : ByteArray, RepU64ListList h (readClaimsLax (ofBytes cb.data.toList)).val r ∧
          ∀ c, (readClaimsLax (ofBytes cb.data.toList)).val = .cons c .nil →
            u64ListLen c = 18 → cb.size = 160) ∧
      (∀ (aA : Refine.Aggr.B2M16.Addr64) (dv da r : SourceValue _root_.MultiStark.F) h h' cs,
        Refine.Aggr.B2M16.RepAddr64 h aA da →
        ObsFn MultiStarkSource.Aggregate.W "Aggregation::aggr_load_sys" [.field 1, dv, da] h r h' cs →
        FieldArgsBounded cs callBound →
        ∃ kb : ByteArray,
          kb.size ≤ 8 * callBound + 7 ∧
          (readSystem (ofBytes kb.data.toList)).ok = 1 ∧
          Refine.Aggr.B2M16.b2m16Addr kb.data.toList = aA) ∧
      (∀ (s : Source _root_.MultiStark.F) (da : Refine.Aggr.B2M16.Addr64)
          (dv dav sys key r : SourceValue _root_.MultiStark.F)
          h mid h' cs₁ cs₂ c,
        Refine.StarkVerifier.FixedSource.check s = true → Refine.Aggr.B2M16.RepAddr64 h da dav →
        ObsFn s.world "Aggregation::aggr_load_sys" [.field 1, dv, dav] h sys mid cs₁ →
        ObsFn s.world "Aggregation::aggr_verify_child" [sys, key] mid r h' cs₂ →
        FieldArgsBounded cs₁ callBound → FieldArgsBounded cs₂ callBound →
        RepU64ListList h' (.cons c .nil) r → u64ListLen c = 18 →
        ∃ kb cb : ByteArray, Refine.Aggr.B2M16.b2m16Addr kb.data.toList = da ∧ cb.size = 160 ∧
          ChildBatch (cs₂.length + 1) kb cb h' r)) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ _ _ _ ok => Refine.EndToEnd.CompiledIxVMGuarded.capRows ok, fun _ _ => rfl,
    WireBridge.FixedChild.reject_empty_claims, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_,
    rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro dv r h h' cs _ ob
    rcases MultiStarkSource.Aggregate.Obs.«Aggregation::aggr_load_sys».obs ob with
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, _, _, hseg, _, _, _, _, _⟩
    cases hseg with
    | n0 _ _ _ hk _ _ _ _ _ => exact one_ne_zero (Value.field.inj hk)
    | other _ _ _ _ ev _ _ _ _ =>
      rcases MultiStarkSource.Aggregate.Obs.«B2M16::address64_eq».obs ev with
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, ldb, _, _, _, _, _, _, -⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, ldb, _, _, _, _, _, _, _, _, -⟩ <;>
      simp [loadValue] at ldb
  · intro s h r v m cs checked empty
    exact Refine.Aggr.FixedClaims.reject_empty checked empty
  · intro s missing checked
    have present := (Refine.Aggr.FixedDispatch.lookups checked).2
    rw [missing] at present
    contradiction
  · intro s missing checked
    have present := (Refine.Aggr.FixedBatch.lookups checked).2
    rw [missing] at present
    contradiction
  · intro s tbl sys missing checked
    simp only [Refine.Aggr.FixedExecution.check, Refine.Aggr.FixedChallenge.check,
      Bool.and_eq_true, and_assoc] at checked
    have present := Refine.Aggr.FixedDispatch.lookup_of_match checked.1
    rw [missing] at present
    contradiction
  · intro s tl missing checked
    simp only [Refine.Aggr.FixedLimbs.check, Bool.and_eq_true, and_assoc] at checked
    have present := Refine.Aggr.FixedDispatch.lookup_of_match checked.2.1
    rw [missing] at present
    contradiction
  · intro s cap missing checked
    simp only [Refine.Aggr.FixedPrep.check, Bool.and_eq_true] at checked
    have present := Refine.Aggr.FixedDispatch.lookup_of_match checked.1
    rw [missing] at present
    contradiction
  · intro s tbl C I missing checked
    simp only [Refine.Aggr.FixedPinRows.check, Bool.and_eq_true, and_assoc] at checked
    have present := Refine.Aggr.FixedDispatch.lookup_of_match checked.1
    rw [missing] at present
    contradiction
  · intro s C missing checked
    simp only [Refine.Aggr.FixedPinLoop.check, Bool.and_eq_true, and_assoc] at checked
    have present := Refine.Aggr.FixedDispatch.lookup_of_match checked.1
    rw [missing] at present
    contradiction
  · intro s missing checked
    simp only [Refine.Aggr.FixedShardLoop.check, Bool.and_eq_true] at checked
    have present := Refine.Aggr.FixedDispatch.lookup_of_match checked.1
    rw [missing] at present
    contradiction
  · intro s tbl sys missing checked
    simp only [Refine.Aggr.FixedBudget.check, Bool.and_eq_true, and_assoc] at checked
    have present := Refine.Aggr.FixedDispatch.lookup_of_match checked.2.2.2.2.1
    rw [missing] at present
    contradiction
  · intro s tbl missing checked
    have body := (Bool.and_eq_true_iff.mp checked).1
    simp only [Refine.Aggr.FixedBatch.sourceChecks, Bool.and_eq_true] at body
    have present := (Refine.Aggr.FixedBatch.lookups body.1.1.2).2
    rw [missing] at present
    contradiction
  · intro s xs shadowed checked
    have nf := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp checked).1
    simp [nf] at shadowed
  · intro s d expected v h r m cs checked rep wrong obs
    exact wrong (Refine.Aggr.FixedKeyDigest.eq_of_obs checked rep obs)
  · intro fuel kb h r observed
    obtain ⟨cb, _, _, _, rep, single⟩ := Refine.Aggr.ChildObserved.single observed
    refine ⟨cb, rep, fun c one width => ?_⟩
    rw [(single c one width.le).1, width]
  · intro aA dv da r h h' cs hda ob hb
    obtain ⟨_, kb, hsz, hok, _, haddr⟩ := Refine.Aggr.FixedLoader.load_sys_one hda ob hb
    exact ⟨kb, hsz, hok, haddr⟩
  · intro s da dv dav sys key r h mid h' cs₁ cs₂ c shared hrep load verify loads calls rep width
    obtain ⟨_, kb, cb, pin, size, _, batch⟩ :=
      Refine.Aggr.FixedRecursive.extract_lenient shared hrep load verify loads calls rep width
    exact ⟨kb, cb, pin, size, batch⟩

/-- info: 'Refine.EndToEnd.NonVacuityWitnesses.nonempty_fixed_child_controls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonempty_fixed_child_controls

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
/-- Negative controls for the prepared shard. Missing helpers and a
self-referential node fail their checks. The ordered node slice passes. -/
theorem nonempty_fixed_shard_controls :
    Nonempty (
      (∀ (s : Source _root_.MultiStark.F) tbl C I,
        s.program.sourceFunction? "FixedIxvmKey::select_active_fixed" = none →
        Refine.Aggr.FixedActive.check s tbl C I ≠ true) ∧
      (∀ (s : Source _root_.MultiStark.F) tbl C,
        s.program.sourceFunction? "FixedIxvmKey::split_shard_pins_fixed" = none →
        Refine.Aggr.FixedSplit.check s tbl C ≠ true) ∧
      (∀ (s : Source _root_.MultiStark.F) tbl sys,
        s.program.sourceFunction? "FixedIxvmKey::verify_shard_fixed" = none →
        Refine.Aggr.FixedShard.check s tbl sys ≠ true) ∧
      (∀ (s : Source _root_.MultiStark.F),
        s.program.sourceFunction? "FixedIxvmKey::eval_at_fixed" = none →
        Refine.Aggr.FixedEval.check s ≠ true) ∧
      (∀ (s : Source _root_.MultiStark.F),
        s.program.sourceFunction? "FixedIxvmKey::fold_roots_fixed" = none →
        Refine.Aggr.FixedRoots.check s ≠ true) ∧
      (∀ (s : Source _root_.MultiStark.F),
        s.program.sourceFunction? "FixedIxvmKey::logup_fingerprint_fixed" = none →
        Refine.Aggr.FixedFingerprint.check s ≠ true) ∧
      (∀ (s : Source _root_.MultiStark.F),
        s.program.sourceFunction? "FixedIxvmKey::logup_steps_fold_fixed" = none →
        Refine.Aggr.FixedLogup.check s ≠ true) ∧
      (∀ (s : Source _root_.MultiStark.F),
        s.program.sourceFunction? "FixedIxvmKey::ood_composition_fixed" = none →
        Refine.Aggr.FixedComp.check s ≠ true) ∧
      (∀ (s : Source _root_.MultiStark.F),
        s.program.sourceFunction? "FixedIxvmKey::ood_loop_fixed" = none →
        Refine.Aggr.FixedOodLoop.check s ≠ true) ∧
      Refine.Aggr.FixedNode.checkNodes (sampleTable 0 4) 2 (.cons (.neg 0) .nil) = false ∧
      Refine.Aggr.FixedNode.checkNodes (sampleTable 0 4) 0
        (.cons (.const 16) (.cons (.const 4) (.cons (.neg 0) .nil))) = true ∧
      (∀ (s : Source _root_.MultiStark.F) tbl C,
        Refine.Aggr.FixedMeta.check s tbl C = true →
        Refine.Aggr.FixedNode.checkCircuits s tbl C = true) ∧
      (∀ (s : Source _root_.MultiStark.F) kb tbl,
        Refine.Aggr.FixedVerifier.programChecks s kb tbl = true →
        Refine.Aggr.FixedShard.check s tbl (WireBridge.FixedChild.sys kb) = true)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · intro s tbl C I missing checked
    simp only [Refine.Aggr.FixedActive.check, Bool.and_eq_true, and_assoc] at checked
    have present := Refine.Aggr.FixedDispatch.lookup_of_match checked.1
    rw [missing] at present
    contradiction
  · intro s tbl C missing checked
    simp only [Refine.Aggr.FixedSplit.check, Bool.and_eq_true, and_assoc] at checked
    have present := Refine.Aggr.FixedDispatch.lookup_of_match checked.1
    rw [missing] at present
    contradiction
  · intro s tbl sys missing checked
    simp only [Refine.Aggr.FixedShard.check, Bool.and_eq_true, and_assoc] at checked
    have present := Refine.Aggr.FixedDispatch.lookup_of_match checked.1
    rw [missing] at present
    contradiction
  · intro s missing checked
    simp only [Refine.Aggr.FixedEval.check, Bool.and_eq_true] at checked
    have present := Refine.Aggr.FixedDispatch.lookup_of_match checked.1
    rw [missing] at present
    contradiction
  · intro s missing checked
    simp only [Refine.Aggr.FixedRoots.check, Bool.and_eq_true] at checked
    have present := Refine.Aggr.FixedDispatch.lookup_of_match checked.1
    rw [missing] at present
    contradiction
  · intro s missing checked
    simp only [Refine.Aggr.FixedFingerprint.check, Bool.and_eq_true] at checked
    have present := Refine.Aggr.FixedDispatch.lookup_of_match checked.1
    rw [missing] at present
    contradiction
  · intro s missing checked
    simp only [Refine.Aggr.FixedLogup.check, Bool.and_eq_true, and_assoc] at checked
    have present := Refine.Aggr.FixedDispatch.lookup_of_match checked.1
    rw [missing] at present
    contradiction
  · intro s missing checked
    simp only [Refine.Aggr.FixedComp.check, Bool.and_eq_true, and_assoc] at checked
    have present := Refine.Aggr.FixedDispatch.lookup_of_match checked.1
    rw [missing] at present
    contradiction
  · intro s missing checked
    simp only [Refine.Aggr.FixedOodLoop.check, Bool.and_eq_true, and_assoc] at checked
    have present := Refine.Aggr.FixedDispatch.lookup_of_match checked.1
    rw [missing] at present
    contradiction
  · intro s tbl C ok
    exact (Bool.and_eq_true_iff.mp ok).1
  · intro s kb tbl ok
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2

/-- info: 'Refine.EndToEnd.NonVacuityWitnesses.nonempty_fixed_shard_controls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonempty_fixed_shard_controls

/-- Check that entry, pair, binding and range controllers reject missing
functions. Decode distinct little-endian indices in an 80-byte identity
and distinguish an empty trace from a malformed field draw. -/
theorem nonempty_fixed_parent_controls :
    Nonempty (
      (∀ (s : Source _root_.MultiStark.F),
        s.program.sourceFunction? "MultiStark::ix_aggr" = none →
        Refine.Aggr.FixedParent.check s ≠ true) ∧
      (∀ (s : Source _root_.MultiStark.F),
        s.program.sourceFunction? "Aggregation::aggr_pair" = none →
        Refine.Aggr.FixedParent.check s ≠ true) ∧
      (∀ (s : Source _root_.MultiStark.F),
        s.program.sourceFunction? "Aggregation::aggr_discharge_binding" = none →
        Refine.Aggr.FixedParent.check s ≠ true) ∧
      (∀ (s : Source _root_.MultiStark.F),
        s.program.sourceFunction? "Aggregation::aggr_child_range" = none →
        Refine.Aggr.FixedParent.check s ≠ true) ∧
      (let blob : List UInt8 := List.replicate 64 0 ++ [7, 1] ++ List.replicate 70 0 ++
        [11, 2] ++ List.replicate 6 0
       blob.length = 144 ∧ (Refine.Aggr.FixedAllowed.params blob).verifyIdx = 263 ∧
         (Refine.Aggr.FixedAllowed.params blob).aggrIdx = 523) ∧
      Refine.Aggr.FixedSamples.check [] = true ∧
      Refine.Aggr.FixedSamples.check [⟨"Transcript::ch_sample_field", [], []⟩] = false) := by
  refine ⟨?_, ?_, ?_, ?_, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
  · intro s missing checked
    simp only [Refine.Aggr.FixedParent.check, Bool.and_eq_true, and_assoc] at checked
    have body := checked.1
    simp only [Refine.Aggr.FixedEntry.check, Bool.and_eq_true] at body
    have present := Refine.Aggr.FixedDispatch.lookup_of_match body.1
    rw [missing] at present
    contradiction
  · intro s missing checked
    simp only [Refine.Aggr.FixedParent.check, Bool.and_eq_true, and_assoc] at checked
    have body := checked.2.1
    simp only [Refine.Aggr.FixedPair.check, Bool.and_eq_true, and_assoc] at body
    have present := Refine.Aggr.FixedDispatch.lookup_of_match body.2.1
    rw [missing] at present
    contradiction
  · intro s missing checked
    simp only [Refine.Aggr.FixedParent.check, Bool.and_eq_true, and_assoc] at checked
    have body := checked.2.2.1
    simp only [Refine.Aggr.FixedBinding.check, Bool.and_eq_true, and_assoc] at body
    have present := Refine.Aggr.FixedDispatch.lookup_of_match body.1
    rw [missing] at present
    contradiction
  · intro s missing checked
    simp only [Refine.Aggr.FixedParent.check, Bool.and_eq_true, and_assoc] at checked
    have body := checked.2.2.2
    simp only [Refine.Aggr.FixedRangeEntry.check, Bool.and_eq_true, and_assoc] at body
    have present := Refine.Aggr.FixedDispatch.lookup_of_match body.1
    rw [missing] at present
    contradiction

/-- info: 'Refine.EndToEnd.NonVacuityWitnesses.nonempty_fixed_parent_controls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonempty_fixed_parent_controls

/-- Reject a missing fixed verifier and incomplete range inputs. Even
an empty list of shard proofs needs the eight-byte count. -/
theorem nonempty_fixed_range_controls :
    Nonempty (
      (∀ (s : Source _root_.MultiStark.F),
        s.program.sourceFunction? "Aggregation::aggr_verify_range_fixed" = none →
        Refine.Aggr.FixedRangeExecution.check s ≠ true) ∧
      (∀ kb tbl ap ad out, ¬ Refine.Aggr.FixedRangeTree.Linked kb tbl ap ad out []) ∧
      (∀ cs : List (Aiur.Generic.SourceSemantics.Call _root_.MultiStark.F),
        cs.length ≤ Refine.callBound → Refine.Aggr.FixedVerifiedNode.frequent cs = []) ∧
      Refine.Range.readPreambleLax 1 .nil = none ∧
      StarkWire.byteListLen (Refine.Aggr.FixedRangeLeaf.proofBytes .nil) = 8) := by
  refine ⟨?_, ?_, fun _ h => Refine.Aggr.FixedVerifiedNode.frequent_nil h, rfl, rfl⟩
  · intro s missing checked
    have leaf := (Bool.and_eq_true_iff.mp checked).2
    have interval := (Bool.and_eq_true_iff.mp leaf).2
    have present := Refine.Aggr.FixedDispatch.lookup_of_match (Bool.and_eq_true_iff.mp interval).1
    rw [missing] at present
    contradiction
  · intro kb tbl ap ad out linked
    cases linked

/-- info: 'Refine.EndToEnd.NonVacuityWitnesses.nonempty_fixed_range_controls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonempty_fixed_range_controls

/-- Controls for the 19-shape unrooted & rooted fixed traversal, child bridge, dynamic link
isolation, adaptive bounds, concrete premise-free live Pure `v7` / 29-binding `B2M16` / 41-chip
pinned parameter non-vacuity (`StreamDriverFixedE2E.pinned_ixvm_c_v7_params_nonvacuous`), and QROM
single-outer barriers. -/
theorem nonempty_wave4_fixed_traversal_and_stream_controls :
    Nonempty (
      (∀ (s : Source _root_.MultiStark.F) (kb vkA : ByteArray)
         (tbl : _root_.MultiStark.FixedIxvmKey.FlatIxvmTables) (idxA : Nat)
         (read : Refine.Aggr.FixedTraversal.StepMap s kb tbl idxA)
         (blob : List UInt8) (n : Ix.Cert.Aggr.Recursion.ByteNode)
         (od : StarkWire.Digest32Words),
        ¬ Refine.Aggr.FixedTraversal.TreeClosed (kb := kb) read vkA blob 0 n od) ∧
      (∀ (s : Source _root_.MultiStark.F) (kb vkA : ByteArray)
         (tbl : _root_.MultiStark.FixedIxvmKey.FlatIxvmTables) (idxA : Nat)
         (read : Refine.Aggr.FixedTraversal.StepMap s kb tbl idxA)
         (blob : List UInt8) (d : Nat) (n : Ix.Cert.Aggr.Recursion.ByteNode)
         (od : StarkWire.Digest32Words),
        ¬ Refine.Aggr.FixedTraversalRooted.TreeCovered (kb := kb) read vkA blob
            ⟨[], [], [], [], []⟩ d n od) ∧
      (∀ (j : Refine.Range.JoinNode) (l r : StarkWire.ByteList),
        Refine.Range.rangeHi64 (Refine.Aggr.B2M16.parseRange64 j.leftBytes) ≠
          Refine.Range.rangeLo64 (Refine.Aggr.B2M16.parseRange64 j.rightBytes) →
        ¬ Refine.Range.JoinOk64 j l r) ∧
      (∀ {kA kV : Key} {idxA : Nat} {vkA : ByteArray}
         {ad od : StarkWire.Digest32Words} {node : Ix.Cert.Aggr.Recursion.ByteNode},
        Ix.Cert.Aggr.RecursionIx.IsVmNode kA kV node →
        ¬ Refine.Aggr.FixedChildBridge.RecursiveChildGates kA kV idxA vkA ad od node) ∧
      (∃ l r o : List UInt8,
        Refine.Aggr.FixedDynamicBridge.PairContextBaseAgreed l r o ∧
        (Refine.Aggr.FixedPair.context l).ctx.axioms ≠
          (Refine.Aggr.FixedPair.context o).ctx.axioms) ∧
      (∀ {s : Source _root_.MultiStark.F} {od : StarkWire.Digest32Words}
         {cs : List (Aiur.Generic.SourceSemantics.Call _root_.MultiStark.F)}
         {ExtStmt : StarkWire.Digest32Words → Prop},
        Refine.Aggr.FixedDynamicBridge.ExternalLinkEvidence s od cs
          Refine.Aggr.FixedDynamicBridge.noBridgeVal →
        ¬ ExtStmt od →
        ∃ (kb : ByteArray) (ap : Refine.Aggr.B2M16.AllowedParams64) (ad : StarkWire.Digest32Words),
          Refine.Aggr.FixedParent.Linked s kb ap ad od cs ∧
          Refine.Aggr.FixedTraversal.ExternalCall s od ∧
          ¬ ExtStmt od ∧
          ∀ (kind : Bool) (d : StarkWire.Digest32Words),
            ¬ Refine.Aggr.FixedParent.Child kb ap ad kind d) ∧
      (∀ {kA kV : Key}
         {sysA sysV : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
         {TA TV : Cryptix.CertiFRI.Exec.Stark.FixedTrace Cryptix.CertiFRI.P3.Goldilocks}
         {NA NV : Nat}
         {vA vV : Cryptix.CertiFRI.P3.Digest × Cryptix.CertiFRI.P3.Wire.PinnedBatch →
           Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.P3.ByteOracle.ByteAns Bool}
         {vkA : ByteArray} {d₀ dA : Cryptix.CertiFRI.P3.Digest}
         {l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns}
         {node : Ix.Cert.Aggr.Recursion.ByteNode}
         (hvA : Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
           (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf (Pinned.aiurProfile kA) kA (sysA.withFixedCommit default) TA)
           NA vA)
         (hvV : Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier
           (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.fixedCheckOf (Pinned.aiurProfile kV) kV (sysV.withFixedCommit default) TV)
           NV vV),
        Cryptix.CertiFRI.P3.Wire.decodeKey vkA = some kA →
        kA.preprocessedCommit = some #[d₀] →
        kA.wireOk = true →
        (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.keyWith kA default).check = true →
        node.1 = vkA →
        Ix.Cert.Aggr.RecursionIx.IsAggrNode kA kV node →
        (∀ G : Cryptix.CertiFRI.P3.DomainSep.KeyedInput → Cryptix.CertiFRI.P3.Digest,
          (∀ x y, l.dlookup x = some y → G x = y) →
          Cryptix.CertiFRI.Merkle.root
            (Cryptix.CertiFRI.P3.ByteOracle.baseHasherOf .v6Batch G)
            (Cryptix.CertiFRI.Exec.Stark.fixedMatsF Cryptix.CertiFRI.P3.GoldilocksExt3.starkModel
              (sysA.withFixedCommit default) TA) = dA) →
        dA ≠ d₀ →
        ¬ Ix.Cert.Aggr.Recursion.Accepts
            (Ix.Cert.Aggr.RecursionPinned.twoKeyVerifier (Pinned.aiurProfile kA) (Pinned.aiurProfile kV)
              kA kV Ix.Cert.MultiStark.Pinned.proofMessagesBytes hvA hvV) l node) ∧
      Refine.EndToEnd.CompiledIxVMFixedAggrE2E.HashCoveredPlain
        [⟨Cryptix.CertiFRI.P3.DomainSep.plainInput ByteArray.empty,
          Cryptix.CertiFRI.P3.Encoding.keyedDigest (Cryptix.CertiFRI.P3.DomainSep.plainInput ByteArray.empty)⟩]
        [.nil] ∧
      (∀ {l : Cryptix.CertiFRI.Oracle.Log Cryptix.CertiFRI.P3.ByteOracle.ByteAns}
         {xs : List StarkWire.ByteList},
        Refine.EndToEnd.CompiledIxVMFixedAggrE2E.HashCovered l xs →
        Refine.Range.Collision64 xs →
        Cryptix.CertiFRI.P3.ByteTranscript.DigestCollision l) ∧
      (∀ {s : Source _root_.MultiStark.F} {kb vkA : ByteArray}
         {tbl : _root_.MultiStark.FixedIxvmKey.FlatIxvmTables}
         {kA kV : Key}
         {sysV : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest}
         {idxA idxV rowCap : Nat} {blob : List UInt8}
         {sourceV : Source Ix.Cert.MultiStark.Fp} {entryV : String}
         {exV : Aiur.Execution.Export Ix.Cert.MultiStark.Fp} {idV : String → Except String Nat}
         {pcV : Ix.Cert.ProgramBridge.CompiledCertOfPerChip sourceV entryV idV}
         {read : Refine.Aggr.FixedTraversal.StepMap s kb tbl idxA}
         {d : Nat} {n : Ix.Cert.Aggr.Recursion.ByteNode} {od : StarkWire.Digest32Words}
         (LeafConcl : Ix.Cert.IxVMBridge.Digest8 → Prop),
        (∃ sum : Refine.Aggr.FixedTraversal.TreeSummary s,
          (∀ cs ∈ sum.traces, ∃ m step, read m = some step ∧ step.cs = cs) ∧
          (∃ step, read n = some step ∧ step.cs ∈ sum.traces) ∧
          (Refine.Range.Collision64 sum.hashed ∨
            (Refine.Aggr.FixedTraversal.TreeSummaryValid s kb vkA kA kV idxA idxV blob sum ∧
             Refine.Aggr.FixedTraversalRooted.TreeCovered (kb := kb) read vkA blob sum d n od ∧
             ∀ lf ∈ sum.leaves, lf.2.2.2.size < 2 ^ 40 →
               Refine.EndToEnd.CompiledIxVMAggrExtract.VmChildStatement8WithCap rowCap kA kV sysV
                 (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV
                   (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val
                     (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)).fixedTables)
                 idxV lf.2 →
               ∃ dd : Ix.Cert.IxVMBridge.Digest8,
                 lf.1 = IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 dd ∧
                 LeafConcl dd))) →
        ∃ sum : Refine.Aggr.FixedTraversal.TreeSummary s,
          (∀ cs ∈ sum.traces, ∃ m step, read m = some step ∧ step.cs = cs) ∧
          (Refine.Range.Collision64 sum.hashed ∨
            (Refine.Aggr.FixedTraversal.TreeSummaryValid s kb vkA kA kV idxA idxV blob sum ∧
             ∀ lf ∈ sum.leaves, lf.2.2.2.size < 2 ^ 40 →
               Refine.EndToEnd.CompiledIxVMAggrExtract.VmChildStatement8WithCap rowCap kA kV sysV
                 (Ix.Cert.MultiStark.FixedTables.fixedTrace sysV
                   (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val
                     (Ix.Cert.ProgramBridge.certBytecodeOf pcV.cert exV)).fixedTables)
                 idxV lf.2 →
               ∃ dd : Ix.Cert.IxVMBridge.Digest8,
                 lf.1 = IxCC.AiurBackend.CompiledSourceLink.digest32OfDigest8 dd ∧
                 LeafConcl dd))) ∧
      (IxCC.AiurBackend.ShippedLinkGate.v7InlinedFnCount = 1706 ∧
       IxCC.AiurBackend.ShippedLinkGate.v7MaxExpandDepth = 5 ∧
       IxCC.AiurBackend.ShippedLinkGate.v7VectorizedCount = 41 ∧
       IxCC.AiurBackend.ShippedLinkGate.v7AllowlistCount = 29 ∧
       IxCC.AiurBackend.CertifiedBuild.checkGroupedCallDepthCap (2 ^ 39) 1706 5 true 16 = true ∧
       IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true (2 ^ 39) (2 ^ 62 - 1)
         1706 5 63 256 1 54 29279994647674880 16 true = true ∧
       IxCC.AiurBackend.ShippedLinkGate.checkV7FriParams
         { logBlowup := 3, numQueries := 187, commitPowBits := 0,
           queryPowBits := 28, maxLogArity := 4, logFinalPolyLen := 8 } = true) ∧
      (∀ (vk₀ : Key) (rows₀ : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Rows),
        Refine.Outer.RecursionEntryMirrorLenient
          (Refine.EndToEnd.CompiledIxVMRecursiveQrom.keyDigest vk₀)
          (Refine.EndToEnd.CompiledIxVMRecursiveQrom.rowsDigest rows₀) →
        ∃ (parent child : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Statement
            Refine.EndToEnd.CompiledIxVMRecursiveQrom.toyDomain)
          (A₀ : Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine
            Refine.EndToEnd.CompiledIxVMRecursiveQrom.toyDomain 0),
          A₀.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.NoChild parent child) = 0 ∧
          A₀.prob (Refine.EndToEnd.CompiledIxVMRecursiveQrom.Conflict parent child) = 1 ∧
          Refine.EndToEnd.CompiledIxVMRecursiveQrom.menuSize parent child = 2 ∧
          Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor parent child = 1 / 2)) := by
  obtain ⟨l, r, o, hagree, hax, _, _⟩ :=
    Refine.Aggr.FixedDynamicBridge.pairContextBase_does_not_determine_body
  have hPinV7 := Refine.EndToEnd.StreamDriverFixedE2E.pinned_ixvm_c_v7_params_nonvacuous
  exact ⟨⟨fun _ _ _ _ _ read blob n od => Refine.Aggr.FixedTraversal.not_treeClosed_zero read _ blob n od,
    fun _ _ _ _ _ _ _ d n od =>
      Refine.Aggr.FixedTraversalRooted.not_treeCovered_of_traces_nil rfl d n od,
    fun j l r hne => Refine.Aggr.FixedTraversalControls.not_joinOk_of_nonAdjacent hne,
    fun hvm => Refine.Aggr.FixedTraversalControls.not_recursiveChildGates_of_isVmNode hvm,
    ⟨l, r, o, hagree, hax⟩,
    fun hev hfalse => Refine.Aggr.FixedDynamicBridge.externalLink_does_not_establish_statement hev hfalse,
    fun hvA hvV hdecA hrA hwA hckA hkey haggr hroot hne =>
      Refine.Aggr.FixedChildBridge.not_accepts_of_oracle_root_mismatch
        (hvA := hvA) (hvV := hvV) hdecA hrA hwA hckA hkey haggr hroot hne,
    Refine.EndToEnd.CompiledIxVMFixedAggrE2E.hashCoveredPlain_nonvacuous_nil,
    fun hcov hcol => Refine.EndToEnd.CompiledIxVMFixedAggrE2E.digestCollision_of_hashCovered_collision hcov hcol,
    fun LeafConcl h => Refine.EndToEnd.CompiledIxVMFixedAggrRootedE2E.fixed_aggr_vset_conclusion_of_rooted LeafConcl h,
    ⟨hPinV7.1, hPinV7.2.1, hPinV7.2.2.1, hPinV7.2.2.2.1,
      hPinV7.2.2.2.2.2.2.1, hPinV7.2.2.2.2.2.2.2.1, hPinV7.2.2.2.2.2.2.2.2⟩,
    fun vk₀ rows₀ hMir =>
      let ⟨parent, child, A₀, h0, h1, h2, h3, _⟩ :=
        Refine.EndToEnd.CompiledIxVMRecursiveQrom.conflict_two_bucket_half_barrier vk₀ rows₀ hMir
      ⟨parent, child, A₀, h0, h1, h2, h3⟩⟩⟩

/-- info: 'Refine.EndToEnd.NonVacuityWitnesses.nonempty_wave4_fixed_traversal_and_stream_controls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonempty_wave4_fixed_traversal_and_stream_controls

/-- **Concrete `CertifiedBindings23Cert` evaluation witness (`W7` / F20):** kernel-checked
evaluation of `checkDepthTable` and `checkStructRecFun` across all 19 primitive/string/bytes
bindings (`concretePrimBytesFirProg`) and all 4 linear BLAKE3 bindings
(`concreteBlake3LinearFirProg`). -/
theorem certifiedBindings23_concrete_evaluated :
    IxCC.Fir.checkDepthTable
      IxCC.AiurBackend.CertifiedBindings23Concrete.concretePrimBytesFirProg
      IxCC.AiurBackend.CertifiedBindings23Concrete.concretePrim15DepthTable = true ∧
    IxCC.Fir.checkStructRecFun
      IxCC.AiurBackend.CertifiedBindings23Concrete.concretePrimBytesFirProg
      IxCC.AiurBackend.CertifiedBindings23Concrete.concretePrim15DepthTable
      15 0 IxCC.AiurBackend.CertifiedBindings23Concrete.concreteCCons.key 1 0 = true ∧
    IxCC.Fir.checkStructRecFun
      IxCC.AiurBackend.CertifiedBindings23Concrete.concretePrimBytesFirProg
      IxCC.AiurBackend.CertifiedBindings23Concrete.concretePrim15DepthTable
      16 0 IxCC.AiurBackend.CertifiedBindings23Concrete.concreteCCons.key 1 0 = true ∧
    IxCC.Fir.checkStructRecFun
      IxCC.AiurBackend.CertifiedBindings23Concrete.concretePrimBytesFirProg
      IxCC.AiurBackend.CertifiedBindings23Concrete.concretePrim15DepthTable
      17 0 IxCC.AiurBackend.CertifiedBindings23Concrete.concreteCCons.key 1 0 = true ∧
    IxCC.Fir.checkDepthTable
      IxCC.AiurBackend.CertifiedBindings23Concrete.concreteBlake3LinearFirProg
      IxCC.AiurBackend.CertifiedBindings23Concrete.concreteBlake3DagTable = true ∧
    IxCC.Fir.checkStructRecFun
      IxCC.AiurBackend.CertifiedBindings23Concrete.concreteBlake3LinearFirProg
      IxCC.AiurBackend.CertifiedBindings23Concrete.concreteBlake3DagTable
      12 2 IxCC.AiurBackend.CertifiedBindings23Concrete.concreteCCons.key 1 4 = true ∧
    IxCC.Fir.checkStructRecFun
      IxCC.AiurBackend.CertifiedBindings23Concrete.concreteBlake3LinearFirProg
      IxCC.AiurBackend.CertifiedBindings23Concrete.concreteBlake3DagTable
      13 2 IxCC.AiurBackend.CertifiedBindings23Concrete.concreteCCons.key 1 4 = true := by
  exact ⟨IxCC.AiurBackend.CertifiedBindings23Concrete.concretePrim19Program_checkDepthTable_15,
    IxCC.AiurBackend.CertifiedBindings23Concrete.concretePrim19Program_checkStructRec_strByteSize,
    IxCC.AiurBackend.CertifiedBindings23Concrete.concretePrim19Program_checkStructRec_strAppend,
    IxCC.AiurBackend.CertifiedBindings23Concrete.concretePrim19Program_checkStructRec_strEq_arg0,
    IxCC.AiurBackend.CertifiedBindings23Concrete.concreteBlake3LinearFirProg_checkDepthTable_dag,
    IxCC.AiurBackend.CertifiedBindings23Concrete.concreteBlake3LinearFirProg_checkStructRec_mergeLoop,
    IxCC.AiurBackend.CertifiedBindings23Concrete.concreteBlake3LinearFirProg_checkStructRec_finalizeStack⟩

/-- info: 'Refine.EndToEnd.NonVacuityWitnesses.certifiedBindings23_concrete_evaluated' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms certifiedBindings23_concrete_evaluated

end FixedControls

/-- The result layout emitted for the sixteen-byte intrinsic on the checked C link. -/
private def packResult : IxCC.Fir.CtorInfo :=
  ⟨.src 8881, 0, 4, 0, [.shared, .shared, .shared, .shared]⟩

private def packFunction : IxCC.Fir.Fun :=
  { key := .const 0 default, params := (List.range 16).map fun i => (i, .obj)
    body := StreamBindings.Pack16.code packResult, vars := 57 }

private def packProgram : IxCC.Fir.Program :=
  { funs := IxCC.Src.NatMap.empty.insert 0 packFunction, size := 1, exports := [0]
    ctors := [⟨.src 8881, 0, 4⟩], known := {} }

private def packInput : List IxCC.Fir.Val :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 255].map
    fun n : Nat => .lit (.nat n)

private def packChanged : IxCC.Fir.Code :=
  .bind 16 (.prim .natMod [.var 0, .lit (.nat 255)])
    (match packFunction.body with
     | .bind _ _ k => k
     | _ => .trap)

private def packFri : Cryptix.CertiFRI.FriParams :=
  { logBlowup := 3, numQueries := 187, commitPowBits := 0,
    queryPowBits := 28, maxLogArity := 4, logFinalPolyLen := 8 }

/-- Run the exact packing expression as a one-function FIR program.
Use different bytes in every slot and a high bit in the last word.
The link driver independently checks the body emitted for the full link.
This fixture exercises the binding and parameter checks only. -/
theorem nonempty_pack16_execution :
    Nonempty (
      StreamBindings.shipped29B2M16KindOfSymbol "ixvm.bytes.pack16_mod" = some .bytesPack16Mod ∧
      StreamBindings.expectedB2M16BindingArity "ixvm.bytes.pack16_mod" = some 16 ∧
      StreamBindings.Pack16.checkedResult packFunction.body = some packResult ∧
      StreamBindings.Pack16.checkedResult packChanged = none ∧
      IxCC.Fir.run packProgram 1 0 packInput =
        .ok (CodecBytesBoundSound.firQuad4 packResult 0x03020100 0x07060504 0x0b0a0908 0xff0e0d0c) ∧
      ShippedLinkGate.checkV7FriParams packFri = true ∧
      MultiStark.V7.PureVerifierV7.meetsCdhz25FloorFri 0 packFri = true ∧
      ShippedLinkGate.checkV7FriParams { packFri with numQueries := 186 } = false) := by
  obtain ⟨kind, arity⟩ := IxCC.AiurBackend.StreamBindings.V7.symbol_tables .bytesPack16Mod
    StreamBindings.shipped29B2M16Bindings_has_b2m16.2
  have checked : StreamBindings.Pack16.checkedResult packFunction.body = some packResult := by
    decide +kernel
  have ran := IxCC.AiurBackend.StreamBindings.Pack16.run
    (P := packProgram) (fd := packFunction) (g := 0) rfl rfl checked
    0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 255
  have fri : ShippedLinkGate.checkV7FriParams packFri = true := by decide
  have floor := Refine.EndToEnd.ShippedLinkGateSound.meetsCdhz25Floor_of_checkV7FriParams fri
  exact ⟨⟨kind, arity, checked, by decide +kernel, ran, fri, floor.2.1, by decide⟩⟩

/-- info: 'Refine.EndToEnd.NonVacuityWitnesses.nonempty_pack16_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonempty_pack16_execution

end Refine.EndToEnd.NonVacuityWitnesses
