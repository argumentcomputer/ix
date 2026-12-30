import Aiur.MultiStarkBridge
import IxCCAiur.Blake3KeyedSpec
import IxCCAiur.CompressionIntrinsicsProof
import IxCCAiur.Compression.CompressWrapSpec
import IxCCAiur.Compression.KzgPairingSpec
import IxCCAiur.Compression.AggregateSpec
import Ix.Cert.AiurCompression.StatementBinding
import Ix.Cert.AiurCompression.DeferredFold
import Ix.Cert.AiurCompression.OuterRelation
import Ix.Cert.AiurCompression.StageBridge
import Ix.Cert.AiurCompression.EndToEnd
import Ix.Cert.AiurCompression.Consistency

/-! # Unified End-to-End Lowered-STARK → `IxCCAiur` → `CompressWrap` / `KzgPacked` / `Pairing` → L3 Soundness Composition

Connects every proved layer of the Lean-compiled multi-stage proof-compression stack with zero
unbridged seams:

```text
  Aiur.MultiStarkBridge (`LoweredSystemSatisfied`, `CircuitStage2Satisfied`, `checkChipEnables`,
                         `Physical.Prepared.checkDepthPlan`, `extractWidthROM`)
    ↓ Section 1: Arbitrary-field / `ZMod p` & stage-2 rational LogUp `checkMemo` + `Blake3KeyedSpec`
  IxCC.AiurBackend.CompressionIntrinsicsProof (`CompressionCert`, `CompressionLowerBridge`,
                                               `WitnessIO`, `Blake3KeyedContracts`)
    ↓ Section 2: Lowered-STARK → `CompressWrapSpec.CompressWrapAccepted` (Stage 1 GL + Stage 2 BN254/BLS12-381)
    ↓ Section 3: Lowered-STARK → `KzgPairingSpec` (`KzgPackedPure` + `PairingPure`, BN254 & BLS12-381)
    ↓ Section 4: Full Multi-Stage `IxCCAiur`-Compiled L3 Chain Soundness (`BN254` & `BLS12-381`)
                 composed with `OuterRelation.aiur_scs_outer_sound` (pure-Rust `plonk::native` &
                 `IxL3PlonkVerifier.sol`), `DeferredFold`, `StatementBinding`, and `RootAggrCertified`
    ↓ Section 5: Constructive Non-Vacuity & Satisfiability Gates over `GLF`, `BN254Fr`, `BLS12381Fr`
```

Key architectural guarantees:
1. **Multi-Field & Stage-2 Rational LogUp Multi-STARK Bridge:**
   Generalizes `Aiur.MultiStarkBridge.lowerFullSystem_checkDepthPlan_checkMemo_unsegmented_goldilocks`
   and `lowerFullSystem_stage2_checkDepthPlan_eval_goldilocks` to arbitrary prime fields `ZMod p`
   (instantiated concretely for Goldilocks `p_G`, BN254 `Fr`, and BLS12-381 `Fr`) in both
   unsegmented and sharded `MEMSEG = 16` modes, and links `CompressionCert.compressionWorldOk`
   directly to `Blake3KeyedSpec.Blake3KeyedContracts` across all 11 Protocol `v6` / `v6-zk` domains.
2. **Stage 1 & Stage 2 Lowered-STARK → `CompressWrapAccepted`:**
   - `loweredStark_compressWrap_sound_goldilocks` (unsegmented, segmented, and stage-2 LogUp),
   - `loweredStark_compressGL_sound_bn254` & `loweredStark_compressGL_sound_bls12381`
     (emulated-Goldilocks `CompressGL` over BN254 `Fr` and BLS12-381 `Fr`).
   Every theorem derives valid `rom.Valid`, Protocol `v6` header `(6, 3, 1)`, 128-bit Johnson
   security floor (`Aiur.meetsSecurityFloor` & `Aiur.meetsSecurityFloor128Johnson`), zero-PoW
   canonicalization, keyed BLAKE3 challenger, global LogUp closure, and exact
   `"ix/compress-wrap/v1\0"` 84-byte BLAKE3 statement binding.
3. **Stage 3 & Stage 4 Lowered-STARK → Key-Bound `KzgPacked` & Optimal Ate `PairingCheck`:**
   - `loweredStark_kzgPacked_sound_bn254` & `loweredStark_kzgPacked_sound_bls12381`,
     `loweredStark_kzgPacked_stepV1_sound_bn254` & `loweredStark_kzgPacked_stepV1_sound_bls12381`,
     and `loweredStark_twoStage_kzgPacked_deferred_fold_sound_{bn254,bls12381}`,
     certifying `IXAUKG01` policy binding, key-bound SHPLONK transcripts (`seedBindsPackedKey = 1`),
     canonical 18/22-word `affine-u80` output, BLS12-381 Bowe prime-order `G1` subgroup membership,
     and two-stage `DeferredFold` soundness.
   - `loweredStark_pairingCheck_sound_bn254` & `loweredStark_pairingCheck_sound_bls12381`,
     certifying exact optimal Ate pairing checks `(φ f)^((q¹² - 1) / r) = 1` in `Fq12` together
     with BLS12-381 Bowe prime-order `G1` subgroup membership (`bls12381FrModulus • P = 0`).
4. **Full Multi-Stage `IxCCAiur`-Compiled L3 Chains & Constructive Non-Vacuity:**
   - The compiled chain over one run, with stage-to-stage knowledge-soundness steps and
     run-indexed escape events, is `RunChain.l3_run_chain_sound_bn254` and
     `RunChain.Bls.l3_run_chain_sound_bls12381` (`RunChain.lean`, `RunChainBls.lean`).
   - `l3_ixcc_statement_binding_unique` gives cross-chain statement uniqueness.
   - `l3_loweredStark_chain_sound_bn254` is superseded: its hypothesis bundle
     `L3LoweredStarkChainBN254` states that every accepted stage proof has a witness, which is
     false for any computationally sound but not perfectly knowledge-sound argument. It and
     its consistency witness `l3_ixcc_compiled_chain_consistent` describe toy models only.

Strictly pure Lean 4, total (zero `partial`/`unsafe`), zero `sorry`, zero `admit`, zero custom
`axiom`, zero `native_decide`, zero `bv_decide`, strictly `⊆ [propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace IxCCAiur.Compression.EndToEndChain

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Optimized Aiur.Optimized.Grouping
open Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open Aiur.Tiling (SmallCast smallCast_zmod trimZeros Ledger)
open Aiur.Tiling.Bridge (checkChipEnables encode Shaped)
open Aiur.Tiling.Grouped (allChips circuitNames)
open IxCC IxCC.AiurBackend
open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.AiurBackend.Lower (qualified qualifyExprF hasDoubleColon entryName)
open IxCC.AiurBackend.Gadgets (WorldHasFn)
open IxCC.AiurBackend.TypedRep (Rep)
open IxCC.AiurBackend.TypedLower (LoweredProgram)
open IxCC.AiurBackend.TypedWorld (checkTypedWorld)
open IxCC.AiurBackend.Progress (checkShape)
open IxCC.AiurBackend.WitnessIO
  (isValidByteList ByteStreamRel StarkIOWorld KzgIOWorld
   WitnessChannelKind witnessVarName witnessWrapperBody)
open IxCC.AiurBackend.CompressionIntrinsics
  (CompressionConfig usesBlake3Library)
open IxCC.AiurBackend.CompressionIntrinsicsProof
  (GLF CompressionLowerBridge CompressionCert
   checkCompressionWorld_sound
   depth_characteristic_goldilocks depth_characteristic_bn254 depth_characteristic_bls12381
   compressionCert_witness_goldilocks compressionCert_witness_bn254 compressionCert_witness_bls12381
   compressionCert_assertOk_bn254 compressionCert_assertOk_bls12381)
open IxCC.AiurBackend.Blake3KeyedSpec (Blake3KeyedContracts)
open Ix.Cert.Compression.Foreign (BN254Fr bn254FrModulus)
open Ix.Cert.Compression.NativeField (bn254FqModulus)
open Ix.Cert.Compression.OuterRelation (BilinearPairing)
open Ix.Cert.Compression.Bls12381.Field
  (BLS12381Fr bls12381FrModulus bls12381FqModulus bls12381CurveAt)
open Ix.Cert.Compression.Bls12381.OuterRelation (Bls12381BilinearPairing)
open Ix.Cert.AiurCompression
open Ix.Cert.MultiStark (K)
open Ix.Cert.Aggr

/-! ## Section 1: Multi-Field (`ZMod p` / BN254 / BLS12-381) & Stage-2 Rational LogUp `MultiStarkBridge` Generalizations -/

section MultiFieldMultiStarkBridge

/-- `2^63` fits strictly below `bn254FrModulus`. -/
theorem bn254_smallCast_63 : SmallCast Aiur.Library.Field.BN254.F (2 ^ 63) :=
  smallCast_zmod Aiur.Library.Field.BN254.modulus (by
    unfold Aiur.Library.Field.BN254.modulus; norm_num)

/-- `2^63` fits strictly below `bls12381FrModulus`. -/
theorem bls12381_smallCast_63 : SmallCast Aiur.Library.Field.BLS12381.F (2 ^ 63) :=
  smallCast_zmod Aiur.Library.Field.BLS12381.modulus (by
    unfold Aiur.Library.Field.BLS12381.modulus; norm_num)

/-- Arbitrary prime `ZMod p` with `2^63 ≤ p` satisfies `SmallCast (ZMod p) (2^63)`. -/
theorem zmod_smallCast_63 {p : Nat} [Fact (Nat.Prime p)] (hp : 2 ^ 63 ≤ p) :
    SmallCast (ZMod p) (2 ^ 63) :=
  smallCast_zmod p hp

theorem sixteen_lt_two_pow_63 : 16 < 2 ^ 63 := by norm_num

theorem maxBatchRows_eq : maxBatchRows = 2 ^ 39 := rfl

/-- **Field-Polymorphic Unsegmented `checkDepthPlan + checkMemo` Bridge
(`lowerFullSystem_checkDepthPlan_checkMemo_unsegmented`):**
Generalizes `Aiur.MultiStarkBridge.lowerFullSystem_checkDepthPlan_checkMemo_unsegmented_goldilocks`
to ANY `[Field F] [DecidableEq F]` with `SmallCast F bound` (`16 < bound`), composing
`Physical.Prepared.checkDepthPlan_sound`, `extractWidthROM_valid_unsegmented`, and
`lowerFullSystem_satisfied_implies_checkMemo`. -/
theorem lowerFullSystem_checkDepthPlan_checkMemo_unsegmented {F : Type} [Field F] [DecidableEq F]
    {source : Generic.Source F} {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : GenericArtifact specialized)
    (physical : Physical.Prepared compiled.artifact)
    {cfg : Depth.Config} {id : String → Except String Nat}
    (plan : Grouping.Plan (Depth.system cfg physical.system) id)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.inlined.program cfg measures plan = true)
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (names : (circuitNames plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (root : Circuit.Message F)
    (traces : List (CircuitTrace F))
    (hsat : LoweredSystemSatisfied callableId plan fixedMaps romWidths logBlowup false
      extDegree romLayout root 0 traces)
    {bound : Nat} (small : SmallCast F bound) (htags : 16 < bound)
    (hrowsBound : totalRows (fnTracesOf callableId plan traces) ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false extDegree romLayout)
      traces < bound)
    (hromCap : List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ bound)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < bound)
    (hmemWidth : ∀ c ∈ allChips plan, ∀ m ∈ c.memory, m.value.words.length < bound)
    (hshaped : Shaped.check (Depth.system cfg physical.system) (allChips plan) callableId root bound = true)
    (hctxEmpty : (Depth.system cfg physical.system).checkContext (Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup traces)
    (Physical.Prepared.DepthCertified compiled physical cfg ∧ cfg.bits ≤ 24 ∧ plan.WellFormedActivation) ∧
    rom.Valid ∧
    ∃ wrows : List (Circuit.WeightedRow F),
      wrows.length ≤ maxBatchRows ∧
      plan.checkMemo (Circuit.Erasure.rawROM rom) root wrows = .ok () := by
  have hplan := Physical.Prepared.checkDepthPlan_sound certOK
  obtain ⟨_, _, hRomAir, _, _⟩ := hsat.split
  set rom := extractWidthROM romWidths romLayout
    (romTracesOf callableId plan fixedMaps logBlowup traces)
  have hromValid : rom.Valid :=
    extractWidthROM_valid_unsegmented small romWidths hndRom romLayout
      logBlowup extDegree _ hRomAir hromCap
  have hctx : (Depth.system cfg physical.system).checkContext (Circuit.Erasure.rawROM rom) root = .ok () := by
    obtain ⟨hformed, hpub, _, hwf⟩ := Circuit.System.checkContext_iff.mp hctxEmpty
    exact Circuit.System.checkContext_iff.mpr ⟨hformed, hpub, Circuit.Erasure.rawROM_valid hromValid, hwf⟩
  obtain ⟨wrows, hlen, hchecked⟩ :=
    lowerFullSystem_satisfied_implies_checkMemo callableId idOk plan hplan.2.2 names fixedMaps
      romWidths logBlowup false extDegree romLayout root 0 traces hsat
      small htags hbudget hromWidths hmemWidth hshaped hctx
  exact ⟨hplan, hromValid, wrows, hlen.trans hrowsBound, hchecked⟩

/-- **BN254 (`Fr`) Unsegmented `checkDepthPlan + checkMemo` Bridge.** -/
theorem lowerFullSystem_checkDepthPlan_checkMemo_unsegmented_bn254
    {source : Generic.Source Aiur.Library.Field.BN254.F} {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : GenericArtifact specialized)
    (physical : Physical.Prepared compiled.artifact)
    {cfg : Depth.Config} {id : String → Except String Nat}
    (plan : Grouping.Plan (Depth.system cfg physical.system) id)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.inlined.program cfg measures plan = true)
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (names : (circuitNames plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (root : Circuit.Message Aiur.Library.Field.BN254.F)
    (traces : List (CircuitTrace Aiur.Library.Field.BN254.F))
    (hsat : LoweredSystemSatisfied callableId plan fixedMaps romWidths logBlowup false
      extDegree romLayout root 0 traces)
    (hrowsBound : totalRows (fnTracesOf callableId plan traces) ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false extDegree romLayout)
      traces < 2 ^ 63)
    (hromCap : List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ 2 ^ 63)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63)
    (hmemWidth : ∀ c ∈ allChips plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63)
    (hshaped : Shaped.check (Depth.system cfg physical.system) (allChips plan) callableId root (2 ^ 63) = true)
    (hctxEmpty : (Depth.system cfg physical.system).checkContext (Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup traces)
    (Physical.Prepared.DepthCertified compiled physical cfg ∧ cfg.bits ≤ 24 ∧ plan.WellFormedActivation) ∧
    rom.Valid ∧
    ∃ wrows : List (Circuit.WeightedRow Aiur.Library.Field.BN254.F),
      wrows.length ≤ maxBatchRows ∧
      plan.checkMemo (Circuit.Erasure.rawROM rom) root wrows = .ok () :=
  lowerFullSystem_checkDepthPlan_checkMemo_unsegmented compiled physical plan certOK callableId idOk
    names fixedMaps romWidths hndRom logBlowup extDegree romLayout root traces hsat
    bn254_smallCast_63 sixteen_lt_two_pow_63 hrowsBound hbudget hromCap hromWidths hmemWidth
    hshaped hctxEmpty

/-- **BLS12-381 (`Fr`) Unsegmented `checkDepthPlan + checkMemo` Bridge.** -/
theorem lowerFullSystem_checkDepthPlan_checkMemo_unsegmented_bls12381
    {source : Generic.Source Aiur.Library.Field.BLS12381.F} {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : GenericArtifact specialized)
    (physical : Physical.Prepared compiled.artifact)
    {cfg : Depth.Config} {id : String → Except String Nat}
    (plan : Grouping.Plan (Depth.system cfg physical.system) id)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.inlined.program cfg measures plan = true)
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (names : (circuitNames plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (root : Circuit.Message Aiur.Library.Field.BLS12381.F)
    (traces : List (CircuitTrace Aiur.Library.Field.BLS12381.F))
    (hsat : LoweredSystemSatisfied callableId plan fixedMaps romWidths logBlowup false
      extDegree romLayout root 0 traces)
    (hrowsBound : totalRows (fnTracesOf callableId plan traces) ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false extDegree romLayout)
      traces < 2 ^ 63)
    (hromCap : List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ 2 ^ 63)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63)
    (hmemWidth : ∀ c ∈ allChips plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63)
    (hshaped : Shaped.check (Depth.system cfg physical.system) (allChips plan) callableId root (2 ^ 63) = true)
    (hctxEmpty : (Depth.system cfg physical.system).checkContext (Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup traces)
    (Physical.Prepared.DepthCertified compiled physical cfg ∧ cfg.bits ≤ 24 ∧ plan.WellFormedActivation) ∧
    rom.Valid ∧
    ∃ wrows : List (Circuit.WeightedRow Aiur.Library.Field.BLS12381.F),
      wrows.length ≤ maxBatchRows ∧
      plan.checkMemo (Circuit.Erasure.rawROM rom) root wrows = .ok () :=
  lowerFullSystem_checkDepthPlan_checkMemo_unsegmented compiled physical plan certOK callableId idOk
    names fixedMaps romWidths hndRom logBlowup extDegree romLayout root traces hsat
    bls12381_smallCast_63 sixteen_lt_two_pow_63 hrowsBound hbudget hromCap hromWidths hmemWidth
    hshaped hctxEmpty

/-- **Arbitrary Prime `ZMod p` Segmented (`MEMSEG = 16`) `checkDepthPlan + checkMemo` Bridge
(`lowerFullSystem_checkDepthPlan_checkMemo_segmented_zmod`):**
Composes `Physical.Prepared.checkDepthPlan_sound`, `extractWidthROM_valid_segmented_zmod`, and
`lowerFullSystem_satisfied_implies_checkMemo` over any prime field `ZMod p` (`bound ≤ p`, `16 < bound`). -/
theorem lowerFullSystem_checkDepthPlan_checkMemo_segmented_zmod {p : Nat} [Fact (Nat.Prime p)]
    {bound : Nat} (hpBound : bound ≤ p) (htags : 16 < bound)
    {source : Generic.Source (ZMod p)} {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : GenericArtifact specialized)
    (physical : Physical.Prepared compiled.artifact)
    {cfg : Depth.Config} {id : String → Except String Nat}
    (plan : Grouping.Plan (Depth.system cfg physical.system) id)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.inlined.program cfg measures plan = true)
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (names : (circuitNames plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (root : Circuit.Message (ZMod p))
    (ivlsOf : Nat → List (Nat × Nat))
    (hdisj : ∀ w ∈ romWidths, DisjointIntervalsP p (ivlsOf w))
    (traces : List (CircuitTrace (ZMod p)))
    (hsat : LoweredSystemSatisfied callableId plan fixedMaps romWidths logBlowup true
      extDegree romLayout root (memsegPreambleLedger romWidths ivlsOf) traces)
    (hrowsBound : totalRows (fnTracesOf callableId plan traces) ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout)
      traces < bound)
    (hromCnt : List.Forall₂ (fun w tr => (extractRomEntries w romLayout tr).length + 1 < p)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < bound)
    (hmemWidth : ∀ c ∈ allChips plan, ∀ m ∈ c.memory, m.value.words.length < bound)
    (hshaped : Shaped.check (Depth.system cfg physical.system) (allChips plan) callableId root bound = true)
    (hctxEmpty : (Depth.system cfg physical.system).checkContext (Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup traces)
    (Physical.Prepared.DepthCertified compiled physical cfg ∧ cfg.bits ≤ 24 ∧ plan.WellFormedActivation) ∧
    rom.Valid ∧
    ∃ wrows : List (Circuit.WeightedRow (ZMod p)),
      wrows.length ≤ maxBatchRows ∧
      plan.checkMemo (Circuit.Erasure.rawROM rom) root wrows = .ok () := by
  have hplan := Physical.Prepared.checkDepthPlan_sound certOK
  have hp16 : 16 < p := lt_of_lt_of_le htags hpBound
  have small : SmallCast (ZMod p) bound := smallCast_zmod p hpBound
  set rom := extractWidthROM romWidths romLayout
    (romTracesOf callableId plan fixedMaps logBlowup traces)
  have hromValid : rom.Valid :=
    extractWidthROM_valid_segmented_zmod hp16 callableId idOk plan fixedMaps romWidths hndRom
      (fun w hw => lt_of_lt_of_le (hromWidths w hw) hpBound) logBlowup extDegree romLayout root
      ivlsOf hdisj traces hsat hromCnt
  have hctx : (Depth.system cfg physical.system).checkContext (Circuit.Erasure.rawROM rom) root = .ok () := by
    obtain ⟨hformed, hpub, _, hwf⟩ := Circuit.System.checkContext_iff.mp hctxEmpty
    exact Circuit.System.checkContext_iff.mpr ⟨hformed, hpub, Circuit.Erasure.rawROM_valid hromValid, hwf⟩
  obtain ⟨wrows, hlen, hchecked⟩ :=
    lowerFullSystem_satisfied_implies_checkMemo callableId idOk plan hplan.2.2 names fixedMaps
      romWidths logBlowup true extDegree romLayout root (memsegPreambleLedger romWidths ivlsOf)
      traces hsat small htags hbudget hromWidths hmemWidth hshaped hctx
  exact ⟨hplan, hromValid, wrows, hlen.trans hrowsBound, hchecked⟩

/-- **Stage-2 Grouped Rational LogUp → `LoweredSystemSatisfied` (Arbitrary Field `F` & Extension `K`):**
Promotes degree-3 chained stage-2 accumulator satisfaction (`CircuitStage2Satisfied`) with
non-degenerate challenges `(β, γ)` directly into `LoweredSystemSatisfied` (supporting both
standalone `boundaryLedger = 0` and segmented `MEMSEG` modes). -/
theorem loweredSystemSatisfied_of_stage2 {F K : Type} [Field F] [DecidableEq F] [Field K]
    (embed : F →+* K) (β γ : K)
    {source : Circuit.System F} {id : String → Except String Nat}
    (callableId : String → Nat) (plan : Grouping.Plan source id)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup : Nat) (segmented : Bool) (extDegree : Nat) (romLayout : RomLayout)
    (root : Circuit.Message F) (boundaryLedger : Ledger F)
    (traces : List (CircuitTrace F))
    (airOk : List.Forall₂ CircuitAirSatisfied
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup segmented extDegree romLayout)
      traces)
    (fixedValid : FixedTablesValid source callableId
      (lowerFixedTables (F := F) fixedMaps logBlowup)
      (tblTracesOf callableId plan fixedMaps logBlowup traces))
    (enablesOk : ∀ c ∈ allChips plan, checkChipEnables c = true)
    (boundaryOk : ∀ t, boundaryLedger t ≠ 0 → t.head? = some (memsegTag : F))
    (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K)
    (hstage2 : ∀ (i : Nat)
      (hi : i < (lowerFullSystem callableId plan fixedMaps romWidths logBlowup segmented
        extDegree romLayout).length),
      CircuitStage2Satisfied embed β γ
        (lowerFullSystem callableId plan fixedMaps romWidths logBlowup segmented
          extDegree romLayout)[i]
        (traces[i]'(airOk.length_eq.symm ▸ hi))
        (acc i) (accInitial i) (accFinal i))
    (hclose :
      ((List.range (lowerFullSystem callableId plan fixedMaps romWidths logBlowup segmented
        extDegree romLayout).length).map fun i => accFinal i - accInitial i).sum +
        (fingerprint β γ ((encode callableId root).map embed))⁻¹ +
        ledgerLogUpSum embed β γ boundaryLedger = 0)
    (hden :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId plan fixedMaps romWidths logBlowup segmented
              extDegree romLayout) traces).sum +
          Finsupp.single (encode callableId root) 1 + boundaryLedger)
      ∀ k ∈ L.support, fingerprint β γ (k.map embed) ≠ 0)
    (hsep :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId plan fixedMaps romWidths logBlowup segmented
              extDegree romLayout) traces).sum +
          Finsupp.single (encode callableId root) 1 + boundaryLedger)
      ∀ k ∈ L.support, ∀ k' ∈ L.support, k' ≠ k →
        rlcEval γ (k'.map embed) ≠ rlcEval γ (k.map embed))
    (hnonroot :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId plan fixedMaps romWidths logBlowup segmented
              extDegree romLayout) traces).sum +
          Finsupp.single (encode callableId root) 1 + boundaryLedger)
      let Q := logupClearedPoly L.support (fun k => rlcEval γ (k.map embed)) (fun k => embed (L k))
      Q ≠ 0 → Q.eval β ≠ 0) :
    LoweredSystemSatisfied callableId plan fixedMaps romWidths logBlowup segmented
      extDegree romLayout root boundaryLedger traces := by
  have hsum0 := batch_stage2_logup_eq_trimmed_sum embed β γ
    (lowerFullSystem callableId plan fixedMaps romWidths logBlowup segmented extDegree romLayout)
    traces acc accInitial accFinal (encode callableId root) boundaryLedger
    airOk.length_eq.symm hstage2 hclose
  have hbal := trimmed_ledger_zero_of_logup_sum embed β γ _ hden hsep hnonroot hsum0
  exact ⟨airOk, fixedValid, enablesOk, boundaryOk, hbal⟩

/-- **Stage-2 Grouped Rational LogUp → `checkDepthPlan + checkMemo` (Unsegmented, Arbitrary Field `F`):**
Composes `loweredSystemSatisfied_of_stage2` with `lowerFullSystem_checkDepthPlan_checkMemo_unsegmented`. -/
theorem lowerFullSystem_stage2_checkDepthPlan_checkMemo_unsegmented
    {F K : Type} [Field F] [DecidableEq F] [Field K] (embed : F →+* K) (β γ : K)
    {source : Generic.Source F} {entries : List String}
    {specialized : Generic.Specialized source entries}
    (compiled : GenericArtifact specialized)
    (physical : Physical.Prepared compiled.artifact)
    {cfg : Depth.Config} {id : String → Except String Nat}
    (plan : Grouping.Plan (Depth.system cfg physical.system) id)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.inlined.program cfg measures plan = true)
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (names : (circuitNames plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (root : Circuit.Message F)
    (traces : List (CircuitTrace F))
    (airOk : List.Forall₂ CircuitAirSatisfied
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false extDegree romLayout)
      traces)
    (fixedValid : FixedTablesValid (Depth.system cfg physical.system) callableId
      (lowerFixedTables (F := F) fixedMaps logBlowup)
      (tblTracesOf callableId plan fixedMaps logBlowup traces))
    (enablesOk : ∀ c ∈ allChips plan, checkChipEnables c = true)
    (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K)
    (hstage2 : ∀ (i : Nat)
      (hi : i < (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false
        extDegree romLayout).length),
      CircuitStage2Satisfied embed β γ
        (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false
          extDegree romLayout)[i]
        (traces[i]'(airOk.length_eq.symm ▸ hi))
        (acc i) (accInitial i) (accFinal i))
    (hclose :
      ((List.range (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false
        extDegree romLayout).length).map fun i => accFinal i - accInitial i).sum +
        (fingerprint β γ ((encode callableId root).map embed))⁻¹ = 0)
    (hden :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false
              extDegree romLayout) traces).sum +
          Finsupp.single (encode callableId root) 1)
      ∀ k ∈ L.support, fingerprint β γ (k.map embed) ≠ 0)
    (hsep :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false
              extDegree romLayout) traces).sum +
          Finsupp.single (encode callableId root) 1)
      ∀ k ∈ L.support, ∀ k' ∈ L.support, k' ≠ k →
        rlcEval γ (k'.map embed) ≠ rlcEval γ (k.map embed))
    (hnonroot :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false
              extDegree romLayout) traces).sum +
          Finsupp.single (encode callableId root) 1)
      let Q := logupClearedPoly L.support (fun k => rlcEval γ (k.map embed)) (fun k => embed (L k))
      Q ≠ 0 → Q.eval β ≠ 0)
    {bound : Nat} (small : SmallCast F bound) (htags : 16 < bound)
    (hrowsBound : totalRows (fnTracesOf callableId plan traces) ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false extDegree romLayout)
      traces < bound)
    (hromCap : List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ bound)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < bound)
    (hmemWidth : ∀ c ∈ allChips plan, ∀ m ∈ c.memory, m.value.words.length < bound)
    (hshaped : Shaped.check (Depth.system cfg physical.system) (allChips plan) callableId root bound = true)
    (hctxEmpty : (Depth.system cfg physical.system).checkContext (Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup traces)
    (Physical.Prepared.DepthCertified compiled physical cfg ∧ cfg.bits ≤ 24 ∧ plan.WellFormedActivation) ∧
    rom.Valid ∧
    ∃ wrows : List (Circuit.WeightedRow F),
      wrows.length ≤ maxBatchRows ∧
      plan.checkMemo (Circuit.Erasure.rawROM rom) root wrows = .ok () := by
  have hsat := loweredSystemSatisfied_of_stage2 embed β γ callableId plan fixedMaps romWidths
    logBlowup false extDegree romLayout root 0 traces airOk fixedValid enablesOk
    (fun _ h => absurd rfl h) acc accInitial accFinal hstage2
    (by simpa [ledgerLogUpSum_zero] using hclose)
    (by simpa [add_zero] using hden)
    (by simpa [add_zero] using hsep)
    (by simpa [add_zero] using hnonroot)
  exact lowerFullSystem_checkDepthPlan_checkMemo_unsegmented compiled physical plan certOK
    callableId idOk names fixedMaps romWidths hndRom logBlowup extDegree romLayout root traces
    hsat small htags hrowsBound hbudget hromCap hromWidths hmemWidth hshaped hctxEmpty

/-- **Stage-2 Grouped Rational LogUp → Source `EvalFn` over Arbitrary Prime `ZMod p`:**
Generalizes `Aiur.MultiStarkBridge.lowerFullSystem_stage2_checkDepthPlan_eval_goldilocks` to any
prime `ZMod p` (`2^63 ≤ p` with depth characteristic `0 < n ≤ 2^39 * 2^24 → (n : ZMod p) ≠ 0`,
immediately satisfied by Goldilocks `p_G`, BN254 `Fr`, and BLS12-381 `Fr`). -/
theorem lowerFullSystem_stage2_checkDepthPlan_eval_zmod
    {p : Nat} [Fact (Nat.Prime p)] (hp63 : 2 ^ 63 ≤ p)
    (characteristic : ∀ n : Nat, 0 < n → n ≤ 2 ^ 39 * 2 ^ 24 → (n : ZMod p) ≠ 0)
    {K : Type} [Field K] (embed : ZMod p →+* K) (β γ : K)
    {program : Aiur.Modules.Program (ZMod p)}
    (prepared : Aiur.Modules.Prepared program) (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {cfg : Depth.Config} {id : String → Except String Nat}
    (plan : Grouping.Plan (Depth.system cfg physical.system) id)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program cfg measures plan = true)
    {external : String}
    {entry : Aiur.Modules.Selection program prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {args : List (SourceValue (ZMod p))} {result : Aiur.Value (ZMod p)}
    {wires : List (Aiur.WireValue (ZMod p))} {output : Aiur.WireValue (ZMod p)}
    (signed : Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Circuit.Message (ZMod p)}
    (rooted : Depth.erase cfg root =
      Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    (arguments : DecodesValues compiled.specialized.program.enums wires (entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (names : (circuitNames plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (traces : List (CircuitTrace (ZMod p)))
    (airOk : List.Forall₂ CircuitAirSatisfied
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false extDegree romLayout)
      traces)
    (fixedValid : FixedTablesValid (Depth.system cfg physical.system) callableId
      (lowerFixedTables (F := ZMod p) fixedMaps logBlowup)
      (tblTracesOf callableId plan fixedMaps logBlowup traces))
    (enablesOk : ∀ c ∈ allChips plan, checkChipEnables c = true)
    (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K)
    (hstage2 : ∀ (i : Nat)
      (hi : i < (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false
        extDegree romLayout).length),
      CircuitStage2Satisfied embed β γ
        (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false
          extDegree romLayout)[i]
        (traces[i]'(airOk.length_eq.symm ▸ hi))
        (acc i) (accInitial i) (accFinal i))
    (hclose :
      ((List.range (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false
        extDegree romLayout).length).map fun i => accFinal i - accInitial i).sum +
        (fingerprint β γ ((encode callableId root).map embed))⁻¹ = 0)
    (hden :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false
              extDegree romLayout) traces).sum +
          Finsupp.single (encode callableId root) 1)
      ∀ k ∈ L.support, fingerprint β γ (k.map embed) ≠ 0)
    (hsep :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false
              extDegree romLayout) traces).sum +
          Finsupp.single (encode callableId root) 1)
      ∀ k ∈ L.support, ∀ k' ∈ L.support, k' ≠ k →
        rlcEval γ (k'.map embed) ≠ rlcEval γ (k.map embed))
    (hnonroot :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false
              extDegree romLayout) traces).sum +
          Finsupp.single (encode callableId root) 1)
      let Q := logupClearedPoly L.support (fun k => rlcEval γ (k.map embed)) (fun k => embed (L k))
      Q ≠ 0 → Q.eval β ≠ 0)
    (hrowsBound : totalRows (fnTracesOf callableId plan traces) ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false extDegree romLayout)
      traces < 2 ^ 63)
    (hromCap : List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ 2 ^ 63)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63)
    (hmemWidth : ∀ c ∈ allChips plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63)
    (hshaped : Shaped.check (Depth.system cfg physical.system) (allChips plan) callableId root (2 ^ 63) = true)
    (hctxEmpty : (Depth.system cfg physical.system).checkContext (Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup traces)
    rom.Valid ∧
    ∃ value heap, prepared.EvalFn external args value heap ∧
      Represents ((Circuit.Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result := by
  obtain ⟨⟨certified, bits, activated⟩, hromValid, wrows, hbound, hchecked⟩ :=
    lowerFullSystem_stage2_checkDepthPlan_checkMemo_unsegmented embed β γ compiled.circuit physical
      plan certOK callableId idOk names fixedMaps romWidths hndRom logBlowup extDegree romLayout
      root traces airOk fixedValid enablesOk acc accInitial accFinal hstage2 hclose hden hsep
      hnonroot (zmod_smallCast_63 hp63) sixteen_lt_two_pow_63 hrowsBound hbudget hromCap hromWidths
      hmemWidth hshaped hctxEmpty
  exact ⟨hromValid,
    prepared.depth_grouped_activated_heap_sound compiled physical certified bits plan activated
      selected hromValid signed rooted outside hbound characteristic hchecked arguments decoded⟩

/-! ### Direct `CompressionCert` → `Blake3KeyedSpec.Blake3KeyedContracts` Bridge -/

/-- Any Goldilocks `CompressionCert` whose lowered program uses `Blake3` automatically provides
full multi-chunk `Blake3KeyedContracts` across all 11 Protocol `v6` / `v6-zk` domains
(`evalProtocolDomain_multiChunk_spec`). -/
theorem compressionCert_blake3KeyedContracts_goldilocks
    {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : LoweredProgram}
    {compCfg : CompressionConfig} {lpComp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program GLF} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat}
    (cert : CompressionCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (compCfg := compCfg) (lpComp := lpComp) prepared i)
    (hUses : usesBlake3Library lpComp.program.functions = true) :
    Blake3KeyedContracts prepared.environment.source.world :=
  Blake3KeyedContracts.ofCheckGoldilocks
    ((checkCompressionWorld_sound cert.compressionWorldOk).2.1 hUses)

/-- Any BN254 `Fr` `CompressionCert` whose lowered program uses `Blake3` automatically provides
full multi-chunk `Blake3KeyedContracts` across all 11 Protocol `v6` / `v6-zk` domains. -/
theorem compressionCert_blake3KeyedContracts_bn254
    {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : LoweredProgram}
    {compCfg : CompressionConfig} {lpComp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program Aiur.Library.Field.BN254.F}
    {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat}
    (cert : CompressionCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (compCfg := compCfg) (lpComp := lpComp) prepared i)
    (hUses : usesBlake3Library lpComp.program.functions = true) :
    Blake3KeyedContracts prepared.environment.source.world :=
  Blake3KeyedContracts.ofCheckBN254
    ((checkCompressionWorld_sound cert.compressionWorldOk).2.1 hUses)

/-- Any BLS12-381 `Fr` `CompressionCert` whose lowered program uses `Blake3` automatically provides
full multi-chunk `Blake3KeyedContracts` across all 11 Protocol `v6` / `v6-zk` domains. -/
theorem compressionCert_blake3KeyedContracts_bls12381
    {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : LoweredProgram}
    {compCfg : CompressionConfig} {lpComp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program Aiur.Library.Field.BLS12381.F}
    {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat}
    (cert : CompressionCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (compCfg := compCfg) (lpComp := lpComp) prepared i)
    (hUses : usesBlake3Library lpComp.program.functions = true) :
    Blake3KeyedContracts prepared.environment.source.world :=
  Blake3KeyedContracts.ofCheckBLS12381
    ((checkCompressionWorld_sound cert.compressionWorldOk).2.1 hUses)

end MultiFieldMultiStarkBridge

/-! ## Section 2: Lowered-STARK → `CompressWrapAccepted` (Stage 1 & Stage 2: Goldilocks, BN254 `Fr`, BLS12-381 `Fr`) -/

section LoweredStarkCompressWrap

open CompressWrapSpec
  (CompressWrapAccepted VerifyRootEvalSound ofUInt8List byteListToUInt8List_ofUInt8List
   compressWrapPubVals checkSecurityFloor_implies_meetsSecurityFloor
   compressionCert_compressWrap_goldilocks compressionCert_compressWrap_bn254
   compressionCert_compressWrap_bls12381)

/-- Direct extraction of `Ix.Aiur.Parameters.meetsSecurityFloor` and the 128-bit finite-`m` Johnson
floor `meetsSecurityFloor128Johnson` from `CompressWrapAccepted` under canonical fixed profile
parameters (`logFinalPolyLen = 0`, `maxLogArity = 1`; `capHeight = 0` is already proved by
`CompressWrapAccepted`). -/
theorem compressWrapAccepted_meetsSecurityFloor_v6
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {keyBytes claimsBytes proofBytes : StarkWire.ByteList}
    (hacc : CompressWrapAccepted r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      keyBytes claimsBytes proofBytes)
    (hchk : CompressWrapPure.checkSecurityFloor (StarkWire.readSystem keyBytes).val.params = 1)
    (hfin : (StarkWire.readSystem keyBytes).val.params.logFinalPolyLen = 0)
    (har : (StarkWire.readSystem keyBytes).val.params.maxLogArity = 1) :
    let p := (StarkWire.readSystem keyBytes).val.params
    let comm : Aiur.CommitmentParameters := ⟨p.logBlowup, p.capHeight⟩
    let fri : Aiur.FriParameters :=
      ⟨p.logFinalPolyLen, p.maxLogArity, p.numQueries, p.commitPowBits, p.queryPowBits⟩
    Aiur.meetsSecurityFloor comm fri = true ∧
    Aiur.meetsSecurityFloor128Johnson Aiur.extensionDegreeV6 Aiur.protocolVersionV6 comm fri = true :=
  checkSecurityFloor_implies_meetsSecurityFloor hchk hacc.batch_accepted.capHeight_zero hfin har

/-- **Stage 1 Headline Theorem (`loweredStark_compressWrap_sound_goldilocks`):**
Composes `Aiur.MultiStarkBridge.lowerFullSystem_checkDepthPlan_checkMemo_unsegmented_goldilocks`
directly with `CompressionIntrinsicsProof.CompressionCert` and
`CompressWrapSpec.compressionCert_compressWrap_goldilocks`:
any lowered Multi-STARK trace family satisfying `LoweredSystemSatisfied` (including
`checkChipEnables` and `cert.depthPlanOk`) on an `IxCCAiur`-compiled Goldilocks
`CompressWrap::verify_root` circuit yields:
1. `rom.Valid` for the extracted width-ROM, and
2. Finite byte streams `(keyBytes, claimsBytes, proofBytes)` satisfying the full mathematical
   `CompressWrapAccepted` postcondition (v6 header pin `(6,3,1)`, security floor, zero-PoW
   canonicalization, keyed BLAKE3 challenger, MMCS/FRI/DEEP/AIR/LogUp/MEMSEG) AND exact
   `"ix/compress-wrap/v1\0"` 84-byte BLAKE3 statement binding! -/
theorem loweredStark_compressWrap_sound_goldilocks
    {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : LoweredProgram}
    {compCfg : CompressionConfig} {lpComp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program GLF} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat}
    (cert : CompressionCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (compCfg := compCfg) (lpComp := lpComp) prepared i)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hsio : StarkIOWorld prepared.environment.source.world)
    (hkio : KzgIOWorld prepared.environment.source.world)
    {wOrig : World GLF}
    (bridge : CompressionLowerBridge prepared.environment.source.world compCfg
      lp.program.functions wOrig)
    {checkFnName : String} {pubParams : List String}
    {channels : List (WitnessChannelKind × Nat)}
    (hchLen : channels.length = 3)
    (hchkQual : hasDoubleColon checkFnName.toList = true)
    (hnd : (pubParams ++ (List.range channels.length).map witnessVarName).Nodup)
    (hwrap : WorldHasFn prepared.environment.source.world (qualified (entryName i)) pubParams
      (qualifyExprF GLF (witnessWrapperBody pubParams channels checkFnName false)))
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    (href : VerifyRootEvalSound wOrig checkFnName
      r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7)
    {wires : List (Aiur.WireValue GLF)} {output : Aiur.WireValue GLF}
    (signed : Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Circuit.Message GLF}
    (rooted : Depth.erase cert.dcfg root =
      Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    (arguments : DecodesValues cert.compiled.specialized.program.enums wires
      (entryValues (compressWrapPubVals GLF r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple []))
    (callableId : String → Nat) (idOk : ∀ x n, cert.id x = .ok n → n = callableId x)
    (names : (circuitNames cert.plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (traces : List (CircuitTrace GLF))
    (hsat : LoweredSystemSatisfied callableId cert.plan fixedMaps romWidths logBlowup false
      extDegree romLayout root 0 traces)
    (hrowsBound : totalRows (fnTracesOf callableId cert.plan traces) ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup false extDegree romLayout)
      traces < 2 ^ 63)
    (hromCap : List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ 2 ^ 63)
      romWidths (romTracesOf callableId cert.plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63)
    (hmemWidth : ∀ c ∈ allChips cert.plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63)
    (hshaped : Shaped.check (Depth.system cert.dcfg cert.physical.system) (allChips cert.plan)
      callableId root (2 ^ 63) = true)
    (hctxEmpty : (Depth.system cert.dcfg cert.physical.system).checkContext
      (Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId cert.plan fixedMaps logBlowup traces)
    rom.Valid ∧
    ∃ keyBytes claimsBytes proofBytes : List UInt8,
      CompressWrapAccepted r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
        (ofUInt8List keyBytes) (ofUInt8List claimsBytes) (ofUInt8List proofBytes) ∧
      [s0, s1, s2, s3, s4, s5, s6, s7] =
        Ix.Cert.AiurCompression.rootStatementWords (Blake3.Pure.digest keyBytes) claimsBytes := by
  obtain ⟨_, hromValid, wrows, hbound, hchecked⟩ :=
    lowerFullSystem_checkDepthPlan_checkMemo_unsegmented_goldilocks cert.compiled.circuit
      cert.physical cert.plan cert.depthPlanOk callableId idOk names fixedMaps romWidths hndRom
      logBlowup extDegree romLayout root traces hsat hrowsBound hbudget hromCap hromWidths
      hmemWidth hshaped hctxEmpty
  exact ⟨hromValid,
    compressionCert_compressWrap_goldilocks cert hAssert hsio hkio bridge hchLen hchkQual hnd
      hwrap href hromValid signed rooted outside hbound hchecked arguments decoded⟩

/-- **Stage 1 Stage-2 Rational LogUp Theorem (`loweredStark_compressWrap_stage2_sound_goldilocks`):**
Starts from the retuned degree-3 stage-2 grouped rational LogUp constraints (`CircuitStage2Satisfied`)
over any extension field `embed : GLF →+* K` and reaches full `CompressWrapAccepted`. -/
theorem loweredStark_compressWrap_stage2_sound_goldilocks
    {K : Type} [Field K] (embed : GLF →+* K) (β γ : K)
    {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : LoweredProgram}
    {compCfg : CompressionConfig} {lpComp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program GLF} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat}
    (cert : CompressionCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (compCfg := compCfg) (lpComp := lpComp) prepared i)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hsio : StarkIOWorld prepared.environment.source.world)
    (hkio : KzgIOWorld prepared.environment.source.world)
    {wOrig : World GLF}
    (bridge : CompressionLowerBridge prepared.environment.source.world compCfg
      lp.program.functions wOrig)
    {checkFnName : String} {pubParams : List String}
    {channels : List (WitnessChannelKind × Nat)}
    (hchLen : channels.length = 3)
    (hchkQual : hasDoubleColon checkFnName.toList = true)
    (hnd : (pubParams ++ (List.range channels.length).map witnessVarName).Nodup)
    (hwrap : WorldHasFn prepared.environment.source.world (qualified (entryName i)) pubParams
      (qualifyExprF GLF (witnessWrapperBody pubParams channels checkFnName false)))
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    (href : VerifyRootEvalSound wOrig checkFnName
      r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7)
    {wires : List (Aiur.WireValue GLF)} {output : Aiur.WireValue GLF}
    (signed : Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Circuit.Message GLF}
    (rooted : Depth.erase cert.dcfg root =
      Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    (arguments : DecodesValues cert.compiled.specialized.program.enums wires
      (entryValues (compressWrapPubVals GLF r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple []))
    (callableId : String → Nat) (idOk : ∀ x n, cert.id x = .ok n → n = callableId x)
    (names : (circuitNames cert.plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (traces : List (CircuitTrace GLF))
    (airOk : List.Forall₂ CircuitAirSatisfied
      (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup false extDegree romLayout)
      traces)
    (fixedValid : FixedTablesValid (Depth.system cert.dcfg cert.physical.system) callableId
      (lowerFixedTables (F := GLF) fixedMaps logBlowup)
      (tblTracesOf callableId cert.plan fixedMaps logBlowup traces))
    (enablesOk : ∀ c ∈ allChips cert.plan, checkChipEnables c = true)
    (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K)
    (hstage2 : ∀ (j : Nat)
      (hj : j < (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup false
        extDegree romLayout).length),
      CircuitStage2Satisfied embed β γ
        (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup false
          extDegree romLayout)[j]
        (traces[j]'(airOk.length_eq.symm ▸ hj))
        (acc j) (accInitial j) (accFinal j))
    (hclose :
      ((List.range (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup false
        extDegree romLayout).length).map fun j => accFinal j - accInitial j).sum +
        (fingerprint β γ ((encode callableId root).map embed))⁻¹ = 0)
    (hden :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup false
              extDegree romLayout) traces).sum +
          Finsupp.single (encode callableId root) 1)
      ∀ k ∈ L.support, fingerprint β γ (k.map embed) ≠ 0)
    (hsep :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup false
              extDegree romLayout) traces).sum +
          Finsupp.single (encode callableId root) 1)
      ∀ k ∈ L.support, ∀ k' ∈ L.support, k' ≠ k →
        rlcEval γ (k'.map embed) ≠ rlcEval γ (k.map embed))
    (hnonroot :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup false
              extDegree romLayout) traces).sum +
          Finsupp.single (encode callableId root) 1)
      let Q := logupClearedPoly L.support (fun k => rlcEval γ (k.map embed)) (fun k => embed (L k))
      Q ≠ 0 → Q.eval β ≠ 0)
    (hrowsBound : totalRows (fnTracesOf callableId cert.plan traces) ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup false extDegree romLayout)
      traces < 2 ^ 63)
    (hromCap : List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ 2 ^ 63)
      romWidths (romTracesOf callableId cert.plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63)
    (hmemWidth : ∀ c ∈ allChips cert.plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63)
    (hshaped : Shaped.check (Depth.system cert.dcfg cert.physical.system) (allChips cert.plan)
      callableId root (2 ^ 63) = true)
    (hctxEmpty : (Depth.system cert.dcfg cert.physical.system).checkContext
      (Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId cert.plan fixedMaps logBlowup traces)
    rom.Valid ∧
    ∃ keyBytes claimsBytes proofBytes : List UInt8,
      CompressWrapAccepted r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
        (ofUInt8List keyBytes) (ofUInt8List claimsBytes) (ofUInt8List proofBytes) ∧
      [s0, s1, s2, s3, s4, s5, s6, s7] =
        Ix.Cert.AiurCompression.rootStatementWords (Blake3.Pure.digest keyBytes) claimsBytes := by
  have hsat := loweredSystemSatisfied_of_stage2 embed β γ callableId cert.plan fixedMaps romWidths
    logBlowup false extDegree romLayout root 0 traces airOk fixedValid enablesOk
    (fun _ h => absurd rfl h) acc accInitial accFinal hstage2
    (by simpa [ledgerLogUpSum_zero] using hclose)
    (by simpa [add_zero] using hden)
    (by simpa [add_zero] using hsep)
    (by simpa [add_zero] using hnonroot)
  exact loweredStark_compressWrap_sound_goldilocks cert hAssert hsio hkio bridge hchLen hchkQual
    hnd hwrap href signed rooted outside arguments decoded callableId idOk names fixedMaps
    romWidths hndRom logBlowup extDegree romLayout traces hsat hrowsBound hbudget hromCap
    hromWidths hmemWidth hshaped hctxEmpty

/-- **Stage 1 Sharded `MEMSEG = 16` Theorem (`loweredStark_compressWrap_segmented_sound_goldilocks`):**
Sharded/batched `MEMSEG` variant of `loweredStark_compressWrap_sound_goldilocks`. -/
theorem loweredStark_compressWrap_segmented_sound_goldilocks
    {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : LoweredProgram}
    {compCfg : CompressionConfig} {lpComp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program GLF} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat}
    (cert : CompressionCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (compCfg := compCfg) (lpComp := lpComp) prepared i)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hsio : StarkIOWorld prepared.environment.source.world)
    (hkio : KzgIOWorld prepared.environment.source.world)
    {wOrig : World GLF}
    (bridge : CompressionLowerBridge prepared.environment.source.world compCfg
      lp.program.functions wOrig)
    {checkFnName : String} {pubParams : List String}
    {channels : List (WitnessChannelKind × Nat)}
    (hchLen : channels.length = 3)
    (hchkQual : hasDoubleColon checkFnName.toList = true)
    (hnd : (pubParams ++ (List.range channels.length).map witnessVarName).Nodup)
    (hwrap : WorldHasFn prepared.environment.source.world (qualified (entryName i)) pubParams
      (qualifyExprF GLF (witnessWrapperBody pubParams channels checkFnName false)))
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    (href : VerifyRootEvalSound wOrig checkFnName
      r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7)
    {wires : List (Aiur.WireValue GLF)} {output : Aiur.WireValue GLF}
    (signed : Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Circuit.Message GLF}
    (rooted : Depth.erase cert.dcfg root =
      Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    (arguments : DecodesValues cert.compiled.specialized.program.enums wires
      (entryValues (compressWrapPubVals GLF r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple []))
    (callableId : String → Nat) (idOk : ∀ x n, cert.id x = .ok n → n = callableId x)
    (names : (circuitNames cert.plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (ivlsOf : Nat → List (Nat × Nat))
    (hdisj : ∀ w ∈ romWidths, DisjointIntervalsP Aiur.Library.U32.Goldilocks.modulus (ivlsOf w))
    (traces : List (CircuitTrace GLF))
    (hsat : LoweredSystemSatisfied callableId cert.plan fixedMaps romWidths logBlowup true
      extDegree romLayout root (memsegPreambleLedger romWidths ivlsOf) traces)
    (hrowsBound : totalRows (fnTracesOf callableId cert.plan traces) ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup true extDegree romLayout)
      traces < 2 ^ 63)
    (hromCnt : List.Forall₂ (fun w tr => (extractRomEntries w romLayout tr).length + 1 <
      Aiur.Library.U32.Goldilocks.modulus)
      romWidths (romTracesOf callableId cert.plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63)
    (hmemWidth : ∀ c ∈ allChips cert.plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63)
    (hshaped : Shaped.check (Depth.system cert.dcfg cert.physical.system) (allChips cert.plan)
      callableId root (2 ^ 63) = true)
    (hctxEmpty : (Depth.system cert.dcfg cert.physical.system).checkContext
      (Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId cert.plan fixedMaps logBlowup traces)
    rom.Valid ∧
    ∃ keyBytes claimsBytes proofBytes : List UInt8,
      CompressWrapAccepted r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
        (ofUInt8List keyBytes) (ofUInt8List claimsBytes) (ofUInt8List proofBytes) ∧
      [s0, s1, s2, s3, s4, s5, s6, s7] =
        Ix.Cert.AiurCompression.rootStatementWords (Blake3.Pure.digest keyBytes) claimsBytes := by
  obtain ⟨_, hromValid, wrows, hbound, hchecked⟩ :=
    lowerFullSystem_checkDepthPlan_checkMemo_segmented_zmod
      (p := Aiur.Library.U32.Goldilocks.modulus)
      (by unfold Aiur.Library.U32.Goldilocks.modulus; norm_num) sixteen_lt_two_pow_63
      cert.compiled.circuit cert.physical cert.plan cert.depthPlanOk callableId idOk names fixedMaps
      romWidths hndRom logBlowup extDegree romLayout root ivlsOf hdisj traces hsat hrowsBound
      hbudget hromCnt hromWidths hmemWidth hshaped hctxEmpty
  exact ⟨hromValid,
    compressionCert_compressWrap_goldilocks cert hAssert hsio hkio bridge hchLen hchkQual hnd
      hwrap href hromValid signed rooted outside hbound hchecked arguments decoded⟩

/-- **Stage 2 Emulated-Goldilocks BN254 Headline Theorem (`loweredStark_compressGL_sound_bn254`):**
Composes `lowerFullSystem_checkDepthPlan_checkMemo_unsegmented_bn254` directly with
`CompressionCert` and `CompressWrapSpec.compressionCert_compressWrap_bn254` for an
`IxCCAiur`-compiled emulated-Goldilocks `CompressGL::verify_root` circuit over `BN254 Fr`. -/
theorem loweredStark_compressGL_sound_bn254
    {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : LoweredProgram}
    {compCfg : CompressionConfig} {lpComp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program Aiur.Library.Field.BN254.F}
    {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat}
    (cert : CompressionCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (compCfg := compCfg) (lpComp := lpComp) prepared i)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hsio : StarkIOWorld prepared.environment.source.world)
    (hkio : KzgIOWorld prepared.environment.source.world)
    {wOrig : World Aiur.Library.Field.BN254.F}
    (bridge : CompressionLowerBridge prepared.environment.source.world compCfg
      lp.program.functions wOrig)
    {checkFnName : String} {pubParams : List String}
    {channels : List (WitnessChannelKind × Nat)}
    (hchLen : channels.length = 3)
    (hchkQual : hasDoubleColon checkFnName.toList = true)
    (hnd : (pubParams ++ (List.range channels.length).map witnessVarName).Nodup)
    (hwrap : WorldHasFn prepared.environment.source.world (qualified (entryName i)) pubParams
      (qualifyExprF Aiur.Library.Field.BN254.F
        (witnessWrapperBody pubParams channels checkFnName false)))
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    (href : VerifyRootEvalSound wOrig checkFnName
      r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7)
    {wires : List (Aiur.WireValue Aiur.Library.Field.BN254.F)}
    {output : Aiur.WireValue Aiur.Library.Field.BN254.F}
    (signed : Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Circuit.Message Aiur.Library.Field.BN254.F}
    (rooted : Depth.erase cert.dcfg root =
      Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    (arguments : DecodesValues cert.compiled.specialized.program.enums wires
      (entryValues (compressWrapPubVals Aiur.Library.Field.BN254.F
        r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple []))
    (callableId : String → Nat) (idOk : ∀ x n, cert.id x = .ok n → n = callableId x)
    (names : (circuitNames cert.plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (traces : List (CircuitTrace Aiur.Library.Field.BN254.F))
    (hsat : LoweredSystemSatisfied callableId cert.plan fixedMaps romWidths logBlowup false
      extDegree romLayout root 0 traces)
    (hrowsBound : totalRows (fnTracesOf callableId cert.plan traces) ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup false extDegree romLayout)
      traces < 2 ^ 63)
    (hromCap : List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ 2 ^ 63)
      romWidths (romTracesOf callableId cert.plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63)
    (hmemWidth : ∀ c ∈ allChips cert.plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63)
    (hshaped : Shaped.check (Depth.system cert.dcfg cert.physical.system) (allChips cert.plan)
      callableId root (2 ^ 63) = true)
    (hctxEmpty : (Depth.system cert.dcfg cert.physical.system).checkContext
      (Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId cert.plan fixedMaps logBlowup traces)
    rom.Valid ∧
    ∃ keyBytes claimsBytes proofBytes : List UInt8,
      CompressWrapAccepted r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
        (ofUInt8List keyBytes) (ofUInt8List claimsBytes) (ofUInt8List proofBytes) ∧
      [s0, s1, s2, s3, s4, s5, s6, s7] =
        Ix.Cert.AiurCompression.rootStatementWords (Blake3.Pure.digest keyBytes) claimsBytes := by
  obtain ⟨_, hromValid, wrows, hbound, hchecked⟩ :=
    lowerFullSystem_checkDepthPlan_checkMemo_unsegmented_bn254 cert.compiled.circuit
      cert.physical cert.plan cert.depthPlanOk callableId idOk names fixedMaps romWidths hndRom
      logBlowup extDegree romLayout root traces hsat hrowsBound hbudget hromCap hromWidths
      hmemWidth hshaped hctxEmpty
  exact ⟨hromValid,
    compressionCert_compressWrap_bn254 cert hAssert hsio hkio bridge hchLen hchkQual hnd
      hwrap href hromValid signed rooted outside hbound hchecked arguments decoded⟩

/-- **Stage 2 Emulated-Goldilocks BN254 Stage-2 Rational LogUp Theorem (`loweredStark_compressGL_stage2_sound_bn254`).** -/
theorem loweredStark_compressGL_stage2_sound_bn254
    {K : Type} [Field K] (embed : Aiur.Library.Field.BN254.F →+* K) (β γ : K)
    {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : LoweredProgram}
    {compCfg : CompressionConfig} {lpComp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program Aiur.Library.Field.BN254.F}
    {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat}
    (cert : CompressionCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (compCfg := compCfg) (lpComp := lpComp) prepared i)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hsio : StarkIOWorld prepared.environment.source.world)
    (hkio : KzgIOWorld prepared.environment.source.world)
    {wOrig : World Aiur.Library.Field.BN254.F}
    (bridge : CompressionLowerBridge prepared.environment.source.world compCfg
      lp.program.functions wOrig)
    {checkFnName : String} {pubParams : List String}
    {channels : List (WitnessChannelKind × Nat)}
    (hchLen : channels.length = 3)
    (hchkQual : hasDoubleColon checkFnName.toList = true)
    (hnd : (pubParams ++ (List.range channels.length).map witnessVarName).Nodup)
    (hwrap : WorldHasFn prepared.environment.source.world (qualified (entryName i)) pubParams
      (qualifyExprF Aiur.Library.Field.BN254.F
        (witnessWrapperBody pubParams channels checkFnName false)))
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    (href : VerifyRootEvalSound wOrig checkFnName
      r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7)
    {wires : List (Aiur.WireValue Aiur.Library.Field.BN254.F)}
    {output : Aiur.WireValue Aiur.Library.Field.BN254.F}
    (signed : Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Circuit.Message Aiur.Library.Field.BN254.F}
    (rooted : Depth.erase cert.dcfg root =
      Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    (arguments : DecodesValues cert.compiled.specialized.program.enums wires
      (entryValues (compressWrapPubVals Aiur.Library.Field.BN254.F
        r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple []))
    (callableId : String → Nat) (idOk : ∀ x n, cert.id x = .ok n → n = callableId x)
    (names : (circuitNames cert.plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (traces : List (CircuitTrace Aiur.Library.Field.BN254.F))
    (airOk : List.Forall₂ CircuitAirSatisfied
      (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup false extDegree romLayout)
      traces)
    (fixedValid : FixedTablesValid (Depth.system cert.dcfg cert.physical.system) callableId
      (lowerFixedTables (F := Aiur.Library.Field.BN254.F) fixedMaps logBlowup)
      (tblTracesOf callableId cert.plan fixedMaps logBlowup traces))
    (enablesOk : ∀ c ∈ allChips cert.plan, checkChipEnables c = true)
    (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K)
    (hstage2 : ∀ (j : Nat)
      (hj : j < (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup false
        extDegree romLayout).length),
      CircuitStage2Satisfied embed β γ
        (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup false
          extDegree romLayout)[j]
        (traces[j]'(airOk.length_eq.symm ▸ hj))
        (acc j) (accInitial j) (accFinal j))
    (hclose :
      ((List.range (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup false
        extDegree romLayout).length).map fun j => accFinal j - accInitial j).sum +
        (fingerprint β γ ((encode callableId root).map embed))⁻¹ = 0)
    (hden :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup false
              extDegree romLayout) traces).sum +
          Finsupp.single (encode callableId root) 1)
      ∀ k ∈ L.support, fingerprint β γ (k.map embed) ≠ 0)
    (hsep :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup false
              extDegree romLayout) traces).sum +
          Finsupp.single (encode callableId root) 1)
      ∀ k ∈ L.support, ∀ k' ∈ L.support, k' ≠ k →
        rlcEval γ (k'.map embed) ≠ rlcEval γ (k.map embed))
    (hnonroot :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup false
              extDegree romLayout) traces).sum +
          Finsupp.single (encode callableId root) 1)
      let Q := logupClearedPoly L.support (fun k => rlcEval γ (k.map embed)) (fun k => embed (L k))
      Q ≠ 0 → Q.eval β ≠ 0)
    (hrowsBound : totalRows (fnTracesOf callableId cert.plan traces) ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup false extDegree romLayout)
      traces < 2 ^ 63)
    (hromCap : List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ 2 ^ 63)
      romWidths (romTracesOf callableId cert.plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63)
    (hmemWidth : ∀ c ∈ allChips cert.plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63)
    (hshaped : Shaped.check (Depth.system cert.dcfg cert.physical.system) (allChips cert.plan)
      callableId root (2 ^ 63) = true)
    (hctxEmpty : (Depth.system cert.dcfg cert.physical.system).checkContext
      (Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId cert.plan fixedMaps logBlowup traces)
    rom.Valid ∧
    ∃ keyBytes claimsBytes proofBytes : List UInt8,
      CompressWrapAccepted r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
        (ofUInt8List keyBytes) (ofUInt8List claimsBytes) (ofUInt8List proofBytes) ∧
      [s0, s1, s2, s3, s4, s5, s6, s7] =
        Ix.Cert.AiurCompression.rootStatementWords (Blake3.Pure.digest keyBytes) claimsBytes := by
  have hsat := loweredSystemSatisfied_of_stage2 embed β γ callableId cert.plan fixedMaps romWidths
    logBlowup false extDegree romLayout root 0 traces airOk fixedValid enablesOk
    (fun _ h => absurd rfl h) acc accInitial accFinal hstage2
    (by simpa [ledgerLogUpSum_zero] using hclose)
    (by simpa [add_zero] using hden)
    (by simpa [add_zero] using hsep)
    (by simpa [add_zero] using hnonroot)
  exact loweredStark_compressGL_sound_bn254 cert hAssert hsio hkio bridge hchLen hchkQual
    hnd hwrap href signed rooted outside arguments decoded callableId idOk names fixedMaps
    romWidths hndRom logBlowup extDegree romLayout traces hsat hrowsBound hbudget hromCap
    hromWidths hmemWidth hshaped hctxEmpty

/-- **Stage 2 Emulated-Goldilocks BLS12-381 Headline Theorem (`loweredStark_compressGL_sound_bls12381`):**
Composes `lowerFullSystem_checkDepthPlan_checkMemo_unsegmented_bls12381` directly with
`CompressionCert` and `CompressWrapSpec.compressionCert_compressWrap_bls12381` for an
`IxCCAiur`-compiled emulated-Goldilocks `CompressGL::verify_root` circuit over `BLS12-381 Fr`. -/
theorem loweredStark_compressGL_sound_bls12381
    {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : LoweredProgram}
    {compCfg : CompressionConfig} {lpComp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program Aiur.Library.Field.BLS12381.F}
    {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat}
    (cert : CompressionCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (compCfg := compCfg) (lpComp := lpComp) prepared i)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hsio : StarkIOWorld prepared.environment.source.world)
    (hkio : KzgIOWorld prepared.environment.source.world)
    {wOrig : World Aiur.Library.Field.BLS12381.F}
    (bridge : CompressionLowerBridge prepared.environment.source.world compCfg
      lp.program.functions wOrig)
    {checkFnName : String} {pubParams : List String}
    {channels : List (WitnessChannelKind × Nat)}
    (hchLen : channels.length = 3)
    (hchkQual : hasDoubleColon checkFnName.toList = true)
    (hnd : (pubParams ++ (List.range channels.length).map witnessVarName).Nodup)
    (hwrap : WorldHasFn prepared.environment.source.world (qualified (entryName i)) pubParams
      (qualifyExprF Aiur.Library.Field.BLS12381.F
        (witnessWrapperBody pubParams channels checkFnName false)))
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    (href : VerifyRootEvalSound wOrig checkFnName
      r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7)
    {wires : List (Aiur.WireValue Aiur.Library.Field.BLS12381.F)}
    {output : Aiur.WireValue Aiur.Library.Field.BLS12381.F}
    (signed : Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Circuit.Message Aiur.Library.Field.BLS12381.F}
    (rooted : Depth.erase cert.dcfg root =
      Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    (arguments : DecodesValues cert.compiled.specialized.program.enums wires
      (entryValues (compressWrapPubVals Aiur.Library.Field.BLS12381.F
        r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple []))
    (callableId : String → Nat) (idOk : ∀ x n, cert.id x = .ok n → n = callableId x)
    (names : (circuitNames cert.plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (traces : List (CircuitTrace Aiur.Library.Field.BLS12381.F))
    (hsat : LoweredSystemSatisfied callableId cert.plan fixedMaps romWidths logBlowup false
      extDegree romLayout root 0 traces)
    (hrowsBound : totalRows (fnTracesOf callableId cert.plan traces) ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup false extDegree romLayout)
      traces < 2 ^ 63)
    (hromCap : List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ 2 ^ 63)
      romWidths (romTracesOf callableId cert.plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63)
    (hmemWidth : ∀ c ∈ allChips cert.plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63)
    (hshaped : Shaped.check (Depth.system cert.dcfg cert.physical.system) (allChips cert.plan)
      callableId root (2 ^ 63) = true)
    (hctxEmpty : (Depth.system cert.dcfg cert.physical.system).checkContext
      (Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId cert.plan fixedMaps logBlowup traces)
    rom.Valid ∧
    ∃ keyBytes claimsBytes proofBytes : List UInt8,
      CompressWrapAccepted r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
        (ofUInt8List keyBytes) (ofUInt8List claimsBytes) (ofUInt8List proofBytes) ∧
      [s0, s1, s2, s3, s4, s5, s6, s7] =
        Ix.Cert.AiurCompression.rootStatementWords (Blake3.Pure.digest keyBytes) claimsBytes := by
  obtain ⟨_, hromValid, wrows, hbound, hchecked⟩ :=
    lowerFullSystem_checkDepthPlan_checkMemo_unsegmented_bls12381 cert.compiled.circuit
      cert.physical cert.plan cert.depthPlanOk callableId idOk names fixedMaps romWidths hndRom
      logBlowup extDegree romLayout root traces hsat hrowsBound hbudget hromCap hromWidths
      hmemWidth hshaped hctxEmpty
  exact ⟨hromValid,
    compressionCert_compressWrap_bls12381 cert hAssert hsio hkio bridge hchLen hchkQual hnd
      hwrap href hromValid signed rooted outside hbound hchecked arguments decoded⟩

/-- **Stage 2 Emulated-Goldilocks BLS12-381 Stage-2 Rational LogUp Theorem (`loweredStark_compressGL_stage2_sound_bls12381`).** -/
theorem loweredStark_compressGL_stage2_sound_bls12381
    {K : Type} [Field K] (embed : Aiur.Library.Field.BLS12381.F →+* K) (β γ : K)
    {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : LoweredProgram}
    {compCfg : CompressionConfig} {lpComp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program Aiur.Library.Field.BLS12381.F}
    {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat}
    (cert : CompressionCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (compCfg := compCfg) (lpComp := lpComp) prepared i)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hsio : StarkIOWorld prepared.environment.source.world)
    (hkio : KzgIOWorld prepared.environment.source.world)
    {wOrig : World Aiur.Library.Field.BLS12381.F}
    (bridge : CompressionLowerBridge prepared.environment.source.world compCfg
      lp.program.functions wOrig)
    {checkFnName : String} {pubParams : List String}
    {channels : List (WitnessChannelKind × Nat)}
    (hchLen : channels.length = 3)
    (hchkQual : hasDoubleColon checkFnName.toList = true)
    (hnd : (pubParams ++ (List.range channels.length).map witnessVarName).Nodup)
    (hwrap : WorldHasFn prepared.environment.source.world (qualified (entryName i)) pubParams
      (qualifyExprF Aiur.Library.Field.BLS12381.F
        (witnessWrapperBody pubParams channels checkFnName false)))
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    (href : VerifyRootEvalSound wOrig checkFnName
      r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7)
    {wires : List (Aiur.WireValue Aiur.Library.Field.BLS12381.F)}
    {output : Aiur.WireValue Aiur.Library.Field.BLS12381.F}
    (signed : Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Circuit.Message Aiur.Library.Field.BLS12381.F}
    (rooted : Depth.erase cert.dcfg root =
      Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    (arguments : DecodesValues cert.compiled.specialized.program.enums wires
      (entryValues (compressWrapPubVals Aiur.Library.Field.BLS12381.F
        r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple []))
    (callableId : String → Nat) (idOk : ∀ x n, cert.id x = .ok n → n = callableId x)
    (names : (circuitNames cert.plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (traces : List (CircuitTrace Aiur.Library.Field.BLS12381.F))
    (airOk : List.Forall₂ CircuitAirSatisfied
      (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup false extDegree romLayout)
      traces)
    (fixedValid : FixedTablesValid (Depth.system cert.dcfg cert.physical.system) callableId
      (lowerFixedTables (F := Aiur.Library.Field.BLS12381.F) fixedMaps logBlowup)
      (tblTracesOf callableId cert.plan fixedMaps logBlowup traces))
    (enablesOk : ∀ c ∈ allChips cert.plan, checkChipEnables c = true)
    (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K)
    (hstage2 : ∀ (j : Nat)
      (hj : j < (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup false
        extDegree romLayout).length),
      CircuitStage2Satisfied embed β γ
        (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup false
          extDegree romLayout)[j]
        (traces[j]'(airOk.length_eq.symm ▸ hj))
        (acc j) (accInitial j) (accFinal j))
    (hclose :
      ((List.range (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup false
        extDegree romLayout).length).map fun j => accFinal j - accInitial j).sum +
        (fingerprint β γ ((encode callableId root).map embed))⁻¹ = 0)
    (hden :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup false
              extDegree romLayout) traces).sum +
          Finsupp.single (encode callableId root) 1)
      ∀ k ∈ L.support, fingerprint β γ (k.map embed) ≠ 0)
    (hsep :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup false
              extDegree romLayout) traces).sum +
          Finsupp.single (encode callableId root) 1)
      ∀ k ∈ L.support, ∀ k' ∈ L.support, k' ≠ k →
        rlcEval γ (k'.map embed) ≠ rlcEval γ (k.map embed))
    (hnonroot :
      let L := Finsupp.mapDomain trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup false
              extDegree romLayout) traces).sum +
          Finsupp.single (encode callableId root) 1)
      let Q := logupClearedPoly L.support (fun k => rlcEval γ (k.map embed)) (fun k => embed (L k))
      Q ≠ 0 → Q.eval β ≠ 0)
    (hrowsBound : totalRows (fnTracesOf callableId cert.plan traces) ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup false extDegree romLayout)
      traces < 2 ^ 63)
    (hromCap : List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ 2 ^ 63)
      romWidths (romTracesOf callableId cert.plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63)
    (hmemWidth : ∀ c ∈ allChips cert.plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63)
    (hshaped : Shaped.check (Depth.system cert.dcfg cert.physical.system) (allChips cert.plan)
      callableId root (2 ^ 63) = true)
    (hctxEmpty : (Depth.system cert.dcfg cert.physical.system).checkContext
      (Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId cert.plan fixedMaps logBlowup traces)
    rom.Valid ∧
    ∃ keyBytes claimsBytes proofBytes : List UInt8,
      CompressWrapAccepted r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
        (ofUInt8List keyBytes) (ofUInt8List claimsBytes) (ofUInt8List proofBytes) ∧
      [s0, s1, s2, s3, s4, s5, s6, s7] =
        Ix.Cert.AiurCompression.rootStatementWords (Blake3.Pure.digest keyBytes) claimsBytes := by
  have hsat := loweredSystemSatisfied_of_stage2 embed β γ callableId cert.plan fixedMaps romWidths
    logBlowup false extDegree romLayout root 0 traces airOk fixedValid enablesOk
    (fun _ h => absurd rfl h) acc accInitial accFinal hstage2
    (by simpa [ledgerLogUpSum_zero] using hclose)
    (by simpa [add_zero] using hden)
    (by simpa [add_zero] using hsep)
    (by simpa [add_zero] using hnonroot)
  exact loweredStark_compressGL_sound_bls12381 cert hAssert hsio hkio bridge hchLen hchkQual
    hnd hwrap href signed rooted outside arguments decoded callableId idOk names fixedMaps
    romWidths hndRom logBlowup extDegree romLayout traces hsat hrowsBound hbudget hromCap
    hromWidths hmemWidth hshaped hctxEmpty

end LoweredStarkCompressWrap

/-! ## Section 3: Lowered-STARK → Key-Bound `KzgPacked` & Optimal Ate `PairingCheck` (Stage 3 & Stage 4, BN254 & BLS12-381) -/

section LoweredStarkKzgAndPairing

open KzgWire PairingPure KzgPackedPure
open IxCCAiur.Compression.KzgPairingSpec

private theorem digest32ToWords_inj {a b : KzgWire.Digest32}
    (h : KzgWire.digest32ToWords a = KzgWire.digest32ToWords b) : a = b := by
  rcases a with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  rcases b with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  simp only [KzgWire.digest32ToWords, KzgWire.DigestWords.mk.injEq] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  simp only [KzgWire.Digest32.mk.injEq]
  exact ⟨UInt32.toNat_inj.mp h0, UInt32.toNat_inj.mp h1, UInt32.toNat_inj.mp h2,
    UInt32.toNat_inj.mp h3, UInt32.toNat_inj.mp h4, UInt32.toNat_inj.mp h5,
    UInt32.toNat_inj.mp h6, UInt32.toNat_inj.mp h7⟩

/-- Exact curve-parameterized `IXAUKG01` policy binding under `KzgWire.blake3HashWords`:
equal policy digests on `WellFormedFor curve` `PackedPolicy` values (`128`B BN254 or `192`B
BLS12-381) either exhibit an explicit `KzgBlake3Collision` or force identical `PackedPolicy` values! -/
theorem kzg_policyDigest_binds_for_or_collision {curve : OuterPairingCurve} {p₁ p₂ : PackedPolicy}
    (hp₁ : p₁.WellFormedFor curve) (hp₂ : p₂.WellFormedFor curve)
    (hdig : KzgWire.blake3HashWords (uint8ListToByteList p₁.encode) =
            KzgWire.blake3HashWords (uint8ListToByteList p₂.encode)) :
    KzgBlake3Collision (uint8ListToByteList p₁.encode) (uint8ListToByteList p₂.encode) ∨
      p₁ = p₂ := by
  have hhash : KzgWire.blake3Hash (uint8ListToByteList p₁.encode) =
      KzgWire.blake3Hash (uint8ListToByteList p₂.encode) :=
    digest32ToWords_inj hdig
  by_cases hbl : uint8ListToByteList p₁.encode = uint8ListToByteList p₂.encode
  · have henc : p₁.encode = p₂.encode := by
      have := congrArg byteListToUInt8List hbl
      rwa [byteListToUInt8List_uint8ListToByteList, byteListToUInt8List_uint8ListToByteList] at this
    exact Or.inr (PackedPolicy.encode_injective_for hp₁ hp₂ henc)
  · exact Or.inl ⟨hbl, hhash⟩

/-- Exact `IXAUKG01` policy binding under `KzgWire.blake3HashWords` (BN254 `128`B specialization):
equal policy digests on well-formed `PackedPolicy` values either exhibit an explicit
`KzgBlake3Collision` or force identical `PackedPolicy` values! -/
theorem kzg_policyDigest_binds_or_collision {p₁ p₂ : PackedPolicy}
    (hp₁ : p₁.WellFormed) (hp₂ : p₂.WellFormed)
    (hdig : KzgWire.blake3HashWords (uint8ListToByteList p₁.encode) =
            KzgWire.blake3HashWords (uint8ListToByteList p₂.encode)) :
    KzgBlake3Collision (uint8ListToByteList p₁.encode) (uint8ListToByteList p₂.encode) ∨
      p₁ = p₂ :=
  kzg_policyDigest_binds_for_or_collision (curve := .bn254) hp₁ hp₂ hdig

/-- **Stage 4 BN254 Lowered-STARK → Key-Bound `KzgPackedPure` + `DeferredFold` Soundness
(`loweredStark_kzgPacked_sound_bn254`):**
Composes `lowerFullSystem_checkDepthPlan_checkMemo_unsegmented_bn254` directly with
`KzgPairingSpec.compressionCert_kzgPacked_bn254_sound`! -/
theorem loweredStark_kzgPacked_sound_bn254
    {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : LoweredProgram}
    {compCfg : CompressionConfig} {lpComp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program Aiur.Library.Field.BN254.F}
    {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat}
    (cert : CompressionCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (compCfg := compCfg) (lpComp := lpComp) prepared i)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hsio : StarkIOWorld prepared.environment.source.world)
    (hkio : KzgIOWorld prepared.environment.source.world)
    {wOrig : World Aiur.Library.Field.BN254.F}
    (bridge : CompressionLowerBridge prepared.environment.source.world compCfg
      lp.program.functions wOrig)
    {checkFnName : String} {pubParams : List String}
    {channels : List (WitnessChannelKind × Nat)}
    (hchkQual : hasDoubleColon checkFnName.toList = true)
    (hnd : (pubParams ++ (List.range channels.length).map witnessVarName).Nodup)
    (hwrap : WorldHasFn prepared.environment.source.world (qualified (entryName i)) pubParams
      (qualifyExprF Aiur.Library.Field.BN254.F
        (witnessWrapperBody pubParams channels checkFnName false)))
    {bp : BilinearPairing} (M : BN254G1Model bp) (anchors : bp.G2 × bp.G2)
    {finalCfg : FinalConfig} {key : PackedKey} {stmtLow stmtHigh : Nat}
    {pub : List (SourceValue Aiur.Library.Field.BN254.F)}
    (hSpec : ∀ (pubArgs : List (SourceValue Aiur.Library.Field.BN254.F))
      (h1 h2 : Heap Aiur.Library.Field.BN254.F)
      (wPtrs : List (SourceValue Aiur.Library.Field.BN254.F)) (ws : List (List UInt8)),
      List.Forall₂ (ByteStreamRel h1) ws wPtrs →
      EvalFn wOrig checkFnName (pubArgs ++ wPtrs) h1 (.field 1) h2 →
      pubArgs = pub →
      ∃ polB claimsB proofB : List UInt8,
        ws = [polB, claimsB, proofB] ∧
        (verifyAccumulatorV1 bn254CurveParams finalCfg key stmtLow stmtHigh
          (uint8ListToByteList polB) (uint8ListToByteList claimsB) (uint8ListToByteList proofB)).ok = 1 ∧
        bn254DeferredVal bp anchors
          (M.toG (verifyAccumulatorV1 bn254CurveParams finalCfg key stmtLow stmtHigh
            (uint8ListToByteList polB) (uint8ListToByteList claimsB) (uint8ListToByteList proofB)).a,
           M.toG (verifyAccumulatorV1 bn254CurveParams finalCfg key stmtLow stmtHigh
            (uint8ListToByteList polB) (uint8ListToByteList claimsB) (uint8ListToByteList proofB)).b) = 1)
    {wires : List (Aiur.WireValue Aiur.Library.Field.BN254.F)}
    {output : Aiur.WireValue Aiur.Library.Field.BN254.F}
    (signed : Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Circuit.Message Aiur.Library.Field.BN254.F}
    (rooted : Depth.erase cert.dcfg root =
      Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    (arguments : DecodesValues cert.compiled.specialized.program.enums wires (entryValues pub))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple []))
    (callableId : String → Nat) (idOk : ∀ x n, cert.id x = .ok n → n = callableId x)
    (names : (circuitNames cert.plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (traces : List (CircuitTrace Aiur.Library.Field.BN254.F))
    (hsat : LoweredSystemSatisfied callableId cert.plan fixedMaps romWidths logBlowup false
      extDegree romLayout root 0 traces)
    (hrowsBound : totalRows (fnTracesOf callableId cert.plan traces) ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup false extDegree romLayout)
      traces < 2 ^ 63)
    (hromCap : List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ 2 ^ 63)
      romWidths (romTracesOf callableId cert.plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63)
    (hmemWidth : ∀ c ∈ allChips cert.plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63)
    (hshaped : Shaped.check (Depth.system cert.dcfg cert.physical.system) (allChips cert.plan)
      callableId root (2 ^ 63) = true)
    (hctxEmpty : (Depth.system cert.dcfg cert.physical.system).checkContext
      (Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId cert.plan fixedMaps logBlowup traces)
    rom.Valid ∧
    ∃ polB claimsB proofB : List UInt8,
      let polBL := uint8ListToByteList polB
      let claimsBL := uint8ListToByteList claimsB
      let proofBL := uint8ListToByteList proofB
      let res := verifyAccumulatorV1 bn254CurveParams finalCfg key stmtLow stmtHigh polBL claimsBL proofBL
      let pp := readChainPolicy bn254CurveParams polBL
      let pc := readClaims bn254CurveParams claimsBL
      let fv := extractNarrowClaimValues pc.claims finalCfg.headers
      let prev := checkPredecessorNarrow bn254CurveParams fv.2 finalCfg.policyDigest finalCfg.stage
        (statementFromLimbs stmtLow stmtHigh).2
      let vr := verifyPacked bn254CurveParams key (readPackedProof bn254CurveParams proofBL).proof pc.claims
      stmtLow < 2 ^ 128 ∧ stmtHigh < 2 ^ 128 ∧
      digestWordsToList (statementFromLimbs stmtLow stmtHigh).2 = unpackLimbsToU32Words stmtLow stmtHigh ∧
      (chainPolicyToCert pp.policy).WellFormed ∧
      (chainPolicyToCert pp.policy).encode = polB ∧
      seedBindsPackedKey bn254CurveParams key.seed key.circuits key.fixed = 1 ∧
      fListLen res.affineWords = aiurTerminalOutputsBN254 ∧
      res.a.x < bn254FqModulus ∧ res.a.y < bn254FqModulus ∧
      res.b.x < bn254FqModulus ∧ res.b.y < bn254FqModulus ∧
      ∃ w : BN254Fr,
        (M.toG res.a, M.toG res.b) =
          bn254FoldStep bp w (M.toG prev.2.1, M.toG prev.2.2) (M.toG vr.a, M.toG vr.b) ∧
        ((bn254DeferredVal bp anchors (M.toG vr.a, M.toG vr.b) = 1 ∧
          bn254DeferredVal bp anchors (M.toG prev.2.1, M.toG prev.2.2) = 1) ∨
         (bn254DeferredVal bp anchors
            (bn254FoldStep bp w (M.toG prev.2.1, M.toG prev.2.2) (M.toG vr.a, M.toG vr.b)) = 1 ∧
          (Finset.univ.filter fun w' : BN254Fr =>
            bn254DeferredVal bp anchors
              (bn254FoldStep bp w' (M.toG prev.2.1, M.toG prev.2.2) (M.toG vr.a, M.toG vr.b)) = 1).card ≤ 1)) := by
  obtain ⟨_, hromValid, wrows, hbound, hchecked⟩ :=
    lowerFullSystem_checkDepthPlan_checkMemo_unsegmented_bn254 cert.compiled.circuit
      cert.physical cert.plan cert.depthPlanOk callableId idOk names fixedMaps romWidths hndRom
      logBlowup extDegree romLayout root traces hsat hrowsBound hbudget hromCap hromWidths
      hmemWidth hshaped hctxEmpty
  exact ⟨hromValid,
    compressionCert_kzgPacked_bn254_sound cert hAssert hsio hkio bridge hchkQual hnd hwrap M
      anchors hSpec hromValid signed rooted outside hbound hchecked arguments decoded⟩

/-- **Stage 4 BLS12-381 Subgroup-Enforced Lowered-STARK → Key-Bound `KzgPackedPure` + `DeferredFold` Soundness
(`loweredStark_kzgPacked_sound_bls12381`):**
Composes `lowerFullSystem_checkDepthPlan_checkMemo_unsegmented_bls12381` directly with
`KzgPairingSpec.compressionCert_kzgPacked_bls12381_sound`, certifying Bowe `G1` prime-order
subgroup membership (`BlsPairInSubgroup bp`), 22-word `5 × u80/u61` affine output, key-bound
SHPLONK transcripts, and `bls12381_foldStep_sound`! -/
theorem loweredStark_kzgPacked_sound_bls12381
    {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : LoweredProgram}
    {compCfg : CompressionConfig} {lpComp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program Aiur.Library.Field.BLS12381.F}
    {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat}
    (cert : CompressionCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (compCfg := compCfg) (lpComp := lpComp) prepared i)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hsio : StarkIOWorld prepared.environment.source.world)
    (hkio : KzgIOWorld prepared.environment.source.world)
    {wOrig : World Aiur.Library.Field.BLS12381.F}
    (bridge : CompressionLowerBridge prepared.environment.source.world compCfg
      lp.program.functions wOrig)
    {checkFnName : String} {pubParams : List String}
    {channels : List (WitnessChannelKind × Nat)}
    (hchkQual : hasDoubleColon checkFnName.toList = true)
    (hnd : (pubParams ++ (List.range channels.length).map witnessVarName).Nodup)
    (hwrap : WorldHasFn prepared.environment.source.world (qualified (entryName i)) pubParams
      (qualifyExprF Aiur.Library.Field.BLS12381.F
        (witnessWrapperBody pubParams channels checkFnName false)))
    {bp : Bls12381BilinearPairing} (M : BLS12381G1Model bp) (anchors : bp.G2 × bp.G2)
    {finalCfg : FinalConfig} {key : PackedKey} {stmtLow stmtHigh : Nat}
    {pub : List (SourceValue Aiur.Library.Field.BLS12381.F)}
    (hSpec : ∀ (pubArgs : List (SourceValue Aiur.Library.Field.BLS12381.F))
      (h1 h2 : Heap Aiur.Library.Field.BLS12381.F)
      (wPtrs : List (SourceValue Aiur.Library.Field.BLS12381.F)) (ws : List (List UInt8)),
      List.Forall₂ (ByteStreamRel h1) ws wPtrs →
      EvalFn wOrig checkFnName (pubArgs ++ wPtrs) h1 (.field 1) h2 →
      pubArgs = pub →
      ∃ polB claimsB proofB : List UInt8,
        ws = [polB, claimsB, proofB] ∧
        (verifyAccumulatorV1 bls12381CurveParams finalCfg key stmtLow stmtHigh
          (uint8ListToByteList polB) (uint8ListToByteList claimsB) (uint8ListToByteList proofB)).ok = 1 ∧
        bls12381DeferredVal bp anchors
          (M.toG (verifyAccumulatorV1 bls12381CurveParams finalCfg key stmtLow stmtHigh
            (uint8ListToByteList polB) (uint8ListToByteList claimsB) (uint8ListToByteList proofB)).a,
           M.toG (verifyAccumulatorV1 bls12381CurveParams finalCfg key stmtLow stmtHigh
            (uint8ListToByteList polB) (uint8ListToByteList claimsB) (uint8ListToByteList proofB)).b) = 1)
    {wires : List (Aiur.WireValue Aiur.Library.Field.BLS12381.F)}
    {output : Aiur.WireValue Aiur.Library.Field.BLS12381.F}
    (signed : Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Circuit.Message Aiur.Library.Field.BLS12381.F}
    (rooted : Depth.erase cert.dcfg root =
      Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    (arguments : DecodesValues cert.compiled.specialized.program.enums wires (entryValues pub))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple []))
    (callableId : String → Nat) (idOk : ∀ x n, cert.id x = .ok n → n = callableId x)
    (names : (circuitNames cert.plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (traces : List (CircuitTrace Aiur.Library.Field.BLS12381.F))
    (hsat : LoweredSystemSatisfied callableId cert.plan fixedMaps romWidths logBlowup false
      extDegree romLayout root 0 traces)
    (hrowsBound : totalRows (fnTracesOf callableId cert.plan traces) ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup false extDegree romLayout)
      traces < 2 ^ 63)
    (hromCap : List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ 2 ^ 63)
      romWidths (romTracesOf callableId cert.plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63)
    (hmemWidth : ∀ c ∈ allChips cert.plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63)
    (hshaped : Shaped.check (Depth.system cert.dcfg cert.physical.system) (allChips cert.plan)
      callableId root (2 ^ 63) = true)
    (hctxEmpty : (Depth.system cert.dcfg cert.physical.system).checkContext
      (Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId cert.plan fixedMaps logBlowup traces)
    rom.Valid ∧
    ∃ polB claimsB proofB : List UInt8,
      let polBL := uint8ListToByteList polB
      let claimsBL := uint8ListToByteList claimsB
      let proofBL := uint8ListToByteList proofB
      let res := verifyAccumulatorV1 bls12381CurveParams finalCfg key stmtLow stmtHigh polBL claimsBL proofBL
      let pp := readChainPolicy bls12381CurveParams polBL
      let pc := readClaims bls12381CurveParams claimsBL
      let fv := extractNarrowClaimValues pc.claims finalCfg.headers
      let prev := checkPredecessorNarrow bls12381CurveParams fv.2 finalCfg.policyDigest finalCfg.stage
        (statementFromLimbs stmtLow stmtHigh).2
      let vr := verifyPacked bls12381CurveParams key (readPackedProof bls12381CurveParams proofBL).proof pc.claims
      stmtLow < 2 ^ 128 ∧ stmtHigh < 2 ^ 128 ∧
      digestWordsToList (statementFromLimbs stmtLow stmtHigh).2 = unpackLimbsToU32Words stmtLow stmtHigh ∧
      (chainPolicyToCert pp.policy).WellFormedFor .bls12381 ∧
      (chainPolicyToCert pp.policy).encode = polB ∧
      seedBindsPackedKey bls12381CurveParams key.seed key.circuits key.fixed = 1 ∧
      fListLen res.affineWords = 22 ∧
      res.a.x < bls12381FqModulus ∧ res.a.y < bls12381FqModulus ∧
      res.b.x < bls12381FqModulus ∧ res.b.y < bls12381FqModulus ∧
      BlsPairInSubgroup bp (M.toG res.a, M.toG res.b) ∧
      ∃ w : BLS12381Fr,
        (M.toG res.a, M.toG res.b) =
          bls12381FoldStep bp w (M.toG prev.2.1, M.toG prev.2.2) (M.toG vr.a, M.toG vr.b) ∧
        ((bls12381DeferredVal bp anchors (M.toG vr.a, M.toG vr.b) = 1 ∧
          bls12381DeferredVal bp anchors (M.toG prev.2.1, M.toG prev.2.2) = 1) ∨
         (bls12381DeferredVal bp anchors
            (bls12381FoldStep bp w (M.toG prev.2.1, M.toG prev.2.2) (M.toG vr.a, M.toG vr.b)) = 1 ∧
          (Finset.univ.filter fun w' : BLS12381Fr =>
            bls12381DeferredVal bp anchors
              (bls12381FoldStep bp w' (M.toG prev.2.1, M.toG prev.2.2) (M.toG vr.a, M.toG vr.b)) = 1).card ≤ 1)) := by
  obtain ⟨_, hromValid, wrows, hbound, hchecked⟩ :=
    lowerFullSystem_checkDepthPlan_checkMemo_unsegmented_bls12381 cert.compiled.circuit
      cert.physical cert.plan cert.depthPlanOk callableId idOk names fixedMaps romWidths hndRom
      logBlowup extDegree romLayout root traces hsat hrowsBound hbudget hromCap hromWidths
      hmemWidth hshaped hctxEmpty
  exact ⟨hromValid,
    compressionCert_kzgPacked_bls12381_sound cert hAssert hsio hkio bridge hchkQual hnd hwrap M
      anchors hSpec hromValid signed rooted outside hbound hchecked arguments decoded⟩

/-- **Stage 3 BN254 Lowered-STARK → `CompressNarrowFixed.stepV1` Soundness
(`loweredStark_kzgPacked_stepV1_sound_bn254`):**
Composes `lowerFullSystem_checkDepthPlan_checkMemo_unsegmented_bn254` +
`compressionCert_witness_bn254` + `stepV1_sound` + `readChainPolicy_sound` +
`verifyPacked_shplonk_sound` + `foldAccumulator_sound_bn254`! -/
theorem loweredStark_kzgPacked_stepV1_sound_bn254
    {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : LoweredProgram}
    {compCfg : CompressionConfig} {lpComp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program Aiur.Library.Field.BN254.F}
    {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat}
    (cert : CompressionCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (compCfg := compCfg) (lpComp := lpComp) prepared i)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hsio : StarkIOWorld prepared.environment.source.world)
    (hkio : KzgIOWorld prepared.environment.source.world)
    {wOrig : World Aiur.Library.Field.BN254.F}
    (bridge : CompressionLowerBridge prepared.environment.source.world compCfg
      lp.program.functions wOrig)
    {checkFnName : String} {pubParams : List String}
    {channels : List (WitnessChannelKind × Nat)}
    (hchkQual : hasDoubleColon checkFnName.toList = true)
    (hnd : (pubParams ++ (List.range channels.length).map witnessVarName).Nodup)
    (hwrap : WorldHasFn prepared.environment.source.world (qualified (entryName i)) pubParams
      (qualifyExprF Aiur.Library.Field.BN254.F
        (witnessWrapperBody pubParams channels checkFnName false)))
    {bp : BilinearPairing} (M : BN254G1Model bp)
    {key : PackedKey} {keyDig polDig stmt : DigestWords} {stage : Nat}
    {pub : List (SourceValue Aiur.Library.Field.BN254.F)}
    (hSpec : ∀ (pubArgs : List (SourceValue Aiur.Library.Field.BN254.F))
      (h1 h2 : Heap Aiur.Library.Field.BN254.F)
      (wPtrs : List (SourceValue Aiur.Library.Field.BN254.F)) (ws : List (List UInt8)),
      List.Forall₂ (ByteStreamRel h1) ws wPtrs →
      EvalFn wOrig checkFnName (pubArgs ++ wPtrs) h1 (.field 1) h2 →
      pubArgs = pub →
      ∃ polB claimsB proofB : List UInt8,
        ws = [polB, claimsB, proofB] ∧
        (stepV1 bn254CurveParams key keyDig polDig stage stmt
          (uint8ListToByteList polB) (uint8ListToByteList claimsB) (uint8ListToByteList proofB)).ok = 1)
    {wires : List (Aiur.WireValue Aiur.Library.Field.BN254.F)}
    {output : Aiur.WireValue Aiur.Library.Field.BN254.F}
    (signed : Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Circuit.Message Aiur.Library.Field.BN254.F}
    (rooted : Depth.erase cert.dcfg root =
      Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    (arguments : DecodesValues cert.compiled.specialized.program.enums wires (entryValues pub))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple []))
    (callableId : String → Nat) (idOk : ∀ x n, cert.id x = .ok n → n = callableId x)
    (names : (circuitNames cert.plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (traces : List (CircuitTrace Aiur.Library.Field.BN254.F))
    (hsat : LoweredSystemSatisfied callableId cert.plan fixedMaps romWidths logBlowup false
      extDegree romLayout root 0 traces)
    (hrowsBound : totalRows (fnTracesOf callableId cert.plan traces) ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup false extDegree romLayout)
      traces < 2 ^ 63)
    (hromCap : List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ 2 ^ 63)
      romWidths (romTracesOf callableId cert.plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63)
    (hmemWidth : ∀ c ∈ allChips cert.plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63)
    (hshaped : Shaped.check (Depth.system cert.dcfg cert.physical.system) (allChips cert.plan)
      callableId root (2 ^ 63) = true)
    (hctxEmpty : (Depth.system cert.dcfg cert.physical.system).checkContext
      (Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId cert.plan fixedMaps logBlowup traces)
    rom.Valid ∧
    ∃ polB claimsB proofB : List UInt8,
      let polBL := uint8ListToByteList polB
      let claimsBL := uint8ListToByteList claimsB
      let proofBL := uint8ListToByteList proofB
      let res := stepV1 bn254CurveParams key keyDig polDig stage stmt polBL claimsBL proofBL
      let pp := readChainPolicy bn254CurveParams polBL
      let pc := readClaims bn254CurveParams claimsBL
      let vr := verifyPacked bn254CurveParams key (readPackedProof bn254CurveParams proofBL).proof pc.claims
      stage = 1 ∧
      KzgWire.blake3HashWords polBL = polDig ∧
      (chainPolicyToCert pp.policy).WellFormed ∧
      (chainPolicyToCert pp.policy).encode = polB ∧
      seedBindsPackedKey bn254CurveParams key.seed key.circuits key.fixed = 1 ∧
      ∃ w : BN254Fr,
        (M.toG res.a, M.toG res.b) = bn254FoldStep bp w (0, 0) (M.toG vr.a, M.toG vr.b) := by
  obtain ⟨_, hromValid, wrows, hbound, hchecked⟩ :=
    lowerFullSystem_checkDepthPlan_checkMemo_unsegmented_bn254 cert.compiled.circuit
      cert.physical cert.plan cert.depthPlanOk callableId idOk names fixedMaps romWidths hndRom
      logBlowup extDegree romLayout root traces hsat hrowsBound hbudget hromCap hromWidths
      hmemWidth hshaped hctxEmpty
  obtain ⟨ws, _, _, hres⟩ :=
    compressionCert_witness_bn254 cert hAssert hsio hkio bridge hchkQual hnd hwrap
      (Spec := fun pubArgs ws => pubArgs = pub →
        ∃ polB claimsB proofB : List UInt8,
          ws = [polB, claimsB, proofB] ∧
          (stepV1 bn254CurveParams key keyDig polDig stage stmt
            (uint8ListToByteList polB) (uint8ListToByteList claimsB) (uint8ListToByteList proofB)).ok = 1)
      hSpec hromValid signed rooted outside hbound hchecked arguments decoded
  obtain ⟨polB, claimsB, proofB, _, hStepOk⟩ := hres rfl
  set polBL := uint8ListToByteList polB
  set claimsBL := uint8ListToByteList claimsB
  set proofBL := uint8ListToByteList proofB
  set res := stepV1 bn254CurveParams key keyDig polDig stage stmt polBL claimsBL proofBL
  set vr := verifyPacked bn254CurveParams key (readPackedProof bn254CurveParams proofBL).proof
    (readClaims bn254CurveParams claimsBL).claims
  have ⟨hfrPos, hfrLt⟩ := bn254CurveParams_frMod_bounds
  obtain ⟨hstage1, _, _, hpolHash, hppOk, _, _, _, _, hvrOk, hfdOk, hpairEq⟩ := stepV1_sound hStepOk
  have hpolS := readChainPolicy_sound hppOk
  have hpolEnc : (chainPolicyToCert (readChainPolicy bn254CurveParams polBL).policy).encode = polB := by
    rw [hpolS.2.2.2.2.2.2.2.2.2.2]
    exact byteListToUInt8List_uint8ListToByteList polB
  obtain ⟨hkb, hvraV, hvrbV, _⟩ :=
    verifyPacked_shplonk_sound M.toG1GroupModel M.valid_of_g1Valid hfrPos hfrLt hvrOk
  obtain ⟨_, _, _, _, hfdStep⟩ :=
    foldAccumulator_sound_bn254 M M.valid_inf M.valid_inf hvraV hvrbV hfdOk
  have haEq : res.a =
      (foldAccumulator bn254CurveParams vr.transcript polDig stmt stage keyDig g1Inf g1Inf vr.a vr.b).2.1 :=
    congrArg Prod.fst hpairEq
  have hbEq : res.b =
      (foldAccumulator bn254CurveParams vr.transcript polDig stmt stage keyDig g1Inf g1Inf vr.a vr.b).2.2 :=
    congrArg Prod.snd hpairEq
  set w : BN254Fr :=
    ((foldWeight bn254CurveParams vr.transcript polDig stmt stage keyDig g1Inf g1Inf vr.a vr.b).2 : BN254Fr)
  have hstepEq : (M.toG res.a, M.toG res.b) = bn254FoldStep bp w (0, 0) (M.toG vr.a, M.toG vr.b) := by
    rw [haEq, hbEq, hfdStep, M.toG_inf]
  exact ⟨hromValid, polB, claimsB, proofB, hstage1, hpolHash, hpolS.2.2.2.2.2.2.2.2.2.1 .bn254 rfl,
    hpolEnc, hkb, w, hstepEq⟩

/-- **Stage 3 BLS12-381 Subgroup-Enforced Lowered-STARK → `CompressNarrowFixed.stepV1` Soundness
(`loweredStark_kzgPacked_stepV1_sound_bls12381`):**
Certifies `BlsPairInSubgroup bp` on both `(M.toG vr.a, M.toG vr.b)` and `(M.toG res.a, M.toG res.b)`,
key-bound SHPLONK transcripts, `IXAUKG01` policy binding, and `bls12381FoldStep`! -/
theorem loweredStark_kzgPacked_stepV1_sound_bls12381
    {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : LoweredProgram}
    {compCfg : CompressionConfig} {lpComp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program Aiur.Library.Field.BLS12381.F}
    {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat}
    (cert : CompressionCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (compCfg := compCfg) (lpComp := lpComp) prepared i)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hsio : StarkIOWorld prepared.environment.source.world)
    (hkio : KzgIOWorld prepared.environment.source.world)
    {wOrig : World Aiur.Library.Field.BLS12381.F}
    (bridge : CompressionLowerBridge prepared.environment.source.world compCfg
      lp.program.functions wOrig)
    {checkFnName : String} {pubParams : List String}
    {channels : List (WitnessChannelKind × Nat)}
    (hchkQual : hasDoubleColon checkFnName.toList = true)
    (hnd : (pubParams ++ (List.range channels.length).map witnessVarName).Nodup)
    (hwrap : WorldHasFn prepared.environment.source.world (qualified (entryName i)) pubParams
      (qualifyExprF Aiur.Library.Field.BLS12381.F
        (witnessWrapperBody pubParams channels checkFnName false)))
    {bp : Bls12381BilinearPairing} (M : BLS12381G1Model bp)
    {key : PackedKey} {keyDig polDig stmt : DigestWords} {stage : Nat}
    {pub : List (SourceValue Aiur.Library.Field.BLS12381.F)}
    (hSpec : ∀ (pubArgs : List (SourceValue Aiur.Library.Field.BLS12381.F))
      (h1 h2 : Heap Aiur.Library.Field.BLS12381.F)
      (wPtrs : List (SourceValue Aiur.Library.Field.BLS12381.F)) (ws : List (List UInt8)),
      List.Forall₂ (ByteStreamRel h1) ws wPtrs →
      EvalFn wOrig checkFnName (pubArgs ++ wPtrs) h1 (.field 1) h2 →
      pubArgs = pub →
      ∃ polB claimsB proofB : List UInt8,
        ws = [polB, claimsB, proofB] ∧
        (stepV1 bls12381CurveParams key keyDig polDig stage stmt
          (uint8ListToByteList polB) (uint8ListToByteList claimsB) (uint8ListToByteList proofB)).ok = 1)
    {wires : List (Aiur.WireValue Aiur.Library.Field.BLS12381.F)}
    {output : Aiur.WireValue Aiur.Library.Field.BLS12381.F}
    (signed : Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Circuit.Message Aiur.Library.Field.BLS12381.F}
    (rooted : Depth.erase cert.dcfg root =
      Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    (arguments : DecodesValues cert.compiled.specialized.program.enums wires (entryValues pub))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple []))
    (callableId : String → Nat) (idOk : ∀ x n, cert.id x = .ok n → n = callableId x)
    (names : (circuitNames cert.plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (traces : List (CircuitTrace Aiur.Library.Field.BLS12381.F))
    (hsat : LoweredSystemSatisfied callableId cert.plan fixedMaps romWidths logBlowup false
      extDegree romLayout root 0 traces)
    (hrowsBound : totalRows (fnTracesOf callableId cert.plan traces) ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup false extDegree romLayout)
      traces < 2 ^ 63)
    (hromCap : List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ 2 ^ 63)
      romWidths (romTracesOf callableId cert.plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63)
    (hmemWidth : ∀ c ∈ allChips cert.plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63)
    (hshaped : Shaped.check (Depth.system cert.dcfg cert.physical.system) (allChips cert.plan)
      callableId root (2 ^ 63) = true)
    (hctxEmpty : (Depth.system cert.dcfg cert.physical.system).checkContext
      (Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId cert.plan fixedMaps logBlowup traces)
    rom.Valid ∧
    ∃ polB claimsB proofB : List UInt8,
      let polBL := uint8ListToByteList polB
      let claimsBL := uint8ListToByteList claimsB
      let proofBL := uint8ListToByteList proofB
      let res := stepV1 bls12381CurveParams key keyDig polDig stage stmt polBL claimsBL proofBL
      let pp := readChainPolicy bls12381CurveParams polBL
      let pc := readClaims bls12381CurveParams claimsBL
      let vr := verifyPacked bls12381CurveParams key (readPackedProof bls12381CurveParams proofBL).proof pc.claims
      stage = 1 ∧
      KzgWire.blake3HashWords polBL = polDig ∧
      (chainPolicyToCert pp.policy).WellFormedFor .bls12381 ∧
      (chainPolicyToCert pp.policy).encode = polB ∧
      seedBindsPackedKey bls12381CurveParams key.seed key.circuits key.fixed = 1 ∧
      BlsPairInSubgroup bp (M.toG vr.a, M.toG vr.b) ∧
      BlsPairInSubgroup bp (M.toG res.a, M.toG res.b) ∧
      ∃ w : BLS12381Fr,
        (M.toG res.a, M.toG res.b) = bls12381FoldStep bp w (0, 0) (M.toG vr.a, M.toG vr.b) := by
  obtain ⟨_, hromValid, wrows, hbound, hchecked⟩ :=
    lowerFullSystem_checkDepthPlan_checkMemo_unsegmented_bls12381 cert.compiled.circuit
      cert.physical cert.plan cert.depthPlanOk callableId idOk names fixedMaps romWidths hndRom
      logBlowup extDegree romLayout root traces hsat hrowsBound hbudget hromCap hromWidths
      hmemWidth hshaped hctxEmpty
  obtain ⟨ws, _, _, hres⟩ :=
    compressionCert_witness_bls12381 cert hAssert hsio hkio bridge hchkQual hnd hwrap
      (Spec := fun pubArgs ws => pubArgs = pub →
        ∃ polB claimsB proofB : List UInt8,
          ws = [polB, claimsB, proofB] ∧
          (stepV1 bls12381CurveParams key keyDig polDig stage stmt
            (uint8ListToByteList polB) (uint8ListToByteList claimsB) (uint8ListToByteList proofB)).ok = 1)
      hSpec hromValid signed rooted outside hbound hchecked arguments decoded
  obtain ⟨polB, claimsB, proofB, _, hStepOk⟩ := hres rfl
  set polBL := uint8ListToByteList polB
  set claimsBL := uint8ListToByteList claimsB
  set proofBL := uint8ListToByteList proofB
  set res := stepV1 bls12381CurveParams key keyDig polDig stage stmt polBL claimsBL proofBL
  set vr := verifyPacked bls12381CurveParams key (readPackedProof bls12381CurveParams proofBL).proof
    (readClaims bls12381CurveParams claimsBL).claims
  have ⟨hfrPos, hfrLt⟩ := bls12381CurveParams_frMod_bounds
  obtain ⟨hstage1, _, _, hpolHash, hppOk, _, _, _, _, hvrOk, hfdOk, hpairEq⟩ := stepV1_sound hStepOk
  have hpolS := readChainPolicy_sound hppOk
  have hpolEnc : (chainPolicyToCert (readChainPolicy bls12381CurveParams polBL).policy).encode = polB := by
    rw [hpolS.2.2.2.2.2.2.2.2.2.2]
    exact byteListToUInt8List_uint8ListToByteList polB
  obtain ⟨hkb, hvraV, hvrbV, _⟩ :=
    verifyPacked_shplonk_sound M.toG1GroupModel M.valid_of_g1Valid hfrPos hfrLt hvrOk
  obtain ⟨_, _, _, _, hsubOut, hfdStep⟩ :=
    foldAccumulator_sound_bls12381 M M.valid_inf M.valid_inf hvraV hvrbV hfdOk
  have haEq : res.a =
      (foldAccumulator bls12381CurveParams vr.transcript polDig stmt stage keyDig g1Inf g1Inf vr.a vr.b).2.1 :=
    congrArg Prod.fst hpairEq
  have hbEq : res.b =
      (foldAccumulator bls12381CurveParams vr.transcript polDig stmt stage keyDig g1Inf g1Inf vr.a vr.b).2.2 :=
    congrArg Prod.snd hpairEq
  set w : BLS12381Fr :=
    ((foldWeight bls12381CurveParams vr.transcript polDig stmt stage keyDig g1Inf g1Inf vr.a vr.b).2 : BLS12381Fr)
  have hstepEq : (M.toG res.a, M.toG res.b) = bls12381FoldStep bp w (0, 0) (M.toG vr.a, M.toG vr.b) := by
    rw [haEq, hbEq, hfdStep, M.toG_inf]
  exact ⟨hromValid, polB, claimsB, proofB, hstage1, hpolHash, hpolS.2.2.2.2.2.2.2.2.2.1 .bls12381 rfl,
    hpolEnc, hkb, ⟨M.inSubgroup_of_valid hvraV, M.inSubgroup_of_valid hvrbV⟩,
    by rw [haEq, hbEq]; exact hsubOut, w, hstepEq⟩

/-- **Stage 4 BN254 Lowered-STARK → Optimal Ate `PairingPure` Soundness
(`loweredStark_pairingCheck_sound_bn254`):**
Composes `lowerFullSystem_checkDepthPlan_checkMemo_unsegmented_bn254` directly with
`KzgPairingSpec.compressionCert_pairingCheck_bn254_sound`, certifying canonical `4 × u80/u14`
affine decoding, curve membership, `wIdx < 3`, and `(φ ml)^((q¹² - 1) / r) = 1` in every field `K`! -/
theorem loweredStark_pairingCheck_sound_bn254
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : LoweredProgram} {compCfg : CompressionConfig} {lpComp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program Aiur.Library.Field.BN254.F}
    {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat} {g : Fir.FunId}
    (cert : CompressionCert (P := f.fir) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (compCfg := compCfg) (lpComp := lpComp) prepared i)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hexp : f.fir.exports[i]? = some g)
    {retR : Rep} (hret : lp.exportReps[i]? = some retR) (hfn : retR.isFieldNat = true)
    {sOrig : Aiur.Generic.Source Aiur.Library.Field.BN254.F}
    (hwOrig : checkTypedWorld sOrig lp = true)
    (bridge : CompressionLowerBridge prepared.environment.source.world compCfg
      lp.program.functions sOrig.world)
    {as : List Aiur.Library.Field.BN254.F}
    {wires : List (Aiur.WireValue Aiur.Library.Field.BN254.F)}
    {output : Aiur.WireValue Aiur.Library.Field.BN254.F}
    (signed : Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Circuit.Message Aiur.Library.Field.BN254.F}
    (rooted : Depth.erase cert.dcfg root =
      Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    (arguments : DecodesValues cert.compiled.specialized.program.enums wires
      (entryValues (as.map Aiur.Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple []))
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : checkShape f.src shapes i as.length = true)
    {pair : AffinePairBN254} {Q0 Q1 : G2Point} {resWit : Fp12} {wIdx : Nat}
    (hSem : (∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
        Sem.Lang.obs (S := CheckedProgram) v = some (.nat 1)) →
      pairingCheckAffineTableBN254 pair Q0 Q1 resWit wIdx = 1)
    (callableId : String → Nat) (idOk : ∀ x n, cert.id x = .ok n → n = callableId x)
    (names : (circuitNames cert.plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (traces : List (CircuitTrace Aiur.Library.Field.BN254.F))
    (hsat : LoweredSystemSatisfied callableId cert.plan fixedMaps romWidths logBlowup false
      extDegree romLayout root 0 traces)
    (hrowsBound : totalRows (fnTracesOf callableId cert.plan traces) ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup false extDegree romLayout)
      traces < 2 ^ 63)
    (hromCap : List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ 2 ^ 63)
      romWidths (romTracesOf callableId cert.plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63)
    (hmemWidth : ∀ c ∈ allChips cert.plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63)
    (hshaped : Shaped.check (Depth.system cert.dcfg cert.physical.system) (allChips cert.plan)
      callableId root (2 ^ 63) = true)
    (hctxEmpty : (Depth.system cert.dcfg cert.physical.system).checkContext
      (Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId cert.plan fixedMaps logBlowup traces)
    let d0 := decodeAffineG1BN254 bn254PairingParams pair.a
    let d1 := decodeAffineG1BN254 bn254PairingParams pair.b
    let ml := millerLoop2 bn254PairingParams bn254AteLoopDigits d0.point Q0 d1.point Q1
    rom.Valid ∧
    d0.ok = 1 ∧ d1.ok = 1 ∧
    g1Validate bn254PairingParams d0.point = true ∧
    g1Validate bn254PairingParams d1.point = true ∧
    wIdx < 3 ∧
    fp12Canonical bn254Fp ml = true ∧ ml ≠ fp12Zero ∧
    fp12Canonical bn254Fp resWit = true ∧ resWit ≠ fp12Zero ∧
    ∀ {K : Type*} [Field K] (φ : ZModFp12 bn254Fp 9 →+* K),
      φ (fp12ToZMod bn254Fp 9 ml) ≠ 0 →
      φ (fp12ToZMod bn254Fp 9 resWit) ≠ 0 →
      (φ (fp12ToZMod bn254Fp 9 ml)) ^ ((bn254Fp ^ 12 - 1) / bn254Fr) = 1 := by
  obtain ⟨_, hromValid, wrows, hbound, hchecked⟩ :=
    lowerFullSystem_checkDepthPlan_checkMemo_unsegmented_bn254 cert.compiled.circuit
      cert.physical cert.plan cert.depthPlanOk callableId idOk names fixedMaps romWidths hndRom
      logBlowup extDegree romLayout root traces hsat hrowsBound hbudget hromCap hromWidths
      hmemWidth hshaped hctxEmpty
  exact ⟨hromValid,
    compressionCert_pairingCheck_bn254_sound hf cert hAssert hexp hret hfn hwOrig bridge
      hromValid signed rooted outside hbound hchecked arguments decoded hcov hshape hSem⟩

/-- **Stage 4 BLS12-381 Lowered-STARK → Optimal Ate `PairingPure` + Bowe Subgroup Soundness
(`loweredStark_pairingCheck_sound_bls12381`):**
Composes `lowerFullSystem_checkDepthPlan_checkMemo_unsegmented_bls12381` directly with
`KzgPairingSpec.compressionCert_pairingCheck_bls12381_sound`, certifying canonical `5 × u80/u61`
affine decoding, **Bowe 2019/814 prime-order `G1` subgroup membership (`bls12381FrModulus • P = 0`)**
on both points, and `(φ ml)^((q¹² - 1) / r) = 1` in every field `K`! -/
theorem loweredStark_pairingCheck_sound_bls12381
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : LoweredProgram} {compCfg : CompressionConfig} {lpComp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program Aiur.Library.Field.BLS12381.F}
    {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat} {g : Fir.FunId}
    (cert : CompressionCert (P := f.fir) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (compCfg := compCfg) (lpComp := lpComp) prepared i)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hexp : f.fir.exports[i]? = some g)
    {retR : Rep} (hret : lp.exportReps[i]? = some retR) (hfn : retR.isFieldNat = true)
    {sOrig : Aiur.Generic.Source Aiur.Library.Field.BLS12381.F}
    (hwOrig : checkTypedWorld sOrig lp = true)
    (bridge : CompressionLowerBridge prepared.environment.source.world compCfg
      lp.program.functions sOrig.world)
    {as : List Aiur.Library.Field.BLS12381.F}
    {wires : List (Aiur.WireValue Aiur.Library.Field.BLS12381.F)}
    {output : Aiur.WireValue Aiur.Library.Field.BLS12381.F}
    (signed : Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Circuit.Message Aiur.Library.Field.BLS12381.F}
    (rooted : Depth.erase cert.dcfg root =
      Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    (arguments : DecodesValues cert.compiled.specialized.program.enums wires
      (entryValues (as.map Aiur.Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple []))
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : checkShape f.src shapes i as.length = true)
    {pair : AffinePairBLS12381} {Q0 Q1 : G2Point} {resWit : Fp12}
    (hSem : (∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
        Sem.Lang.obs (S := CheckedProgram) v = some (.nat 1)) →
      pairingCheckAffineBLS12381 bls12381PairingParams pair Q0 Q1 resWit = 1)
    (callableId : String → Nat) (idOk : ∀ x n, cert.id x = .ok n → n = callableId x)
    (names : (circuitNames cert.plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (traces : List (CircuitTrace Aiur.Library.Field.BLS12381.F))
    (hsat : LoweredSystemSatisfied callableId cert.plan fixedMaps romWidths logBlowup false
      extDegree romLayout root 0 traces)
    (hrowsBound : totalRows (fnTracesOf callableId cert.plan traces) ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup false extDegree romLayout)
      traces < 2 ^ 63)
    (hromCap : List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ 2 ^ 63)
      romWidths (romTracesOf callableId cert.plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63)
    (hmemWidth : ∀ c ∈ allChips cert.plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63)
    (hshaped : Shaped.check (Depth.system cert.dcfg cert.physical.system) (allChips cert.plan)
      callableId root (2 ^ 63) = true)
    (hctxEmpty : (Depth.system cert.dcfg cert.physical.system).checkContext
      (Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId cert.plan fixedMaps logBlowup traces)
    let d0 := decodeAffineG1BLS12381 bls12381PairingParams pair.a
    let d1 := decodeAffineG1BLS12381 bls12381PairingParams pair.b
    let ml := millerLoop2Binary bls12381PairingParams d0.point Q0 d1.point Q1
    rom.Valid ∧
    d0.ok = 1 ∧ d1.ok = 1 ∧
    (∃ u0 : Bls12381AffineU80Point, u0.x.toNat = d0.point.x ∧ u0.y.toNat = d0.point.y ∧
      (if u0.infinity then 1 else 0) = d0.point.isInf) ∧
    (∃ u1 : Bls12381AffineU80Point, u1.x.toNat = d1.point.x ∧ u1.y.toNat = d1.point.y ∧
      (if u1.infinity then 1 else 0) = d1.point.isInf) ∧
    (∃ P0_aff : (bls12381CurveAt bls12381FqModulus).Point,
      (d0.point = g1Inf → P0_aff = 0) ∧
      (d0.point.isInf = 0 →
        ∃ hns, P0_aff = .some (d0.point.x : ZMod bls12381FqModulus)
          (d0.point.y : ZMod bls12381FqModulus) hns) ∧
      bls12381FrModulus • P0_aff = 0) ∧
    (∃ P1_aff : (bls12381CurveAt bls12381FqModulus).Point,
      (d1.point = g1Inf → P1_aff = 0) ∧
      (d1.point.isInf = 0 →
        ∃ hns, P1_aff = .some (d1.point.x : ZMod bls12381FqModulus)
          (d1.point.y : ZMod bls12381FqModulus) hns) ∧
      bls12381FrModulus • P1_aff = 0) ∧
    fp12Canonical bls12381Fp ml = true ∧ ml ≠ fp12Zero ∧
    fp12Canonical bls12381Fp resWit = true ∧ resWit ≠ fp12Zero ∧
    ∀ {K : Type*} [Field K] (φ : ZModFp12 bls12381Fp 1 →+* K),
      φ (fp12ToZMod bls12381Fp 1 ml) ≠ 0 →
      φ (fp12ToZMod bls12381Fp 1 resWit) ≠ 0 →
      (φ (fp12ToZMod bls12381Fp 1 ml)) ^ ((bls12381Fp ^ 12 - 1) / bls12381Fr) = 1 := by
  obtain ⟨_, hromValid, wrows, hbound, hchecked⟩ :=
    lowerFullSystem_checkDepthPlan_checkMemo_unsegmented_bls12381 cert.compiled.circuit
      cert.physical cert.plan cert.depthPlanOk callableId idOk names fixedMaps romWidths hndRom
      logBlowup extDegree romLayout root traces hsat hrowsBound hbudget hromCap hromWidths
      hmemWidth hshaped hctxEmpty
  exact ⟨hromValid,
    compressionCert_pairingCheck_bls12381_sound hf cert hAssert hexp hret hfn hwOrig bridge
      hromValid signed rooted outside hbound hchecked arguments decoded hcov hshape hSem⟩

end LoweredStarkKzgAndPairing

/-! ## Section 4: Full Multi-Stage `IxCCAiur`-Compiled L3 Chain Soundness (`BN254` & `BLS12-381`) -/

section FullMultiStageChain

open CompressWrapSpec (CompressWrapAccepted VerifyRootEvalSound ofUInt8List compressWrapPubVals)
open IxCCAiur.Compression.KzgPairingSpec
  (BN254G1Model BLS12381G1Model uint8ListToByteList chainPolicyToCert digestWordsToList
   KzgBlake3Collision readChainPolicy_sound stepV1_sound verifyAccumulatorV1_sound
   verifyPacked_shplonk_sound foldAccumulator_sound_bn254 foldAccumulator_sound_bls12381
   encodeAffinePairWords_bn254_sound encodeAffinePairWords_bls12381_sound
   bn254CurveParams_frMod_bounds bls12381CurveParams_frMod_bounds
   byteListToUInt8List_uint8ListToByteList ZModFp12 fp12ToZMod)

private theorem vector32_eq_of_list_eq {v₁ v₂ : Vector UInt8 32} (h : v₁.toList = v₂.toList) :
    v₁ = v₂ :=
  Vector.ext fun i hi => by
    have := congrArg (fun l => l[i]?) h
    simpa [Vector.getElem?_toList, hi] using this

/-! ### 4.1 Reusable Lowered-STARK Stage Witness Bundles -/

/-- **Generic Lowered Multi-STARK Stage Witness (`LoweredStarkStageWitness`):**
Packages a complete lowered Multi-STARK witness for an entry `name ∈ entries` of
`source : Generic.Source F` on public arguments `args`, backed directly by
`Physical.Prepared.checkDepthPlan`, `Aiur.MultiStarkBridge.LoweredSystemSatisfied`
(including `checkChipEnables` on all chips of `plan`), and the lookup/row/ROM bounds. -/
structure LoweredStarkStageWitness (F : Type) [Field F] [DecidableEq F]
    (source : Generic.Source F) (entries : List String)
    (name : String) (args : List (SourceValue F)) where
  specialized : Generic.Specialized source entries
  compiled : GenericArtifact specialized
  physical : Physical.Prepared compiled.artifact
  cfg : Depth.Config
  id : String → Except String Nat
  plan : Grouping.Plan (Depth.system cfg physical.system) id
  measures : Depth.Structural.Plan
  depthPlanOk : physical.checkDepthPlan compiled.inlined.program cfg measures plan = true
  entry : name ∈ entries
  result : Aiur.Value F
  wires : List (Aiur.WireValue F)
  output : Aiur.WireValue F
  signed : Circuit.Erasure.Signed compiled.system ⟨name, wires, output⟩
  root : Circuit.Message F
  rooted : Depth.erase cfg root = Circuit.Erasure.message compiled.system ⟨name, wires, output⟩
  outside : root.channel ∉ cfg.names
  arguments : DecodesValues specialized.program.enums wires (entryValues args)
  decoded : output.decode specialized.program.enums = some result
  callableId : String → Nat
  idOk : ∀ x n, id x = .ok n → n = callableId x
  names : (circuitNames plan).Nodup
  fixedMaps : List FixedMapMeta
  romWidths : List Nat
  hndRom : romWidths.Nodup
  logBlowup : Nat
  extDegree : Nat
  romLayout : RomLayout
  traces : List (CircuitTrace F)
  hsat : LoweredSystemSatisfied callableId plan fixedMaps romWidths logBlowup false
    extDegree romLayout root 0 traces
  hrowsBound : totalRows (fnTracesOf callableId plan traces) ≤ maxBatchRows
  hbudget : systemLookupBudget
    (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false extDegree romLayout)
    traces < 2 ^ 63
  hromCap : List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ 2 ^ 63)
    romWidths (romTracesOf callableId plan fixedMaps logBlowup traces)
  hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63
  hmemWidth : ∀ c ∈ allChips plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63
  hshaped : Shaped.check (Depth.system cfg physical.system) (allChips plan) callableId root (2 ^ 63) = true
  hctxEmpty : (Depth.system cfg physical.system).checkContext (Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ()

/-- Width-ROM extracted from a `LoweredStarkStageWitness`. -/
def LoweredStarkStageWitness.extractedRom {F : Type} [Field F] [DecidableEq F]
    {source : Generic.Source F} {entries : List String} {name : String} {args : List (SourceValue F)}
    (w : LoweredStarkStageWitness F source entries name args) : Aiur.WidthROM F :=
  extractWidthROM w.romWidths w.romLayout (romTracesOf w.callableId w.plan w.fixedMaps w.logBlowup w.traces)

/-- Direct soundness extraction from ANY `LoweredStarkStageWitness`: proves `w.extractedRom.Valid`,
`EvalFn source.world name args [] value heap`, and `Represents ... heap value w.result`! -/
theorem LoweredStarkStageWitness.eval_sound {F : Type} [Field F] [DecidableEq F]
    (small : SmallCast F (2 ^ 63))
    (characteristic : ∀ n : Nat, 0 < n → n ≤ 2 ^ 39 * 2 ^ 24 → (n : F) ≠ 0)
    {source : Generic.Source F} {entries : List String} {name : String} {args : List (SourceValue F)}
    (w : LoweredStarkStageWitness F source entries name args) :
    w.extractedRom.Valid ∧
    ∃ value heap, EvalFn source.world name args [] value heap ∧
      Represents ((Circuit.Erasure.typedROM w.compiled.system w.extractedRom).decode
        w.specialized.program.enums) heap value w.result := by
  obtain ⟨⟨certified, bits, activated⟩, hromValid, wrows, hbound, hchecked⟩ :=
    lowerFullSystem_checkDepthPlan_checkMemo_unsegmented w.compiled w.physical w.plan w.depthPlanOk
      w.callableId w.idOk w.names w.fixedMaps w.romWidths w.hndRom w.logBlowup w.extDegree
      w.romLayout w.root w.traces w.hsat small sixteen_lt_two_pow_63 w.hrowsBound w.hbudget
      w.hromCap w.hromWidths w.hmemWidth w.hshaped w.hctxEmpty
  exact ⟨hromValid,
    w.physical.depth_grouped_activated_heap_sound w.compiled certified bits w.plan activated
      w.entry hromValid w.signed w.rooted w.outside hbound characteristic hchecked w.arguments
      w.decoded⟩

/-- Construct a `LoweredStarkStageWitness` directly from an `IxCCAiur` `CompressionCert` plus
a lowered Multi-STARK trace satisfying `LoweredSystemSatisfied`. -/
def LoweredStarkStageWitness.ofCompressionCert {F : Type} [Field F] [DecidableEq F]
    {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : LoweredProgram}
    {compCfg : CompressionConfig} {lpComp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program F} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat}
    (cert : CompressionCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (compCfg := compCfg) (lpComp := lpComp) prepared i)
    {args : List (SourceValue F)} {result : Aiur.Value F}
    {wires : List (Aiur.WireValue F)} {output : Aiur.WireValue F}
    (signed : Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Circuit.Message F}
    (rooted : Depth.erase cert.dcfg root =
      Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    (arguments : DecodesValues cert.compiled.specialized.program.enums wires (entryValues args))
    (decoded : output.decode cert.compiled.specialized.program.enums = some result)
    (callableId : String → Nat) (idOk : ∀ x n, cert.id x = .ok n → n = callableId x)
    (names : (circuitNames cert.plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (traces : List (CircuitTrace F))
    (hsat : LoweredSystemSatisfied callableId cert.plan fixedMaps romWidths logBlowup false
      extDegree romLayout root 0 traces)
    (hrowsBound : totalRows (fnTracesOf callableId cert.plan traces) ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup false extDegree romLayout)
      traces < 2 ^ 63)
    (hromCap : List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ 2 ^ 63)
      romWidths (romTracesOf callableId cert.plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63)
    (hmemWidth : ∀ c ∈ allChips cert.plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63)
    (hshaped : Shaped.check (Depth.system cert.dcfg cert.physical.system) (allChips cert.plan)
      callableId root (2 ^ 63) = true)
    (hctxEmpty : (Depth.system cert.dcfg cert.physical.system).checkContext
      (Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    LoweredStarkStageWitness F prepared.environment.source prepared.entries
      cert.entry.resolved.name args where
  specialized := cert.compiled.specialized
  compiled := cert.compiled.circuit
  physical := cert.physical
  cfg := cert.dcfg
  id := cert.id
  plan := cert.plan
  measures := cert.measures
  depthPlanOk := cert.depthPlanOk
  entry := Aiur.Modules.Prepared.entry_mem cert.selected
  result := result
  wires := wires
  output := output
  signed := signed
  root := root
  rooted := rooted
  outside := outside
  arguments := arguments
  decoded := decoded
  callableId := callableId
  idOk := idOk
  names := names
  fixedMaps := fixedMaps
  romWidths := romWidths
  hndRom := hndRom
  logBlowup := logBlowup
  extDegree := extDegree
  romLayout := romLayout
  traces := traces
  hsat := hsat
  hrowsBound := hrowsBound
  hbudget := hbudget
  hromCap := hromCap
  hromWidths := hromWidths
  hmemWidth := hmemWidth
  hshaped := hshaped
  hctxEmpty := hctxEmpty

/-- **Concrete `IxCCAiur`-Compiled `CompressWrap` / `CompressGL` Lowered-STARK Stage Bundle:**
Packages an `IxCCAiur` `CompressionCert` + `LoweredSystemSatisfied` trace for a 3-channel
`CompressWrapPure.verifyRootBytes` verifier over any prime field `F` (`GLF`, `BN254Fr`, `BLS12381Fr`). -/
structure IxccCompressWrapStage (F : Type) [Field F] [DecidableEq F]
    (s0 s1 s2 s3 s4 s5 s6 s7 : Nat) where
  P : Fir.Program
  shapeCert : Fir.Shape.ShapeCert
  sched : Schedule.CircuitSchedule
  lp : LoweredProgram
  compCfg : CompressionConfig
  lpComp : LoweredProgram
  moduleProg : Aiur.Modules.Program F
  prepared : Aiur.Modules.Prepared moduleProg
  entryIdx : Nat
  cert : CompressionCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp)
    (compCfg := compCfg) (lpComp := lpComp) prepared entryIdx
  hAssert : cert.aliasSpec.assertOk = true
  hsio : StarkIOWorld prepared.environment.source.world
  hkio : KzgIOWorld prepared.environment.source.world
  wOrig : World F
  bridge : CompressionLowerBridge prepared.environment.source.world compCfg
    lp.program.functions wOrig
  checkFnName : String
  pubParams : List String
  channels : List (WitnessChannelKind × Nat)
  hchLen : channels.length = 3
  hchkQual : hasDoubleColon checkFnName.toList = true
  hnd : (pubParams ++ (List.range channels.length).map witnessVarName).Nodup
  hwrap : WorldHasFn prepared.environment.source.world (qualified (entryName entryIdx)) pubParams
    (qualifyExprF F (witnessWrapperBody pubParams channels checkFnName false))
  href : VerifyRootEvalSound wOrig checkFnName 0 0 0 0 0 0 0 0 s0 s1 s2 s3 s4 s5 s6 s7
  wires : List (Aiur.WireValue F)
  output : Aiur.WireValue F
  signed : Circuit.Erasure.Signed cert.compiled.circuit.system
    ⟨cert.entry.resolved.name, wires, output⟩
  root : Circuit.Message F
  rooted : Depth.erase cert.dcfg root =
    Circuit.Erasure.message cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩
  outside : root.channel ∉ cert.dcfg.names
  arguments : DecodesValues cert.compiled.specialized.program.enums wires
    (entryValues (compressWrapPubVals F 0 0 0 0 0 0 0 0 s0 s1 s2 s3 s4 s5 s6 s7))
  decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple [])
  callableId : String → Nat
  idOk : ∀ x n, cert.id x = .ok n → n = callableId x
  names : (circuitNames cert.plan).Nodup
  fixedMaps : List FixedMapMeta
  romWidths : List Nat
  hndRom : romWidths.Nodup
  logBlowup : Nat
  extDegree : Nat
  romLayout : RomLayout
  traces : List (CircuitTrace F)
  hsat : LoweredSystemSatisfied callableId cert.plan fixedMaps romWidths logBlowup false
    extDegree romLayout root 0 traces
  hrowsBound : totalRows (fnTracesOf callableId cert.plan traces) ≤ maxBatchRows
  hbudget : systemLookupBudget
    (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup false extDegree romLayout)
    traces < 2 ^ 63
  hromCap : List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ 2 ^ 63)
    romWidths (romTracesOf callableId cert.plan fixedMaps logBlowup traces)
  hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63
  hmemWidth : ∀ c ∈ allChips cert.plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63
  hshaped : Shaped.check (Depth.system cert.dcfg cert.physical.system) (allChips cert.plan)
    callableId root (2 ^ 63) = true
  hctxEmpty : (Depth.system cert.dcfg cert.physical.system).checkContext
    (Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ()

/-- Helper to unpack a 8-element `List Nat` into 8 words for `IxccCompressWrapStage`. -/
abbrev IxccCompressWrapStageOfWords (F : Type) [Field F] [DecidableEq F] (ws : List Nat) :=
  IxccCompressWrapStage F
    (ws.getD 0 0) (ws.getD 1 0) (ws.getD 2 0) (ws.getD 3 0)
    (ws.getD 4 0) (ws.getD 5 0) (ws.getD 6 0) (ws.getD 7 0)

private theorem list_eq_eight_getD {ws : List Nat} (hlen : ws.length = 8) :
    [ws.getD 0 0, ws.getD 1 0, ws.getD 2 0, ws.getD 3 0,
     ws.getD 4 0, ws.getD 5 0, ws.getD 6 0, ws.getD 7 0] = ws := by
  rcases ws with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hlen ⊢

/-- **Concrete `IxCCAiur`-Compiled Stage 3 (`KzgPackedPure.stepV1`) Lowered-STARK Stage Bundle (BN254).** -/
structure IxccKzgStepV1StageBN254 (bp : BilinearPairing) (M : BN254G1Model bp)
    (polDig stmt : KzgWire.DigestWords) where
  P : Fir.Program
  shapeCert : Fir.Shape.ShapeCert
  sched : Schedule.CircuitSchedule
  lp : LoweredProgram
  compCfg : CompressionConfig
  lpComp : LoweredProgram
  moduleProg : Aiur.Modules.Program Aiur.Library.Field.BN254.F
  prepared : Aiur.Modules.Prepared moduleProg
  entryIdx : Nat
  cert : CompressionCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp)
    (compCfg := compCfg) (lpComp := lpComp) prepared entryIdx
  hAssert : cert.aliasSpec.assertOk = true
  hsio : StarkIOWorld prepared.environment.source.world
  hkio : KzgIOWorld prepared.environment.source.world
  wOrig : World Aiur.Library.Field.BN254.F
  bridge : CompressionLowerBridge prepared.environment.source.world compCfg
    lp.program.functions wOrig
  checkFnName : String
  pubParams : List String
  channels : List (WitnessChannelKind × Nat)
  hchkQual : hasDoubleColon checkFnName.toList = true
  hnd : (pubParams ++ (List.range channels.length).map witnessVarName).Nodup
  hwrap : WorldHasFn prepared.environment.source.world (qualified (entryName entryIdx)) pubParams
    (qualifyExprF Aiur.Library.Field.BN254.F
      (witnessWrapperBody pubParams channels checkFnName false))
  key : KzgWire.PackedKey
  keyDig : KzgWire.DigestWords
  stage : Nat
  pub : List (SourceValue Aiur.Library.Field.BN254.F)
  hSpec : ∀ (pubArgs : List (SourceValue Aiur.Library.Field.BN254.F))
    (h1 h2 : Heap Aiur.Library.Field.BN254.F)
    (wPtrs : List (SourceValue Aiur.Library.Field.BN254.F)) (ws : List (List UInt8)),
    List.Forall₂ (ByteStreamRel h1) ws wPtrs →
    EvalFn wOrig checkFnName (pubArgs ++ wPtrs) h1 (.field 1) h2 →
    pubArgs = pub →
    ∃ polB claimsB proofB : List UInt8,
      ws = [polB, claimsB, proofB] ∧
      (KzgPackedPure.stepV1 KzgWire.bn254CurveParams key keyDig polDig stage stmt
        (uint8ListToByteList polB) (uint8ListToByteList claimsB) (uint8ListToByteList proofB)).ok = 1
  wires : List (Aiur.WireValue Aiur.Library.Field.BN254.F)
  output : Aiur.WireValue Aiur.Library.Field.BN254.F
  signed : Circuit.Erasure.Signed cert.compiled.circuit.system
    ⟨cert.entry.resolved.name, wires, output⟩
  root : Circuit.Message Aiur.Library.Field.BN254.F
  rooted : Depth.erase cert.dcfg root =
    Circuit.Erasure.message cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩
  outside : root.channel ∉ cert.dcfg.names
  arguments : DecodesValues cert.compiled.specialized.program.enums wires (entryValues pub)
  decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple [])
  callableId : String → Nat
  idOk : ∀ x n, cert.id x = .ok n → n = callableId x
  names : (circuitNames cert.plan).Nodup
  fixedMaps : List FixedMapMeta
  romWidths : List Nat
  hndRom : romWidths.Nodup
  logBlowup : Nat
  extDegree : Nat
  romLayout : RomLayout
  traces : List (CircuitTrace Aiur.Library.Field.BN254.F)
  hsat : LoweredSystemSatisfied callableId cert.plan fixedMaps romWidths logBlowup false
    extDegree romLayout root 0 traces
  hrowsBound : totalRows (fnTracesOf callableId cert.plan traces) ≤ maxBatchRows
  hbudget : systemLookupBudget
    (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup false extDegree romLayout)
    traces < 2 ^ 63
  hromCap : List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ 2 ^ 63)
    romWidths (romTracesOf callableId cert.plan fixedMaps logBlowup traces)
  hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63
  hmemWidth : ∀ c ∈ allChips cert.plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63
  hshaped : Shaped.check (Depth.system cert.dcfg cert.physical.system) (allChips cert.plan)
    callableId root (2 ^ 63) = true
  hctxEmpty : (Depth.system cert.dcfg cert.physical.system).checkContext
    (Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ()

/-- **Concrete `IxCCAiur`-Compiled Stage 4 (`KzgPackedPure.verifyAccumulatorV1`) Lowered-STARK Stage Bundle (BN254).** -/
structure IxccKzgFinalStageBN254 (bp : BilinearPairing) (M : BN254G1Model bp)
    (anchors : bp.G2 × bp.G2) (finalCfg : KzgPackedPure.FinalConfig)
    (stmtLow stmtHigh : Nat) where
  P : Fir.Program
  shapeCert : Fir.Shape.ShapeCert
  sched : Schedule.CircuitSchedule
  lp : LoweredProgram
  compCfg : CompressionConfig
  lpComp : LoweredProgram
  moduleProg : Aiur.Modules.Program Aiur.Library.Field.BN254.F
  prepared : Aiur.Modules.Prepared moduleProg
  entryIdx : Nat
  cert : CompressionCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp)
    (compCfg := compCfg) (lpComp := lpComp) prepared entryIdx
  hAssert : cert.aliasSpec.assertOk = true
  hsio : StarkIOWorld prepared.environment.source.world
  hkio : KzgIOWorld prepared.environment.source.world
  wOrig : World Aiur.Library.Field.BN254.F
  bridge : CompressionLowerBridge prepared.environment.source.world compCfg
    lp.program.functions wOrig
  checkFnName : String
  pubParams : List String
  channels : List (WitnessChannelKind × Nat)
  hchkQual : hasDoubleColon checkFnName.toList = true
  hnd : (pubParams ++ (List.range channels.length).map witnessVarName).Nodup
  hwrap : WorldHasFn prepared.environment.source.world (qualified (entryName entryIdx)) pubParams
    (qualifyExprF Aiur.Library.Field.BN254.F
      (witnessWrapperBody pubParams channels checkFnName false))
  key : KzgWire.PackedKey
  pub : List (SourceValue Aiur.Library.Field.BN254.F)
  hSpec : ∀ (pubArgs : List (SourceValue Aiur.Library.Field.BN254.F))
    (h1 h2 : Heap Aiur.Library.Field.BN254.F)
    (wPtrs : List (SourceValue Aiur.Library.Field.BN254.F)) (ws : List (List UInt8)),
    List.Forall₂ (ByteStreamRel h1) ws wPtrs →
    EvalFn wOrig checkFnName (pubArgs ++ wPtrs) h1 (.field 1) h2 →
    pubArgs = pub →
    ∃ polB claimsB proofB : List UInt8,
      ws = [polB, claimsB, proofB] ∧
      (KzgPackedPure.verifyAccumulatorV1 KzgWire.bn254CurveParams finalCfg key stmtLow stmtHigh
        (uint8ListToByteList polB) (uint8ListToByteList claimsB) (uint8ListToByteList proofB)).ok = 1 ∧
      bn254DeferredVal bp anchors
        (M.toG (KzgPackedPure.verifyAccumulatorV1 KzgWire.bn254CurveParams finalCfg key stmtLow stmtHigh
          (uint8ListToByteList polB) (uint8ListToByteList claimsB) (uint8ListToByteList proofB)).a,
         M.toG (KzgPackedPure.verifyAccumulatorV1 KzgWire.bn254CurveParams finalCfg key stmtLow stmtHigh
          (uint8ListToByteList polB) (uint8ListToByteList claimsB) (uint8ListToByteList proofB)).b) = 1
  wires : List (Aiur.WireValue Aiur.Library.Field.BN254.F)
  output : Aiur.WireValue Aiur.Library.Field.BN254.F
  signed : Circuit.Erasure.Signed cert.compiled.circuit.system
    ⟨cert.entry.resolved.name, wires, output⟩
  root : Circuit.Message Aiur.Library.Field.BN254.F
  rooted : Depth.erase cert.dcfg root =
    Circuit.Erasure.message cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩
  outside : root.channel ∉ cert.dcfg.names
  arguments : DecodesValues cert.compiled.specialized.program.enums wires (entryValues pub)
  decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple [])
  callableId : String → Nat
  idOk : ∀ x n, cert.id x = .ok n → n = callableId x
  names : (circuitNames cert.plan).Nodup
  fixedMaps : List FixedMapMeta
  romWidths : List Nat
  hndRom : romWidths.Nodup
  logBlowup : Nat
  extDegree : Nat
  romLayout : RomLayout
  traces : List (CircuitTrace Aiur.Library.Field.BN254.F)
  hsat : LoweredSystemSatisfied callableId cert.plan fixedMaps romWidths logBlowup false
    extDegree romLayout root 0 traces
  hrowsBound : totalRows (fnTracesOf callableId cert.plan traces) ≤ maxBatchRows
  hbudget : systemLookupBudget
    (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup false extDegree romLayout)
    traces < 2 ^ 63
  hromCap : List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ 2 ^ 63)
    romWidths (romTracesOf callableId cert.plan fixedMaps logBlowup traces)
  hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63
  hmemWidth : ∀ c ∈ allChips cert.plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63
  hshaped : Shaped.check (Depth.system cert.dcfg cert.physical.system) (allChips cert.plan)
    callableId root (2 ^ 63) = true
  hctxEmpty : (Depth.system cert.dcfg cert.physical.system).checkContext
    (Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ()

/-- **Concrete `IxCCAiur`-Compiled Stage 3 (`KzgPackedPure.stepV1`) Lowered-STARK Stage Bundle (BLS12-381).** -/
structure IxccKzgStepV1StageBLS12381 (bp : Bls12381BilinearPairing) (M : BLS12381G1Model bp)
    (polDig stmt : KzgWire.DigestWords) where
  P : Fir.Program
  shapeCert : Fir.Shape.ShapeCert
  sched : Schedule.CircuitSchedule
  lp : LoweredProgram
  compCfg : CompressionConfig
  lpComp : LoweredProgram
  moduleProg : Aiur.Modules.Program Aiur.Library.Field.BLS12381.F
  prepared : Aiur.Modules.Prepared moduleProg
  entryIdx : Nat
  cert : CompressionCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp)
    (compCfg := compCfg) (lpComp := lpComp) prepared entryIdx
  hAssert : cert.aliasSpec.assertOk = true
  hsio : StarkIOWorld prepared.environment.source.world
  hkio : KzgIOWorld prepared.environment.source.world
  wOrig : World Aiur.Library.Field.BLS12381.F
  bridge : CompressionLowerBridge prepared.environment.source.world compCfg
    lp.program.functions wOrig
  checkFnName : String
  pubParams : List String
  channels : List (WitnessChannelKind × Nat)
  hchkQual : hasDoubleColon checkFnName.toList = true
  hnd : (pubParams ++ (List.range channels.length).map witnessVarName).Nodup
  hwrap : WorldHasFn prepared.environment.source.world (qualified (entryName entryIdx)) pubParams
    (qualifyExprF Aiur.Library.Field.BLS12381.F
      (witnessWrapperBody pubParams channels checkFnName false))
  key : KzgWire.PackedKey
  keyDig : KzgWire.DigestWords
  stage : Nat
  pub : List (SourceValue Aiur.Library.Field.BLS12381.F)
  hSpec : ∀ (pubArgs : List (SourceValue Aiur.Library.Field.BLS12381.F))
    (h1 h2 : Heap Aiur.Library.Field.BLS12381.F)
    (wPtrs : List (SourceValue Aiur.Library.Field.BLS12381.F)) (ws : List (List UInt8)),
    List.Forall₂ (ByteStreamRel h1) ws wPtrs →
    EvalFn wOrig checkFnName (pubArgs ++ wPtrs) h1 (.field 1) h2 →
    pubArgs = pub →
    ∃ polB claimsB proofB : List UInt8,
      ws = [polB, claimsB, proofB] ∧
      (KzgPackedPure.stepV1 KzgWire.bls12381CurveParams key keyDig polDig stage stmt
        (uint8ListToByteList polB) (uint8ListToByteList claimsB) (uint8ListToByteList proofB)).ok = 1
  wires : List (Aiur.WireValue Aiur.Library.Field.BLS12381.F)
  output : Aiur.WireValue Aiur.Library.Field.BLS12381.F
  signed : Circuit.Erasure.Signed cert.compiled.circuit.system
    ⟨cert.entry.resolved.name, wires, output⟩
  root : Circuit.Message Aiur.Library.Field.BLS12381.F
  rooted : Depth.erase cert.dcfg root =
    Circuit.Erasure.message cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩
  outside : root.channel ∉ cert.dcfg.names
  arguments : DecodesValues cert.compiled.specialized.program.enums wires (entryValues pub)
  decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple [])
  callableId : String → Nat
  idOk : ∀ x n, cert.id x = .ok n → n = callableId x
  names : (circuitNames cert.plan).Nodup
  fixedMaps : List FixedMapMeta
  romWidths : List Nat
  hndRom : romWidths.Nodup
  logBlowup : Nat
  extDegree : Nat
  romLayout : RomLayout
  traces : List (CircuitTrace Aiur.Library.Field.BLS12381.F)
  hsat : LoweredSystemSatisfied callableId cert.plan fixedMaps romWidths logBlowup false
    extDegree romLayout root 0 traces
  hrowsBound : totalRows (fnTracesOf callableId cert.plan traces) ≤ maxBatchRows
  hbudget : systemLookupBudget
    (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup false extDegree romLayout)
    traces < 2 ^ 63
  hromCap : List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ 2 ^ 63)
    romWidths (romTracesOf callableId cert.plan fixedMaps logBlowup traces)
  hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63
  hmemWidth : ∀ c ∈ allChips cert.plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63
  hshaped : Shaped.check (Depth.system cert.dcfg cert.physical.system) (allChips cert.plan)
    callableId root (2 ^ 63) = true
  hctxEmpty : (Depth.system cert.dcfg cert.physical.system).checkContext
    (Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ()

/-- **Concrete `IxCCAiur`-Compiled Stage 4 (`KzgPackedPure.verifyAccumulatorV1`) Lowered-STARK Stage Bundle (BLS12-381).** -/
structure IxccKzgFinalStageBLS12381 (bp : Bls12381BilinearPairing) (M : BLS12381G1Model bp)
    (anchors : bp.G2 × bp.G2) (finalCfg : KzgPackedPure.FinalConfig)
    (stmtLow stmtHigh : Nat) where
  P : Fir.Program
  shapeCert : Fir.Shape.ShapeCert
  sched : Schedule.CircuitSchedule
  lp : LoweredProgram
  compCfg : CompressionConfig
  lpComp : LoweredProgram
  moduleProg : Aiur.Modules.Program Aiur.Library.Field.BLS12381.F
  prepared : Aiur.Modules.Prepared moduleProg
  entryIdx : Nat
  cert : CompressionCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp)
    (compCfg := compCfg) (lpComp := lpComp) prepared entryIdx
  hAssert : cert.aliasSpec.assertOk = true
  hsio : StarkIOWorld prepared.environment.source.world
  hkio : KzgIOWorld prepared.environment.source.world
  wOrig : World Aiur.Library.Field.BLS12381.F
  bridge : CompressionLowerBridge prepared.environment.source.world compCfg
    lp.program.functions wOrig
  checkFnName : String
  pubParams : List String
  channels : List (WitnessChannelKind × Nat)
  hchkQual : hasDoubleColon checkFnName.toList = true
  hnd : (pubParams ++ (List.range channels.length).map witnessVarName).Nodup
  hwrap : WorldHasFn prepared.environment.source.world (qualified (entryName entryIdx)) pubParams
    (qualifyExprF Aiur.Library.Field.BLS12381.F
      (witnessWrapperBody pubParams channels checkFnName false))
  key : KzgWire.PackedKey
  pub : List (SourceValue Aiur.Library.Field.BLS12381.F)
  hSpec : ∀ (pubArgs : List (SourceValue Aiur.Library.Field.BLS12381.F))
    (h1 h2 : Heap Aiur.Library.Field.BLS12381.F)
    (wPtrs : List (SourceValue Aiur.Library.Field.BLS12381.F)) (ws : List (List UInt8)),
    List.Forall₂ (ByteStreamRel h1) ws wPtrs →
    EvalFn wOrig checkFnName (pubArgs ++ wPtrs) h1 (.field 1) h2 →
    pubArgs = pub →
    ∃ polB claimsB proofB : List UInt8,
      ws = [polB, claimsB, proofB] ∧
      (KzgPackedPure.verifyAccumulatorV1 KzgWire.bls12381CurveParams finalCfg key stmtLow stmtHigh
        (uint8ListToByteList polB) (uint8ListToByteList claimsB) (uint8ListToByteList proofB)).ok = 1 ∧
      bls12381DeferredVal bp anchors
        (M.toG (KzgPackedPure.verifyAccumulatorV1 KzgWire.bls12381CurveParams finalCfg key stmtLow stmtHigh
          (uint8ListToByteList polB) (uint8ListToByteList claimsB) (uint8ListToByteList proofB)).a,
         M.toG (KzgPackedPure.verifyAccumulatorV1 KzgWire.bls12381CurveParams finalCfg key stmtLow stmtHigh
          (uint8ListToByteList polB) (uint8ListToByteList claimsB) (uint8ListToByteList proofB)).b) = 1
  wires : List (Aiur.WireValue Aiur.Library.Field.BLS12381.F)
  output : Aiur.WireValue Aiur.Library.Field.BLS12381.F
  signed : Circuit.Erasure.Signed cert.compiled.circuit.system
    ⟨cert.entry.resolved.name, wires, output⟩
  root : Circuit.Message Aiur.Library.Field.BLS12381.F
  rooted : Depth.erase cert.dcfg root =
    Circuit.Erasure.message cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩
  outside : root.channel ∉ cert.dcfg.names
  arguments : DecodesValues cert.compiled.specialized.program.enums wires (entryValues pub)
  decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple [])
  callableId : String → Nat
  idOk : ∀ x n, cert.id x = .ok n → n = callableId x
  names : (circuitNames cert.plan).Nodup
  fixedMaps : List FixedMapMeta
  romWidths : List Nat
  hndRom : romWidths.Nodup
  logBlowup : Nat
  extDegree : Nat
  romLayout : RomLayout
  traces : List (CircuitTrace Aiur.Library.Field.BLS12381.F)
  hsat : LoweredSystemSatisfied callableId cert.plan fixedMaps romWidths logBlowup false
    extDegree romLayout root 0 traces
  hrowsBound : totalRows (fnTracesOf callableId cert.plan traces) ≤ maxBatchRows
  hbudget : systemLookupBudget
    (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup false extDegree romLayout)
    traces < 2 ^ 63
  hromCap : List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ 2 ^ 63)
    romWidths (romTracesOf callableId cert.plan fixedMaps logBlowup traces)
  hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63
  hmemWidth : ∀ c ∈ allChips cert.plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63
  hshaped : Shaped.check (Depth.system cert.dcfg cert.physical.system) (allChips cert.plan)
    callableId root (2 ^ 63) = true
  hctxEmpty : (Depth.system cert.dcfg cert.physical.system).checkContext
    (Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ()

/-- **Concrete `IxCCAiur`-Compiled BLS12-381 Optimal Ate Pairing Stage Bundle (`IxccPairingStageBLS12381`).** -/
structure IxccPairingStageBLS12381 where
  cfg : Recheck.Config
  P : Src.Program
  c : Recheck.Cert
  f : Recheck.FrontFir
  hf : Recheck.runFir cfg P c = .ok f
  shapeCert : Fir.Shape.ShapeCert
  sched : Schedule.CircuitSchedule
  lp : LoweredProgram
  compCfg : CompressionConfig
  lpComp : LoweredProgram
  moduleProg : Aiur.Modules.Program Aiur.Library.Field.BLS12381.F
  prepared : Aiur.Modules.Prepared moduleProg
  entryIdx : Nat
  g : Fir.FunId
  cert : CompressionCert (P := f.fir) (shapeCert := shapeCert) (sched := sched) (lp := lp)
    (compCfg := compCfg) (lpComp := lpComp) prepared entryIdx
  hAssert : cert.aliasSpec.assertOk = true
  hexp : f.fir.exports[entryIdx]? = some g
  retR : Rep
  hret : lp.exportReps[entryIdx]? = some retR
  hfn : retR.isFieldNat = true
  sOrig : Aiur.Generic.Source Aiur.Library.Field.BLS12381.F
  hwOrig : checkTypedWorld sOrig lp = true
  bridge : CompressionLowerBridge prepared.environment.source.world compCfg
    lp.program.functions sOrig.world
  as : List Aiur.Library.Field.BLS12381.F
  wires : List (Aiur.WireValue Aiur.Library.Field.BLS12381.F)
  output : Aiur.WireValue Aiur.Library.Field.BLS12381.F
  signed : Circuit.Erasure.Signed cert.compiled.circuit.system
    ⟨cert.entry.resolved.name, wires, output⟩
  root : Circuit.Message Aiur.Library.Field.BLS12381.F
  rooted : Depth.erase cert.dcfg root =
    Circuit.Erasure.message cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩
  outside : root.channel ∉ cert.dcfg.names
  arguments : DecodesValues cert.compiled.specialized.program.enums wires
    (entryValues (as.map Aiur.Value.field))
  decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple [])
  hcov : f.Covered c (entryIdx, as.map ZMod.val)
  shapes : SrcShape.Cert
  hshape : checkShape f.src shapes entryIdx as.length = true
  pair : KzgWire.AffinePairBLS12381
  Q0 : PairingPure.G2Point
  Q1 : PairingPure.G2Point
  resWit : PairingPure.Fp12
  hSem : (∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (entryIdx, as.map ZMod.val) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (.nat 1)) →
    PairingPure.pairingCheckAffineBLS12381 PairingPure.bls12381PairingParams pair Q0 Q1 resWit = 1
  callableId : String → Nat
  idOk : ∀ x n, cert.id x = .ok n → n = callableId x
  names : (circuitNames cert.plan).Nodup
  fixedMaps : List FixedMapMeta
  romWidths : List Nat
  hndRom : romWidths.Nodup
  logBlowup : Nat
  extDegree : Nat
  romLayout : RomLayout
  traces : List (CircuitTrace Aiur.Library.Field.BLS12381.F)
  hsat : LoweredSystemSatisfied callableId cert.plan fixedMaps romWidths logBlowup false
    extDegree romLayout root 0 traces
  hrowsBound : totalRows (fnTracesOf callableId cert.plan traces) ≤ maxBatchRows
  hbudget : systemLookupBudget
    (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup false extDegree romLayout)
    traces < 2 ^ 63
  hromCap : List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ 2 ^ 63)
    romWidths (romTracesOf callableId cert.plan fixedMaps logBlowup traces)
  hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63
  hmemWidth : ∀ c ∈ allChips cert.plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63
  hshaped : Shaped.check (Depth.system cert.dcfg cert.physical.system) (allChips cert.plan)
    callableId root (2 ^ 63) = true
  hctxEmpty : (Depth.system cert.dcfg cert.physical.system).checkContext
    (Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ()

/-- **Two-Stage Lowered-STARK BN254 `KzgPacked` → `DeferredFold` Composition
(`loweredStark_twoStage_kzgPacked_deferred_fold_sound_bn254`):**
Composes a Stage 3 lowered-STARK `KzgPackedPure.stepV1` bundle (`IxccKzgStepV1StageBN254`) and a
Stage 4 lowered-STARK `KzgPackedPure.verifyAccumulatorV1` bundle (`IxccKzgFinalStageBN254`)
directly into `KzgPairingSpec.twoStage_kzgPacked_deferred_fold_sound_bn254` and
`Ix.Cert.AiurCompression.bn254_l3_deferred_fold_sound`. -/
theorem loweredStark_twoStage_kzgPacked_deferred_fold_sound_bn254
    {bp : BilinearPairing} {M : BN254G1Model bp} {anchors : bp.G2 × bp.G2}
    {finalCfg : KzgPackedPure.FinalConfig} {stmtLow stmtHigh : Nat}
    {polDig stmt₁ : KzgWire.DigestWords}
    (s₃ : IxccKzgStepV1StageBN254 bp M polDig stmt₁)
    (s₄ : IxccKzgFinalStageBN254 bp M anchors finalCfg stmtLow stmtHigh)
    (hCarry :
      ∀ polB₃ claimsB₃ proofB₃ polB₄ claimsB₄ proofB₄ : List UInt8,
        let res₁ := KzgPackedPure.stepV1 KzgWire.bn254CurveParams s₃.key s₃.keyDig polDig s₃.stage stmt₁
          (uint8ListToByteList polB₃) (uint8ListToByteList claimsB₃) (uint8ListToByteList proofB₃)
        let res₂ := KzgPackedPure.verifyAccumulatorV1 KzgWire.bn254CurveParams finalCfg s₄.key
          stmtLow stmtHigh (uint8ListToByteList polB₄) (uint8ListToByteList claimsB₄)
          (uint8ListToByteList proofB₄)
        res₁.ok = 1 → res₂.ok = 1 →
        let stmt₂ := (KzgPackedPure.statementFromLimbs stmtLow stmtHigh).2
        let fv := KzgPackedPure.extractNarrowClaimValues
          (KzgWire.readClaims KzgWire.bn254CurveParams (uint8ListToByteList claimsB₄)).claims finalCfg.headers
        let prev := KzgPackedPure.checkPredecessorNarrow KzgWire.bn254CurveParams fv.2
          finalCfg.policyDigest finalCfg.stage stmt₂
        prev.2 = (res₁.a, res₁.b)) :
    (extractWidthROM s₃.romWidths s₃.romLayout
      (romTracesOf s₃.callableId s₃.cert.plan s₃.fixedMaps s₃.logBlowup s₃.traces)).Valid ∧
    (extractWidthROM s₄.romWidths s₄.romLayout
      (romTracesOf s₄.callableId s₄.cert.plan s₄.fixedMaps s₄.logBlowup s₄.traces)).Valid ∧
    ∃ polB₃ claimsB₃ proofB₃ polB₄ claimsB₄ proofB₄ : List UInt8,
      let res₁ := KzgPackedPure.stepV1 KzgWire.bn254CurveParams s₃.key s₃.keyDig polDig s₃.stage stmt₁
        (uint8ListToByteList polB₃) (uint8ListToByteList claimsB₃) (uint8ListToByteList proofB₃)
      let res₂ := KzgPackedPure.verifyAccumulatorV1 KzgWire.bn254CurveParams finalCfg s₄.key
        stmtLow stmtHigh (uint8ListToByteList polB₄) (uint8ListToByteList claimsB₄)
        (uint8ListToByteList proofB₄)
      let vr₁ := KzgPackedPure.verifyPacked KzgWire.bn254CurveParams s₃.key
        (KzgWire.readPackedProof KzgWire.bn254CurveParams (uint8ListToByteList proofB₃)).proof
        (KzgWire.readClaims KzgWire.bn254CurveParams (uint8ListToByteList claimsB₃)).claims
      let vr₂ := KzgPackedPure.verifyPacked KzgWire.bn254CurveParams s₄.key
        (KzgWire.readPackedProof KzgWire.bn254CurveParams (uint8ListToByteList proofB₄)).proof
        (KzgWire.readClaims KzgWire.bn254CurveParams (uint8ListToByteList claimsB₄)).claims
      let cur₁ : bp.G1 × bp.G1 := (M.toG vr₁.a, M.toG vr₁.b)
      let cur₂ : bp.G1 × bp.G1 := (M.toG vr₂.a, M.toG vr₂.b)
      KzgWire.fListLen res₂.affineWords = aiurTerminalOutputsBN254 ∧
      res₂.a.x < bn254FqModulus ∧ res₂.a.y < bn254FqModulus ∧
      res₂.b.x < bn254FqModulus ∧ res₂.b.y < bn254FqModulus ∧
      KzgWire.seedBindsPackedKey KzgWire.bn254CurveParams s₃.key.seed s₃.key.circuits s₃.key.fixed = 1 ∧
      KzgWire.seedBindsPackedKey KzgWire.bn254CurveParams s₄.key.seed s₄.key.circuits s₄.key.fixed = 1 ∧
      ∃ w₁ w₂ : BN254Fr,
        (M.toG res₁.a, M.toG res₁.b) = bn254FoldStep bp w₁ (0, 0) cur₁ ∧
        (M.toG res₂.a, M.toG res₂.b) = bn254FoldStep bp w₂ (bn254FoldStep bp w₁ (0, 0) cur₁) cur₂ ∧
        ((bn254DeferredVal bp anchors cur₁ = 1 ∧ bn254DeferredVal bp anchors cur₂ = 1) ∨
          (bn254DeferredVal bp anchors
            (bn254FoldStep bp w₂ (bn254FoldStep bp w₁ (0, 0) cur₁) cur₂) = 1 ∧
            (Finset.univ.filter fun w' : BN254Fr =>
              bn254DeferredVal bp anchors
                (bn254FoldStep bp w' (bn254FoldStep bp w₁ (0, 0) cur₁) cur₂) = 1).card ≤ 1)) := by
  obtain ⟨_, hrom₃, _, hbound₃, hchecked₃⟩ :=
    lowerFullSystem_checkDepthPlan_checkMemo_unsegmented_bn254 s₃.cert.compiled.circuit
      s₃.cert.physical s₃.cert.plan s₃.cert.depthPlanOk s₃.callableId s₃.idOk s₃.names s₃.fixedMaps
      s₃.romWidths s₃.hndRom s₃.logBlowup s₃.extDegree s₃.romLayout s₃.root s₃.traces s₃.hsat
      s₃.hrowsBound s₃.hbudget s₃.hromCap s₃.hromWidths s₃.hmemWidth s₃.hshaped s₃.hctxEmpty
  obtain ⟨_, hrom₄, _, hbound₄, hchecked₄⟩ :=
    lowerFullSystem_checkDepthPlan_checkMemo_unsegmented_bn254 s₄.cert.compiled.circuit
      s₄.cert.physical s₄.cert.plan s₄.cert.depthPlanOk s₄.callableId s₄.idOk s₄.names s₄.fixedMaps
      s₄.romWidths s₄.hndRom s₄.logBlowup s₄.extDegree s₄.romLayout s₄.root s₄.traces s₄.hsat
      s₄.hrowsBound s₄.hbudget s₄.hromCap s₄.hromWidths s₄.hmemWidth s₄.hshaped s₄.hctxEmpty
  obtain ⟨ws₃, _, _, hres₃⟩ :=
    compressionCert_witness_bn254 s₃.cert s₃.hAssert s₃.hsio s₃.hkio s₃.bridge s₃.hchkQual
      s₃.hnd s₃.hwrap (Spec := fun pubArgs ws => pubArgs = s₃.pub →
        ∃ polB claimsB proofB : List UInt8,
          ws = [polB, claimsB, proofB] ∧
          (KzgPackedPure.stepV1 KzgWire.bn254CurveParams s₃.key s₃.keyDig polDig s₃.stage stmt₁
            (uint8ListToByteList polB) (uint8ListToByteList claimsB) (uint8ListToByteList proofB)).ok = 1)
      s₃.hSpec hrom₃ s₃.signed s₃.rooted s₃.outside hbound₃ hchecked₃ s₃.arguments s₃.decoded
  obtain ⟨ws₄, _, _, hres₄⟩ :=
    compressionCert_witness_bn254 s₄.cert s₄.hAssert s₄.hsio s₄.hkio s₄.bridge s₄.hchkQual
      s₄.hnd s₄.hwrap (Spec := fun pubArgs ws => pubArgs = s₄.pub →
        ∃ polB claimsB proofB : List UInt8,
          ws = [polB, claimsB, proofB] ∧
          (KzgPackedPure.verifyAccumulatorV1 KzgWire.bn254CurveParams finalCfg s₄.key stmtLow stmtHigh
            (uint8ListToByteList polB) (uint8ListToByteList claimsB) (uint8ListToByteList proofB)).ok = 1 ∧
          bn254DeferredVal bp anchors
            (M.toG (KzgPackedPure.verifyAccumulatorV1 KzgWire.bn254CurveParams finalCfg s₄.key stmtLow stmtHigh
              (uint8ListToByteList polB) (uint8ListToByteList claimsB) (uint8ListToByteList proofB)).a,
             M.toG (KzgPackedPure.verifyAccumulatorV1 KzgWire.bn254CurveParams finalCfg s₄.key stmtLow stmtHigh
              (uint8ListToByteList polB) (uint8ListToByteList claimsB) (uint8ListToByteList proofB)).b) = 1)
      s₄.hSpec hrom₄ s₄.signed s₄.rooted s₄.outside hbound₄ hchecked₄ s₄.arguments s₄.decoded
  obtain ⟨polB₃, claimsB₃, proofB₃, _, h1⟩ := hres₃ rfl
  obtain ⟨polB₄, claimsB₄, proofB₄, _, h2, hTerm⟩ := hres₄ rfl
  exact ⟨hrom₃, hrom₄, polB₃, claimsB₃, proofB₃, polB₄, claimsB₄, proofB₄,
    KzgPairingSpec.twoStage_kzgPacked_deferred_fold_sound_bn254 M anchors h1 h2
      (hCarry polB₃ claimsB₃ proofB₃ polB₄ claimsB₄ proofB₄ h1 h2) hTerm⟩

/-- **Two-Stage Lowered-STARK BLS12-381 Subgroup-Enforced `KzgPacked` → `DeferredFold` Composition
(`loweredStark_twoStage_kzgPacked_deferred_fold_sound_bls12381`):**
Composes a Stage 3 lowered-STARK `KzgPackedPure.stepV1` bundle (`IxccKzgStepV1StageBLS12381`) and a
Stage 4 lowered-STARK `KzgPackedPure.verifyAccumulatorV1` bundle (`IxccKzgFinalStageBLS12381`)
directly into `KzgPairingSpec.twoStage_kzgPacked_deferred_fold_sound_bls12381` and
`Ix.Cert.AiurCompression.bls12381_l3_deferred_fold_sound`. -/
theorem loweredStark_twoStage_kzgPacked_deferred_fold_sound_bls12381
    {bp : Bls12381BilinearPairing} {M : BLS12381G1Model bp} {anchors : bp.G2 × bp.G2}
    {finalCfg : KzgPackedPure.FinalConfig} {stmtLow stmtHigh : Nat}
    {polDig stmt₁ : KzgWire.DigestWords}
    (s₃ : IxccKzgStepV1StageBLS12381 bp M polDig stmt₁)
    (s₄ : IxccKzgFinalStageBLS12381 bp M anchors finalCfg stmtLow stmtHigh)
    (hCarry :
      ∀ polB₃ claimsB₃ proofB₃ polB₄ claimsB₄ proofB₄ : List UInt8,
        let res₁ := KzgPackedPure.stepV1 KzgWire.bls12381CurveParams s₃.key s₃.keyDig polDig s₃.stage stmt₁
          (uint8ListToByteList polB₃) (uint8ListToByteList claimsB₃) (uint8ListToByteList proofB₃)
        let res₂ := KzgPackedPure.verifyAccumulatorV1 KzgWire.bls12381CurveParams finalCfg s₄.key
          stmtLow stmtHigh (uint8ListToByteList polB₄) (uint8ListToByteList claimsB₄)
          (uint8ListToByteList proofB₄)
        res₁.ok = 1 → res₂.ok = 1 →
        let stmt₂ := (KzgPackedPure.statementFromLimbs stmtLow stmtHigh).2
        let fv := KzgPackedPure.extractNarrowClaimValues
          (KzgWire.readClaims KzgWire.bls12381CurveParams (uint8ListToByteList claimsB₄)).claims finalCfg.headers
        let prev := KzgPackedPure.checkPredecessorNarrow KzgWire.bls12381CurveParams fv.2
          finalCfg.policyDigest finalCfg.stage stmt₂
        prev.2 = (res₁.a, res₁.b)) :
    (extractWidthROM s₃.romWidths s₃.romLayout
      (romTracesOf s₃.callableId s₃.cert.plan s₃.fixedMaps s₃.logBlowup s₃.traces)).Valid ∧
    (extractWidthROM s₄.romWidths s₄.romLayout
      (romTracesOf s₄.callableId s₄.cert.plan s₄.fixedMaps s₄.logBlowup s₄.traces)).Valid ∧
    ∃ polB₃ claimsB₃ proofB₃ polB₄ claimsB₄ proofB₄ : List UInt8,
      let res₁ := KzgPackedPure.stepV1 KzgWire.bls12381CurveParams s₃.key s₃.keyDig polDig s₃.stage stmt₁
        (uint8ListToByteList polB₃) (uint8ListToByteList claimsB₃) (uint8ListToByteList proofB₃)
      let res₂ := KzgPackedPure.verifyAccumulatorV1 KzgWire.bls12381CurveParams finalCfg s₄.key
        stmtLow stmtHigh (uint8ListToByteList polB₄) (uint8ListToByteList claimsB₄)
        (uint8ListToByteList proofB₄)
      let vr₁ := KzgPackedPure.verifyPacked KzgWire.bls12381CurveParams s₃.key
        (KzgWire.readPackedProof KzgWire.bls12381CurveParams (uint8ListToByteList proofB₃)).proof
        (KzgWire.readClaims KzgWire.bls12381CurveParams (uint8ListToByteList claimsB₃)).claims
      let vr₂ := KzgPackedPure.verifyPacked KzgWire.bls12381CurveParams s₄.key
        (KzgWire.readPackedProof KzgWire.bls12381CurveParams (uint8ListToByteList proofB₄)).proof
        (KzgWire.readClaims KzgWire.bls12381CurveParams (uint8ListToByteList claimsB₄)).claims
      let cur₁ : bp.G1 × bp.G1 := (M.toG vr₁.a, M.toG vr₁.b)
      let cur₂ : bp.G1 × bp.G1 := (M.toG vr₂.a, M.toG vr₂.b)
      KzgWire.fListLen res₂.affineWords = 22 ∧
      res₂.a.x < bls12381FqModulus ∧ res₂.a.y < bls12381FqModulus ∧
      res₂.b.x < bls12381FqModulus ∧ res₂.b.y < bls12381FqModulus ∧
      BlsPairInSubgroup bp (M.toG res₂.a, M.toG res₂.b) ∧
      KzgWire.seedBindsPackedKey KzgWire.bls12381CurveParams s₃.key.seed s₃.key.circuits s₃.key.fixed = 1 ∧
      KzgWire.seedBindsPackedKey KzgWire.bls12381CurveParams s₄.key.seed s₄.key.circuits s₄.key.fixed = 1 ∧
      ∃ w₁ w₂ : BLS12381Fr,
        (M.toG res₁.a, M.toG res₁.b) = bls12381FoldStep bp w₁ (0, 0) cur₁ ∧
        (M.toG res₂.a, M.toG res₂.b) = bls12381FoldStep bp w₂ (bls12381FoldStep bp w₁ (0, 0) cur₁) cur₂ ∧
        ((bls12381DeferredVal bp anchors cur₁ = 1 ∧ bls12381DeferredVal bp anchors cur₂ = 1) ∨
          (bls12381DeferredVal bp anchors
            (bls12381FoldStep bp w₂ (bls12381FoldStep bp w₁ (0, 0) cur₁) cur₂) = 1 ∧
            (Finset.univ.filter fun w' : BLS12381Fr =>
              bls12381DeferredVal bp anchors
                (bls12381FoldStep bp w' (bls12381FoldStep bp w₁ (0, 0) cur₁) cur₂) = 1).card ≤ 1)) := by
  obtain ⟨_, hrom₃, _, hbound₃, hchecked₃⟩ :=
    lowerFullSystem_checkDepthPlan_checkMemo_unsegmented_bls12381 s₃.cert.compiled.circuit
      s₃.cert.physical s₃.cert.plan s₃.cert.depthPlanOk s₃.callableId s₃.idOk s₃.names s₃.fixedMaps
      s₃.romWidths s₃.hndRom s₃.logBlowup s₃.extDegree s₃.romLayout s₃.root s₃.traces s₃.hsat
      s₃.hrowsBound s₃.hbudget s₃.hromCap s₃.hromWidths s₃.hmemWidth s₃.hshaped s₃.hctxEmpty
  obtain ⟨_, hrom₄, _, hbound₄, hchecked₄⟩ :=
    lowerFullSystem_checkDepthPlan_checkMemo_unsegmented_bls12381 s₄.cert.compiled.circuit
      s₄.cert.physical s₄.cert.plan s₄.cert.depthPlanOk s₄.callableId s₄.idOk s₄.names s₄.fixedMaps
      s₄.romWidths s₄.hndRom s₄.logBlowup s₄.extDegree s₄.romLayout s₄.root s₄.traces s₄.hsat
      s₄.hrowsBound s₄.hbudget s₄.hromCap s₄.hromWidths s₄.hmemWidth s₄.hshaped s₄.hctxEmpty
  obtain ⟨ws₃, _, _, hres₃⟩ :=
    compressionCert_witness_bls12381 s₃.cert s₃.hAssert s₃.hsio s₃.hkio s₃.bridge s₃.hchkQual
      s₃.hnd s₃.hwrap (Spec := fun pubArgs ws => pubArgs = s₃.pub →
        ∃ polB claimsB proofB : List UInt8,
          ws = [polB, claimsB, proofB] ∧
          (KzgPackedPure.stepV1 KzgWire.bls12381CurveParams s₃.key s₃.keyDig polDig s₃.stage stmt₁
            (uint8ListToByteList polB) (uint8ListToByteList claimsB) (uint8ListToByteList proofB)).ok = 1)
      s₃.hSpec hrom₃ s₃.signed s₃.rooted s₃.outside hbound₃ hchecked₃ s₃.arguments s₃.decoded
  obtain ⟨ws₄, _, _, hres₄⟩ :=
    compressionCert_witness_bls12381 s₄.cert s₄.hAssert s₄.hsio s₄.hkio s₄.bridge s₄.hchkQual
      s₄.hnd s₄.hwrap (Spec := fun pubArgs ws => pubArgs = s₄.pub →
        ∃ polB claimsB proofB : List UInt8,
          ws = [polB, claimsB, proofB] ∧
          (KzgPackedPure.verifyAccumulatorV1 KzgWire.bls12381CurveParams finalCfg s₄.key stmtLow stmtHigh
            (uint8ListToByteList polB) (uint8ListToByteList claimsB) (uint8ListToByteList proofB)).ok = 1 ∧
          bls12381DeferredVal bp anchors
            (M.toG (KzgPackedPure.verifyAccumulatorV1 KzgWire.bls12381CurveParams finalCfg s₄.key stmtLow stmtHigh
              (uint8ListToByteList polB) (uint8ListToByteList claimsB) (uint8ListToByteList proofB)).a,
             M.toG (KzgPackedPure.verifyAccumulatorV1 KzgWire.bls12381CurveParams finalCfg s₄.key stmtLow stmtHigh
              (uint8ListToByteList polB) (uint8ListToByteList claimsB) (uint8ListToByteList proofB)).b) = 1)
      s₄.hSpec hrom₄ s₄.signed s₄.rooted s₄.outside hbound₄ hchecked₄ s₄.arguments s₄.decoded
  obtain ⟨polB₃, claimsB₃, proofB₃, _, h1⟩ := hres₃ rfl
  obtain ⟨polB₄, claimsB₄, proofB₄, _, h2, hTerm⟩ := hres₄ rfl
  exact ⟨hrom₃, hrom₄, polB₃, claimsB₃, proofB₃, polB₄, claimsB₄, proofB₄,
    KzgPairingSpec.twoStage_kzgPacked_deferred_fold_sound_bls12381 M anchors h1 h2
      (hCarry polB₃ claimsB₃ proofB₃ polB₄ claimsB₄ proofB₄ h1 h2) hTerm⟩

/-! ### 4.4 Unified Lowered-STARK Multi-Stage Chain (`l3_loweredStark_chain_sound_{bn254,bls12381}`)
& Statement-Binding Uniqueness -/

/-- **Unified Lowered-STARK Multi-Stage BN254 Chain Bundle (`L3LoweredStarkChainBN254`):**
Replaces the legacy per-stage backend records of `Ix.Cert.AiurCompression.StageBridge` uniformly
with `LoweredStarkStageWitness` (`Aiur.MultiStarkBridge.LoweredSystemSatisfied` +
`Physical.Prepared.checkDepthPlan` + `checkChipEnables`) across ALL FOUR stages (Goldilocks
Stage 1 + BN254 Stages 2–4), composed directly with `OuterRelation.aiur_scs_outer_sound`,
`DeferredFold.bn254_foldStep_sound`, `StatementBinding`, and `RootAggrCertified`.

Constructively proved satisfiable (non-vacuous on `toyPairing` with `e(1, 1) ≠ 1` and real
kernel-compiled `LoweredSystemSatisfied` witnesses for every stage) in Section 5.

**Superseded; not a soundness statement for the deployed system.** The fields `outerToStage4`,
`stage4ToStage3`, `stage3ToStage2`, `stage2ToStage1` and `rootFriToAggr` state that every
accepted proof of a stage has a witness (perfect deterministic extraction). These fields are
false for any argument that is computationally sound but not perfectly knowledge sound: such an
argument has accepted proofs of false statements, found only by infeasible computation
(`ChainAudit.perfectExtraction_false_of_computationally_sound`). The toy models of Section 5
satisfy them because their verifiers have no such proofs. The soundness statement of the chain
is `RunChain.l3_run_chain_sound_bn254`. -/
structure L3LoweredStarkChainBN254
    (sha256 : List UInt8 → List UInt8)
    (manifest : StageManifest)
    (stmtPolicy : StatementPolicy)
    (rootClaimsBytes : List UInt8)
    (finalCfg : _root_.MultiStark.Final.Configuration)
    (finalHeaders : List NarrowClaimHeader)
    (bp : BilinearPairing)
    (vk : AiurScsVerifyingKey bp sha256)
    (packedCodec : Bn254PackedAccCodec bp)
    (stmtLow stmtHigh : Nat)
    (wrapSrc : Generic.Source GLF) (wrapEntries : List String)
    (glSrc : Generic.Source BN254Fr) (glEntries : List String)
    (narrowSrc : Generic.Source BN254Fr) (narrowEntries : List String)
    (finalSrc : Generic.Source BN254Fr) (finalEntries : List String)
    (sem : _root_.Aggr.AggrSemantics Address Address Ix.DynamicLink.EvalAssumption Address K
      Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry)
    (batchClaim : Nat → _root_.Aggr.ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (Ix.DynamicLink.EvalAssumption → Prop) → Prop)
    (claimsBindStmt : List UInt8 →
      _root_.Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address K
        Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry → Prop) where
  manifest_pinned : ManifestPinned sha256 manifest
  finalCfg_validated : validateFinalNarrowConfig finalCfg finalHeaders = .ok ()
  finalCfg_matches_manifest :
    finalCfg.policyDigest = manifest.finalPolicyDigestWords ∧
    finalCfg.anchors = manifest.finalAnchors.map (·.toNat)
  vk_matches_manifest :
    vk.expectedSpec.anchorsBytes = manifest.outerPairingAnchors ∧
    manifest.terminalScs.bytes = vk.scsBytes
  policy_matches_manifest :
    stmtPolicy.whenTwoLayer fun wp => wp.wrapKeyDigest = manifest.wrapKeyDigest
  public_statement_eq :
    (stmtLow, stmtHigh) = stmtPolicy.terminalLimbs manifest.rootKeyPin rootClaimsBytes
  WrapFriAccepted : List UInt8 → List UInt8 → Prop
  RootFriAccepted : List UInt8 → List UInt8 → Prop
  FinalExecRel :
    Nat → Nat → SourceValue BN254Fr → Heap BN254Fr →
    PackedPolicy → BN254Fr → (bp.G1 × bp.G1) → (bp.G1 × bp.G1) → List BN254Fr → Prop
  finalExecRel_spec :
    ∀ low high value₄ heap₄ finalPolicy w₂ prevAcc cur₂ prevAccWords,
      low < 2 ^ 128 → high < 2 ^ 128 →
      EvalFn finalSrc.world compressFinalNarrowEntry (compressFinalArgs BN254Fr low high) [] value₄ heap₄ →
      FinalExecRel low high value₄ heap₄ finalPolicy w₂ prevAcc cur₂ prevAccWords →
      finalPolicy.WellFormed ∧
      finalCfg.policyDigest = packBytes32ToU32Words finalPolicy.digest.toList ∧
      finalCfg.anchors = finalPolicy.anchors.map (·.toNat) ∧
      w₂ ≠ 0 ∧
      packedCodec.decodePacked prevAccWords = some prevAcc ∧
      decodeFinalSourceValue vk.expectedSpec.affineCodec value₄ = some (bn254FoldStep bp w₂ prevAcc cur₂)
  NarrowExecRel :
    List Nat → List Nat → SourceValue BN254Fr → Heap BN254Fr →
    PackedPolicy → BN254Fr → (bp.G1 × bp.G1) → Prop
  narrowExecRel_spec :
    ∀ policyWords stmtWords value₃ heap₃ narrowPolicy w₁ cur₁,
      CanonicalU32Digest8 policyWords → CanonicalU32Digest8 stmtWords →
      EvalFn narrowSrc.world compressNarrowFixedEntry
        (compressNarrowArgs BN254Fr policyWords 1 stmtWords) [] value₃ heap₃ →
      NarrowExecRel policyWords stmtWords value₃ heap₃ narrowPolicy w₁ cur₁ →
      narrowPolicy.WellFormed ∧
      policyWords = packBytes32ToU32Words narrowPolicy.digest.toList ∧
      narrowPolicy.glKeyDigest = (Blake3.Pure.digest manifest.glKey.bytes).toList ∧
      w₁ ≠ 0 ∧
      decodeNarrowSourceValue packedCodec value₃ = some (bn254FoldStep bp w₁ (0, 0) cur₁)
  GlExecRel :
    List Nat → SourceValue BN254Fr → Heap BN254Fr → List UInt8 → List UInt8 → Prop
  glExecRel_spec :
    ∀ stmtWords value₂ heap₂ innerKeyBytes innerClaimsBytes,
      CanonicalU32Digest8 stmtWords →
      EvalFn glSrc.world MultiStark.CompressGL.entry (compressGLArgs BN254Fr stmtWords) [] value₂ heap₂ →
      GlExecRel stmtWords value₂ heap₂ innerKeyBytes innerClaimsBytes →
      stmtWords = packBytes32ToU32Words
        (compressWrapStatementDigest (Blake3.Pure.digest innerKeyBytes).toList
          (Blake3.Pure.digest innerClaimsBytes).toList).toList ∧
      stmtPolicy.glAccepted WrapFriAccepted RootFriAccepted innerKeyBytes innerClaimsBytes
  WrapExecRel :
    List Nat → SourceValue GLF → Heap GLF → List UInt8 → List UInt8 → Prop
  wrapExecRel_spec :
    stmtPolicy.whenTwoLayer fun _ =>
      ∀ stmtWords value₁ heap₁ rootKeyBytes' rootClaimsBytes',
        CanonicalU32Digest8 stmtWords →
        EvalFn wrapSrc.world compressWrapEntry (compressWrapArgs stmtWords) [] value₁ heap₁ →
        WrapExecRel stmtWords value₁ heap₁ rootKeyBytes' rootClaimsBytes' →
        stmtWords = packBytes32ToU32Words
          (compressWrapStatementDigest (Blake3.Pure.digest rootKeyBytes').toList
            (Blake3.Pure.digest rootClaimsBytes').toList).toList ∧
        RootFriAccepted rootKeyBytes' rootClaimsBytes'
  finalSemantic :
    ∀ low high value₄ heap₄, low < 2 ^ 128 → high < 2 ^ 128 →
      EvalFn finalSrc.world compressFinalNarrowEntry (compressFinalArgs BN254Fr low high) [] value₄ heap₄ →
      ∃ finalPolicy w₂ prevAcc cur₂ prevAccWords,
        FinalExecRel low high value₄ heap₄ finalPolicy w₂ prevAcc cur₂ prevAccWords
  narrowSemantic :
    ∀ policyWords stmtWords value₃ heap₃,
      CanonicalU32Digest8 policyWords → CanonicalU32Digest8 stmtWords →
      EvalFn narrowSrc.world compressNarrowFixedEntry
        (compressNarrowArgs BN254Fr policyWords 1 stmtWords) [] value₃ heap₃ →
      ∃ narrowPolicy w₁ cur₁,
        NarrowExecRel policyWords stmtWords value₃ heap₃ narrowPolicy w₁ cur₁
  glSemantic :
    ∀ stmtWords value₂ heap₂, CanonicalU32Digest8 stmtWords →
      EvalFn glSrc.world MultiStark.CompressGL.entry (compressGLArgs BN254Fr stmtWords) [] value₂ heap₂ →
      ∃ innerKeyBytes innerClaimsBytes, GlExecRel stmtWords value₂ heap₂ innerKeyBytes innerClaimsBytes
  wrapSemantic :
    stmtPolicy.whenTwoLayer fun _ =>
      ∀ stmtWords value₁ heap₁, CanonicalU32Digest8 stmtWords →
        EvalFn wrapSrc.world compressWrapEntry (compressWrapArgs stmtWords) [] value₁ heap₁ →
        ∃ rootKeyBytes' rootClaimsBytes', WrapExecRel stmtWords value₁ heap₁ rootKeyBytes' rootClaimsBytes'
  outerToStage4 :
    ∀ (w : Nat → BN254Fr) (H : List BN254Fr → BN254Fr),
      vk.expectedSpec.scs.Satisfied w [(stmtLow : BN254Fr), (stmtHigh : BN254Fr)] H →
      ∃ w₄ : LoweredStarkStageWitness BN254Fr finalSrc finalEntries compressFinalNarrowEntry
        (compressFinalArgs BN254Fr stmtLow stmtHigh),
        w₄.result = .tuple ((vk.expectedSpec.outputWires.map w).map Aiur.Value.field)
  stage4ToStage3 :
    ∀ low high value₄ heap₄ finalPolicy w₂ prevAcc cur₂ prevAccWords,
      low < 2 ^ 128 → high < 2 ^ 128 →
      EvalFn finalSrc.world compressFinalNarrowEntry (compressFinalArgs BN254Fr low high) [] value₄ heap₄ →
      FinalExecRel low high value₄ heap₄ finalPolicy w₂ prevAcc cur₂ prevAccWords →
      bn254DeferredVal bp vk.expectedSpec.anchors cur₂ = 1 →
      ∃ w₃ : LoweredStarkStageWitness BN254Fr narrowSrc narrowEntries compressNarrowFixedEntry
        (compressNarrowArgs BN254Fr finalCfg.policyDigest 1 (unpackLimbsToU32Words low high)),
        w₃.result = .tuple (prevAccWords.map Aiur.Value.field)
  stage3ToStage2 :
    ∀ stmtWords value₃ heap₃ narrowPolicy w₁ cur₁,
      CanonicalU32Digest8 stmtWords →
      EvalFn narrowSrc.world compressNarrowFixedEntry
        (compressNarrowArgs BN254Fr finalCfg.policyDigest 1 stmtWords) [] value₃ heap₃ →
      NarrowExecRel finalCfg.policyDigest stmtWords value₃ heap₃ narrowPolicy w₁ cur₁ →
      bn254DeferredVal bp vk.expectedSpec.anchors cur₁ = 1 →
      Nonempty (LoweredStarkStageWitness BN254Fr glSrc glEntries MultiStark.CompressGL.entry
        (compressGLArgs BN254Fr stmtWords))
  stage2ToStage1 :
    stmtPolicy.whenTwoLayer fun wp =>
      ∀ wrapKeyBytes rootStmtWords,
        CanonicalU32Digest8 rootStmtWords →
        Blake3.Pure.digest wrapKeyBytes = wp.wrapKeyDigest →
        WrapFriAccepted wrapKeyBytes (wp.claimsBytes rootStmtWords) →
        Nonempty (LoweredStarkStageWitness GLF wrapSrc wrapEntries compressWrapEntry
          (compressWrapArgs rootStmtWords))
  rootFriToAggr :
    ∀ rootKeyBytes,
      Blake3.Pure.digest rootKeyBytes = manifest.rootKeyPin →
      RootFriAccepted rootKeyBytes rootClaimsBytes →
      ∃ (rootStmt : _root_.Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address K
          Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry),
        Nonempty (AcceptedAggrTree sem batchClaim rootStmt) ∧
        claimsBindStmt rootClaimsBytes rootStmt

section L3Run

variable {sha256 : List UInt8 → List UInt8} {manifest : StageManifest}
  {stmtPolicy : StatementPolicy} {rootClaimsBytes : List UInt8}
  {finalCfg : _root_.MultiStark.Final.Configuration} {finalHeaders : List NarrowClaimHeader}
  {bp : BilinearPairing} {vk : AiurScsVerifyingKey bp sha256}
  {packedCodec : Bn254PackedAccCodec bp} {stmtLow stmtHigh : Nat}
  {wrapSrc : Generic.Source GLF} {wrapEntries : List String}
  {glSrc : Generic.Source BN254Fr} {glEntries : List String}
  {narrowSrc : Generic.Source BN254Fr} {narrowEntries : List String}
  {finalSrc : Generic.Source BN254Fr} {finalEntries : List String}
  {sem : _root_.Aggr.AggrSemantics Address Address Ix.DynamicLink.EvalAssumption Address K
    Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry}
  {batchClaim : Nat → _root_.Aggr.ValidatorMode Address → (Address → Prop) → (Address → Prop) →
    (Address → Prop) → (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
  {claimsBindStmt : List UInt8 →
    _root_.Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address K
      Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry → Prop}

/-- A Stage 4 (`CompressFinalNarrow`) execution on `(stmtLow, stmtHigh)` whose returned value is
the tuple of outer output wires `outWords`, together with the values `ch.FinalExecRel` assigns to
it. -/
structure L3LoweredStarkFinalRunBN254
    (ch : L3LoweredStarkChainBN254 sha256 manifest stmtPolicy rootClaimsBytes
      finalCfg finalHeaders bp vk packedCodec stmtLow stmtHigh
      wrapSrc wrapEntries glSrc glEntries narrowSrc narrowEntries finalSrc finalEntries
      sem batchClaim claimsBindStmt)
    (outWords : List BN254Fr) where
  value : SourceValue BN254Fr
  heap : Heap BN254Fr
  policy : PackedPolicy
  w₂ : BN254Fr
  prevAcc : bp.G1 × bp.G1
  cur₂ : bp.G1 × bp.G1
  prevAccWords : List BN254Fr
  eval : EvalFn finalSrc.world compressFinalNarrowEntry
    (compressFinalArgs BN254Fr stmtLow stmtHigh) [] value heap
  rel : ch.FinalExecRel stmtLow stmtHigh value heap policy w₂ prevAcc cur₂ prevAccWords
  value_eq : value = .tuple (outWords.map Aiur.Value.field)

/-- A Stage 3 (`CompressNarrowFixed`) execution on `(policyDigest, 1, glStmtWords)` whose
returned value is the tuple `accWords` (the packed accumulator Stage 4 consumed), together with
the values `ch.NarrowExecRel` assigns to it. -/
structure L3LoweredStarkNarrowRunBN254
    (ch : L3LoweredStarkChainBN254 sha256 manifest stmtPolicy rootClaimsBytes
      finalCfg finalHeaders bp vk packedCodec stmtLow stmtHigh
      wrapSrc wrapEntries glSrc glEntries narrowSrc narrowEntries finalSrc finalEntries
      sem batchClaim claimsBindStmt)
    (accWords : List BN254Fr) where
  value : SourceValue BN254Fr
  heap : Heap BN254Fr
  policy : PackedPolicy
  w₁ : BN254Fr
  cur₁ : bp.G1 × bp.G1
  eval : EvalFn narrowSrc.world compressNarrowFixedEntry
    (compressNarrowArgs BN254Fr finalCfg.policyDigest 1
      (stmtPolicy.terminalStatementWords manifest.rootKeyPin rootClaimsBytes)) [] value heap
  rel : ch.NarrowExecRel finalCfg.policyDigest
    (stmtPolicy.terminalStatementWords manifest.rootKeyPin rootClaimsBytes)
    value heap policy w₁ cur₁
  value_eq : value = .tuple (accWords.map Aiur.Value.field)

/-- A Stage 2 (`CompressGL`) execution on `glStmtWords`, together with the inner key/claims
bytes `ch.GlExecRel` assigns to it. -/
structure L3LoweredStarkGlRunBN254
    (ch : L3LoweredStarkChainBN254 sha256 manifest stmtPolicy rootClaimsBytes
      finalCfg finalHeaders bp vk packedCodec stmtLow stmtHigh
      wrapSrc wrapEntries glSrc glEntries narrowSrc narrowEntries finalSrc finalEntries
      sem batchClaim claimsBindStmt) where
  value : SourceValue BN254Fr
  heap : Heap BN254Fr
  innerKeyBytes : List UInt8
  innerClaimsBytes : List UInt8
  eval : EvalFn glSrc.world MultiStark.CompressGL.entry
    (compressGLArgs BN254Fr (stmtPolicy.terminalStatementWords manifest.rootKeyPin rootClaimsBytes))
    [] value heap
  rel : ch.GlExecRel (stmtPolicy.terminalStatementWords manifest.rootKeyPin rootClaimsBytes)
    value heap innerKeyBytes innerClaimsBytes

/-- A Stage 1 (`CompressWrap`) execution on the root statement words, together with the root
key/claims bytes `ch.WrapExecRel` assigns to it. -/
structure L3LoweredStarkWrapRunBN254
    (ch : L3LoweredStarkChainBN254 sha256 manifest stmtPolicy rootClaimsBytes
      finalCfg finalHeaders bp vk packedCodec stmtLow stmtHigh
      wrapSrc wrapEntries glSrc glEntries narrowSrc narrowEntries finalSrc finalEntries
      sem batchClaim claimsBindStmt) where
  value : SourceValue GLF
  heap : Heap GLF
  keyBytes : List UInt8
  claimsBytes : List UInt8
  eval : EvalFn wrapSrc.world compressWrapEntry
    (compressWrapArgs (rootStatementWords manifest.rootKeyPin rootClaimsBytes)) [] value heap
  rel : ch.WrapExecRel (rootStatementWords manifest.rootKeyPin rootClaimsBytes)
    value heap keyBytes claimsBytes

/-- **One run of the lowered-STARK L3 BN254 chain behind an accepted outer witness `acc`:** the
stage executions extracted from `acc` through the bridges of `ch`, each present once the checks
it depends on have passed:
- `final`: the Stage 4 execution whose output is `acc`'s output wires (when the proven SCS and
  pairing files are the pinned ones);
- `narrow`: the Stage 3 execution whose output is the accumulator Stage 4 consumed (when `cur₂`
  passes the pairing check);
- `gl`: a Stage 2 execution (when `cur₁` passes the pairing check);
- `wrap`: in two-layer mode, a Stage 1 execution (when Stage 2's inner key and claims are the
  wrap policy's).
`L3LoweredStarkRunBN254.nonempty` shows every accepted `acc` has a run. -/
structure L3LoweredStarkRunBN254
    (acc : AiurScsOuterAccepted vk stmtLow stmtHigh)
    (ch : L3LoweredStarkChainBN254 sha256 manifest stmtPolicy rootClaimsBytes
      finalCfg finalHeaders bp vk packedCodec stmtLow stmtHigh
      wrapSrc wrapEntries glSrc glEntries narrowSrc narrowEntries finalSrc finalEntries
      sem batchClaim claimsBindStmt) where
  final : acc.provenScsBytes = vk.scsBytes → acc.provenPairingBytes = vk.pairingBytes →
    L3LoweredStarkFinalRunBN254 ch (vk.expectedSpec.outputWires.map acc.wireAssignment)
  narrow : ∀ hScs hPair,
    bn254DeferredVal bp vk.expectedSpec.anchors (final hScs hPair).cur₂ = 1 →
    L3LoweredStarkNarrowRunBN254 ch (final hScs hPair).prevAccWords
  gl : ∀ hScs hPair hCur₂,
    bn254DeferredVal bp vk.expectedSpec.anchors (narrow hScs hPair hCur₂).cur₁ = 1 →
    L3LoweredStarkGlRunBN254 ch
  wrap : ∀ wp : WrapPolicySpec, stmtPolicy = .twoLayerWrap wp → ∀ hScs hPair hCur₂ hCur₁,
    Blake3.Pure.digest (gl hScs hPair hCur₂ hCur₁).innerKeyBytes = wp.wrapKeyDigest →
    (gl hScs hPair hCur₂ hCur₁).innerClaimsBytes =
      wp.claimsBytes (rootStatementWords manifest.rootKeyPin rootClaimsBytes) →
    L3LoweredStarkWrapRunBN254 ch

/-- Every accepted outer witness has a run: the stage bridges and semantic contracts of `ch`
produce each stage execution once the checks it depends on have passed. -/
theorem L3LoweredStarkRunBN254.nonempty
    (acc : AiurScsOuterAccepted vk stmtLow stmtHigh)
    (ch : L3LoweredStarkChainBN254 sha256 manifest stmtPolicy rootClaimsBytes
      finalCfg finalHeaders bp vk packedCodec stmtLow stmtHigh
      wrapSrc wrapEntries glSrc glEntries narrowSrc narrowEntries finalSrc finalEntries
      sem batchClaim claimsBindStmt) :
    Nonempty (L3LoweredStarkRunBN254 acc ch) := by
  have hCfgValid := validateFinalNarrowConfig_ok_spec ch.finalCfg_validated
  have hPolCanon : CanonicalU32Digest8 finalCfg.policyDigest :=
    ⟨hCfgValid.policyDigest_len, hCfgValid.policyDigest_u32⟩
  have hGlCanon : CanonicalU32Digest8
      (stmtPolicy.terminalStatementWords manifest.rootKeyPin rootClaimsBytes) :=
    canonicalU32Digest8_terminalStatementWords stmtPolicy manifest.rootKeyPin rootClaimsBytes
  have hRootCanon : CanonicalU32Digest8 (rootStatementWords manifest.rootKeyPin rootClaimsBytes) :=
    canonicalU32Digest8_rootStatementWords manifest.rootKeyPin rootClaimsBytes
  have hUnpack : unpackLimbsToU32Words stmtLow stmtHigh =
      stmtPolicy.terminalStatementWords manifest.rootKeyPin rootClaimsBytes := by
    have hLow : stmtLow = (stmtPolicy.terminalLimbs manifest.rootKeyPin rootClaimsBytes).1 :=
      congrArg Prod.fst ch.public_statement_eq
    have hHigh : stmtHigh = (stmtPolicy.terminalLimbs manifest.rootKeyPin rootClaimsBytes).2 :=
      congrArg Prod.snd ch.public_statement_eq
    rw [hLow, hHigh, stmtPolicy.unpack_terminalLimbs]
  have hFinal : acc.provenScsBytes = vk.scsBytes → acc.provenPairingBytes = vk.pairingBytes →
      Nonempty (L3LoweredStarkFinalRunBN254 ch
        (vk.expectedSpec.outputWires.map acc.wireAssignment)) := by
    intro hScs hPair
    obtain ⟨w₄, hRes₄⟩ :=
      ch.outerToStage4 acc.wireAssignment acc.commitOracle (acc.scsSat hScs hPair)
    obtain ⟨_, value₄, heap₄, hEval₄, hRep₄⟩ :=
      w₄.eval_sound bn254_smallCast_63 depth_characteristic_bn254
    rw [hRes₄] at hRep₄
    obtain ⟨finalPolicy, w₂, prevAcc, cur₂, prevAccWords, hRel₄⟩ :=
      ch.finalSemantic stmtLow stmtHigh value₄ heap₄ acc.stmtLow_lt acc.stmtHigh_lt hEval₄
    exact ⟨⟨value₄, heap₄, finalPolicy, w₂, prevAcc, cur₂, prevAccWords, hEval₄, hRel₄,
      DepthBridge.represents_field_tuple hRep₄⟩⟩
  have hNarrow : ∀ f : L3LoweredStarkFinalRunBN254 ch
        (vk.expectedSpec.outputWires.map acc.wireAssignment),
      bn254DeferredVal bp vk.expectedSpec.anchors f.cur₂ = 1 →
      Nonempty (L3LoweredStarkNarrowRunBN254 ch f.prevAccWords) := by
    intro f hCur
    obtain ⟨w₃, hRes₃⟩ := ch.stage4ToStage3 stmtLow stmtHigh f.value f.heap f.policy f.w₂
      f.prevAcc f.cur₂ f.prevAccWords acc.stmtLow_lt acc.stmtHigh_lt f.eval f.rel hCur
    obtain ⟨_, value₃, heap₃, hEval₃, hRep₃⟩ :=
      w₃.eval_sound bn254_smallCast_63 depth_characteristic_bn254
    rw [hUnpack] at hEval₃
    rw [hRes₃] at hRep₃
    obtain ⟨narrowPolicy, w₁, cur₁, hRel₃⟩ :=
      ch.narrowSemantic finalCfg.policyDigest _ value₃ heap₃ hPolCanon hGlCanon hEval₃
    exact ⟨⟨value₃, heap₃, narrowPolicy, w₁, cur₁, hEval₃, hRel₃,
      DepthBridge.represents_field_tuple hRep₃⟩⟩
  have hGl : ∀ {accWords : List BN254Fr} (n : L3LoweredStarkNarrowRunBN254 ch accWords),
      bn254DeferredVal bp vk.expectedSpec.anchors n.cur₁ = 1 →
      Nonempty (L3LoweredStarkGlRunBN254 ch) := by
    intro _ n hCur
    obtain ⟨w₂Stage⟩ :=
      ch.stage3ToStage2 _ n.value n.heap n.policy n.w₁ n.cur₁ hGlCanon n.eval n.rel hCur
    obtain ⟨_, value₂, heap₂, hEval₂, _⟩ :=
      w₂Stage.eval_sound bn254_smallCast_63 depth_characteristic_bn254
    obtain ⟨innerKeyBytes, innerClaimsBytes, hRel₂⟩ :=
      ch.glSemantic _ value₂ heap₂ hGlCanon hEval₂
    exact ⟨⟨value₂, heap₂, innerKeyBytes, innerClaimsBytes, hEval₂, hRel₂⟩⟩
  have hWrap : ∀ wp : WrapPolicySpec, stmtPolicy = .twoLayerWrap wp →
      ∀ g : L3LoweredStarkGlRunBN254 ch,
      Blake3.Pure.digest g.innerKeyBytes = wp.wrapKeyDigest →
      g.innerClaimsBytes = wp.claimsBytes (rootStatementWords manifest.rootKeyPin rootClaimsBytes) →
      Nonempty (L3LoweredStarkWrapRunBN254 ch) := by
    intro wp hwp g hKey hClaims
    subst hwp
    obtain ⟨_, hGlAcc⟩ := ch.glExecRel_spec _ g.value g.heap g.innerKeyBytes g.innerClaimsBytes
      hGlCanon g.eval g.rel
    rw [hClaims] at hGlAcc
    obtain ⟨w₁Stage⟩ := ch.stage2ToStage1 g.innerKeyBytes _ hRootCanon hKey hGlAcc
    obtain ⟨_, value₁, heap₁, hEval₁, _⟩ :=
      w₁Stage.eval_sound goldilocks_smallCast_63 depth_characteristic_goldilocks
    obtain ⟨rootKeyBytes', rootClaimsBytes', hRel₁⟩ :=
      ch.wrapSemantic _ value₁ heap₁ hRootCanon hEval₁
    exact ⟨⟨value₁, heap₁, rootKeyBytes', rootClaimsBytes', hEval₁, hRel₁⟩⟩
  exact ⟨{ final := fun hScs hPair => Classical.choice (hFinal hScs hPair)
           narrow := fun _ _ hCur => Classical.choice (hNarrow _ hCur)
           gl := fun _ _ _ hCur => Classical.choice (hGl _ hCur)
           wrap := fun wp hwp _ _ _ _ hKey hClaims => Classical.choice (hWrap wp hwp _ hKey hClaims) }⟩

/-- **Run-indexed cryptographic escape predicate** for `L3LoweredStarkChainBN254`: every
disjunct is a collision or a challenge hit on values of the run `run`:
1. SHA-256 collision between the proven SCS file bytes and the pinned SCS bytes;
2. SHA-256 collision between the proven pairing configuration bytes and the pinned bytes;
3. BLAKE3 collision between the run's Stage 4 `"IXAUKG01"` policy and `manifest.policy`;
4. BLAKE3 collision between the run's Stage 3 `"IXAUKG01"` policy and `manifest.policy`;
5. the run's Stage 2 inner key/claims bytes collide with the expected statement
   (`glStatementCollision`);
6. in two-layer mode, the run's Stage 1 root key/claims bytes collide with the root statement
   (`rootStatementCollision`);
7. the run's Stage 4 fold challenge `w₂` satisfied the folded pairing check while landing in an
   algebraic bad set of size `≤ 1` out of `bn254FrModulus`. -/
def L3LoweredStarkEscapeBN254
    {acc : AiurScsOuterAccepted vk stmtLow stmtHigh}
    {ch : L3LoweredStarkChainBN254 sha256 manifest stmtPolicy rootClaimsBytes
      finalCfg finalHeaders bp vk packedCodec stmtLow stmtHigh
      wrapSrc wrapEntries glSrc glEntries narrowSrc narrowEntries finalSrc finalEntries
      sem batchClaim claimsBindStmt}
    (run : L3LoweredStarkRunBN254 acc ch) : Prop :=
  Sha256Collision sha256 acc.provenScsBytes vk.scsBytes ∨
  Sha256Collision sha256 acc.provenPairingBytes vk.pairingBytes ∨
  (∃ hScs hPair, Blake3Collision (run.final hScs hPair).policy.encode manifest.policy.encode) ∨
  (∃ hScs hPair hCur₂,
    Blake3Collision (run.narrow hScs hPair hCur₂).policy.encode manifest.policy.encode) ∨
  (∃ hScs hPair hCur₂ hCur₁,
    glStatementCollision stmtPolicy manifest.rootKeyPin rootClaimsBytes
      (run.gl hScs hPair hCur₂ hCur₁).innerKeyBytes
      (run.gl hScs hPair hCur₂ hCur₁).innerClaimsBytes) ∨
  (∃ wp hwp hScs hPair hCur₂ hCur₁ hKey hClaims,
    rootStatementCollision manifest.rootKeyPin rootClaimsBytes
      (run.wrap wp hwp hScs hPair hCur₂ hCur₁ hKey hClaims).keyBytes
      (run.wrap wp hwp hScs hPair hCur₂ hCur₁ hKey hClaims).claimsBytes) ∨
  (∃ hScs hPair,
    bn254DeferredVal bp vk.expectedSpec.anchors
      (bn254FoldStep bp (run.final hScs hPair).w₂ (run.final hScs hPair).prevAcc
        (run.final hScs hPair).cur₂) = 1 ∧
    (Finset.univ.filter fun w' : BN254Fr =>
      bn254DeferredVal bp vk.expectedSpec.anchors
        (bn254FoldStep bp w' (run.final hScs hPair).prevAcc (run.final hScs hPair).cur₂) = 1).card
      ≤ 1)

end L3Run

/-- **Unified Lowered-STARK Multi-Stage BN254 Soundness (`l3_loweredStark_chain_sound_bn254`):**
Every stage's soundness is discharged directly from `LoweredStarkStageWitness.eval_sound`
(`LoweredSystemSatisfied` + `checkDepthPlan` + `checkChipEnables`), proving `rom.Valid` at every
stage, `prevAcc = bn254FoldStep bp w₁ (0, 0) cur₁`, individual pairing checks `= 1`,
`StatementPolicy` binding, and `RootAggrCertified`.

The conclusion holds for every run `run` of the chain behind `acc` (`L3LoweredStarkRunBN254`,
which exists by `L3LoweredStarkRunBN254.nonempty`): either an escape event occurred on that run's
values (`L3LoweredStarkEscapeBN254 run`), or the soundness conclusion holds.

**Superseded.** The hypothesis `L3LoweredStarkChainBN254` contains fields stating that every
accepted proof has a witness; those hypotheses are false for any computationally sound but not
perfectly knowledge-sound system, which every deployed stage argument is. The theorem is kept
as a statement about the toy models of Section 5 only. The soundness statement of the chain is
`RunChain.l3_run_chain_sound_bn254`. -/
theorem l3_loweredStark_chain_sound_bn254
    {sha256 : List UInt8 → List UInt8} {manifest : StageManifest} {stmtPolicy : StatementPolicy}
    {rootClaimsBytes : List UInt8} {finalCfg : _root_.MultiStark.Final.Configuration}
    {finalHeaders : List NarrowClaimHeader} {bp : BilinearPairing}
    {vk : AiurScsVerifyingKey bp sha256} {packedCodec : Bn254PackedAccCodec bp}
    {stmtLow stmtHigh : Nat}
    {wrapSrc : Generic.Source GLF} {wrapEntries : List String}
    {glSrc : Generic.Source BN254Fr} {glEntries : List String}
    {narrowSrc : Generic.Source BN254Fr} {narrowEntries : List String}
    {finalSrc : Generic.Source BN254Fr} {finalEntries : List String}
    {sem : _root_.Aggr.AggrSemantics Address Address Ix.DynamicLink.EvalAssumption Address K
      Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {claimsBindStmt : List UInt8 →
      _root_.Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address K
        Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry → Prop}
    (acc : AiurScsOuterAccepted vk stmtLow stmtHigh)
    (ch : L3LoweredStarkChainBN254 sha256 manifest stmtPolicy rootClaimsBytes
      finalCfg finalHeaders bp vk packedCodec stmtLow stmtHigh
      wrapSrc wrapEntries glSrc glEntries narrowSrc narrowEntries finalSrc finalEntries
      sem batchClaim claimsBindStmt)
    (run : L3LoweredStarkRunBN254 acc ch) :
    L3LoweredStarkEscapeBN254 run ∨
      (FinalNarrowConfigValid finalCfg finalHeaders ∧
       manifest.glKeyAnchors = manifest.outerPairingAnchors ∧
       manifest.narrowKeyAnchors = manifest.outerPairingAnchors ∧
       manifest.finalAnchors = manifest.outerPairingAnchors ∧
       ∃ value₄ heap₄ finalPolicy w₂ prevAcc cur₂ prevAccWords,
         EvalFn finalSrc.world compressFinalNarrowEntry (compressFinalArgs BN254Fr stmtLow stmtHigh) [] value₄ heap₄ ∧
         ch.FinalExecRel stmtLow stmtHigh value₄ heap₄ finalPolicy w₂ prevAcc cur₂ prevAccWords ∧
         finalPolicy = manifest.policy ∧
         bn254DeferredVal bp vk.expectedSpec.anchors cur₂ = 1 ∧
         bn254DeferredVal bp vk.expectedSpec.anchors prevAcc = 1 ∧
         ∃ value₃ heap₃ narrowPolicy w₁ cur₁,
           EvalFn narrowSrc.world compressNarrowFixedEntry
             (compressNarrowArgs BN254Fr finalCfg.policyDigest 1
               (stmtPolicy.terminalStatementWords manifest.rootKeyPin rootClaimsBytes)) [] value₃ heap₃ ∧
           ch.NarrowExecRel finalCfg.policyDigest
             (stmtPolicy.terminalStatementWords manifest.rootKeyPin rootClaimsBytes)
             value₃ heap₃ narrowPolicy w₁ cur₁ ∧
           narrowPolicy = manifest.policy ∧
           prevAcc = bn254FoldStep bp w₁ (0, 0) cur₁ ∧
           bn254DeferredVal bp vk.expectedSpec.anchors cur₁ = 1 ∧
           (∃ value₂ heap₂,
             EvalFn glSrc.world MultiStark.CompressGL.entry
               (compressGLArgs BN254Fr
                 (stmtPolicy.terminalStatementWords manifest.rootKeyPin rootClaimsBytes)) [] value₂ heap₂) ∧
           (match stmtPolicy with
            | .twoLayerWrap _ =>
              ∃ value₁ heap₁,
                EvalFn wrapSrc.world compressWrapEntry
                  (compressWrapArgs (rootStatementWords manifest.rootKeyPin rootClaimsBytes)) [] value₁ heap₁
            | .singleLayerDirect => True) ∧
           ∃ (rootKeyBytes : List UInt8)
             (rootStmt : _root_.Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address K
               Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry)
             (t : AcceptedAggrTree sem batchClaim rootStmt),
             RootAggrCertified manifest.rootKeyPin rootKeyBytes rootClaimsBytes claimsBindStmt
               rootStmt t) := by
  rcases aiur_scs_outer_sound acc with hColScs | hColPair | ⟨_, _, _, d0, d1, hDecOuter, hPairOuter⟩
  · exact Or.inl (Or.inl hColScs)
  · exact Or.inl (Or.inr (Or.inl hColPair))
  by_cases hScs : acc.provenScsBytes = vk.scsBytes
  swap
  · exact Or.inl (Or.inl ⟨hScs, acc.provenScs_pin.trans vk.scs_pin_ok.symm⟩)
  by_cases hPair : acc.provenPairingBytes = vk.pairingBytes
  swap
  · exact Or.inl (Or.inr (Or.inl ⟨hPair, acc.provenPairing_pin.trans vk.pairing_pin_ok.symm⟩))
  have hCfgValid := validateFinalNarrowConfig_ok_spec ch.finalCfg_validated
  have hChain := manifestPinned_chain_integrity ch.manifest_pinned
  rcases hf : run.final hScs hPair with
    ⟨value₄, heap₄, finalPolicy, w₂, prevAcc, cur₂, prevAccWords, hEval₄, hRel₄, hVal₄⟩
  have hDecVal₄ : decodeFinalSourceValue vk.expectedSpec.affineCodec value₄ = some (d0, d1) := by
    rw [hVal₄, decodeFinalSourceValue_fieldTuple, hDecOuter]
  obtain ⟨hPolWf₄, hPolDig₄, _, _, hDecPrev, hDecFold₄⟩ :=
    ch.finalExecRel_spec stmtLow stmtHigh value₄ heap₄ finalPolicy w₂ prevAcc cur₂ prevAccWords
      acc.stmtLow_lt acc.stmtHigh_lt hEval₄ hRel₄
  have hPolWordsEq₄ : packBytes32ToU32Words finalPolicy.digest.toList =
      packBytes32ToU32Words manifest.policy.digest.toList := by
    rw [← hPolDig₄, ch.finalCfg_matches_manifest.1, ch.manifest_pinned.final_binds_policy]
  have hPolDigEq₄ : finalPolicy.digest = manifest.policy.digest :=
    vector32_eq_of_list_eq (packBytes32ToU32Words_injective (by simp) (by simp) hPolWordsEq₄)
  rcases packedPolicy_digest_binds_or_collision hPolWf₄ ch.manifest_pinned.policy_wf hPolDigEq₄ with
    hColPol₄ | hPolEq₄
  · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨hScs, hPair, by rw [hf]; exact hColPol₄⟩)))
  have hPairEq : (d0, d1) = bn254FoldStep bp w₂ prevAcc cur₂ :=
    Option.some.inj (hDecVal₄.symm.trans hDecFold₄)
  have hFoldOne : bn254DeferredVal bp vk.expectedSpec.anchors (bn254FoldStep bp w₂ prevAcc cur₂) = 1 :=
    hPairEq ▸ hPairOuter
  rcases bn254_foldStep_sound bp vk.expectedSpec.anchors w₂ prevAcc cur₂ hFoldOne with
    ⟨hCur2One, hPrevOne⟩ | hBadW2
  · set glStmtWords := stmtPolicy.terminalStatementWords manifest.rootKeyPin rootClaimsBytes
    have hPolCanon : CanonicalU32Digest8 finalCfg.policyDigest :=
      ⟨hCfgValid.policyDigest_len, hCfgValid.policyDigest_u32⟩
    have hGlCanon : CanonicalU32Digest8 glStmtWords :=
      canonicalU32Digest8_terminalStatementWords stmtPolicy manifest.rootKeyPin rootClaimsBytes
    have hCur2' : bn254DeferredVal bp vk.expectedSpec.anchors (run.final hScs hPair).cur₂ = 1 := by
      rw [hf]; exact hCur2One
    rcases hn : run.narrow hScs hPair hCur2' with
      ⟨value₃, heap₃, narrowPolicy, w₁, cur₁, hEval₃, hRel₃, hVal₃⟩
    simp only [hf] at hVal₃
    have hDecVal₃ : decodeNarrowSourceValue packedCodec value₃ = some prevAcc := by
      rw [hVal₃, decodeNarrowSourceValue_fieldTuple, hDecPrev]
    obtain ⟨hPolWf₃, hPolDig₃, _, _, hDecFold₃⟩ :=
      ch.narrowExecRel_spec finalCfg.policyDigest glStmtWords value₃ heap₃ narrowPolicy w₁ cur₁
        hPolCanon hGlCanon hEval₃ hRel₃
    have hPolWordsEq₃ : packBytes32ToU32Words narrowPolicy.digest.toList =
        packBytes32ToU32Words manifest.policy.digest.toList := by
      rw [← hPolDig₃, ch.finalCfg_matches_manifest.1, ch.manifest_pinned.final_binds_policy]
    have hPolDigEq₃ : narrowPolicy.digest = manifest.policy.digest :=
      vector32_eq_of_list_eq (packBytes32ToU32Words_injective (by simp) (by simp) hPolWordsEq₃)
    rcases packedPolicy_digest_binds_or_collision hPolWf₃ ch.manifest_pinned.policy_wf hPolDigEq₃ with
      hColPol₃ | hPolEq₃
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hScs, hPair, hCur2', by rw [hn]; exact hColPol₃⟩))))
    have hPrevEqAcc1 : prevAcc = bn254FoldStep bp w₁ (0, 0) cur₁ :=
      Option.some.inj (hDecVal₃.symm.trans hDecFold₃)
    have hCur1One : bn254DeferredVal bp vk.expectedSpec.anchors cur₁ = 1 := by
      have h1 := hPrevOne
      rw [hPrevEqAcc1, bn254DeferredVal_foldStep, bn254DeferredVal_zero, one_pow, mul_one] at h1
      exact h1
    have hCur1' : bn254DeferredVal bp vk.expectedSpec.anchors
        (run.narrow hScs hPair hCur2').cur₁ = 1 := by
      rw [hn]; exact hCur1One
    rcases hg : run.gl hScs hPair hCur2' hCur1' with
      ⟨value₂, heap₂, innerKeyBytes, innerClaimsBytes, hEval₂, hRel₂⟩
    obtain ⟨hGlStmtEq, hGlAcc⟩ :=
      ch.glExecRel_spec glStmtWords value₂ heap₂ innerKeyBytes innerClaimsBytes hGlCanon hEval₂ hRel₂
    have hFinish :
        ∀ (rootKeyBytes : List UInt8),
          Blake3.Pure.digest rootKeyBytes = manifest.rootKeyPin →
          ch.RootFriAccepted rootKeyBytes rootClaimsBytes →
          ∃ (rootKeyBytes' : List UInt8)
            (rootStmt : _root_.Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address K
              Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry)
            (t : AcceptedAggrTree sem batchClaim rootStmt),
            RootAggrCertified manifest.rootKeyPin rootKeyBytes' rootClaimsBytes claimsBindStmt
              rootStmt t := by
      intro rootKeyBytes hRkPin hRkAcc
      obtain ⟨rootStmt, ⟨t⟩, hBind⟩ := ch.rootFriToAggr rootKeyBytes hRkPin hRkAcc
      exact ⟨rootKeyBytes, rootStmt, t,
        ⟨hRkPin, hBind,
          _root_.Aggr.aggrDerivation19_invariant (acceptedAggrTree_refines_derivation19 t)⟩⟩
    cases stmtPolicy with
    | singleLayerDirect =>
      simp only [glStmtWords, StatementPolicy.terminalStatementWords,
        StatementPolicy.glStatementWords, rootStatementWords] at hGlStmtEq
      have hDig := vector32_eq_of_list_eq (packBytes32ToU32Words_injective (by simp) (by simp) hGlStmtEq.symm)
      rcases compressWrap_statement_binds_root_or_collision (by simp) (by simp) hDig with
        hColPre | ⟨hKeyList, hClDigList⟩
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hScs, hPair, hCur2', hCur1', by rw [hg]; exact Or.inl hColPre⟩)))))
      · have hRkPin : Blake3.Pure.digest innerKeyBytes = manifest.rootKeyPin :=
          vector32_eq_of_list_eq hKeyList
        have hClDig : Blake3.Pure.digest innerClaimsBytes = Blake3.Pure.digest rootClaimsBytes :=
          vector32_eq_of_list_eq hClDigList
        by_cases hClEq : innerClaimsBytes = rootClaimsBytes
        · rw [hClEq] at hGlAcc
          exact Or.inr ⟨hCfgValid, hChain.1, hChain.2.1, hChain.2.2.1,
            value₄, heap₄, finalPolicy, w₂, prevAcc, cur₂, prevAccWords,
            hEval₄, hRel₄, hPolEq₄, hCur2One, hPrevOne,
            value₃, heap₃, narrowPolicy, w₁, cur₁,
            hEval₃, hRel₃, hPolEq₃, hPrevEqAcc1, hCur1One,
            ⟨value₂, heap₂, hEval₂⟩, trivial, hFinish innerKeyBytes hRkPin hGlAcc⟩
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨hScs, hPair, hCur2', hCur1', by rw [hg]; exact Or.inr ⟨hClEq, hClDig⟩⟩)))))
    | twoLayerWrap wp =>
      set rootWords := rootStatementWords manifest.rootKeyPin rootClaimsBytes
      simp only [glStmtWords, StatementPolicy.terminalStatementWords,
        StatementPolicy.glStatementWords, WrapPolicySpec.glStatementWords] at hGlStmtEq
      have hOuterDig := vector32_eq_of_list_eq (packBytes32ToU32Words_injective (by simp) (by simp) hGlStmtEq.symm)
      rcases compressWrap_statement_binds_root_or_collision (by simp) (by simp) hOuterDig with
        hColOuter | ⟨hWkList, hWcDigList⟩
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hScs, hPair, hCur2', hCur1', by rw [hg]; exact Or.inl hColOuter⟩)))))
      · have hWkPin : Blake3.Pure.digest innerKeyBytes = wp.wrapKeyDigest :=
          vector32_eq_of_list_eq hWkList
        have hWcDig : Blake3.Pure.digest innerClaimsBytes = Blake3.Pure.digest (wp.claimsBytes rootWords) :=
          vector32_eq_of_list_eq hWcDigList
        by_cases hWcEq : innerClaimsBytes = wp.claimsBytes rootWords
        · rw [hWcEq] at hGlAcc
          have hKey' : Blake3.Pure.digest (run.gl hScs hPair hCur2' hCur1').innerKeyBytes =
              wp.wrapKeyDigest := by
            rw [hg]; exact hWkPin
          have hClaims' : (run.gl hScs hPair hCur2' hCur1').innerClaimsBytes =
              wp.claimsBytes rootWords := by
            rw [hg]; exact hWcEq
          rcases hw : run.wrap wp rfl hScs hPair hCur2' hCur1' hKey' hClaims' with
            ⟨value₁, heap₁, rootKeyBytes', rootClaimsBytes', hEval₁, hRel₁⟩
          have hRootCanon : CanonicalU32Digest8 rootWords :=
            canonicalU32Digest8_rootStatementWords manifest.rootKeyPin rootClaimsBytes
          obtain ⟨hWrapStmtEq, hRootAcc⟩ :=
            ch.wrapExecRel_spec rootWords value₁ heap₁ rootKeyBytes' rootClaimsBytes' hRootCanon hEval₁ hRel₁
          simp only [rootWords, rootStatementWords] at hWrapStmtEq
          have hInnerDig := vector32_eq_of_list_eq (packBytes32ToU32Words_injective (by simp) (by simp) hWrapStmtEq.symm)
          rcases compressWrap_statement_binds_root_or_collision (by simp) (by simp) hInnerDig with
            hColInner | ⟨hRkList, hRcDigList⟩
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨wp, rfl, hScs, hPair, hCur2', hCur1', hKey', hClaims',
                by rw [hw]; exact Or.inl hColInner⟩))))))
          · have hRkPin : Blake3.Pure.digest rootKeyBytes' = manifest.rootKeyPin :=
              vector32_eq_of_list_eq hRkList
            have hRcDig : Blake3.Pure.digest rootClaimsBytes' = Blake3.Pure.digest rootClaimsBytes :=
              vector32_eq_of_list_eq hRcDigList
            by_cases hRcEq : rootClaimsBytes' = rootClaimsBytes
            · rw [hRcEq] at hRootAcc
              exact Or.inr ⟨hCfgValid, hChain.1, hChain.2.1, hChain.2.2.1,
                value₄, heap₄, finalPolicy, w₂, prevAcc, cur₂, prevAccWords,
                hEval₄, hRel₄, hPolEq₄, hCur2One, hPrevOne,
                value₃, heap₃, narrowPolicy, w₁, cur₁,
                hEval₃, hRel₃, hPolEq₃, hPrevEqAcc1, hCur1One,
                ⟨value₂, heap₂, hEval₂⟩, ⟨value₁, heap₁, hEval₁⟩,
                hFinish rootKeyBytes' hRkPin hRootAcc⟩
            · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨wp, rfl, hScs, hPair, hCur2', hCur1', hKey', hClaims',
                  by rw [hw]; exact Or.inr ⟨hRcEq, hRcDig⟩⟩))))))
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨hScs, hPair, hCur2', hCur1', by rw [hg]; exact Or.inr ⟨hWcEq, hWcDig⟩⟩)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hScs, hPair, by rw [hf]; exact hBadW2⟩))))))

/-- Escape-freeness on honest non-colliding runs of `L3LoweredStarkChainBN254`: when the proven
SCS/pairing files are the pinned ones, executed stage policies equal `manifest.policy`, executed
inner keys/claims agree with the public statement, and Stage 4's deferred operands pass honestly
(or fail the folded check), no run `run` satisfies `L3LoweredStarkEscapeBN254 run`. -/
theorem l3LoweredStarkEscapeBN254_false_on_honest
    {sha256 : List UInt8 → List UInt8} {manifest : StageManifest} {stmtPolicy : StatementPolicy}
    {rootClaimsBytes : List UInt8} {finalCfg : _root_.MultiStark.Final.Configuration}
    {finalHeaders : List NarrowClaimHeader} {bp : BilinearPairing}
    {vk : AiurScsVerifyingKey bp sha256} {packedCodec : Bn254PackedAccCodec bp}
    {stmtLow stmtHigh : Nat}
    {wrapSrc : Generic.Source GLF} {wrapEntries : List String}
    {glSrc : Generic.Source BN254Fr} {glEntries : List String}
    {narrowSrc : Generic.Source BN254Fr} {narrowEntries : List String}
    {finalSrc : Generic.Source BN254Fr} {finalEntries : List String}
    {sem : _root_.Aggr.AggrSemantics Address Address Ix.DynamicLink.EvalAssumption Address K
      Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {claimsBindStmt : List UInt8 →
      _root_.Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address K
        Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry → Prop}
    (acc : AiurScsOuterAccepted vk stmtLow stmtHigh)
    (ch : L3LoweredStarkChainBN254 sha256 manifest stmtPolicy rootClaimsBytes
      finalCfg finalHeaders bp vk packedCodec stmtLow stmtHigh
      wrapSrc wrapEntries glSrc glEntries narrowSrc narrowEntries finalSrc finalEntries
      sem batchClaim claimsBindStmt)
    (hScs : acc.provenScsBytes = vk.scsBytes)
    (hPair : acc.provenPairingBytes = vk.pairingBytes)
    (hFinalHonest : ∀ value₄ heap₄ finalPolicy w₂ prevAcc cur₂ prevAccWords,
      EvalFn finalSrc.world compressFinalNarrowEntry (compressFinalArgs BN254Fr stmtLow stmtHigh) [] value₄ heap₄ →
      ch.FinalExecRel stmtLow stmtHigh value₄ heap₄ finalPolicy w₂ prevAcc cur₂ prevAccWords →
      finalPolicy = manifest.policy ∧
      ((bn254DeferredVal bp vk.expectedSpec.anchors prevAcc = 1 ∧
        bn254DeferredVal bp vk.expectedSpec.anchors cur₂ = 1) ∨
       bn254DeferredVal bp vk.expectedSpec.anchors (bn254FoldStep bp w₂ prevAcc cur₂) ≠ 1))
    (hNarrowHonest : ∀ value₃ heap₃ narrowPolicy w₁ cur₁,
      EvalFn narrowSrc.world compressNarrowFixedEntry
        (compressNarrowArgs BN254Fr finalCfg.policyDigest 1
          (stmtPolicy.terminalStatementWords manifest.rootKeyPin rootClaimsBytes)) [] value₃ heap₃ →
      ch.NarrowExecRel finalCfg.policyDigest
        (stmtPolicy.terminalStatementWords manifest.rootKeyPin rootClaimsBytes)
        value₃ heap₃ narrowPolicy w₁ cur₁ →
      narrowPolicy = manifest.policy)
    (hStmtHonest :
      match stmtPolicy with
      | .twoLayerWrap wp =>
        (∀ value₂ heap₂ innerKeyBytes innerClaimsBytes,
          EvalFn glSrc.world MultiStark.CompressGL.entry
            (compressGLArgs BN254Fr
              (wp.glStatementWords (rootStatementWords manifest.rootKeyPin rootClaimsBytes))) [] value₂ heap₂ →
          ch.GlExecRel
            (wp.glStatementWords (rootStatementWords manifest.rootKeyPin rootClaimsBytes))
            value₂ heap₂ innerKeyBytes innerClaimsBytes →
          Blake3.Pure.digest innerKeyBytes = wp.wrapKeyDigest ∧
          innerClaimsBytes = wp.claimsBytes (rootStatementWords manifest.rootKeyPin rootClaimsBytes)) ∧
        (∀ value₁ heap₁ rootKeyBytes' rootClaimsBytes',
          EvalFn wrapSrc.world compressWrapEntry
            (compressWrapArgs (rootStatementWords manifest.rootKeyPin rootClaimsBytes)) [] value₁ heap₁ →
          ch.WrapExecRel (rootStatementWords manifest.rootKeyPin rootClaimsBytes)
            value₁ heap₁ rootKeyBytes' rootClaimsBytes' →
          Blake3.Pure.digest rootKeyBytes' = manifest.rootKeyPin ∧
          rootClaimsBytes' = rootClaimsBytes)
      | .singleLayerDirect =>
        ∀ value₂ heap₂ innerKeyBytes innerClaimsBytes,
          EvalFn glSrc.world MultiStark.CompressGL.entry
            (compressGLArgs BN254Fr (rootStatementWords manifest.rootKeyPin rootClaimsBytes)) [] value₂ heap₂ →
          ch.GlExecRel (rootStatementWords manifest.rootKeyPin rootClaimsBytes)
            value₂ heap₂ innerKeyBytes innerClaimsBytes →
          Blake3.Pure.digest innerKeyBytes = manifest.rootKeyPin ∧
          innerClaimsBytes = rootClaimsBytes) :
    ∀ run : L3LoweredStarkRunBN254 acc ch, ¬ L3LoweredStarkEscapeBN254 run := by
  intro run
  rintro (hColScs | hColPair | ⟨hS, hP, hColPol4⟩ | ⟨hS, hP, hC2, hColPol3⟩ |
    ⟨hS, hP, hC2, hC1, hStmtCol⟩ | ⟨wp, hwp, hS, hP, hC2, hC1, hK, hCl, hRootCol⟩ |
    ⟨hS, hP, hFoldEq, hCard⟩)
  · exact hColScs.1 hScs
  · exact hColPair.1 hPair
  · exact hColPol4.1 (congrArg PackedPolicy.encode
      (hFinalHonest _ _ _ _ _ _ _ (run.final hS hP).eval (run.final hS hP).rel).1)
  · exact hColPol3.1 (congrArg PackedPolicy.encode
      (hNarrowHonest _ _ _ _ _ (run.narrow hS hP hC2).eval (run.narrow hS hP hC2).rel))
  · have hEv2 := (run.gl hS hP hC2 hC1).eval
    have hRel2 := (run.gl hS hP hC2 hC1).rel
    revert hStmtCol hEv2 hRel2
    generalize (run.gl hS hP hC2 hC1).innerKeyBytes = ik
    generalize (run.gl hS hP hC2 hC1).innerClaimsBytes = ic
    generalize (run.gl hS hP hC2 hC1).value = v2
    generalize (run.gl hS hP hC2 hC1).heap = h2
    intro hStmtCol hEv2 hRel2
    cases stmtPolicy with
    | twoLayerWrap wp =>
      rcases hStmtCol with hColPre | hColCl
      · obtain ⟨hk, hc⟩ := hStmtHonest.1 _ _ _ _ hEv2 hRel2
        exact hColPre.1 (by rw [hk, hc])
      · exact hColCl.1 (hStmtHonest.1 _ _ _ _ hEv2 hRel2).2
    | singleLayerDirect =>
      rcases hStmtCol with hColPre | hColCl
      · obtain ⟨hk, hc⟩ := hStmtHonest _ _ _ _ hEv2 hRel2
        exact hColPre.1 (by rw [hk, hc])
      · exact hColCl.1 (hStmtHonest _ _ _ _ hEv2 hRel2).2
  · have hEv1 := (run.wrap wp hwp hS hP hC2 hC1 hK hCl).eval
    have hRel1 := (run.wrap wp hwp hS hP hC2 hC1 hK hCl).rel
    revert hRootCol hEv1 hRel1
    generalize (run.wrap wp hwp hS hP hC2 hC1 hK hCl).keyBytes = rk
    generalize (run.wrap wp hwp hS hP hC2 hC1 hK hCl).claimsBytes = rc
    generalize (run.wrap wp hwp hS hP hC2 hC1 hK hCl).value = v1
    generalize (run.wrap wp hwp hS hP hC2 hC1 hK hCl).heap = h1
    intro hRootCol hEv1 hRel1
    subst hwp
    rcases hRootCol with hColPre | hColCl
    · obtain ⟨hk, hc⟩ := hStmtHonest.2 _ _ _ _ hEv1 hRel1
      exact hColPre.1 (by rw [hk, hc])
    · exact hColCl.1 (hStmtHonest.2 _ _ _ _ hEv1 hRel1).2
  · have hHon := (hFinalHonest _ _ _ _ _ _ _ (run.final hS hP).eval (run.final hS hP).rel).2
    revert hFoldEq hCard hHon
    generalize (run.final hS hP).w₂ = w2
    generalize (run.final hS hP).prevAcc = prevAcc
    generalize (run.final hS hP).cur₂ = cur2
    intro hFoldEq hCard hHon
    rcases hHon with ⟨hPrev, hCur2⟩ | hNe
    · have hmem : ∀ w' : BN254Fr, w' ∈ Finset.univ.filter fun w' : BN254Fr =>
          bn254DeferredVal bp vk.expectedSpec.anchors (bn254FoldStep bp w' prevAcc cur2) = 1 := by
        intro w'
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [bn254DeferredVal_foldStep, hPrev, hCur2, one_pow, mul_one]⟩
      exact zero_ne_one (Finset.card_le_one.mp hCard 0 (hmem 0) 1 (hmem 1))
    · exact hNe hFoldEq

/-- **Cross-Curve Statement-Binding Uniqueness (`l3_ixcc_statement_binding_unique`):**
Unifies `CompressWrapSpec.compressWrapAccepted_statement_unique_or_collision` with
`Ix.Cert.AiurCompression.statementChain_unique_{bn254,bls12381}_or_collision` across both
`BN254Fr` and `BLS12381Fr`. -/
theorem l3_ixcc_statement_binding_unique {pol₁ pol₂ : StatementPolicy}
    {pin₁ pin₂ : Vector UInt8 32}
    (c₁ : AiurStageStatementChain pol₁ pin₁) (c₂ : AiurStageStatementChain pol₂ pin₂)
    (hSameKind : pol₁ = .singleLayerDirect ↔ pol₂ = .singleLayerDirect)
    (hAgree : ((c₁.terminalLow : BN254Fr) = (c₂.terminalLow : BN254Fr) ∧
               (c₁.terminalHigh : BN254Fr) = (c₂.terminalHigh : BN254Fr)) ∨
              ((c₁.terminalLow : BLS12381Fr) = (c₂.terminalLow : BLS12381Fr) ∧
               (c₁.terminalHigh : BLS12381Fr) = (c₂.terminalHigh : BLS12381Fr))) :
    StatementChainCollision c₁ c₂ ∨
      (pol₁ = pol₂ ∧ pin₁ = pin₂ ∧
       c₁.rootKeyBytes = c₂.rootKeyBytes ∧ c₁.rootClaimsBytes = c₂.rootClaimsBytes) :=
  aiur_compression_statement_binding_unique c₁ c₂ hSameKind hAgree

end FullMultiStageChain

/-! ## Section 5: Constructive Non-Vacuity & Satisfiability Gates (`l3_ixcc_compiled_chain_consistent`)

Constructively inhabits the ENTIRE hypothesis bundle of `l3_loweredStark_chain_sound_bn254`
(in both `twoLayerWrap` and `singleLayerDirect` modes!) with:
- Real kernel-compiled `FlatAssertSpec` → `LoweredSystemSatisfied` + `checkDepthPlan = true` +
  `checkChipEnables = true` + `Shaped.check = true` + `checkContext = .ok ()` witnesses for
  ALL FOUR STAGES over Goldilocks (`GLF`) and `BN254Fr`,
- A non-trivial bilinear pairing (`toyPairing` with `e(1, 1) ≠ 1`), AND
- A cryptographic escape predicate that no run satisfies (`L3LoweredStarkEscapeBN254`), proving the
  unified chain theorem cannot imply `False` and lands squarely in its main non-escape soundness
  branch!

Also constructs a real `LoweredStarkStageWitness` over `BLS12381Fr` together with a non-trivial
`Bls12381BilinearPairing` (`e(1, 1) ≠ 1`) confirming multi-curve non-vacuity across all three
production fields (`GLF`, `BN254Fr`, `BLS12381Fr`). -/

section ConstructiveConsistency

open Ix.Cert.AiurCompression.Consistency

/-! ### 5.1 Polymorphic `FlatAssertSpec` → `LoweredStarkStageWitness` (Works Over `GLF`, `BN254Fr`, `BLS12381Fr`!) -/

section FlatAssertLoweredStark

variable {F : Type} [Field F] [DecidableEq F]

/-- Single-row `CircuitTrace F` matching `FlatAssertSpec.mainTrace` (`allConsts ++ [1, 1]`). -/
def flatAssertCircuitTrace (s : FlatAssertSpec F) : CircuitTrace F where
  height := 1
  mainRow := fun _ v => (s.allConsts ++ [1, 1]).getD v 0
  prepRow := fun _ _ => 0

private theorem flatAssert_checkDepthPlan (s : FlatAssertSpec F)
    (hSym : Generic.Instance.ofSymbol s.fnName = .ok ⟨s.fnName, []⟩)
    (hNodup : Aiur.findDuplicate (s.params.map Prod.fst) [] = none) :
    (s.prepared hSym hNodup).checkDepthPlan (s.compiled hSym hNodup).inlined.program
      trivialDepthCfg [] (s.plan hSym hNodup) = true := by
  obtain ⟨hcert1, _, hcert2⟩ := s.certified hSym hNodup
  have hact := s.activated hSym hNodup
  rw [Physical.Prepared.checkDepthPlan_iff]
  exact ⟨⟨hcert1, by simpa [Depth.Structural.check, trivialDepthCfg] using hcert2⟩, by decide, hact⟩

private theorem flatAssert_lowerPlanFunctions (s : FlatAssertSpec F)
    (hSym : Generic.Instance.ofSymbol s.fnName = .ok ⟨s.fnName, []⟩)
    (hNodup : Aiur.findDuplicate (s.params.map Prod.fst) [] = none) :
    lowerPlanFunctionsOrdered (fun _ => 0) (s.plan hSym hNodup) =
      [lowerSingleChip (fun _ => 0) (Activation.compile s.erasedChip) s.erasedChip.numVars] := by
  unfold lowerPlanFunctionsOrdered
  have hgroups : (s.plan hSym hNodup).groups = [] := rfl
  have hchips : (Depth.system trivialDepthCfg (s.prepared hSym hNodup).system).chips = [s.erasedChip] := by
    rw [s.depthSystem_eq hSym hNodup]
  simp only [hgroups, List.find?_nil, hchips, List.foldl_cons, List.foldl_nil, List.nil_append]

private theorem flatAssert_lowerFullSystem (s : FlatAssertSpec F)
    (hSym : Generic.Instance.ofSymbol s.fnName = .ok ⟨s.fnName, []⟩)
    (hNodup : Aiur.findDuplicate (s.params.map Prod.fst) [] = none) :
    lowerFullSystem (fun _ => 0) (s.plan hSym hNodup) [] [] 1 false 3 .scalar =
      [compileRetune 1 3 (lowerSingleChip (fun _ => 0) (Activation.compile s.erasedChip) s.erasedChip.numVars)] := by
  rw [lowerFullSystem_eq_map _ _ _ _ _ _ 3 .scalar, flatAssert_lowerPlanFunctions s hSym hNodup]
  simp [lowerFixedTables, lowerRomCircuitsWithLayout, lowerRomCircuits, groupFixedMaps]

private theorem flatAssert_assign_eq_trace (s : FlatAssertSpec F) :
    ((Aiur.Tiling.WideStage.unitAirs (fun _ => 0) [((s.erasedChip, none), 1)]).headD (defaultAirF F)).assign
      (s.mainTrace 0) 0 = (flatAssertCircuitTrace s).mainRow 0 := by
  have hw : ((Aiur.Tiling.WideStage.unitAirs (fun _ => 0) [((s.erasedChip, none), 1)]).headD
      (defaultAirF F)).circuit.width = s.allConsts.length + 2 := rfl
  funext v
  rw [Aiur.Tiling.WideStage.Air.assign_apply, hw]
  split_ifs with hv
  · rfl
  · have hge : (s.allConsts ++ [1, 1]).length ≤ v := by
      rw [List.length_append]
      exact Nat.not_lt.mp hv
    change (0 : F) = (s.allConsts ++ [1, 1]).getD v 0
    symm
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]

private theorem flatAssert_loweredSystemSatisfied (s : FlatAssertSpec F)
    (hSym : Generic.Instance.ofSymbol s.fnName = .ok ⟨s.fnName, []⟩)
    (hNodup : Aiur.findDuplicate (s.params.map Prod.fst) [] = none) :
    LoweredSystemSatisfied (fun _ => 0) (s.plan hSym hNodup) [] [] 1 false 3 .scalar
      s.erasedRootMsg 0 [flatAssertCircuitTrace s] where
  airOk := by
    rw [flatAssert_lowerFullSystem s hSym hNodup]
    refine List.Forall₂.cons ?_ List.Forall₂.nil
    intro r hr
    have hr0 : r = 0 := by simp [flatAssertCircuitTrace] at hr; omega
    subst hr0
    rw [lowerSingleChip_rowSatisfied_iff, ← flatAssert_assign_eq_trace]
    exact s.lower_holds_mainTrace
  fixedValid := by
    simp [FixedTablesValid, tblTracesOf, flatAssert_lowerPlanFunctions, lowerFixedTables, groupFixedMaps]
  enablesOk := by
    intro c hc
    simp only [allChips, FlatAssertSpec.plan, List.flatMap_nil, List.append_nil, List.mem_singleton] at hc
    subst hc
    simp [checkChipEnables, FlatAssertSpec.erasedChip, Circuit.Erasure.chip, FlatAssertSpec.physChip]
    exact Or.inl rfl
  boundaryOk := fun _ h => absurd rfl h
  logupBalanced := by
    rw [flatAssert_lowerFullSystem s hSym hNodup]
    simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons, List.sum_nil, add_zero]
    have hled : circuitLedger
        (compileRetune 1 3 (lowerSingleChip (fun _ => 0) (Activation.compile s.erasedChip) s.erasedChip.numVars))
        (flatAssertCircuitTrace s) =
        Finsupp.single (encode (fun _ => 0) s.erasedRootMsg) (-1) := by
      unfold circuitLedger
      have hh : (flatAssertCircuitTrace s).height = 1 := rfl
      rw [hh]
      simp only [List.range_one, List.map_singleton, List.sum_singleton]
      rw [lowerSingleChip_rowLedger_eq, ← flatAssert_assign_eq_trace]
      have hrec := s.lower_receive_tuple_mainTrace
      unfold Aiur.Tiling.Circuit.rowLedger
      set a := ((Aiur.Tiling.WideStage.unitAirs (fun _ => 0) [((s.erasedChip, none), 1)]).headD
        (defaultAirF F)).assign (s.mainTrace 0) 0
      have hmap : ((Aiur.Tiling.Bridge.lower (fun _ => 0) s.erasedChip).lookups.map
          fun l => l.entry a) = [Finsupp.single (encode (fun _ => 0) s.erasedRootMsg) (-1)] := by
        have := congrArg (List.map fun p : List F × F => Finsupp.single p.1 p.2) hrec
        simpa [Aiur.Tiling.Lookup.entry, List.map_map, Function.comp_def] using this
      rw [hmap, List.sum_singleton]
    rw [hled]
    have hsum0 : Finsupp.single (encode (fun _ => 0) s.erasedRootMsg) (-1 : F) +
        Finsupp.single (encode (fun _ => 0) s.erasedRootMsg) (1 : F) = 0 := by
      rw [← Finsupp.single_add, neg_add_cancel, Finsupp.single_zero]
    rw [hsum0, Finsupp.mapDomain_zero]

private theorem flatAssert_erasedRootMsg_eq (s : FlatAssertSpec F) :
    s.erasedRootMsg = Circuit.Erasure.flatten s.typedRootMsg := by
  have hdyn : Circuit.Erasure.dynamic (⟨[s.physChip], [], [], []⟩ : Circuit.System F) s.fnName = true := by
    simp [Circuit.Erasure.dynamic, Circuit.System.findChip?, FlatAssertSpec.physChip]
  have hch : s.typedRootMsg.channel = s.fnName := rfl
  simp only [FlatAssertSpec.erasedRootMsg, Circuit.Erasure.message, hch, hdyn, ↓reduceIte]

private theorem flatAssert_shaped_check (s : FlatAssertSpec F)
    (hSym : Generic.Instance.ofSymbol s.fnName = .ok ⟨s.fnName, []⟩)
    (hNodup : Aiur.findDuplicate (s.params.map Prod.fst) [] = none) :
    Shaped.check (Depth.system trivialDepthCfg (s.prepared hSym hNodup).system)
      (allChips (s.plan hSym hNodup)) (fun _ => 0) s.erasedRootMsg (2 ^ 63) = true := by
  have hchan := s.chanIds_singleton hSym hNodup
  have hshapeEq : Circuit.Erasure.messageShape s.erasedRootMsg =
      Circuit.Erasure.signature s.erasedChip := by
    rw [flatAssert_erasedRootMsg_eq]
    have hwm : (FlatAssertSpec.mkInputWires 0 s.params).flatMap WireValue.words =
        List.range' 0 s.inConsts.length := by
      have go : ∀ off (ps : List (String × FlatVal F)),
          (FlatAssertSpec.mkInputWires off ps).flatMap WireValue.words =
            List.range' off (ps.flatMap fun p => p.2.words).length := by
        intro off ps
        induction ps generalizing off with
        | nil => rfl
        | cons p rest ih =>
          simp only [FlatAssertSpec.mkInputWires, List.flatMap_cons, List.length_append,
            FlatVal.words_length]
          rw [ih, ← Nat.one_mul p.2.width, ← List.range'_append]; simp
      exact go 0 s.params
    unfold Circuit.Erasure.messageShape Circuit.Erasure.signature
    simp only [FlatAssertSpec.erasedChip, Circuit.Erasure.chip, FlatAssertSpec.physChip,
      FlatAssertSpec.typedRootMsg, FlatAssertSpec.wires, FlatAssertSpec.outputWire,
      Circuit.Erasure.flatten, Circuit.Erasure.pack, Circuit.Erasure.shape,
      FlatAssertSpec.inputWireVars,
      List.map_singleton, FlatVal.wireVal,
      FlatAssertSpec.inConsts, hwm, List.flatMap_map, List.length_map, List.length_range']
  unfold Shaped.check
  have hallChips : allChips (s.plan hSym hNodup) = [s.erasedChip] := by
    simp [allChips, FlatAssertSpec.plan]
  have hmapsNil : (Depth.system trivialDepthCfg (s.prepared hSym hNodup).system).mapClaims = [] := by
    rw [s.depthSystem_eq hSym hNodup]; rfl
  have hsendsNil : s.erasedChip.sends = [] := rfl
  have hmemNil : s.erasedChip.memory = [] := rfl
  simp only [hallChips, hmapsNil, hsendsNil, hmemNil, List.all_cons, List.all_nil, Bool.and_true,
    Bool.true_and, hshapeEq, decide_true, Bool.or_true, Bool.and_eq_true, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq]
  refine ⟨fun x hx y hy => Or.inr ((hchan x hx).trans (hchan y hy).symm),
    fun _ _ => by norm_num⟩

private theorem flatAssert_checkContext_empty (s : FlatAssertSpec F)
    (hSym : Generic.Instance.ofSymbol s.fnName = .ok ⟨s.fnName, []⟩)
    (hNodup : Aiur.findDuplicate (s.params.map Prod.fst) [] = none) :
    (Depth.system trivialDepthCfg (s.prepared hSym hNodup).system).checkContext
      (Circuit.Erasure.rawROM ⟨[]⟩) s.erasedRootMsg = .ok () := by
  rw [s.depthSystem_eq hSym hNodup, Circuit.System.checkContext_iff, flatAssert_erasedRootMsg_eq]
  have hrawValid : (Circuit.Erasure.rawROM (F := F) ⟨[]⟩).Valid :=
    Circuit.Erasure.rawROM_valid (fun _ ha => by cases ha)
  refine ⟨⟨?_, ?_⟩, ?_, hrawValid, ⟨by simp, ?_⟩⟩
  · intro arg harg
    simp only [Circuit.Erasure.flatten, List.mem_singleton] at harg
    subst harg
    exact ⟨_, (FlatVal.arr _).wireVal_decode⟩
  · simp only [Circuit.Erasure.flatten]
    exact ⟨_, (FlatVal.arr _).wireVal_decode⟩
  · intro arg harg
    simp only [Circuit.Erasure.flatten, List.mem_singleton] at harg
    subst harg
    exact (FlatVal.arr _).coreTy_pointerFree
  · intro chip hchip
    simp only [List.mem_singleton] at hchip
    subst hchip
    exact s.erasedChip_wellFormed

/-- **Polymorphic `FlatAssertSpec` → `LoweredStarkStageWitness` Builder:**
Constructs a real kernel-checked `LoweredStarkStageWitness` (`LoweredSystemSatisfied` +
`checkDepthPlan = true` + `checkChipEnables = true` + `Shaped.check = true` +
`checkContext = .ok ()`) for ANY `s : FlatAssertSpec F` over ANY field `F`! -/
def flatAssertToLoweredStarkStageWitness (s : FlatAssertSpec F)
    (hSym : Generic.Instance.ofSymbol s.fnName = .ok ⟨s.fnName, []⟩)
    (hNodup : Aiur.findDuplicate (s.params.map Prod.fst) [] = none) :
    LoweredStarkStageWitness F s.source [s.fnName] s.fnName s.args where
  specialized := s.specialized hSym hNodup
  compiled := s.compiled hSym hNodup
  physical := s.prepared hSym hNodup
  cfg := trivialDepthCfg
  id := fun _ => .ok 0
  plan := s.plan hSym hNodup
  measures := []
  depthPlanOk := flatAssert_checkDepthPlan s hSym hNodup
  entry := List.mem_cons_self
  result := s.resultVal
  wires := s.wires
  output := s.outputWire
  signed := s.signed hSym hNodup
  root := s.erasedRootMsg
  rooted := s.rooted hSym hNodup
  outside := s.outside
  arguments := s.arguments hSym hNodup
  decoded := s.decoded hSym hNodup
  callableId := fun _ => 0
  idOk := fun _ _ h => by simp at h; exact h.symm
  names := by simp [circuitNames, FlatAssertSpec.plan]
  fixedMaps := []
  romWidths := []
  hndRom := List.nodup_nil
  logBlowup := 1
  extDegree := 3
  romLayout := .scalar
  traces := [flatAssertCircuitTrace s]
  hsat := flatAssert_loweredSystemSatisfied s hSym hNodup
  hrowsBound := by
    simp [totalRows, fnTracesOf, flatAssert_lowerPlanFunctions, flatAssertCircuitTrace, maxBatchRows]
  hbudget := by
    rw [flatAssert_lowerFullSystem s hSym hNodup]
    have hlen : (compileRetune (F := F) 1 3
        (lowerSingleChip (fun _ => 0) (Activation.compile s.erasedChip) s.erasedChip.numVars)).lookups.length = 1 := by
      unfold compileRetune
      have hperm := (retune_lookups_perm
        (compileCircuit (lowerSingleChip (fun _ => 0) (Activation.compile s.erasedChip) s.erasedChip.numVars) 3)
        (2 ^ 1) 3).1
      rw [hperm.length_eq]
      simp [compileCircuit, lowerSingleChip, Activation.compile, FlatAssertSpec.erasedChip,
        Circuit.Erasure.chip, FlatAssertSpec.physChip]
    simp [systemLookupBudget, flatAssertCircuitTrace, hlen]
  hromCap := by
    simp [romTracesOf, flatAssert_lowerPlanFunctions, lowerFixedTables]
  hromWidths := fun _ h => by cases h
  hmemWidth := fun c hc m hm => by
    simp only [allChips, FlatAssertSpec.plan, List.flatMap_nil, List.append_nil, List.mem_singleton] at hc
    subst hc
    simp [FlatAssertSpec.erasedChip, Circuit.Erasure.chip, FlatAssertSpec.physChip] at hm
  hshaped := flatAssert_shaped_check s hSym hNodup
  hctxEmpty := flatAssert_checkContext_empty s hSym hNodup

end FlatAssertLoweredStark

/-! ### 5.2 Constructive Non-Vacuity Witness for `l3_loweredStark_chain_sound_bn254` (Two-Layer & Single-Layer) -/

private def mkToyLoweredChainTwoLayer :
    L3LoweredStarkChainBN254 toySha256 (toyManifest (aiurScsMagic ++ [0x01]))
      (.twoLayerWrap toyWrapPolicy) toyRootClaimsBytes toyFinalCfg toyFinalHeaders
      toyPairing toyTwoVk toyPackedCodec toyTwoLimbs.1 toyTwoLimbs.2
      toyWrapSpec.source [compressWrapEntry]
      (mkToyGlSpec toyGlWords).source [MultiStark.CompressGL.entry]
      (mkToyNarrowSpec toyPolicyWords toyGlWords).source [compressNarrowFixedEntry]
      (mkToyFinalSpec toyTwoLimbs.1 toyTwoLimbs.2).source [compressFinalNarrowEntry]
      toySem toyBatchClaim toyClaimsBindStmt where
  manifest_pinned := toyTwoGaps.manifest_pinned
  finalCfg_validated := toyTwoGaps.finalCfg_validated
  finalCfg_matches_manifest := toyTwoGaps.finalCfg_matches_manifest
  vk_matches_manifest := toyTwoGaps.vk_matches_manifest
  policy_matches_manifest := toyTwoGaps.policy_matches_manifest
  public_statement_eq := toyTwoGaps.public_statement_eq
  WrapFriAccepted := toyTwoGaps.WrapFriAccepted
  RootFriAccepted := toyTwoGaps.RootFriAccepted
  FinalExecRel := toyTwoGaps.FinalExecRel
  finalExecRel_spec := toyTwoGaps.finalExecRel_spec
  NarrowExecRel := toyTwoGaps.NarrowExecRel
  narrowExecRel_spec := toyTwoGaps.narrowExecRel_spec
  GlExecRel := toyTwoGaps.GlExecRel
  glExecRel_spec := toyTwoGaps.glExecRel_spec
  WrapExecRel := toyTwoGaps.WrapExecRel
  wrapExecRel_spec := toyTwoGaps.wrapExecRel_spec
  finalSemantic := toyTwoGaps.finalSemantic
  narrowSemantic := toyTwoGaps.narrowSemantic
  glSemantic := toyTwoGaps.glSemantic
  wrapSemantic := toyTwoGaps.wrapSemantic
  outerToStage4 := by
    intro w H hSat
    have hSym : Generic.Instance.ofSymbol (mkToyFinalSpec toyTwoLimbs.1 toyTwoLimbs.2).fnName =
        .ok ⟨(mkToyFinalSpec toyTwoLimbs.1 toyTwoLimbs.2).fnName, []⟩ :=
      mkToyFinalSpec_sym toyTwoLimbs.1 toyTwoLimbs.2
    have hNodup : Aiur.findDuplicate ((mkToyFinalSpec toyTwoLimbs.1 toyTwoLimbs.2).params.map Prod.fst) [] = none :=
      mkToyFinalSpec_nodup toyTwoLimbs.1 toyTwoLimbs.2
    have hOut : (toyTwoVk.expectedSpec.outputWires.map w) = bn254AffineZeroPairWords := by
      have hPin : ∀ g ∈ toyOutputPinGates, g.Holds w :=
        fun g hg => hSat.2.2 g (List.mem_append_right _ hg)
      exact outputWires_eq_of_pinGates hPin
    refine ⟨flatAssertToLoweredStarkStageWitness (mkToyFinalSpec toyTwoLimbs.1 toyTwoLimbs.2) hSym hNodup, ?_⟩
    simp only [flatAssertToLoweredStarkStageWitness, FlatAssertSpec.resultVal, mkToyFinalSpec, hOut]
  stage4ToStage3 := by
    rintro low high v4 h4 fPol w2 pAcc c2 pWords _ _ _ ⟨hLowEq, hHighEq, _, _, _, _, _, hPWEq⟩ _
    rw [hLowEq, hHighEq, hPWEq, toyTwoLimbs_unpack]
    have hSym := mkToyNarrowSpec_sym toyPolicyWords toyGlWords
    have hNodup := mkToyNarrowSpec_nodup toyPolicyWords toyGlWords
    refine ⟨flatAssertToLoweredStarkStageWitness (mkToyNarrowSpec toyPolicyWords toyGlWords) hSym hNodup, rfl⟩
  stage3ToStage2 := by
    rintro sW v3 h3 nPol w1 c1 _ _ ⟨_, hsW, _, _, _, _⟩ _
    rw [hsW]
    exact ⟨flatAssertToLoweredStarkStageWitness (mkToyGlSpec toyGlWords)
      (mkToyGlSpec_sym toyGlWords) (mkToyGlSpec_nodup toyGlWords)⟩
  stage2ToStage1 := by
    rintro wk rW hrc _ ⟨_, hclaims⟩
    have hW : rW = toyRootWords :=
      (WrapPolicySpec.claimsBytes_injective hrc.1 toyRootWords_canon.1
        hrc.2 toyRootWords_canon.2 rfl hclaims).2
    rw [hW]
    exact ⟨flatAssertToLoweredStarkStageWitness toyWrapSpec toyWrapSpec_sym toyWrapSpec_nodup⟩
  rootFriToAggr := toyTwoGaps.rootFriToAggr

/-- **Non-Trivial BLS12-381 Bilinear Pairing Witness (`toyBlsPairing`):**
`G1 = G2 = BLS12381Fr`, `InPrimeSubgroupG1 := fun _ => True`, `GT = Multiplicative BLS12381Fr`,
`e P H = ofAdd (P * H)`, with `toyBlsPairing.e 1 1 ≠ 1`! -/
abbrev toyBlsPairing : Bls12381BilinearPairing where
  G1 := BLS12381Fr
  G2 := BLS12381Fr
  GT := Multiplicative BLS12381Fr
  InPrimeSubgroupG1 := fun _ => True
  inSubgroup_zero := trivial
  inSubgroup_add := fun _ _ => trivial
  inSubgroup_neg := fun _ => trivial
  smul := fun ρ P => ρ * P
  inSubgroup_smul := fun _ {_} _ => trivial
  e := fun P H => Multiplicative.ofAdd (P * H)
  e_add := fun H _ _ => by simp [add_mul, ofAdd_add]
  e_smul := fun ρ {P} H _ => by
    have hmul : (ρ.val • (P * H) : BLS12381Fr) = (ρ * P) * H := by
      rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc]
    rw [← ofAdd_nsmul, hmul]
  gt_pow_order := fun x => by
    have hmod : (bls12381FrModulus : BLS12381Fr) = 0 := ZMod.natCast_self bls12381FrModulus
    have h1 : x ^ bls12381FrModulus =
        Multiplicative.ofAdd (bls12381FrModulus • Multiplicative.toAdd x) := by
      rw [ofAdd_nsmul, ofAdd_toAdd]
    rw [h1, nsmul_eq_mul, hmod, zero_mul]
    rfl

theorem toyBlsPairing_nontrivial : toyBlsPairing.e (1 : BLS12381Fr) (1 : BLS12381Fr) ≠ 1 := by
  intro h
  have h0 : (1 : BLS12381Fr) = 0 := by
    have h' := congrArg Multiplicative.toAdd h
    simp only [toyBlsPairing, mul_one] at h'
    exact h'
  exact one_ne_zero h0

/-- Concrete kernel-compiled `LoweredStarkStageWitness` over `BLS12381Fr` for `CompressGL::verify_root`. -/
def toyBlsGlSpec (targetWords : List Nat) : FlatAssertSpec BLS12381Fr :=
  mkVerifyRootSpec BLS12381Fr MultiStark.CompressGL.entry targetWords

theorem toyBlsGlSpec_sym (targetWords : List Nat) :
    Generic.Instance.ofSymbol (toyBlsGlSpec targetWords).fnName =
      .ok ⟨(toyBlsGlSpec targetWords).fnName, []⟩ :=
  mkToyGlSpec_sym targetWords

theorem toyBlsGlSpec_nodup (targetWords : List Nat) :
    Aiur.findDuplicate ((toyBlsGlSpec targetWords).params.map Prod.fst) [] = none := by
  simp only [toyBlsGlSpec, mkVerifyRootSpec, List.map_cons, List.map_nil]
  decide

/-- **Headline Non-Vacuity & Constructive Consistency Gate (`l3_ixcc_compiled_chain_consistent`):**
Constructively inhabits the ENTIRE hypothesis bundle of `l3_loweredStark_chain_sound_bn254` on a
non-trivial bilinear pairing (`e(1, 1) ≠ 1`) with real kernel-compiled
`LoweredStarkStageWitness`es (`LoweredSystemSatisfied` + `checkDepthPlan = true` +
`checkChipEnables = true` + `Shaped.check = true` + `checkContext = .ok ()`) across ALL FOUR L3
stages (Goldilocks + BN254), proves that no run satisfies `L3LoweredStarkEscapeBN254` (so the
headline theorem lands squarely in its non-escape soundness branch), AND constructs a real kernel-compiled BLS12-381
`LoweredStarkStageWitness` + non-trivial `Bls12381BilinearPairing` (`e(1, 1) ≠ 1`) with honest
two-stage subgroup-enforced deferred fold! -/
theorem l3_ixcc_compiled_chain_consistent :
    (∃ (sha256 : List UInt8 → List UInt8)
      (manifest : StageManifest)
      (wp : WrapPolicySpec)
      (rootClaimsBytes : List UInt8)
      (finalCfg : _root_.MultiStark.Final.Configuration)
      (finalHeaders : List NarrowClaimHeader)
      (bp : BilinearPairing)
      (vk : AiurScsVerifyingKey bp sha256)
      (packedCodec : Bn254PackedAccCodec bp)
      (stmtLow stmtHigh : Nat)
      (wrapSrc : Generic.Source GLF) (wrapEntries : List String)
      (glSrc : Generic.Source BN254Fr) (glEntries : List String)
      (narrowSrc : Generic.Source BN254Fr) (narrowEntries : List String)
      (finalSrc : Generic.Source BN254Fr) (finalEntries : List String)
      (sem : _root_.Aggr.AggrSemantics Address Address Ix.DynamicLink.EvalAssumption Address K
        Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry)
      (batchClaim : Nat → _root_.Aggr.ValidatorMode Address → (Address → Prop) → (Address → Prop) →
        (Address → Prop) → (Ix.DynamicLink.EvalAssumption → Prop) → Prop)
      (claimsBindStmt : List UInt8 →
        _root_.Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address K
          Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry → Prop)
      (acc : AiurScsOuterAccepted vk stmtLow stmtHigh)
      (ch : L3LoweredStarkChainBN254 sha256 manifest (.twoLayerWrap wp) rootClaimsBytes
        finalCfg finalHeaders bp vk packedCodec stmtLow stmtHigh
        wrapSrc wrapEntries glSrc glEntries narrowSrc narrowEntries finalSrc finalEntries
        sem batchClaim claimsBindStmt),
      (∃ P Q, bp.e P Q ≠ 1) ∧
        ∀ run : L3LoweredStarkRunBN254 acc ch, ¬ L3LoweredStarkEscapeBN254 run) ∧
    (∃ (bpBls : Bls12381BilinearPairing) (anchorsBls : bpBls.G2 × bpBls.G2)
      (w₁ w₂ : BLS12381Fr) (cur₁ cur₂ : bpBls.G1 × bpBls.G1),
      (∃ P Q, bpBls.e P Q ≠ 1) ∧
      BlsPairInSubgroup bpBls cur₁ ∧ BlsPairInSubgroup bpBls cur₂ ∧
      bls12381DeferredVal bpBls anchorsBls
        (bls12381FoldStep bpBls w₂ (bls12381FoldStep bpBls w₁ (0, 0) cur₁) cur₂) = 1 ∧
      Nonempty (LoweredStarkStageWitness BLS12381Fr (toyBlsGlSpec toyGlWords).source
        [MultiStark.CompressGL.entry] MultiStark.CompressGL.entry
        (compressGLArgs BLS12381Fr toyGlWords))) := by
  refine ⟨?_, ?_⟩
  · refine ⟨toySha256, toyManifest (aiurScsMagic ++ [0x01]), toyWrapPolicy, toyRootClaimsBytes,
      toyFinalCfg, toyFinalHeaders, toyPairing, toyTwoVk, toyPackedCodec,
      toyTwoLimbs.1, toyTwoLimbs.2,
      toyWrapSpec.source, [compressWrapEntry],
      (mkToyGlSpec toyGlWords).source, [MultiStark.CompressGL.entry],
      (mkToyNarrowSpec toyPolicyWords toyGlWords).source, [compressNarrowFixedEntry],
      (mkToyFinalSpec toyTwoLimbs.1 toyTwoLimbs.2).source, [compressFinalNarrowEntry],
      toySem, toyBatchClaim, toyClaimsBindStmt,
      toyTwoAcc, mkToyLoweredChainTwoLayer, ⟨1, 1, toyPairing_nontrivial⟩, ?_⟩
    refine l3LoweredStarkEscapeBN254_false_on_honest toyTwoAcc mkToyLoweredChainTwoLayer rfl rfl ?_ ?_ ?_
    · rintro v4 h4 fPol w2 pAcc c2 pWords _ ⟨_, _, _, hfPol, _, hpAcc, hc2, _⟩
      rw [hfPol, hpAcc, hc2]
      exact ⟨rfl, Or.inl ⟨toyPrevAcc_passes, toyCur2_passes⟩⟩
    · rintro v3 h3 nPol w1 c1 _ ⟨_, _, _, hnPol, _, _⟩
      rw [hnPol]; rfl
    · dsimp only
      refine ⟨?_, ?_⟩
      · rintro v2 h2 ik ic _ ⟨_, hik, hic⟩; rw [hik, hic]; exact ⟨rfl, rfl⟩
      · rintro v1 h1 rk rc _ ⟨_, hrk, hrc⟩; rw [hrk, hrc]; exact ⟨rfl, rfl⟩
  · refine ⟨toyBlsPairing, (1, 1), (2 : BLS12381Fr), (2 : BLS12381Fr),
      (1, -1), (-2, 2), ⟨1, 1, toyBlsPairing_nontrivial⟩, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩,
      ?_, ?_⟩
    · simp [bls12381DeferredVal, bls12381FoldStep, toyBlsPairing]
    · have hw := flatAssertToLoweredStarkStageWitness (toyBlsGlSpec toyGlWords)
        (toyBlsGlSpec_sym toyGlWords) (toyBlsGlSpec_nodup toyGlWords)
      exact ⟨hw⟩

end ConstructiveConsistency

/-! ## Section 6: Kernel-Checked Axiom Fences (`⊆ [propext, Classical.choice, Quot.sound]`)

Every headline theorem across Sections 1–5 is machine-fenced below with
`#guard_msgs (whitespace := lax) in #print axioms`, certifying ZERO `sorry`, ZERO `admit`,
ZERO custom `axiom`, ZERO `native_decide` (`Lean.ofReduceBool`), and ZERO `bv_decide`. -/

section AxiomFences

-- Section 1: Multi-Field & Stage-2 Rational LogUp Multi-STARK Bridges + Blake3KeyedSpec
/-- info: 'IxCCAiur.Compression.EndToEndChain.lowerFullSystem_checkDepthPlan_checkMemo_unsegmented' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerFullSystem_checkDepthPlan_checkMemo_unsegmented

/-- info: 'IxCCAiur.Compression.EndToEndChain.lowerFullSystem_checkDepthPlan_checkMemo_unsegmented_bn254' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerFullSystem_checkDepthPlan_checkMemo_unsegmented_bn254

/-- info: 'IxCCAiur.Compression.EndToEndChain.lowerFullSystem_checkDepthPlan_checkMemo_unsegmented_bls12381' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerFullSystem_checkDepthPlan_checkMemo_unsegmented_bls12381

/-- info: 'IxCCAiur.Compression.EndToEndChain.lowerFullSystem_checkDepthPlan_checkMemo_segmented_zmod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerFullSystem_checkDepthPlan_checkMemo_segmented_zmod

/-- info: 'IxCCAiur.Compression.EndToEndChain.loweredSystemSatisfied_of_stage2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms loweredSystemSatisfied_of_stage2

/-- info: 'IxCCAiur.Compression.EndToEndChain.lowerFullSystem_stage2_checkDepthPlan_checkMemo_unsegmented' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerFullSystem_stage2_checkDepthPlan_checkMemo_unsegmented

/-- info: 'IxCCAiur.Compression.EndToEndChain.lowerFullSystem_stage2_checkDepthPlan_eval_zmod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerFullSystem_stage2_checkDepthPlan_eval_zmod

/-- info: 'IxCCAiur.Compression.EndToEndChain.compressionCert_blake3KeyedContracts_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compressionCert_blake3KeyedContracts_goldilocks

/-- info: 'IxCCAiur.Compression.EndToEndChain.compressionCert_blake3KeyedContracts_bn254' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compressionCert_blake3KeyedContracts_bn254

/-- info: 'IxCCAiur.Compression.EndToEndChain.compressionCert_blake3KeyedContracts_bls12381' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compressionCert_blake3KeyedContracts_bls12381

-- Section 2: Lowered-STARK → CompressWrapAccepted (Goldilocks, BN254, BLS12-381)
/-- info: 'IxCCAiur.Compression.EndToEndChain.compressWrapAccepted_meetsSecurityFloor_v6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compressWrapAccepted_meetsSecurityFloor_v6

/-- info: 'IxCCAiur.Compression.EndToEndChain.loweredStark_compressWrap_sound_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms loweredStark_compressWrap_sound_goldilocks

/-- info: 'IxCCAiur.Compression.EndToEndChain.loweredStark_compressWrap_stage2_sound_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms loweredStark_compressWrap_stage2_sound_goldilocks

/-- info: 'IxCCAiur.Compression.EndToEndChain.loweredStark_compressWrap_segmented_sound_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms loweredStark_compressWrap_segmented_sound_goldilocks

/-- info: 'IxCCAiur.Compression.EndToEndChain.loweredStark_compressGL_sound_bn254' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms loweredStark_compressGL_sound_bn254

/-- info: 'IxCCAiur.Compression.EndToEndChain.loweredStark_compressGL_stage2_sound_bn254' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms loweredStark_compressGL_stage2_sound_bn254

/-- info: 'IxCCAiur.Compression.EndToEndChain.loweredStark_compressGL_sound_bls12381' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms loweredStark_compressGL_sound_bls12381

/-- info: 'IxCCAiur.Compression.EndToEndChain.loweredStark_compressGL_stage2_sound_bls12381' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms loweredStark_compressGL_stage2_sound_bls12381

-- Section 3: Lowered-STARK → Key-Bound KzgPacked & Optimal Ate PairingCheck (BN254 & BLS12-381)
/-- info: 'IxCCAiur.Compression.EndToEndChain.kzg_policyDigest_binds_for_or_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kzg_policyDigest_binds_for_or_collision

/-- info: 'IxCCAiur.Compression.EndToEndChain.kzg_policyDigest_binds_or_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kzg_policyDigest_binds_or_collision

/-- info: 'IxCCAiur.Compression.EndToEndChain.loweredStark_kzgPacked_sound_bn254' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms loweredStark_kzgPacked_sound_bn254

/-- info: 'IxCCAiur.Compression.EndToEndChain.loweredStark_kzgPacked_sound_bls12381' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms loweredStark_kzgPacked_sound_bls12381

/-- info: 'IxCCAiur.Compression.EndToEndChain.loweredStark_kzgPacked_stepV1_sound_bn254' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms loweredStark_kzgPacked_stepV1_sound_bn254

/-- info: 'IxCCAiur.Compression.EndToEndChain.loweredStark_kzgPacked_stepV1_sound_bls12381' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms loweredStark_kzgPacked_stepV1_sound_bls12381

/-- info: 'IxCCAiur.Compression.EndToEndChain.loweredStark_pairingCheck_sound_bn254' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms loweredStark_pairingCheck_sound_bn254

/-- info: 'IxCCAiur.Compression.EndToEndChain.loweredStark_pairingCheck_sound_bls12381' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms loweredStark_pairingCheck_sound_bls12381

-- Section 4: Full Multi-Stage IxCCAiur-Compiled L3 Chains (BN254 & BLS12-381) + Statement Uniqueness
/-- info: 'IxCCAiur.Compression.EndToEndChain.LoweredStarkStageWitness.eval_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LoweredStarkStageWitness.eval_sound

/-- info: 'IxCCAiur.Compression.EndToEndChain.loweredStark_twoStage_kzgPacked_deferred_fold_sound_bn254' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms loweredStark_twoStage_kzgPacked_deferred_fold_sound_bn254

/-- info: 'IxCCAiur.Compression.EndToEndChain.loweredStark_twoStage_kzgPacked_deferred_fold_sound_bls12381' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms loweredStark_twoStage_kzgPacked_deferred_fold_sound_bls12381

/-- info: 'IxCCAiur.Compression.EndToEndChain.l3_loweredStark_chain_sound_bn254' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms l3_loweredStark_chain_sound_bn254

/-- info: 'IxCCAiur.Compression.EndToEndChain.L3LoweredStarkRunBN254.nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms L3LoweredStarkRunBN254.nonempty

/-- info: 'IxCCAiur.Compression.EndToEndChain.l3LoweredStarkEscapeBN254_false_on_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms l3LoweredStarkEscapeBN254_false_on_honest

/-- info: 'IxCCAiur.Compression.EndToEndChain.l3_ixcc_statement_binding_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms l3_ixcc_statement_binding_unique

-- Section 5: Constructive Non-Vacuity & Satisfiability Gate
/-- info: 'IxCCAiur.Compression.EndToEndChain.l3_ixcc_compiled_chain_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms l3_ixcc_compiled_chain_consistent

end AxiomFences

end IxCCAiur.Compression.EndToEndChain
