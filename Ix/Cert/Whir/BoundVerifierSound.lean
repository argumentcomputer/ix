import Ix.Cert.Whir.BoundVerifier
import Ix.Cert.Whir.EnvelopeV2Pins
import CryptixProofs.CertiWHIR.P3.WhirExt5Sound
import CryptixProofs.CertiWHIR.Exec.TraceExtract
import CryptixProofs.CertiWHIR.Exec.WhirVerScheduleSound

/-! # Executed Option D2 (`WHIR-in-WHIR`) Bound Verifier Soundness, `Hop 2.5` Binding & HVZK (`Ix.Cert.Whir.BoundVerifierSound`)

Composes the shipped pure-Lean zero-FFI Option D2 / Option A (`m_4 = 23`, Path I `m = 24`)
bound verifier `Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes` directly with:

1. **`CryptixProofs.CertiWHIR.Exec.WhirVerScheduleSound` & `TraceExtract.DagPushCerts`:**
   - All **9** production `(viaM24Bridge, Hop3Tier, Hop4Preset)` schedules in
     `Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor` satisfy `WhirVerConfig.isValid = true`
     (`prodWhirVerConfigFor_isValid`), `TraceExtract.phaseTableWellFormed`
     (`all_prodWhirVerConfigs_phaseTableWellFormed`), `TraceExtract.checkDagPushSafe`
     (`all_prodWhirVerConfigs_dagPushSafe`, eliminating EVERY `¬ WhirVerDagPushOk` disjunct!),
     AND unconditional `safe256` schedule soundness with **ZERO `NoLeafAlias` hypothesis**
     (`prodDirect_schedule_sound`, `prodBridged_schedule_sound`).
2. **`CryptixProofs.CertiWHIR.P3.WhirExt5Sound` & `TraceExtract` (Option A `m_4 = 23` + Path I `m = 24`):**
   - Exact Option A `m_4 = 23` QROM contexts (`hop4V7JM23ZkCtx`, `hop4Cdhz25M23ZkCtx`,
     `hop4V7JM23TransCtx`, `hop4Cdhz25M23TransCtx`) certified `.OK` and `step0WeightOK259` directly
     from `WhirExt5Sound`, unified with Path I `m = 24` (`hop4V7JM24TransCtx`, `hop4Cdhz25M24TransCtx`)
     in `hop4QromCtxForHeader hdr` matching `BoundVerifier.hop4WhirParamsForHeader hdr` literally.
   - Live `F9 05` `verifyWhirZkWithWeightWith` 128-bit PQ QROM-Q1 forgery capstones
     (`prod_hop4_m23_zk_qrom_128_end_to_end_soundness`,
     `exec_qrom_soundness_hop4_{v7J,cdhz25}_m23_zk_with_weight_128`,
     `exec_qrom_soundness_hop4_{v7J,cdhz25}_m23_transparent_128`) bounding `WhirForgeZkWithWeightGen`
     under `runVerifierInQromGenWithWeight` by `≤ ((Q + Nv) / 2^128)^2 < 1` (3-stage Round-0 peeling
     `betaMask → batchGamma → zookRho` recovering all 6 clauses of `ExistsValidWhirOpeningZkWithWeight`).
   - **`hwLo`-free shipped unindexed-leaf (`UnindexedSaltedAns`) `verifyWhirZkWithWeightWith` HVZK**
     for Option A `m_4 = 23` (`exec_whir_zk_with_weight_unindexed_hvzk_hop4_{v7J,cdhz25}_m23` for
     `msbCoord ≠ 0` and `exec_whir_zk_with_weight_msbZero_unindexed_hvzk_hop4_{v7J,cdhz25}_m23` for
     `msbCoord = 0`): ZERO obsolete `hwLo` hypothesis, `S ≤ 2^11` covering `Hop4ZkMaskLayout.build 23`
     (`1057 ≤ 2048`), exact `tvDist = 0` on `SuffixKerSurj` (and unconditionally when `msbCoord = 0`),
     bad-`evalPoint` & expected algebraic `tvDist ≤ 1/2^315`, `Pr[ρ = 0] ≤ 1/2^319`, and shipped
     unindexed `64 B`-salt Merkle hiding `≤ 1/2^354` on `L_0 = 2^29`!
3. **`CryptixProofs.CertiWHIR.Exec.TraceExtract` (Boundary 1 + Boundary 2A End-to-End Composition):**
   - Headline executed transparent theorem **`verifyBoundWhirEnvelopeV2Bytes_transparent_sound`**
     (`F9 04`, `< 512,000 B`, pinned Option 1A VK, canonical claim binding, `cfg.isValid = true`,
     `phaseTableWellFormed`, `checkDagPushSafe`, exact `verifyBoundHop4TransparentForWhirVerWith = true`,
     `hop4TransNonWhirError < 2^-256`, Boundary 1/2A `WhirForgeTransparentGen ∨ BadWhirVerAirTransTranscript ∨
     Hop 3` with **ZERO `¬ WhirVerDagPushOk`** and **ZERO `NoLeafAlias`**, AND QROM-128 bound
     `≤ ((Q + Nv) / 2^128)^2 < 1`).
   - Headline executed ZK theorems **`verifyBoundWhirEnvelopeV2Bytes_zk_sound`**,
     **`verifyBoundWhirEnvelopeV2Bytes_zk_hvzk`**, & **`verifyBoundWhirEnvelopeV2Bytes_zk_msbZero_hvzk`**
     (`F9 05`, `< 560,000 B`, `m_4 = 23`, `64 B` leaf salts, pinned Option 1A VK, canonical claim binding,
     live `WhirForgeZkWithWeightGen` + `prod_hop4_m23_zk_qrom_128_end_to_end_soundness`, **ZERO
     `¬ WhirVerDagPushOk`**, **ZERO `NoLeafAlias`**, direct `Hop 4 → Hop 3` & bridged `Hop 4b → Hop 4a`,
     live `F9 05` QROM-128 bound `≤ ((Q + Nv) / 2^128)^2 < 1`, AND `hwLo`-free unindexed-salt HVZK).
   - Direct QROM-backend corollaries **`verifyBoundWhirEnvelopeV2With_qrom_transparent_implies_hop3`**
     and **`verifyBoundWhirEnvelopeV2With_qrom_bridge_zk_implies_hop3`** (both with **ZERO
     `¬ WhirVerDagPushOk`**!).
4. **`Hop 2.5` Narrow-Tiling Claim Binding (`hop25NarrowClaimsBytes_ok_binds_digest64`,
   `hop25NarrowClaimsBytes_injective_digest64`, `verifyBoundWhirEnvelopeV2Bytes_hop25_binds_innerClaimDigest`):**
   - Ties the 16 packed `u32` words in `hop25NarrowClaimsBytes busCode innerClaimsBytes = .ok out`
     (`176 B`, `W = 20`) bit-for-bit to `v7ClaimDigest64OfBytes innerClaimsBytes` and proves strict
     injectivity on `v7ClaimDigest64OfBytes`.
   - **Honest open boundaries:** `Hop 3` Micro-VM ROM refinement (`Hop3Rom` Phase 3) to
     `BatchVerifierV7`, adaptive `ctx` (`outer.zWhir`, `outer.targetsExt`, `outer.extraMask` vs fixed-`ctx`
     QROM experiment), `Hop 2.5` `FixedHopV7Full::verify_root` circuit-to-inner-`aggregation-v7-{a,c}`
     refinement, and computational `BLAKE2b-512` compression collision events (`BadWhirVerDagHash`,
     `BadCoreRomHash`, quantified separately from algebraic `Fp^5` errors) remain explicit boundaries.

Zero `sorry`, zero `axiom`, zero `native_decide`, zero `bv_decide`; standard axioms
`[propext, Classical.choice, Quot.sound]` only.
-/

set_option autoImplicit false

namespace Ix.Cert.Whir.BoundVerifierSound

open Polynomial Finset
open Ix.Cert.Whir
open Ix.Cert.Whir.BoundVerifier
open Ix.Crypto.Blake2b512 (Digest64)
open Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.P3.GoldilocksExt5
open Cryptix.CertiFRI.Zk
open Cryptix.CertiWHIR Cryptix.CertiWHIR.Multilinear Cryptix.CertiWHIR.Ext5Air
open Cryptix.CertiWHIR.Hop3Air Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.WhirVerTables
open Cryptix.CertiWHIR.WhirMCA Cryptix.CertiWHIR.WhirZk Cryptix.CertiWHIR.WhirZkWithWeight
open Cryptix.CertiWHIR.Qrom
open Cryptix.CertiWHIR.P3.WhirExt5Sound
open Cryptix.CertiWHIR.Exec.Hop4AirSound
open Cryptix.CertiWHIR.Exec.TraceExtract
open Cryptix.CertiWHIR.Exec.WhirVerSchedule
open Cryptix.CertiWHIR.Exec.WhirVerScheduleSound
open scoped BigOperators

/-! ## 1. Production `WhirVerTables` Well-Formedness, `checkDagPushSafe` & `safe256` Schedule Soundness (All 9 Configs) -/

/-- Kernel-checked: all **9** compiled production `(viaM24Bridge, Hop3Tier, Hop4Preset)` schedules
in `Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor` satisfy `TraceExtract.phaseTableWellFormed`
(valid opcodes `< 39`, valid next-state targets `< fsmHaltSentinel`, valid `splitMode` constants,
and valid sibling-side bits `∈ {0, 1}`). -/
theorem all_prodWhirVerConfigs_phaseTableWellFormed
    (viaBridge : Bool) (t : Ix.Cert.Whir.Hop3Tier) (p : Ix.Cert.Whir.Hop4Preset) :
    phaseTableWellFormed
      (prodWhirVerConfigFor viaBridge (toCryptixHop3Tier t) (toCryptixHop4Preset p)).phaseTable :=
  prodWhirVerConfigFor_phaseTableWellFormed viaBridge (toCryptixHop3Tier t) (toCryptixHop4Preset p)

/-- Kernel-checked: all **9** compiled production `(viaM24Bridge, Hop3Tier, Hop4Preset)` schedules
pass the 1-pass PCC `OP_CH_DAG_PUSH` safety & single-assignment disjointness verifier
`checkDagPushSafe`, completely eliminating `¬ WhirVerDagPushOk` across all Hop 4 / 4a / 4b proofs. -/
theorem all_prodWhirVerConfigs_dagPushSafe
    (viaBridge : Bool) (t : Ix.Cert.Whir.Hop3Tier) (p : Ix.Cert.Whir.Hop4Preset) :
    ∃ cert, checkDagPushSafe
      (prodWhirVerConfigFor viaBridge (toCryptixHop3Tier t) (toCryptixHop4Preset p)).phaseTable
      (prodWhirVerConfigFor viaBridge (toCryptixHop3Tier t) (toCryptixHop4Preset p)).memSize
      cert = true :=
  prodWhirVerConfigFor_dagPushSafe viaBridge (toCryptixHop3Tier t) (toCryptixHop4Preset p)

/-- **Complete 9-Config `safe256` Production Schedule Soundness Summary (`all_prodWhirVerConfigs_safe256_schedule_sound`):**
Bundles `WhirVerScheduleSound.prodWhirVerConfigFor_isValid`, `all_prodWhirVerConfigs_phaseTableWellFormed`,
`prodDirect_schedule_sound` (3 direct configs), and `prodBridged_schedule_sound` (6 bridged configs)
with **ZERO `NoLeafAlias` hypothesis** across ALL 9 production schedules! -/
theorem all_prodWhirVerConfigs_safe256_schedule_sound :
    (∀ (viaBridge : Bool) (t : Ix.Cert.Whir.Hop3Tier) (p : Ix.Cert.Whir.Hop4Preset),
      let cfg := prodWhirVerConfigFor viaBridge (toCryptixHop3Tier t) (toCryptixHop4Preset p)
      cfg.isValid = true ∧ phaseTableWellFormed cfg.phaseTable) ∧
    (∀ (t : Ix.Cert.Whir.Hop3Tier) (p : Ix.Cert.Whir.Hop4Preset)
      {hop3Cfg : CoreProgramConfig} {innerVk claim hop3Vk : Cryptix.CertiFRI.P3.Digest64}
      {tape : FsmTape} {maxSteps : Nat},
      hop3Cfg.isValid = true →
      DirectHop3DagSpec hop3Cfg (hop3TierParams (toCryptixHop3Tier t)) innerVk claim tape.dagRegs →
      runWhirVerFsm (prodWhirVerConfigFor false (toCryptixHop3Tier t) (toCryptixHop4Preset p)).phaseTable
        (hop4PubIoMap innerVk claim hop3Vk)
        (prodWhirVerConfigFor false (toCryptixHop3Tier t) (toCryptixHop4Preset p)).memSize maxSteps tape =
        some true →
      hop3VkDigest64 (hop3TierParams (toCryptixHop3Tier t)) innerVk = hop3Vk ∧
      (ChStuckOnTape tape ∨
        ∃ hop3Env : ByteArray,
          verifyBoundHop3TransparentForProgWith blake2bWhirOracle hop3Cfg
            (hop3TierParams (toCryptixHop3Tier t)) innerVk claim hop3Env = true)) ∧
    (∀ (t : Ix.Cert.Whir.Hop3Tier) (p : Ix.Cert.Whir.Hop4Preset)
      {innerVk claim hop3Vk hop4aVk : Cryptix.CertiFRI.P3.Digest64}
      {tape : FsmTape} {maxSteps : Nat},
      BridgedHop4aDagSpec (prodWhirVerConfigFor false (toCryptixHop3Tier t) (toCryptixHop4Preset p))
        (hop4M24TransParams (toCryptixHop4Preset p)) innerVk claim hop3Vk tape.dagRegs →
      runWhirVerFsm (prodWhirVerConfigFor true (toCryptixHop3Tier t) (toCryptixHop4Preset p)).phaseTable
        (hop4PubIoMapOpt innerVk claim hop3Vk (some hop4aVk))
        (prodWhirVerConfigFor true (toCryptixHop3Tier t) (toCryptixHop4Preset p)).memSize maxSteps tape =
        some true →
      hop4aVkDigest64 (toCryptixHop4Preset p) innerVk hop3Vk = hop4aVk ∧
      (ChStuckOnTape tape ∨
        ∃ hop4aEnv : ByteArray,
          verifyBoundHop4TransparentForWhirVerWith blake2bWhirOracle
            (prodWhirVerConfigFor false (toCryptixHop3Tier t) (toCryptixHop4Preset p))
            (hop4M24TransParams (toCryptixHop4Preset p)) innerVk claim hop3Vk hop4aEnv = true)) :=
  ⟨fun vb t p => ⟨prodWhirVerConfigFor_isValid vb (toCryptixHop3Tier t) (toCryptixHop4Preset p),
      all_prodWhirVerConfigs_phaseTableWellFormed vb t p⟩,
   fun t p {_ _ _ _ _ _} hcfg hdag hrun =>
      prodDirect_schedule_sound (toCryptixHop3Tier t) (toCryptixHop4Preset p) hcfg hdag hrun,
   fun t p {_ _ _ _ _ _} hdag hrun =>
      prodBridged_schedule_sound (toCryptixHop3Tier t) (toCryptixHop4Preset p) hdag hrun⟩

/-! ## 2. Exact Option A (`m_4 = 23`) + Path I (`m = 24`) QROM-Q1 Contexts (`hop4QromCtxForHeader`) -/

/-- Uniform generalized QROM context matching `BoundVerifier.hop4WhirParamsForHeader hdr` literally
across all 6 executed Option A (`m_4 = 23`) + Path I (`m = 24`) `Hop 4` configurations, reusing
Wave H3a's certified `WhirExt5Sound.hop4*M23*Ctx` and `WhirQrom.hop4*M24TransCtx` directly. -/
def hop4QromCtxForHeader (hdr : Ix.Cert.Whir.WhirEnvelopeHeaderV2)
    (evalPointArr targetsArr : Array GoldilocksExt5) : WhirQromGenCtx :=
  if !hdr.zk && hdr.logN == whirProdM24LogN then
    match hdr.preset with
    | .v7J    => hop4V7JM24TransCtx evalPointArr targetsArr
    | .cdhz25 => hop4Cdhz25M24TransCtx evalPointArr targetsArr
  else
    match hdr.preset, hdr.zk with
    | .v7J, true     => hop4V7JM23ZkCtx evalPointArr targetsArr
    | .cdhz25, true  => hop4Cdhz25M23ZkCtx evalPointArr targetsArr
    | .v7J, false    => hop4V7JM23TransCtx evalPointArr targetsArr
    | .cdhz25, false => hop4Cdhz25M23TransCtx evalPointArr targetsArr

theorem hop4QromCtxForHeader_p (hdr : Ix.Cert.Whir.WhirEnvelopeHeaderV2)
    (e t : Array GoldilocksExt5) :
    (hop4QromCtxForHeader hdr e t).p = hop4WhirParamsForHeader hdr := by
  unfold hop4QromCtxForHeader hop4WhirParamsForHeader
  split_ifs
  · cases hdr.preset <;> rfl
  · cases hdr.preset <;> cases hdr.zk <;> rfl

theorem hop4QromCtxForHeader_numRounds (hdr : Ix.Cert.Whir.WhirEnvelopeHeaderV2)
    (e t : Array GoldilocksExt5) :
    (hop4QromCtxForHeader hdr e t).numRounds = 5 := by
  unfold hop4QromCtxForHeader
  split_ifs
  · cases hdr.preset <;> rfl
  · cases hdr.preset <;> cases hdr.zk <;> rfl

theorem hop4QromCtxForHeader_ok (hdr : Ix.Cert.Whir.WhirEnvelopeHeaderV2)
    (e t : Array GoldilocksExt5) :
    (hop4QromCtxForHeader hdr e t).OK := by
  unfold hop4QromCtxForHeader
  split_ifs
  · cases hdr.preset
    · exact hop4V7JM24TransCtx_ok e t
    · exact hop4Cdhz25M24TransCtx_ok e t
  · cases hdr.preset <;> cases hdr.zk
    · exact hop4V7JM23TransCtx_ok e t
    · exact hop4V7JM23ZkCtx_ok e t
    · exact hop4Cdhz25M23TransCtx_ok e t
    · exact hop4Cdhz25M23ZkCtx_ok e t

theorem hop4QromCtxForHeader_zk_eq_prodHop4M23ZkCtx
    {hdr : Ix.Cert.Whir.WhirEnvelopeHeaderV2} (hzkT : hdr.zk = true)
    (e t : Array GoldilocksExt5) :
    hop4QromCtxForHeader hdr e t = prodHop4M23ZkCtx (toCryptixHop4Preset hdr.preset) e t := by
  unfold hop4QromCtxForHeader prodHop4M23ZkCtx
  simp only [hzkT, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases hdr.preset <;> rfl

theorem hop4QromCtxForHeader_step0Weight259_ok
    {hdr : Ix.Cert.Whir.WhirEnvelopeHeaderV2} (hzkT : hdr.zk = true)
    (e t : Array GoldilocksExt5) :
    ((hop4QromCtxForHeader hdr e t).rcAt 0).step0WeightOK259 := by
  rw [hop4QromCtxForHeader_zk_eq_prodHop4M23ZkCtx hzkT]
  exact prodHop4M23ZkCtx_step0Weight259_ok (toCryptixHop4Preset hdr.preset) e t

theorem hop4QromCtxForHeader_mode (hdr : Ix.Cert.Whir.WhirEnvelopeHeaderV2)
    (e t : Array GoldilocksExt5) :
    (hop4QromCtxForHeader hdr e t).p.mode = if hdr.zk then .zk else .transparent := by
  unfold hop4QromCtxForHeader
  by_cases h : (!hdr.zk && hdr.logN == whirProdM24LogN) = true
  · have hzkF : hdr.zk = false := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.1
    simp only [h, ↓reduceIte]
    simp only [hzkF, Bool.false_eq_true, ↓reduceIte]
    cases hdr.preset <;> rfl
  · simp only [h]
    cases hdr.preset <;> cases hdr.zk <;> rfl

theorem hop4QromCtxForHeader_logNumRows_bounds (hdr : Ix.Cert.Whir.WhirEnvelopeHeaderV2)
    (e t : Array GoldilocksExt5) :
    5 ≤ (hop4QromCtxForHeader hdr e t).p.logNumRows ∧
    (hop4QromCtxForHeader hdr e t).p.logNumRows ≤ 27 := by
  unfold hop4QromCtxForHeader
  split_ifs
  · cases hdr.preset <;>
      exact ⟨by simp [hop4V7JM24TransCtx, hop4Cdhz25M24TransCtx, hop4V7JM24TransParams,
                      hop4Cdhz25M24TransParams, hop3V7J1ShB8Params],
             by simp [hop4V7JM24TransCtx, hop4Cdhz25M24TransCtx, hop4V7JM24TransParams,
                      hop4Cdhz25M24TransParams, hop3V7J1ShB8Params]⟩
  · cases hdr.preset <;> cases hdr.zk <;>
      exact ⟨by simp [hop4V7JM23ZkCtx, hop4Cdhz25M23ZkCtx, hop4V7JM23TransCtx, hop4Cdhz25M23TransCtx,
                      hop4V7JM23ZkParams, hop4Cdhz25M23ZkParams, hop4V7JM23TransParams, hop4Cdhz25M23TransParams],
             by simp [hop4V7JM23ZkCtx, hop4Cdhz25M23ZkCtx, hop4V7JM23TransCtx, hop4Cdhz25M23TransCtx,
                      hop4V7JM23ZkParams, hop4Cdhz25M23ZkParams, hop4V7JM23TransParams, hop4Cdhz25M23TransParams]⟩

/-! ## 3. Live `F9 05` Option A (`m_4 = 23`) `hwLo`-Free Unindexed-Salt `verifyWhirZkWithWeightWith` HVZK & QROM-128 Re-Exports -/

/-- **Exact Option A (`m_4 = 23`) `Hop 4` Live `verifyWhirZkWithWeightWith` (`msbCoord ≠ 0`)
`hwLo`-Free Unindexed-Salt Full-Protocol HVZK (Both `v7-J` & `CDHZ25`, Closes Red-Team A1 Part 2 & A5):**
Directly dispatches to Wave H3a's `exec_whir_zk_with_weight_unindexed_hvzk_hop4_{v7J,cdhz25}_m23`
on the ACTUAL executed `BoundVerifier` ZK parameters `hop4ProdWhirParams preset true` (`m = 23`,
`C = 20`, `k₀ = q_0 * 2^3 = 520`, `S ≤ 2^11` covering `Hop4ZkMaskLayout.build 23` with `1057 ≤ 2048`
slots, `L_0 = 2^29`, `64 B` leaf salts, `R = 5`, `fln_ext = 9`):
- **ZERO `hwLo` hypothesis**,
- Exact `tvDist = 0` on every `evalPoint : Fin 23 → Fp5Model` satisfying `SuffixKerSurj`,
- Bad-`evalPoint` probability & marginalized expected algebraic `tvDist ≤ 1 / 2^315`,
- `Pr[ρ = 0] = 1 / |Fp^5| ≤ 1 / 2^319`,
- Shipped unindexed-leaf (`UnindexedSaltedAns`, `RO(payload || salt_64B)`) 64B-salt Merkle hiding
  `≤ N_RO * L_unopened / 2^512 + L_unopened * (L_0 - 1) / 2^512 ≤ 1 / 2^354` for `N_RO ≤ 2^128`! -/
theorem exec_whir_zk_with_weight_unindexed_hvzk_hop4_m23
    (preset : Ix.Cert.Whir.Hop4Preset)
    {RestView : Type*} [Fintype RestView]
    {S N_RO : ℕ} {Row Digest : Type}
    [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
    (hSb : S ≤ 2 ^ 11) (hN : N_RO ≤ 2 ^ 128)
    (fs : Fin 20 → Fin (2 ^ 23) → GoldilocksField)
    {xs : Fin 520 → GoldilocksField} (hxs : Function.Injective xs) (hnz : ∀ i : Fin 520, xs i ≠ 0)
    {msbCoord : Fp5Model} (hmsb : msbCoord ≠ 0) (msbWeights : Fin S → Fp5Model)
    (γ : Fp5Model) {ρ : Fp5Model} (hρ : ρ ≠ 0)
    (round1ToR : (Fin (2 * 2 ^ 23) → Fp5Model) → RestView)
    (depth : ℕ)
    (rows : Fin (2 ^ (hop4ProdWhirParams preset true).zkExtParams.roundLeaves 0) → Row)
    (opened : Finset (Fin (2 ^ (hop4ProdWhirParams preset true).zkExtParams.roundLeaves 0)))
    (D : SaltedMerkleView (2 ^ (hop4ProdWhirParams preset true).zkExtParams.roundLeaves 0)
        Row Salt64 Digest opened →
      OracleComp (UnindexedSaltedAns Row Salt64 Digest) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    let p := hop4ProdWhirParams preset true
    let hSN : S ≤ 2 ^ 23 := le_trans hSb (by decide : 2 ^ 11 ≤ 2 ^ 23)
    p.zkSaltBytes = 64 ∧
    p.shapeValid = true ∧
    p.queries.headD 0 * 2 ^ p.foldingFactor = 520 ∧
    (Hop4Air.Hop4ZkMaskLayout.build 23).totalSlots ≤ 2 ^ 11 ∧
    (Hop4Air.validateHop4ZkLayout p).isSome = true ∧
    (∀ evalPoint targets em proof root0 maskTarget,
      Cryptix.CertiWHIR.verifyWhirZkWithWeightWith blake2bWhirOracle p
        evalPoint targets (some em) proof = some (root0, maskTarget) →
      4 ≤ proof.size ∧ proof[0]! = 0xF9 ∧ proof[1]! = 0x05 ∧ proof[2]! = 0x00 ∧ proof[3]! = 0x06 ∧
      em.rDots.size = p.numCols ∧ em.msbWeights.size ≤ 2 ^ p.logNumRows) ∧
    (∀ evalPoint : Fin 23 → Fp5Model,
      SuffixKerSurj Fp5Model.embedHom hSN xs (eqWeights evalPoint) →
      tvDist
        (realZkWithWeightView Fp5Model.embedHom fs xs (eqHalfWeights (eqWeights evalPoint) msbCoord)
          (msbSparseWeights hSN msbWeights) γ ρ round1ToR)
        (simZkWithWeightMsbNeZeroView Fp5Model.embedHom hSN xs (eqWeights evalPoint) msbCoord
          msbWeights γ ρ round1ToR) = 0) ∧
    unifProb (id : (Fin 23 → Fp5Model) → (Fin 23 → Fp5Model))
      (fun evalPoint => ¬ SuffixKerSurj Fp5Model.embedHom hSN xs (eqWeights evalPoint)) ≤
      1 / (2 : ℝ) ^ 315 ∧
    unifExpect (id : (Fin 23 → Fp5Model) → (Fin 23 → Fp5Model))
      (fun evalPoint =>
        tvDist
          (realZkWithWeightView Fp5Model.embedHom fs xs
            (eqHalfWeights (eqWeights evalPoint) msbCoord)
            (msbSparseWeights hSN msbWeights) γ ρ round1ToR)
          (simZkWithWeightMsbNeZeroView Fp5Model.embedHom hSN xs (eqWeights evalPoint) msbCoord
            msbWeights γ ρ round1ToR)) ≤
      1 / (2 : ℝ) ^ 315 ∧
    (((Finset.univ.filter fun r : Fp5Model => r = 0).card : ℝ) / (Fintype.card Fp5Model : ℝ) =
        (1 : ℝ) / (Fintype.card Fp5Model : ℝ) ∧
      (1 : ℝ) / (Fintype.card Fp5Model : ℝ) ≤ 1 / (2 : ℝ) ^ 319) ∧
    |realUnindexedMerkleGame depth rows opened D -
      idealUnindexedMerkleGame depth opened (fun i => rows i.1) D| ≤
      (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 +
        ((Finset.univ \ opened).card : ℝ) *
          ((2 ^ p.zkExtParams.roundLeaves 0 - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 512 ∧
    |realUnindexedMerkleGame depth rows opened D -
      idealUnindexedMerkleGame depth opened (fun i => rows i.1) D| ≤ 1 / (2 : ℝ) ^ 354 := by
  cases preset with
  | v7J =>
    exact exec_whir_zk_with_weight_unindexed_hvzk_hop4_v7J_m23 hSb hN fs hxs hnz hmsb msbWeights
      γ hρ round1ToR depth rows opened D hD
  | cdhz25 =>
    exact exec_whir_zk_with_weight_unindexed_hvzk_hop4_cdhz25_m23 hSb hN fs hxs hnz hmsb msbWeights
      γ hρ round1ToR depth rows opened D hD

/-- **Exact Option A (`m_4 = 23`) `Hop 4` Live `verifyWhirZkWithWeightWith` (`msbCoord = 0`)
`hwLo`-Free Unconditional Exact `tvDist = 0` + Unindexed 64B-Salt HVZK (`≤ 1 / 2^354`):**
Directly dispatches to Wave H3a's `exec_whir_zk_with_weight_msbZero_unindexed_hvzk_hop4_{v7J,cdhz25}_m23`. -/
theorem exec_whir_zk_with_weight_msbZero_unindexed_hvzk_hop4_m23
    (preset : Ix.Cert.Whir.Hop4Preset)
    {RestView : Type*} [Fintype RestView]
    {S N_RO : ℕ} {Row Digest : Type}
    [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
    (hSb : S ≤ 2 ^ 11) (hN : N_RO ≤ 2 ^ 128)
    (fs : Fin 20 → Fin (2 ^ 23) → GoldilocksField)
    {xs : Fin 520 → GoldilocksField} (hxs : Function.Injective xs) (hnz : ∀ i : Fin 520, xs i ≠ 0)
    (wEval : Fin (2 ^ 23) → Fp5Model) (msbWeights : Fin S → Fp5Model)
    (targets : Fin 20 → Fp5Model)
    (htargets : ∀ c : Fin 20, targets c = ∑ a : Fin (2 ^ 23), wEval a * Fp5Model.embedHom (fs c a))
    (γ : Fp5Model) {ρ : Fp5Model} (hρ : ρ ≠ 0)
    (round1ToR : (Fin (2 * 2 ^ 23) → Fp5Model) → RestView)
    (depth : ℕ)
    (rows : Fin (2 ^ (hop4ProdWhirParams preset true).zkExtParams.roundLeaves 0) → Row)
    (opened : Finset (Fin (2 ^ (hop4ProdWhirParams preset true).zkExtParams.roundLeaves 0)))
    (D : SaltedMerkleView (2 ^ (hop4ProdWhirParams preset true).zkExtParams.roundLeaves 0)
        Row Salt64 Digest opened →
      OracleComp (UnindexedSaltedAns Row Salt64 Digest) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    let p := hop4ProdWhirParams preset true
    let hSN : S ≤ 2 ^ 23 := le_trans hSb (by decide : 2 ^ 11 ≤ 2 ^ 23)
    p.zkSaltBytes = 64 ∧
    p.shapeValid = true ∧
    p.queries.headD 0 * 2 ^ p.foldingFactor = 520 ∧
    tvDist
      (realZkWithWeightView Fp5Model.embedHom fs xs (eqHalfWeights wEval 0)
        (msbSparseWeights hSN msbWeights) γ ρ round1ToR)
      (simZkWithWeightMsbZeroView Fp5Model.embedHom hSN xs wEval msbWeights targets γ ρ
        round1ToR) = 0 ∧
    |realUnindexedMerkleGame depth rows opened D -
      idealUnindexedMerkleGame depth opened (fun i => rows i.1) D| ≤
      (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 +
        ((Finset.univ \ opened).card : ℝ) *
          ((2 ^ p.zkExtParams.roundLeaves 0 - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 512 ∧
    |realUnindexedMerkleGame depth rows opened D -
      idealUnindexedMerkleGame depth opened (fun i => rows i.1) D| ≤ 1 / (2 : ℝ) ^ 354 := by
  cases preset with
  | v7J =>
    exact exec_whir_zk_with_weight_msbZero_unindexed_hvzk_hop4_v7J_m23 hSb hN fs hxs hnz
      wEval msbWeights targets htargets γ hρ round1ToR depth rows opened D hD
  | cdhz25 =>
    exact exec_whir_zk_with_weight_msbZero_unindexed_hvzk_hop4_cdhz25_m23 hSb hN fs hxs hnz
      wEval msbWeights targets htargets γ hρ round1ToR depth rows opened D hD

/-- Direct re-export of Wave H3a's Option A (`m_4 = 23`) & `m = 22` live `verifyWhirZkWithWeightWith`
`hwLo`-free unindexed-salt HVZK theorems. -/
abbrev hop4_m23_v7J_zk_with_weight_hvzk_ref := @exec_whir_zk_with_weight_unindexed_hvzk_hop4_v7J_m23
abbrev hop4_m23_cdhz25_zk_with_weight_hvzk_ref := @exec_whir_zk_with_weight_unindexed_hvzk_hop4_cdhz25_m23
abbrev hop4_m23_v7J_zk_with_weight_msbZero_hvzk_ref := @exec_whir_zk_with_weight_msbZero_unindexed_hvzk_hop4_v7J_m23
abbrev hop4_m23_cdhz25_zk_with_weight_msbZero_hvzk_ref := @exec_whir_zk_with_weight_msbZero_unindexed_hvzk_hop4_cdhz25_m23
abbrev hop4_m22_v7J_zk_with_weight_hvzk_ref := @exec_whir_zk_with_weight_unindexed_hvzk_hop4_v7J
abbrev hop4_m22_cdhz25_zk_with_weight_hvzk_ref := @exec_whir_zk_with_weight_unindexed_hvzk_hop4_cdhz25

/-- Direct re-export of Wave H3a's Option A (`m_4 = 23`), `m = 22`, and Path I (`m = 24`)
live `verifyWhirZkWithWeightWith` and transparent Hop-4 QROM-128 theorems. -/
abbrev hop4_m23_v7J_zk_with_weight_qrom128_ref := @exec_qrom_soundness_hop4_v7J_m23_zk_with_weight_128
abbrev hop4_m23_cdhz25_zk_with_weight_qrom128_ref := @exec_qrom_soundness_hop4_cdhz25_m23_zk_with_weight_128
abbrev hop4_m23_v7J_transparent_qrom128_ref := @exec_qrom_soundness_hop4_v7J_m23_transparent_128
abbrev hop4_m23_cdhz25_transparent_qrom128_ref := @exec_qrom_soundness_hop4_cdhz25_m23_transparent_128
abbrev hop4_m22_v7J_zk_with_weight_qrom128_ref := @exec_qrom_soundness_hop4_v7J_zk_with_weight_128
abbrev hop4_m22_cdhz25_zk_with_weight_qrom128_ref := @exec_qrom_soundness_hop4_cdhz25_zk_with_weight_128
abbrev hop4_m22_v7J_transparent_qrom128_ref := @exec_qrom_soundness_hop4_v7J_transparent_128
abbrev hop4_m22_cdhz25_transparent_qrom128_ref := @exec_qrom_soundness_hop4_cdhz25_transparent_128
abbrev hop4_m24_v7J_transparent_qrom128_ref := @exec_qrom_soundness_hop4_v7J_m24_transparent_128
abbrev hop4_m24_cdhz25_transparent_qrom128_ref := @exec_qrom_soundness_hop4_cdhz25_m24_transparent_128

/-! ## 4. QROM-Relativized `BoundHop4Backend` & Headline Executed Verifier Soundness Theorems -/

/-- QROM-oracle-relativized `BoundHop4Backend` invoking `Hop4Air.verifyBoundHop4{Transparent,Zk}ForWhirVerWith`
over the compressed-oracle database `D` (`whirOracleOfDbFor numRounds D`) and the exact compiled
`WhirVerTables.prodWhirVerConfigFor` schedule. -/
noncomputable def qromWhirVerHop4Backend (D : WhirQromX → Option WhirQromY) (numRounds : Nat := 5) :
    BoundHop4Backend where
  verifyTransparent := fun tier preset p vk cl h3 body h4a? =>
    let cfg := prodWhirVerConfigFor h4a?.isSome (toCryptixHop3Tier tier) (toCryptixHop4Preset preset)
    verifyBoundHop4TransparentForWhirVerWith (whirOracleOfDbFor numRounds D) cfg p vk cl h3 body h4a?
  verifyZk := fun tier preset p vk cl h3 body h4a? =>
    let cfg := prodWhirVerConfigFor h4a?.isSome (toCryptixHop3Tier tier) (toCryptixHop4Preset preset)
    verifyBoundHop4ZkForWhirVerWith (whirOracleOfDbFor numRounds D) cfg p vk cl h3 body h4a?
  isLinked := true

set_option maxRecDepth 2000 in
/-- **Headline Executed Transparent (`F9 04`) Option D2 Bound Verifier Soundness Theorem
(`verifyBoundWhirEnvelopeV2Bytes_transparent_sound`):**

From ANY accepting call to the shipped pure-Lean zero-FFI verifier
`BoundVerifier.verifyBoundWhirEnvelopeV2Bytes expectedInnerVkDigest64 claimsBytes envelope = .ok hdr`
with `hdr.zk = false`, proves:
1. **Concrete Wire & Statement Binding Guards:**
   - `141 ≤ envelope.size < 512,000` (`< 500 KiB`), `hdr.viaM24Bridge = false`,
     `hdr.logN ∈ {23, 24}`, `hdr.numCols = 20`, `hdr.saltBytes = 0`,
   - Pinned Option 1A inner VK (`∃ prog : PinnedAggrV7Program, hdr.innerVkDigest64 = prog.vkDigest64`),
   - Canonical claim binding (`v7ClaimDigest64OfBytes claimsBytes = .ok clBytes` → `hdr.claimDigest64`),
   - Compiled `WhirVerTables.prodWhirVerConfigFor` schedule validity (`cfg.isValid = true`) AND
     `phaseTableWellFormed cfg.phaseTable`,
   - Exact executed `Hop4Air.verifyBoundHop4TransparentForWhirVerWith blake2bWhirOracle cfg hop4Params
     vkC clC h3C innerBody none = true`.
2. **Non-WHIR Algebraic Dominance:**
   `hop4TransNonWhirError hop4Params.logNumRows < 1 / ((2 : ℝ) ^ 128) ^ 2` (`≪ 2^-200`).
3. **Boundary 1 + Boundary 2A `safe256` End-to-End Composition (ZERO `NoLeafAlias`, ZERO `¬ WhirVerDagPushOk`!):**
   For any QROM database `D` accepting `(cfg, hop4Params, vkC, clC, h3C, innerBody)` under
   `whirOracleOfDbFor 5 D`, any SSA DAG `dag` with `DagOutputsOutside dag 16 349` matching
   `(cfg.dagLen, cfg.innerDagDigest64)`, and any valid `hop3Cfg`, unconditionally yields ONE of:
   - **WHIR PQ QROM Forgery (`WhirForgeTransparentGen`),**
   - **Non-WHIR AIR/GKR/LogUp/Shift/DAG Bad Event (`BadWhirVerAirTransTranscript`, ZERO `¬ WhirVerDagPushOk`!),** OR
   - **Chronological `WhirVerAir` execution (`DagSatisfied dag tape.dagRegs ∧ runWhirVerFsm = some true`)**
     which (under `DirectHop3DagSpec`) unconditionally certifies via `WhirVerScheduleSound.prodDirect_schedule_sound`
     that `hop3VkDigest64 (hop3TierParams hdr.hop3Tier) vkC = h3C` AND either `ChStuckOnTape tape`
     OR concrete `Hop 3` `verifyBoundHop3TransparentForProgWith blake2bWhirOracle hop3Cfg ... = true`!
4. **Unified Hash-Only 128-Bit PQ QROM-Q1 Forgery Bound (`≤ ((Q + Nv) / 2^128)^2 < 1`):**
   Holds for the exact executed `hop4QromCtxForHeader hdr evalPointArr targetsArr` (covering BOTH
   Option A `m_4 = 23` via `exec_qrom_soundness_hop4_{v7J,cdhz25}_m23_transparent_128` AND
   Path I `m = 24` via `exec_qrom_soundness_hop4_{v7J,cdhz25}_m24_transparent_128`)! -/
theorem verifyBoundWhirEnvelopeV2Bytes_transparent_sound
    {expectedInnerVkDigest64 claimsBytes envelope : ByteArray}
    {hdr : Ix.Cert.Whir.WhirEnvelopeHeaderV2}
    (hacc : verifyBoundWhirEnvelopeV2Bytes expectedInnerVkDigest64 claimsBytes envelope = .ok hdr)
    (hzkF : hdr.zk = false)
    {W_aux : Type*} [Fintype W_aux]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeTransparentGen (hop4QromCtxForHeader hdr evalPointArr targetsArr)
      (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))] :
    let innerBody := envelope.extract whirHeaderV2Len envelope.size
    let hop3Vk := deriveHop3VkDigest64 hdr.hop3Tier hdr.innerVkDigest64
    let hop4Params := hop4WhirParamsForHeader hdr
    let cfg := prodWhirVerConfigFor false (toCryptixHop3Tier hdr.hop3Tier) (toCryptixHop4Preset hdr.preset)
    let vkC := toCryptixDigest64 hdr.innerVkDigest64
    let clC := toCryptixDigest64 hdr.claimDigest64
    let h3C := toCryptixDigest64 hop3Vk
    let ctx := hop4QromCtxForHeader hdr evalPointArr targetsArr
    -- (1) Concrete wire, pinned-VK, claim-binding, schedule, and executed verifier guards
    whirHeaderV2Len ≤ envelope.size ∧
    envelope.size < whirMaxTransparentEnvelopeBytes ∧
    hdr.viaM24Bridge = false ∧
    (hdr.logN = whirProdLogN ∨ hdr.logN = whirProdM24LogN) ∧
    hdr.numCols = whirProdNumCols ∧
    hdr.saltBytes = 0 ∧
    (∃ prog : PinnedAggrV7Program,
      hdr.innerVkDigest64 = prog.vkDigest64 ∧ isPinnedAggrV7Vk64 hdr.innerVkDigest64 = true) ∧
    (∃ clBytes,
      Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes claimsBytes = .ok clBytes ∧
      Ix.Crypto.Blake2b512.Digest64.ofBytes? clBytes = some hdr.claimDigest64) ∧
    cfg.isValid = true ∧
    phaseTableWellFormed cfg.phaseTable ∧
    verifyBoundHop4TransparentForWhirVerWith blake2bWhirOracle cfg hop4Params
      vkC clC h3C innerBody none = true ∧
    -- (2) Non-WHIR algebraic dominance (`< 2^-256 ≪ 2^-200`)
    hop4TransNonWhirError hop4Params.logNumRows < 1 / ((2 : ℝ) ^ 128) ^ 2 ∧
    -- (3) Boundary 1 + Boundary 2A `safe256` end-to-end reduction (ZERO `NoLeafAlias`, ZERO `¬ WhirVerDagPushOk`!)
    (∀ (D : WhirQromX → Option WhirQromY) (dag : Array DagEntry) (hop3Cfg : CoreProgramConfig),
      DagEntriesSsa dag →
      DagOutputsOutside dag 16 349 →
      cfg.dagLen = dag.size →
      cfg.innerDagDigest64 = dagDigest64With blake2bWhirOracle dag →
      verifyBoundHop4TransparentForWhirVerWith (whirOracleOfDbFor 5 D) cfg hop4Params
        vkC clC h3C innerBody none = true →
      (∃ (whirBody : ByteArray) (outer : OuterAirTransparentResult),
        WhirForgeTransparentGen { ctx with evalPointArr := outer.zWhir, targetsArr := outer.targets }
          (fun _ : Unit => whirBody) ((), D)) ∨
      (∃ (outer : OuterAirTransparentResult)
        (W : Fin (2 ^ (hop4Params.logNumRows - 2)) → MacroRow Goldilocks)
        (wit : AirSectionTransWitness (whirOracleOfDbFor 5 D)
          evalWhirVerBankedAirResidual (evalWhirVer16LogupLeaves cfg.phaseTable) hop4Params
          (Cryptix.CertiWHIR.Hop4Air.hop4PubIoBytesOpt vkC clC h3C none)
          (hop4WhirVerSignedPubEntriesOpt cfg vkC clC h3C none) outer)
        (den0 : GoldilocksExt5)
        (chain : GkrTransChain 0 (gkrLayerSchedule (hop4Params.logNumRows + 2)).toList
          #[] (wit.pubRat.mul den0) den0 wit.rLu wit.vNum wit.vDen),
        BadWhirVerAirTransTranscript dag W wit den0 chain) ∨
      (∃ (tape : FsmTape) (steps : Nat),
        Cryptix.CertiWHIR.Exec.TraceExtract.DagSatisfied dag tape.dagRegs ∧
        runWhirVerFsm cfg.phaseTable (hop4PubIoMap vkC clC h3C) cfg.memSize (steps + 1) tape = some true ∧
        (hop3Cfg.isValid = true →
          DirectHop3DagSpec hop3Cfg (hop3TierParams (toCryptixHop3Tier hdr.hop3Tier)) vkC clC tape.dagRegs →
          hop3VkDigest64 (hop3TierParams (toCryptixHop3Tier hdr.hop3Tier)) vkC = h3C ∧
          (ChStuckOnTape tape ∨
            ∃ hop3Env : ByteArray,
              verifyBoundHop3TransparentForProgWith blake2bWhirOracle hop3Cfg
                (hop3TierParams (toCryptixHop3Tier hdr.hop3Tier)) vkC clC hop3Env = true)))) ∧
    -- (4) Unified hash-only 128-bit PQ QROM-Q1 forgery bound
    measProb
      (WhirForgeTransparentGen ctx
        (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))
      (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) ≤
      ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 ∧
    measProb
      (WhirForgeTransparentGen ctx
        (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))
      (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) < (1 : ℝ) := by
  have hg := verifyBoundWhirEnvelopeV2Bytes_accept_guards hacc
  obtain ⟨hge, hltCap, _, _, hpin, hcl, _, ⟨hlogN, hnumCols, _, hsalt⟩, hnoBr, _, htrAcc, _⟩ := hg
  have hbrF : hdr.viaM24Bridge = false := hnoBr hzkF
  have hlt512 : envelope.size < whirMaxTransparentEnvelopeBytes := by
    rw [hzkF] at hltCap; exact hltCap
  have hlog2324 : hdr.logN = whirProdLogN ∨ hdr.logN = whirProdM24LogN := by
    rw [hlogN]
    unfold hop4WhirParamsForHeader
    split_ifs
    · cases hdr.preset <;> exact Or.inr rfl
    · cases hdr.preset <;> simp [hzkF, hop4ProdWhirParams, hop4V7JM23TransParams,
        hop4Cdhz25M23TransParams, whirProdLogN]
  have hcols20 : hdr.numCols = whirProdNumCols := by
    rw [hnumCols]
    unfold hop4WhirParamsForHeader
    split_ifs
    · cases hdr.preset <;> rfl
    · cases hdr.preset <;> simp [hzkF, hop4ProdWhirParams, hop4V7JM23TransParams,
        hop4Cdhz25M23TransParams, whirProdNumCols]
  have hsalt0 : hdr.saltBytes = 0 := by
    have h0 : hdr.saltBytes.toNat = 0 := by
      rw [hsalt]
      unfold hop4WhirParamsForHeader
      split_ifs
      · cases hdr.preset <;> rfl
      · cases hdr.preset <;> simp [hzkF, hop4ProdWhirParams, hop4V7JM23TransParams,
          hop4Cdhz25M23TransParams]
    exact UInt8.toNat_inj.mp h0
  have hcfgVal' : (prodWhirVerConfigFor false (toCryptixHop3Tier hdr.hop3Tier)
      (toCryptixHop4Preset hdr.preset)).isValid = true :=
    prodWhirVerConfigFor_isValid false (toCryptixHop3Tier hdr.hop3Tier) (toCryptixHop4Preset hdr.preset)
  have hphWf : phaseTableWellFormed (prodWhirVerConfigFor false
      (toCryptixHop3Tier hdr.hop3Tier) (toCryptixHop4Preset hdr.preset)).phaseTable :=
    all_prodWhirVerConfigs_phaseTableWellFormed false hdr.hop3Tier hdr.preset
  have htrAcc' : verifyBoundHop4TransparentForWhirVerWith blake2bWhirOracle
      (prodWhirVerConfigFor false (toCryptixHop3Tier hdr.hop3Tier) (toCryptixHop4Preset hdr.preset))
      (hop4WhirParamsForHeader hdr)
      (toCryptixDigest64 hdr.innerVkDigest64)
      (toCryptixDigest64 hdr.claimDigest64)
      (toCryptixDigest64 (deriveHop3VkDigest64 hdr.hop3Tier hdr.innerVkDigest64))
      (envelope.extract whirHeaderV2Len envelope.size) none = true := by
    have h1 := htrAcc hzkF
    simpa only [hbrF] using h1
  let ctx := hop4QromCtxForHeader hdr evalPointArr targetsArr
  have hctxOk : ctx.OK := hop4QromCtxForHeader_ok hdr evalPointArr targetsArr
  have hctxP : ctx.p = hop4WhirParamsForHeader hdr :=
    hop4QromCtxForHeader_p hdr evalPointArr targetsArr
  have hctxR : ctx.numRounds = 5 := hop4QromCtxForHeader_numRounds hdr evalPointArr targetsArr
  have hctxM : ctx.p.mode = .transparent := by
    rw [hop4QromCtxForHeader_mode hdr evalPointArr targetsArr, hzkF]; rfl
  have ⟨hm5, hm27⟩ := hop4QromCtxForHeader_logNumRows_bounds hdr evalPointArr targetsArr
  have hnonWhir : hop4TransNonWhirError (hop4WhirParamsForHeader hdr).logNumRows <
      1 / ((2 : ℝ) ^ 128) ^ 2 := by
    rw [← hctxP]; exact hop4TransNonWhirError_lt_two_neg_256 hm5 hm27
  have hqrom : measProb
      (WhirForgeTransparentGen ctx
        (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))
      (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) ≤
      ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 ∧
    measProb
      (WhirForgeTransparentGen ctx
        (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))
      (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) < (1 : ℝ) :=
    qrom_soundness_whir_gen_transparent_128 hctxOk hctxM hAdvU hψ0 hNv hN proofOf
  refine ⟨hge, hlt512, hbrF, hlog2324, hcols20, hsalt0, hpin, hcl, hcfgVal', hphWf, htrAcc',
    hnonWhir, ?_, hqrom.1, hqrom.2⟩
  intro D dag hop3Cfg hSsa hDagOut hDagLen hDagDig hQromAcc
  have hcast : ∀ (P : WhirParams) (R : Nat),
      P = ctx.p → R = ctx.numRounds →
      verifyBoundHop4TransparentForWhirVerWith (whirOracleOfDbFor R D)
        (prodWhirVerConfigFor false (toCryptixHop3Tier hdr.hop3Tier) (toCryptixHop4Preset hdr.preset)) P
        (toCryptixDigest64 hdr.innerVkDigest64)
        (toCryptixDigest64 hdr.claimDigest64)
        (toCryptixDigest64 (deriveHop3VkDigest64 hdr.hop3Tier hdr.innerVkDigest64))
        (envelope.extract whirHeaderV2Len envelope.size) none = true →
      (∃ (whirBody : ByteArray) (outer : OuterAirTransparentResult),
        WhirForgeTransparentGen { ctx with evalPointArr := outer.zWhir, targetsArr := outer.targets }
          (fun _ : Unit => whirBody) ((), D)) ∨
      (∃ (outer : OuterAirTransparentResult)
        (W : Fin (2 ^ (P.logNumRows - 2)) → MacroRow Goldilocks)
        (wit : AirSectionTransWitness (whirOracleOfDbFor R D)
          evalWhirVerBankedAirResidual
          (evalWhirVer16LogupLeaves
            (prodWhirVerConfigFor false (toCryptixHop3Tier hdr.hop3Tier) (toCryptixHop4Preset hdr.preset)).phaseTable)
          P
          (Cryptix.CertiWHIR.Hop4Air.hop4PubIoBytesOpt
            (toCryptixDigest64 hdr.innerVkDigest64) (toCryptixDigest64 hdr.claimDigest64)
            (toCryptixDigest64 (deriveHop3VkDigest64 hdr.hop3Tier hdr.innerVkDigest64)) none)
          (hop4WhirVerSignedPubEntriesOpt
            (prodWhirVerConfigFor false (toCryptixHop3Tier hdr.hop3Tier) (toCryptixHop4Preset hdr.preset))
            (toCryptixDigest64 hdr.innerVkDigest64) (toCryptixDigest64 hdr.claimDigest64)
            (toCryptixDigest64 (deriveHop3VkDigest64 hdr.hop3Tier hdr.innerVkDigest64)) none) outer)
        (den0 : GoldilocksExt5)
        (chain : GkrTransChain 0 (gkrLayerSchedule (P.logNumRows + 2)).toList
          #[] (wit.pubRat.mul den0) den0 wit.rLu wit.vNum wit.vDen),
        BadWhirVerAirTransTranscript dag W wit den0 chain) ∨
      (∃ (tape : FsmTape) (steps : Nat),
        Cryptix.CertiWHIR.Exec.TraceExtract.DagSatisfied dag tape.dagRegs ∧
        runWhirVerFsm
          (prodWhirVerConfigFor false (toCryptixHop3Tier hdr.hop3Tier) (toCryptixHop4Preset hdr.preset)).phaseTable
          (hop4PubIoMap (toCryptixDigest64 hdr.innerVkDigest64) (toCryptixDigest64 hdr.claimDigest64)
            (toCryptixDigest64 (deriveHop3VkDigest64 hdr.hop3Tier hdr.innerVkDigest64)))
          (prodWhirVerConfigFor false (toCryptixHop3Tier hdr.hop3Tier) (toCryptixHop4Preset hdr.preset)).memSize
          (steps + 1) tape = some true) := by
    rintro _ _ rfl rfl hqa
    rcases prod_hop4_transparent_qrom_end_to_end_soundness false
        (toCryptixHop3Tier hdr.hop3Tier) (toCryptixHop4Preset hdr.preset)
        hctxOk hm27 dag hSsa hDagOut hDagLen hDagDig hqa with hForge | hBad | hTrace
    · exact Or.inl hForge
    · exact Or.inr (Or.inl hBad)
    · rcases hTrace with ⟨T⟩
      obtain ⟨tape, steps, hdagSat, hrun⟩ := chron_whirVerAir_sound T
      exact Or.inr (Or.inr ⟨tape, steps, hdagSat, hrun⟩)
  rcases hcast (hop4WhirParamsForHeader hdr) 5 hctxP.symm hctxR.symm hQromAcc
    with hForge | hBad | ⟨tape, steps, hdagSat, hrun⟩
  · exact Or.inl hForge
  · exact Or.inr (Or.inl hBad)
  · exact Or.inr (Or.inr ⟨tape, steps, hdagSat, hrun, fun h3Val h3Dag =>
      prodDirect_schedule_sound (toCryptixHop3Tier hdr.hop3Tier) (toCryptixHop4Preset hdr.preset)
        h3Val h3Dag hrun⟩)

/-- **Direct QROM-Backend Transparent `Hop 4 → Hop 3` Composition Corollary
(`verifyBoundWhirEnvelopeV2With_qrom_transparent_implies_hop3`):**
Composes `BoundVerifier.verifyBoundWhirEnvelopeV2With (qromWhirVerHop4Backend D 5)` directly with
`TraceExtract.prod_hop4_transparent_qrom_implies_verifyBoundHop3Transparent` AND
`WhirVerScheduleSound.prodDirect_hScheduleSound` (discharging `hScheduleSound`, `NoLeafAlias`,
AND `¬ WhirVerDagPushOk` unconditionally for all 3 production `Hop3Tier` tables!). -/
theorem verifyBoundWhirEnvelopeV2With_qrom_transparent_implies_hop3
    {D : WhirQromX → Option WhirQromY}
    {expectedInnerVkDigest64 claimsBytes envelope : ByteArray}
    {res : VerifiedWhirV2Envelope}
    (hacc : verifyBoundWhirEnvelopeV2With (qromWhirVerHop4Backend D 5)
      expectedInnerVkDigest64 claimsBytes envelope true = .ok res)
    (hzkF : res.header.zk = false)
    (dag : Array DagEntry) (hop3Cfg : CoreProgramConfig)
    (hSsa : DagEntriesSsa dag)
    (hDagOut : DagOutputsOutside dag 16 349)
    (hCfgLen : (prodWhirVerConfigFor false (toCryptixHop3Tier res.header.hop3Tier)
      (toCryptixHop4Preset res.header.preset)).dagLen = dag.size)
    (hCfgDig : (prodWhirVerConfigFor false (toCryptixHop3Tier res.header.hop3Tier)
      (toCryptixHop4Preset res.header.preset)).innerDagDigest64 = dagDigest64With blake2bWhirOracle dag)
    (h3CfgVal : hop3Cfg.isValid = true)
    (hNoStuck : ∀ tape maxSteps,
      runWhirVerFsm (prodWhirVerConfigFor false (toCryptixHop3Tier res.header.hop3Tier)
        (toCryptixHop4Preset res.header.preset)).phaseTable
        (hop4PubIoMap (toCryptixDigest64 res.header.innerVkDigest64)
          (toCryptixDigest64 res.header.claimDigest64)
          (toCryptixDigest64 res.hop3VkDigest64))
        (prodWhirVerConfigFor false (toCryptixHop3Tier res.header.hop3Tier)
          (toCryptixHop4Preset res.header.preset)).memSize maxSteps tape = some true →
      ¬ ChStuckOnTape tape)
    (hDagSpec : ∀ tape maxSteps,
      Cryptix.CertiWHIR.Exec.TraceExtract.DagSatisfied dag tape.dagRegs →
      runWhirVerFsm (prodWhirVerConfigFor false (toCryptixHop3Tier res.header.hop3Tier)
        (toCryptixHop4Preset res.header.preset)).phaseTable
        (hop4PubIoMap (toCryptixDigest64 res.header.innerVkDigest64)
          (toCryptixDigest64 res.header.claimDigest64)
          (toCryptixDigest64 res.hop3VkDigest64))
        (prodWhirVerConfigFor false (toCryptixHop3Tier res.header.hop3Tier)
          (toCryptixHop4Preset res.header.preset)).memSize maxSteps tape = some true →
      DirectHop3DagSpec hop3Cfg (hop3TierParams (toCryptixHop3Tier res.header.hop3Tier))
        (toCryptixDigest64 res.header.innerVkDigest64)
        (toCryptixDigest64 res.header.claimDigest64) tape.dagRegs) :
    let ctx := hop4QromCtxForHeader res.header #[] #[]
    let cfg := prodWhirVerConfigFor false (toCryptixHop3Tier res.header.hop3Tier)
      (toCryptixHop4Preset res.header.preset)
    let vkC := toCryptixDigest64 res.header.innerVkDigest64
    let clC := toCryptixDigest64 res.header.claimDigest64
    let h3C := toCryptixDigest64 res.hop3VkDigest64
    let h3P := hop3TierParams (toCryptixHop3Tier res.header.hop3Tier)
    (∃ (whirBody : ByteArray) (outer : OuterAirTransparentResult),
      WhirForgeTransparentGen { ctx with evalPointArr := outer.zWhir, targetsArr := outer.targets }
        (fun _ : Unit => whirBody) ((), D)) ∨
    (∃ (outer : OuterAirTransparentResult)
      (W : Fin (2 ^ (ctx.p.logNumRows - 2)) → MacroRow Goldilocks)
      (wit : AirSectionTransWitness (whirOracleOfDbFor 5 D)
        evalWhirVerBankedAirResidual (evalWhirVer16LogupLeaves cfg.phaseTable) ctx.p
        (Cryptix.CertiWHIR.Hop4Air.hop4PubIoBytesOpt vkC clC h3C none)
        (hop4WhirVerSignedPubEntriesOpt cfg vkC clC h3C none) outer)
      (den0 : GoldilocksExt5)
      (chain : GkrTransChain 0 (gkrLayerSchedule (ctx.p.logNumRows + 2)).toList
        #[] (wit.pubRat.mul den0) den0 wit.rLu wit.vNum wit.vDen),
      BadWhirVerAirTransTranscript dag W wit den0 chain) ∨
    (hop3VkDigest64 h3P vkC = h3C ∧
      ∃ (hop3Env airSection whirBody : ByteArray) (outer : OuterAirTransparentResult),
        verifyBoundHop3TransparentForProgWith blake2bWhirOracle hop3Cfg h3P vkC clC hop3Env = true ∧
        unpackAirEnvelope hop3Env .transparent = some (airSection, whirBody) ∧
        verifyAirSectionTransparentWith blake2bWhirOracle h3P
          (hop3PubIoBytes vkC clC) (hop3SignedPubEntries hop3Cfg vkC clC) airSection = some outer ∧
        extractWhirRoot0 whirBody = some outer.root0 ∧
        Cryptix.CertiWHIR.verifyTransparentMultiWith blake2bWhirOracle h3P
          outer.zWhir outer.targets whirBody = true) := by
  obtain ⟨_, _, _, hdecOk, ⟨expectedVk, _, hvkEq, _, hh4aEq, _, _⟩, _, _,
    ⟨_, hh4PEq, _, _, _, _⟩, _, hver⟩ := verifyBoundWhirEnvelopeV2With_invariants hacc
  have hbrF : res.header.viaM24Bridge = false :=
    WhirEnvelopeHeaderV2.decode_rejects_transparent_bridge hdecOk hzkF
  have hh4aNone : res.hop4aVkDigest64? = none := by rw [hh4aEq, hbrF]; rfl
  simp only [hzkF, Bool.false_eq_true, ↓reduceIte, hh4aNone, Option.map_none,
    qromWhirVerHop4Backend, Option.isSome_none, hh4PEq] at hver
  let ctx := hop4QromCtxForHeader res.header #[] #[]
  have hctxOk : ctx.OK := hop4QromCtxForHeader_ok res.header #[] #[]
  have hctxP : ctx.p = hop4WhirParamsForHeader res.header := hop4QromCtxForHeader_p res.header #[] #[]
  have hctxR : ctx.numRounds = 5 := hop4QromCtxForHeader_numRounds res.header #[] #[]
  have ⟨_, hm27⟩ := hop4QromCtxForHeader_logNumRows_bounds res.header #[] #[]
  have hcast : ∀ (P : WhirParams) (R : Nat),
      P = ctx.p → R = ctx.numRounds →
      verifyBoundHop4TransparentForWhirVerWith (whirOracleOfDbFor R D)
        (prodWhirVerConfigFor false (toCryptixHop3Tier res.header.hop3Tier) (toCryptixHop4Preset res.header.preset)) P
        (toCryptixDigest64 res.header.innerVkDigest64)
        (toCryptixDigest64 res.header.claimDigest64)
        (toCryptixDigest64 res.hop3VkDigest64)
        (envelope.extract whirHeaderV2Len envelope.size) none = true →
      (∀ tape maxSteps,
        Cryptix.CertiWHIR.Exec.TraceExtract.DagSatisfied dag tape.dagRegs →
        runWhirVerFsm
          (prodWhirVerConfigFor false (toCryptixHop3Tier res.header.hop3Tier) (toCryptixHop4Preset res.header.preset)).phaseTable
          (hop4PubIoMap (toCryptixDigest64 res.header.innerVkDigest64)
            (toCryptixDigest64 res.header.claimDigest64) (toCryptixDigest64 res.hop3VkDigest64))
          (prodWhirVerConfigFor false (toCryptixHop3Tier res.header.hop3Tier) (toCryptixHop4Preset res.header.preset)).memSize
          maxSteps tape = some true →
        hop3VkDigest64With blake2bWhirOracle (hop3TierParams (toCryptixHop3Tier res.header.hop3Tier))
          (toCryptixDigest64 res.header.innerVkDigest64) = toCryptixDigest64 res.hop3VkDigest64 ∧
        ∃ hop3Env : ByteArray,
          verifyBoundHop3TransparentForProgWith blake2bWhirOracle hop3Cfg
            (hop3TierParams (toCryptixHop3Tier res.header.hop3Tier))
            (toCryptixDigest64 res.header.innerVkDigest64)
            (toCryptixDigest64 res.header.claimDigest64) hop3Env = true) →
      (∃ (whirBody : ByteArray) (outer : OuterAirTransparentResult),
        WhirForgeTransparentGen { ctx with evalPointArr := outer.zWhir, targetsArr := outer.targets }
          (fun _ : Unit => whirBody) ((), D)) ∨
      (∃ (outer : OuterAirTransparentResult)
        (W : Fin (2 ^ (ctx.p.logNumRows - 2)) → MacroRow Goldilocks)
        (wit : AirSectionTransWitness (whirOracleOfDbFor R D)
          evalWhirVerBankedAirResidual
          (evalWhirVer16LogupLeaves
            (prodWhirVerConfigFor false (toCryptixHop3Tier res.header.hop3Tier) (toCryptixHop4Preset res.header.preset)).phaseTable)
          ctx.p
          (Cryptix.CertiWHIR.Hop4Air.hop4PubIoBytesOpt (toCryptixDigest64 res.header.innerVkDigest64)
            (toCryptixDigest64 res.header.claimDigest64) (toCryptixDigest64 res.hop3VkDigest64) none)
          (hop4WhirVerSignedPubEntriesOpt
            (prodWhirVerConfigFor false (toCryptixHop3Tier res.header.hop3Tier) (toCryptixHop4Preset res.header.preset))
            (toCryptixDigest64 res.header.innerVkDigest64)
            (toCryptixDigest64 res.header.claimDigest64) (toCryptixDigest64 res.hop3VkDigest64) none) outer)
        (den0 : GoldilocksExt5)
        (chain : GkrTransChain 0 (gkrLayerSchedule (ctx.p.logNumRows + 2)).toList
          #[] (wit.pubRat.mul den0) den0 wit.rLu wit.vNum wit.vDen),
        BadWhirVerAirTransTranscript dag W wit den0 chain) ∨
      (hop3VkDigest64 (hop3TierParams (toCryptixHop3Tier res.header.hop3Tier))
          (toCryptixDigest64 res.header.innerVkDigest64) = toCryptixDigest64 res.hop3VkDigest64 ∧
        ∃ (hop3Env airSection whirBody : ByteArray) (outer : OuterAirTransparentResult),
          verifyBoundHop3TransparentForProgWith blake2bWhirOracle hop3Cfg
            (hop3TierParams (toCryptixHop3Tier res.header.hop3Tier))
            (toCryptixDigest64 res.header.innerVkDigest64)
            (toCryptixDigest64 res.header.claimDigest64) hop3Env = true ∧
          unpackAirEnvelope hop3Env .transparent = some (airSection, whirBody) ∧
          verifyAirSectionTransparentWith blake2bWhirOracle
            (hop3TierParams (toCryptixHop3Tier res.header.hop3Tier))
            (hop3PubIoBytes (toCryptixDigest64 res.header.innerVkDigest64)
              (toCryptixDigest64 res.header.claimDigest64))
            (hop3SignedPubEntries hop3Cfg (toCryptixDigest64 res.header.innerVkDigest64)
              (toCryptixDigest64 res.header.claimDigest64)) airSection = some outer ∧
          extractWhirRoot0 whirBody = some outer.root0 ∧
          Cryptix.CertiWHIR.verifyTransparentMultiWith blake2bWhirOracle
            (hop3TierParams (toCryptixHop3Tier res.header.hop3Tier))
            outer.zWhir outer.targets whirBody = true) := by
    rintro _ _ rfl rfl hqa hsch
    exact prod_hop4_transparent_qrom_implies_verifyBoundHop3Transparent
      (toCryptixHop3Tier res.header.hop3Tier) (toCryptixHop4Preset res.header.preset)
      (H3 := blake2bWhirOracle)
      (hop3Params := hop3TierParams (toCryptixHop3Tier res.header.hop3Tier))
      (hop3Cfg := hop3Cfg) hctxOk hm27 dag hSsa hDagOut hCfgLen hCfgDig hqa hsch
  exact hcast (hop4WhirParamsForHeader res.header) 5 hctxP.symm hctxR.symm hver
    (fun tape maxSteps hdagSat hrun =>
      prodDirect_hScheduleSound (toCryptixHop3Tier res.header.hop3Tier)
        (toCryptixHop4Preset res.header.preset)
        (hNoStuck tape maxSteps hrun) h3CfgVal (hDagSpec tape maxSteps hdagSat hrun) hrun)

set_option maxRecDepth 2000 in
/-- **Headline Executed Hiding ZK (`F9 05`) Option D2 Bound Verifier Soundness Theorem
(`verifyBoundWhirEnvelopeV2Bytes_zk_sound`):**

From ANY accepting call to the shipped pure-Lean zero-FFI verifier
`BoundVerifier.verifyBoundWhirEnvelopeV2Bytes expectedInnerVkDigest64 claimsBytes envelope = .ok hdr`
with `hdr.zk = true`, proves via Wave H3a's `prod_hop4_m23_zk_qrom_128_end_to_end_soundness`:
1. **Concrete Wire, Geometry & Statement Binding Guards:**
   - `141 ≤ envelope.size < 560,000` (`< 550 KiB`, Option A `m_4 = 23`),
     `hdr.logN = 23`, `hdr.numCols = 20`, `hdr.saltBytes = 64`,
   - Pinned Option 1A inner VK (`PinnedAggrV7Program`),
   - Canonical claim binding (`v7ClaimDigest64OfBytes claimsBytes` → `hdr.claimDigest64`),
   - Compiled `WhirVerTables.prodWhirVerConfigFor` schedule validity (`cfg.isValid = true`) AND
     `phaseTableWellFormed cfg.phaseTable`,
   - Exact executed `Hop4Air.verifyBoundHop4ZkForWhirVerWith blake2bWhirOracle cfg hop4Params
     vkC clC h3C innerBody h4aC? = true`.
2. **Non-WHIR ZK Algebraic Dominance:**
   `hop4ZkNonWhirError hop4Params.logNumRows < 1 / ((2 : ℝ) ^ 128) ^ 2` (`≪ 2^-200`).
3. **Boundary 1 + Boundary 2A `safe256` End-to-End Composition (ZERO `NoLeafAlias`, ZERO `¬ WhirVerDagPushOk`!):**
   - Outer WHIR forgery expressed directly as live `F9 05` **`WhirForgeZkWithWeightGen`** (matching
     `verifyWhirZkWithWeightWith ... (some outer.extraMask)` literally!),
   - Non-WHIR bad transcript `BadWhirVerAirZkTranscript` with **ZERO `¬ WhirVerDagPushOk`**!
   - Covers BOTH direct (`viaM24Bridge = false` → `Hop 3` via `prodDirect_schedule_sound`) AND
     bridged (`viaM24Bridge = true` → `Hop 4a` `m = 24` via `prodBridged_schedule_sound`)!
4. **Live `F9 05` Unified Hash-Only 128-Bit PQ QROM-Q1 Forgery Bound (`≤ ((Q + Nv) / 2^128)^2 < 1`):**
   Bounds `WhirForgeZkWithWeightGen` directly under `runVerifierInQromGenWithWeight` for the exact
   executed Option A `m_4 = 23` ZK context `hop4QromCtxForHeader hdr evalPointArr targetsArr`
   (3-stage Round-0 peeling `betaMask → batchGamma → zookRho` recovering all 6 clauses of
   `ExistsValidWhirOpeningZkWithWeight`)! -/
theorem verifyBoundWhirEnvelopeV2Bytes_zk_sound
    {expectedInnerVkDigest64 claimsBytes envelope : ByteArray}
    {hdr : Ix.Cert.Whir.WhirEnvelopeHeaderV2}
    (hacc : verifyBoundWhirEnvelopeV2Bytes expectedInnerVkDigest64 claimsBytes envelope = .ok hdr)
    (hzkT : hdr.zk = true)
    {W_aux : Type*} [Fintype W_aux]
    (evalPointArr targetsArr : Array GoldilocksExt5) (em : ExtraMaskOpening)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeZkWithWeightGen (hop4QromCtxForHeader hdr evalPointArr targetsArr) em
      (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))] :
    let innerBody := envelope.extract whirHeaderV2Len envelope.size
    let hop3Vk := deriveHop3VkDigest64 hdr.hop3Tier hdr.innerVkDigest64
    let hop4aVk? :=
      if hdr.viaM24Bridge then some (deriveHop4aVkDigest64 hdr.preset hdr.innerVkDigest64 hop3Vk)
      else none
    let hop4Params := hop4WhirParamsForHeader hdr
    let cfg := prodWhirVerConfigFor hdr.viaM24Bridge (toCryptixHop3Tier hdr.hop3Tier)
      (toCryptixHop4Preset hdr.preset)
    let vkC := toCryptixDigest64 hdr.innerVkDigest64
    let clC := toCryptixDigest64 hdr.claimDigest64
    let h3C := toCryptixDigest64 hop3Vk
    let h4aC? := hop4aVk?.map toCryptixDigest64
    let ctx := hop4QromCtxForHeader hdr evalPointArr targetsArr
    -- (1) Concrete wire, geometry, pinned-VK, claim-binding, schedule & executed verifier guards
    whirHeaderV2Len ≤ envelope.size ∧
    envelope.size < whirMaxEnvelopeBytes ∧
    hdr.logN = whirProdLogN ∧
    hdr.numCols = whirProdNumCols ∧
    hdr.saltBytes = whirZkSaltBytes ∧
    (∃ prog : PinnedAggrV7Program,
      hdr.innerVkDigest64 = prog.vkDigest64 ∧ isPinnedAggrV7Vk64 hdr.innerVkDigest64 = true) ∧
    (∃ clBytes,
      Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes claimsBytes = .ok clBytes ∧
      Ix.Crypto.Blake2b512.Digest64.ofBytes? clBytes = some hdr.claimDigest64) ∧
    cfg.isValid = true ∧
    phaseTableWellFormed cfg.phaseTable ∧
    verifyBoundHop4ZkForWhirVerWith blake2bWhirOracle cfg hop4Params
      vkC clC h3C innerBody h4aC? = true ∧
    -- (2) Non-WHIR ZK algebraic dominance (`< 2^-256 ≪ 2^-200`)
    hop4ZkNonWhirError hop4Params.logNumRows < 1 / ((2 : ℝ) ^ 128) ^ 2 ∧
    -- (3) Boundary 1 + Boundary 2A `safe256` end-to-end reduction (ZERO `NoLeafAlias`, ZERO `¬ WhirVerDagPushOk`!)
    (∀ (D : WhirQromX → Option WhirQromY) (dag : Array DagEntry),
      DagEntriesSsa dag →
      DagOutputsOutside dag 16 349 →
      cfg.dagLen = dag.size →
      cfg.innerDagDigest64 = dagDigest64With blake2bWhirOracle dag →
      verifyBoundHop4ZkForWhirVerWith (whirOracleOfDbFor 5 D) cfg hop4Params
        vkC clC h3C innerBody h4aC? = true →
      (∃ (whirBody : ByteArray) (outer : OuterAirZkResult),
        WhirForgeZkWithWeightGen
          { ctx with evalPointArr := outer.zWhir, targetsArr := outer.targetsExt }
          outer.extraMask (fun _ : Unit => whirBody) ((), D)) ∨
      (∃ (outer : OuterAirZkResult)
        (WExt : Fin (2 ^ (hop4Params.logNumRows - 1)) → MacroRow Goldilocks)
        (gMask : Nat → Fp5Model)
        (wit : AirSectionZkWitness (whirOracleOfDbFor 5 D)
          evalWhirVerBankedAirResidual (evalWhirVer16LogupLeaves cfg.phaseTable) hop4Params
          (Hop4ZkMaskLayout.build hop4Params.logNumRows)
          (Cryptix.CertiWHIR.Hop4Air.hop4PubIoBytesOpt vkC clC h3C h4aC?)
          (hop4WhirVerSignedPubEntriesOpt cfg vkC clC h3C h4aC?) outer)
        (y0 vDen0 : GoldilocksExt5)
        (chain : GkrZkChain 0 0 (gkrLayerSchedule (hop4Params.logNumRows + 2)).toList wit.gkrRecords.toList
          #[] y0 (wit.pubRat.mul vDen0) vDen0 wit.rLu wit.yFinal wit.vNum wit.vDen),
        BadWhirVerAirZkTranscript dag WExt gMask wit y0 vDen0 chain) ∨
      (∃ (tape : FsmTape) (steps : Nat),
        Cryptix.CertiWHIR.Exec.TraceExtract.DagSatisfied dag tape.dagRegs ∧
        runWhirVerFsm cfg.phaseTable (hop4PubIoMapOpt vkC clC h3C h4aC?) cfg.memSize (steps + 1) tape =
          some true ∧
        (hdr.viaM24Bridge = false →
          ∀ hop3Cfg : CoreProgramConfig, hop3Cfg.isValid = true →
            DirectHop3DagSpec hop3Cfg (hop3TierParams (toCryptixHop3Tier hdr.hop3Tier)) vkC clC tape.dagRegs →
            hop3VkDigest64 (hop3TierParams (toCryptixHop3Tier hdr.hop3Tier)) vkC = h3C ∧
            (ChStuckOnTape tape ∨
              ∃ hop3Env : ByteArray,
                verifyBoundHop3TransparentForProgWith blake2bWhirOracle hop3Cfg
                  (hop3TierParams (toCryptixHop3Tier hdr.hop3Tier)) vkC clC hop3Env = true)) ∧
        (hdr.viaM24Bridge = true →
          BridgedHop4aDagSpec
            (prodWhirVerConfigFor false (toCryptixHop3Tier hdr.hop3Tier) (toCryptixHop4Preset hdr.preset))
            (hop4M24TransParams (toCryptixHop4Preset hdr.preset)) vkC clC h3C tape.dagRegs →
          hop4aVkDigest64 (toCryptixHop4Preset hdr.preset) vkC h3C =
            toCryptixDigest64 (deriveHop4aVkDigest64 hdr.preset hdr.innerVkDigest64 hop3Vk) ∧
          (ChStuckOnTape tape ∨
            ∃ hop4aEnv : ByteArray,
              verifyBoundHop4TransparentForWhirVerWith blake2bWhirOracle
                (prodWhirVerConfigFor false (toCryptixHop3Tier hdr.hop3Tier) (toCryptixHop4Preset hdr.preset))
                (hop4M24TransParams (toCryptixHop4Preset hdr.preset)) vkC clC h3C hop4aEnv = true)))) ∧
    -- (4) Live `F9 05` `verifyWhirZkWithWeightWith` 128-bit PQ QROM-Q1 forgery bound
    measProb
      (WhirForgeZkWithWeightGen ctx em
        (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))
      (runVerifierInQromGenWithWeight ctx em proofOf hAdvU hψ0 Q Nv) ≤
      ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 ∧
    measProb
      (WhirForgeZkWithWeightGen ctx em
        (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))
      (runVerifierInQromGenWithWeight ctx em proofOf hAdvU hψ0 Q Nv) < (1 : ℝ) := by
  have hg := verifyBoundWhirEnvelopeV2Bytes_accept_guards hacc
  obtain ⟨hge, hltCap, _, _, hpin, hcl, _, ⟨hlogN, hnumCols, _, hsalt⟩, _, _, _, hzkAcc⟩ := hg
  have hlt560 : envelope.size < whirMaxEnvelopeBytes := by
    rw [hzkT] at hltCap; exact hltCap
  have hparamsEq : hop4WhirParamsForHeader hdr = hop4ProdParams (toCryptixHop4Preset hdr.preset) .zk := by
    unfold hop4WhirParamsForHeader
    simp only [hzkT, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    cases hdr.preset <;> rfl
  have hlog23 : hdr.logN = whirProdLogN := by
    rw [hlogN, hparamsEq]; cases hdr.preset <;> rfl
  have hcols20 : hdr.numCols = whirProdNumCols := by
    rw [hnumCols, hparamsEq]; cases hdr.preset <;> rfl
  have hsalt64 : hdr.saltBytes = whirZkSaltBytes := by
    have h64 : hdr.saltBytes.toNat = whirZkSaltBytes.toNat := by
      rw [hsalt, hparamsEq]; cases hdr.preset <;> rfl
    exact UInt8.toNat_inj.mp h64
  have hcfgVal' := prodWhirVerConfigFor_isValid hdr.viaM24Bridge
    (toCryptixHop3Tier hdr.hop3Tier) (toCryptixHop4Preset hdr.preset)
  have hphWf := all_prodWhirVerConfigs_phaseTableWellFormed hdr.viaM24Bridge hdr.hop3Tier hdr.preset
  have hzkAcc' := hzkAcc hzkT
  have hctxEq : hop4QromCtxForHeader hdr evalPointArr targetsArr =
      prodHop4M23ZkCtx (toCryptixHop4Preset hdr.preset) evalPointArr targetsArr :=
    hop4QromCtxForHeader_zk_eq_prodHop4M23ZkCtx hzkT evalPointArr targetsArr
  have hlogParams : (hop4WhirParamsForHeader hdr).logNumRows = 23 := by
    rw [hparamsEq]; cases hdr.preset <;> rfl
  let _ : DecidablePred (WhirForgeZkWithWeightGen
      (prodHop4M23ZkCtx (toCryptixHop4Preset hdr.preset) evalPointArr targetsArr) em
      (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s))) := by
    simpa only [hctxEq] using ‹DecidablePred (WhirForgeZkWithWeightGen
      (hop4QromCtxForHeader hdr evalPointArr targetsArr) em
      (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))›
  obtain ⟨hnonWhir23, hqLe, hqLt, hExt⟩ :=
    prod_hop4_m23_zk_qrom_128_end_to_end_soundness hdr.viaM24Bridge
      (toCryptixHop3Tier hdr.hop3Tier) (toCryptixHop4Preset hdr.preset)
      evalPointArr targetsArr em hAdvU hψ0 hNv hN proofOf
  have hnonWhir : hop4ZkNonWhirError (hop4WhirParamsForHeader hdr).logNumRows <
      1 / ((2 : ℝ) ^ 128) ^ 2 := by
    rw [hlogParams]; exact hnonWhir23
  have hqLe' : measProb
      (WhirForgeZkWithWeightGen (hop4QromCtxForHeader hdr evalPointArr targetsArr) em
        (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))
      (runVerifierInQromGenWithWeight (hop4QromCtxForHeader hdr evalPointArr targetsArr)
        em proofOf hAdvU hψ0 Q Nv) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 := by
    simpa only [hctxEq] using hqLe
  have hqLt' : measProb
      (WhirForgeZkWithWeightGen (hop4QromCtxForHeader hdr evalPointArr targetsArr) em
        (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))
      (runVerifierInQromGenWithWeight (hop4QromCtxForHeader hdr evalPointArr targetsArr)
        em proofOf hAdvU hψ0 Q Nv) < (1 : ℝ) := by
    simpa only [hctxEq] using hqLt
  refine ⟨hge, hlt560, hlog23, hcols20, hsalt64, hpin, hcl, hcfgVal', hphWf, hzkAcc',
    hnonWhir, ?_, hqLe', hqLt'⟩
  intro D dag hSsa hDagOut hDagLen hDagDig hQromAcc
  let h4aC? := (if hdr.viaM24Bridge then
      some (deriveHop4aVkDigest64 hdr.preset hdr.innerVkDigest64
        (deriveHop3VkDigest64 hdr.hop3Tier hdr.innerVkDigest64))
    else none).map toCryptixDigest64
  have hQromAcc' : verifyBoundHop4ZkForWhirVerWith (whirOracleOfDbFor 5 D)
      (prodWhirVerConfigFor hdr.viaM24Bridge (toCryptixHop3Tier hdr.hop3Tier) (toCryptixHop4Preset hdr.preset))
      (hop4ProdParams (toCryptixHop4Preset hdr.preset) .zk)
      (toCryptixDigest64 hdr.innerVkDigest64)
      (toCryptixDigest64 hdr.claimDigest64)
      (toCryptixDigest64 (deriveHop3VkDigest64 hdr.hop3Tier hdr.innerVkDigest64))
      (envelope.extract whirHeaderV2Len envelope.size) h4aC? = true := by
    rwa [← hparamsEq]
  have hpCtx : (prodHop4M23ZkCtx (toCryptixHop4Preset hdr.preset) evalPointArr targetsArr).p =
      hop4WhirParamsForHeader hdr := by
    rw [← hctxEq]; exact hop4QromCtxForHeader_p hdr evalPointArr targetsArr
  rcases hExt D (toCryptixDigest64 hdr.innerVkDigest64) (toCryptixDigest64 hdr.claimDigest64)
      (toCryptixDigest64 (deriveHop3VkDigest64 hdr.hop3Tier hdr.innerVkDigest64)) h4aC?
      (envelope.extract whirHeaderV2Len envelope.size) dag hSsa hDagOut hDagLen hDagDig hQromAcc'
    with hForge | hBad | hTrace
  · left
    simpa only [hctxEq] using hForge
  · right; left
    let P : WhirParams → Prop := fun p =>
      ∃ (outer : OuterAirZkResult)
        (WExt : Fin (2 ^ (p.logNumRows - 1)) → MacroRow Goldilocks)
        (gMask : Nat → Fp5Model)
        (wit : AirSectionZkWitness (whirOracleOfDbFor 5 D)
          evalWhirVerBankedAirResidual
          (evalWhirVer16LogupLeaves
            (prodWhirVerConfigFor hdr.viaM24Bridge
              (toCryptixHop3Tier hdr.hop3Tier) (toCryptixHop4Preset hdr.preset)).phaseTable)
          p (Hop4ZkMaskLayout.build p.logNumRows)
          (Cryptix.CertiWHIR.Hop4Air.hop4PubIoBytesOpt
            (toCryptixDigest64 hdr.innerVkDigest64) (toCryptixDigest64 hdr.claimDigest64)
            (toCryptixDigest64 (deriveHop3VkDigest64 hdr.hop3Tier hdr.innerVkDigest64)) h4aC?)
          (hop4WhirVerSignedPubEntriesOpt
            (prodWhirVerConfigFor hdr.viaM24Bridge
              (toCryptixHop3Tier hdr.hop3Tier) (toCryptixHop4Preset hdr.preset))
            (toCryptixDigest64 hdr.innerVkDigest64) (toCryptixDigest64 hdr.claimDigest64)
            (toCryptixDigest64 (deriveHop3VkDigest64 hdr.hop3Tier hdr.innerVkDigest64)) h4aC?)
          outer)
        (y0 vDen0 : GoldilocksExt5)
        (chain : GkrZkChain 0 0 (gkrLayerSchedule (p.logNumRows + 2)).toList wit.gkrRecords.toList
          #[] y0 (wit.pubRat.mul vDen0) vDen0 wit.rLu wit.yFinal wit.vNum wit.vDen),
        BadWhirVerAirZkTranscript dag WExt gMask wit y0 vDen0 chain
    exact (congrArg P hpCtx).mp hBad
  · rcases hTrace with ⟨T⟩
    obtain ⟨tape, steps, hdagSat, hrun⟩ := chron_whirVerAir_sound T
    right; right
    refine ⟨tape, steps, hdagSat, hrun, ?_, ?_⟩
    · intro hbrF hop3Cfg h3Val h3Dag
      have hrun' : runWhirVerFsm
          (prodWhirVerConfigFor false (toCryptixHop3Tier hdr.hop3Tier) (toCryptixHop4Preset hdr.preset)).phaseTable
          (hop4PubIoMap (toCryptixDigest64 hdr.innerVkDigest64) (toCryptixDigest64 hdr.claimDigest64)
            (toCryptixDigest64 (deriveHop3VkDigest64 hdr.hop3Tier hdr.innerVkDigest64)))
          (prodWhirVerConfigFor false (toCryptixHop3Tier hdr.hop3Tier) (toCryptixHop4Preset hdr.preset)).memSize
          (steps + 1) tape = some true := by
        simpa only [h4aC?, hbrF, Bool.false_eq_true, ↓reduceIte, Option.map_none, hop4PubIoMap] using hrun
      exact prodDirect_schedule_sound (toCryptixHop3Tier hdr.hop3Tier) (toCryptixHop4Preset hdr.preset)
        h3Val h3Dag hrun'
    · intro hbrT h4aDag
      have hrun' : runWhirVerFsm
          (prodWhirVerConfigFor true (toCryptixHop3Tier hdr.hop3Tier) (toCryptixHop4Preset hdr.preset)).phaseTable
          (hop4PubIoMapOpt (toCryptixDigest64 hdr.innerVkDigest64) (toCryptixDigest64 hdr.claimDigest64)
            (toCryptixDigest64 (deriveHop3VkDigest64 hdr.hop3Tier hdr.innerVkDigest64))
            (some (toCryptixDigest64 (deriveHop4aVkDigest64 hdr.preset hdr.innerVkDigest64
              (deriveHop3VkDigest64 hdr.hop3Tier hdr.innerVkDigest64)))))
          (prodWhirVerConfigFor true (toCryptixHop3Tier hdr.hop3Tier) (toCryptixHop4Preset hdr.preset)).memSize
          (steps + 1) tape = some true := by
        simpa only [h4aC?, hbrT, ↓reduceIte, Option.map_some] using hrun
      exact prodBridged_schedule_sound (toCryptixHop3Tier hdr.hop3Tier) (toCryptixHop4Preset hdr.preset)
        h4aDag hrun'

/-- **Headline Executed Hiding ZK (`F9 05`) `hwLo`-Free Unindexed-Salt HVZK Theorem
(`verifyBoundWhirEnvelopeV2Bytes_zk_hvzk`, `msbCoord ≠ 0`):**
Pairs an accepted `F9 05` ZK call `verifyBoundWhirEnvelopeV2Bytes ... = .ok hdr` directly with
Wave H3a's **`hwLo`-free** unindexed-leaf (`UnindexedSaltedAns`) `verifyWhirZkWithWeightWith` HVZK
on the ACTUAL executed Option A `m_4 = 23` parameters (`S ≤ 2^11` covering `Hop4ZkMaskLayout.build 23`
with `1057 ≤ 2048` slots, `k₀ = 520`, exact `tvDist = 0` on `SuffixKerSurj`, bad-`evalPoint` &
expected algebraic `tvDist ≤ 1/2^315`, `Pr[ρ = 0] ≤ 1/2^319`, and shipped unindexed `64 B`-salt
Merkle hiding `≤ 1/2^354` on `L_0 = 2^29`)! -/
theorem verifyBoundWhirEnvelopeV2Bytes_zk_hvzk
    {expectedInnerVkDigest64 claimsBytes envelope : ByteArray}
    {hdr : Ix.Cert.Whir.WhirEnvelopeHeaderV2}
    (hacc : verifyBoundWhirEnvelopeV2Bytes expectedInnerVkDigest64 claimsBytes envelope = .ok hdr)
    (hzkT : hdr.zk = true)
    {RestView : Type*} [Fintype RestView]
    {S N_RO : ℕ} {Row Digest : Type}
    [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
    (hSb : S ≤ 2 ^ 11) (hN : N_RO ≤ 2 ^ 128)
    (fs : Fin 20 → Fin (2 ^ 23) → GoldilocksField)
    {xs : Fin 520 → GoldilocksField} (hxs : Function.Injective xs) (hnz : ∀ i : Fin 520, xs i ≠ 0)
    {msbCoord : Fp5Model} (hmsb : msbCoord ≠ 0) (msbWeights : Fin S → Fp5Model)
    (γ : Fp5Model) {ρ : Fp5Model} (hρ : ρ ≠ 0)
    (round1ToR : (Fin (2 * 2 ^ 23) → Fp5Model) → RestView)
    (depth : ℕ)
    (rows : Fin (2 ^ (hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0) → Row)
    (opened : Finset (Fin (2 ^ (hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0)))
    (D : SaltedMerkleView (2 ^ (hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0)
        Row Salt64 Digest opened →
      OracleComp (UnindexedSaltedAns Row Salt64 Digest) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    let hSN : S ≤ 2 ^ 23 := le_trans hSb (by decide : 2 ^ 11 ≤ 2 ^ 23)
    envelope.size < whirMaxEnvelopeBytes ∧
    hdr.saltBytes = 64 ∧
    hop4WhirParamsForHeader hdr = hop4ProdWhirParams hdr.preset true ∧
    (Hop4Air.Hop4ZkMaskLayout.build 23).totalSlots ≤ 2 ^ 11 ∧
    (∀ evalPoint : Fin 23 → Fp5Model,
      SuffixKerSurj Fp5Model.embedHom hSN xs (eqWeights evalPoint) →
      tvDist
        (realZkWithWeightView Fp5Model.embedHom fs xs (eqHalfWeights (eqWeights evalPoint) msbCoord)
          (msbSparseWeights hSN msbWeights) γ ρ round1ToR)
        (simZkWithWeightMsbNeZeroView Fp5Model.embedHom hSN xs (eqWeights evalPoint) msbCoord
          msbWeights γ ρ round1ToR) = 0) ∧
    unifProb (id : (Fin 23 → Fp5Model) → (Fin 23 → Fp5Model))
      (fun evalPoint => ¬ SuffixKerSurj Fp5Model.embedHom hSN xs (eqWeights evalPoint)) ≤
      1 / (2 : ℝ) ^ 315 ∧
    unifExpect (id : (Fin 23 → Fp5Model) → (Fin 23 → Fp5Model))
      (fun evalPoint =>
        tvDist
          (realZkWithWeightView Fp5Model.embedHom fs xs
            (eqHalfWeights (eqWeights evalPoint) msbCoord)
            (msbSparseWeights hSN msbWeights) γ ρ round1ToR)
          (simZkWithWeightMsbNeZeroView Fp5Model.embedHom hSN xs (eqWeights evalPoint) msbCoord
            msbWeights γ ρ round1ToR)) ≤
      1 / (2 : ℝ) ^ 315 ∧
    (1 : ℝ) / (Fintype.card Fp5Model : ℝ) ≤ 1 / (2 : ℝ) ^ 319 ∧
    |realUnindexedMerkleGame depth rows opened D -
      idealUnindexedMerkleGame depth opened (fun i => rows i.1) D| ≤ 1 / (2 : ℝ) ^ 354 := by
  have hg := verifyBoundWhirEnvelopeV2Bytes_accept_guards hacc
  obtain ⟨_, hltCap, _, _, _, _, _, ⟨_, _, _, hsalt⟩, _, _, _, _⟩ := hg
  have hlt560 : envelope.size < whirMaxEnvelopeBytes := by rw [hzkT] at hltCap; exact hltCap
  have hparamsEq : hop4WhirParamsForHeader hdr = hop4ProdWhirParams hdr.preset true := by
    unfold hop4WhirParamsForHeader; simp [hzkT]
  have hsalt64 : hdr.saltBytes = 64 := by
    have h64 : hdr.saltBytes.toNat = 64 := by
      rw [hsalt, hparamsEq]; cases hdr.preset <;> rfl
    exact UInt8.toNat_inj.mp h64
  have hhv := exec_whir_zk_with_weight_unindexed_hvzk_hop4_m23 hdr.preset hSb hN fs hxs hnz
    hmsb msbWeights γ hρ round1ToR depth rows opened D hD
  exact ⟨hlt560, hsalt64, hparamsEq, hhv.2.2.2.1, hhv.2.2.2.2.2.2.1,
    hhv.2.2.2.2.2.2.2.1, hhv.2.2.2.2.2.2.2.2.1, hhv.2.2.2.2.2.2.2.2.2.1.2,
    hhv.2.2.2.2.2.2.2.2.2.2.2⟩

/-- **Headline Executed Hiding ZK (`F9 05`) `hwLo`-Free Unindexed-Salt HVZK Theorem
(`verifyBoundWhirEnvelopeV2Bytes_zk_msbZero_hvzk`, `msbCoord = 0`):**
Unconditional exact algebraic `tvDist = 0` + shipped unindexed `64 B`-salt Merkle hiding
`≤ 1 / 2^354` on the ACTUAL executed Option A `m_4 = 23` parameters! -/
theorem verifyBoundWhirEnvelopeV2Bytes_zk_msbZero_hvzk
    {expectedInnerVkDigest64 claimsBytes envelope : ByteArray}
    {hdr : Ix.Cert.Whir.WhirEnvelopeHeaderV2}
    (hacc : verifyBoundWhirEnvelopeV2Bytes expectedInnerVkDigest64 claimsBytes envelope = .ok hdr)
    (hzkT : hdr.zk = true)
    {RestView : Type*} [Fintype RestView]
    {S N_RO : ℕ} {Row Digest : Type}
    [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
    (hSb : S ≤ 2 ^ 11) (hN : N_RO ≤ 2 ^ 128)
    (fs : Fin 20 → Fin (2 ^ 23) → GoldilocksField)
    {xs : Fin 520 → GoldilocksField} (hxs : Function.Injective xs) (hnz : ∀ i : Fin 520, xs i ≠ 0)
    (wEval : Fin (2 ^ 23) → Fp5Model) (msbWeights : Fin S → Fp5Model)
    (targets : Fin 20 → Fp5Model)
    (htargets : ∀ c : Fin 20, targets c = ∑ a : Fin (2 ^ 23), wEval a * Fp5Model.embedHom (fs c a))
    (γ : Fp5Model) {ρ : Fp5Model} (hρ : ρ ≠ 0)
    (round1ToR : (Fin (2 * 2 ^ 23) → Fp5Model) → RestView)
    (depth : ℕ)
    (rows : Fin (2 ^ (hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0) → Row)
    (opened : Finset (Fin (2 ^ (hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0)))
    (D : SaltedMerkleView (2 ^ (hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0)
        Row Salt64 Digest opened →
      OracleComp (UnindexedSaltedAns Row Salt64 Digest) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    let hSN : S ≤ 2 ^ 23 := le_trans hSb (by decide : 2 ^ 11 ≤ 2 ^ 23)
    envelope.size < whirMaxEnvelopeBytes ∧
    hdr.saltBytes = 64 ∧
    hop4WhirParamsForHeader hdr = hop4ProdWhirParams hdr.preset true ∧
    tvDist
      (realZkWithWeightView Fp5Model.embedHom fs xs (eqHalfWeights wEval 0)
        (msbSparseWeights hSN msbWeights) γ ρ round1ToR)
      (simZkWithWeightMsbZeroView Fp5Model.embedHom hSN xs wEval msbWeights targets γ ρ
        round1ToR) = 0 ∧
    |realUnindexedMerkleGame depth rows opened D -
      idealUnindexedMerkleGame depth opened (fun i => rows i.1) D| ≤ 1 / (2 : ℝ) ^ 354 := by
  have hg := verifyBoundWhirEnvelopeV2Bytes_accept_guards hacc
  obtain ⟨_, hltCap, _, _, _, _, _, ⟨_, _, _, hsalt⟩, _, _, _, _⟩ := hg
  have hlt560 : envelope.size < whirMaxEnvelopeBytes := by rw [hzkT] at hltCap; exact hltCap
  have hparamsEq : hop4WhirParamsForHeader hdr = hop4ProdWhirParams hdr.preset true := by
    unfold hop4WhirParamsForHeader; simp [hzkT]
  have hsalt64 : hdr.saltBytes = 64 := by
    have h64 : hdr.saltBytes.toNat = 64 := by
      rw [hsalt, hparamsEq]; cases hdr.preset <;> rfl
    exact UInt8.toNat_inj.mp h64
  have hhv := exec_whir_zk_with_weight_msbZero_unindexed_hvzk_hop4_m23 hdr.preset hSb hN fs hxs hnz
    wEval msbWeights targets htargets γ hρ round1ToR depth rows opened D hD
  exact ⟨hlt560, hsalt64, hparamsEq, hhv.2.2.2.1, hhv.2.2.2.2.2⟩

/-- **Direct QROM-Backend 2-Hop Bridged ZK (`Hop 4b ZK → Hop 4a m=24 Trans → Hop 3`) Composition Corollary
(`verifyBoundWhirEnvelopeV2With_qrom_bridge_zk_implies_hop3`):**
Composes `BoundVerifier.verifyBoundWhirEnvelopeV2With (qromWhirVerHop4Backend D 5)` (`viaM24Bridge = true`)
directly with `TraceExtract.prod_hop4_bridge_zk_qrom_implies_verifyTransparentMulti` AND
`WhirVerScheduleSound.prodBridged_h4bSound` + `prodDirect_hScheduleSound` (discharging `h4bSound`,
`h4aSound`, `NoLeafAlias`, AND `¬ WhirVerDagPushOk` across all 6 bridged production schedules, with
live `F9 05` `WhirForgeZkWithWeightGen`!). -/
theorem verifyBoundWhirEnvelopeV2With_qrom_bridge_zk_implies_hop3
    {D : WhirQromX → Option WhirQromY}
    {expectedInnerVkDigest64 claimsBytes envelope : ByteArray}
    {res : VerifiedWhirV2Envelope}
    (hacc : verifyBoundWhirEnvelopeV2With (qromWhirVerHop4Backend D 5)
      expectedInnerVkDigest64 claimsBytes envelope true = .ok res)
    (hzkT : res.header.zk = true)
    (hbrT : res.header.viaM24Bridge = true)
    (dag4b dag4a : Array DagEntry) (hop3Cfg : CoreProgramConfig)
    (hSsa4b : DagEntriesSsa dag4b)
    (hDagOut4b : DagOutputsOutside dag4b 16 349)
    (hCfgLen4b : (prodWhirVerConfigFor true (toCryptixHop3Tier res.header.hop3Tier)
      (toCryptixHop4Preset res.header.preset)).dagLen = dag4b.size)
    (hCfgDig4b : (prodWhirVerConfigFor true (toCryptixHop3Tier res.header.hop3Tier)
      (toCryptixHop4Preset res.header.preset)).innerDagDigest64 = dagDigest64With blake2bWhirOracle dag4b)
    (h3CfgVal : hop3Cfg.isValid = true)
    (hExtract4a : ∀ hop4aEnv : ByteArray,
      verifyBoundHop4TransparentForWhirVerWith blake2bWhirOracle
        (prodWhirVerConfigFor false (toCryptixHop3Tier res.header.hop3Tier)
          (toCryptixHop4Preset res.header.preset))
        (hop4M24TransParams (toCryptixHop4Preset res.header.preset))
        (toCryptixDigest64 res.header.innerVkDigest64)
        (toCryptixDigest64 res.header.claimDigest64)
        (toCryptixDigest64 res.hop3VkDigest64) hop4aEnv = true →
      Nonempty (ChronWhirVerAirTrace
        (hop4PubIoMap (toCryptixDigest64 res.header.innerVkDigest64)
          (toCryptixDigest64 res.header.claimDigest64)
          (toCryptixDigest64 res.hop3VkDigest64))
        (prodWhirVerConfigFor false (toCryptixHop3Tier res.header.hop3Tier)
          (toCryptixHop4Preset res.header.preset)) dag4a))
    (hNoStuck4b : ∀ tape maxSteps,
      runWhirVerFsm (prodWhirVerConfigFor true (toCryptixHop3Tier res.header.hop3Tier)
        (toCryptixHop4Preset res.header.preset)).phaseTable
        (hop4PubIoMapOpt (toCryptixDigest64 res.header.innerVkDigest64)
          (toCryptixDigest64 res.header.claimDigest64)
          (toCryptixDigest64 res.hop3VkDigest64)
          (some (toCryptixDigest64 (deriveHop4aVkDigest64 res.header.preset
            res.header.innerVkDigest64 res.hop3VkDigest64))))
        (prodWhirVerConfigFor true (toCryptixHop3Tier res.header.hop3Tier)
          (toCryptixHop4Preset res.header.preset)).memSize maxSteps tape = some true →
      ¬ ChStuckOnTape tape)
    (hNoStuck4a : ∀ tape maxSteps,
      runWhirVerFsm (prodWhirVerConfigFor false (toCryptixHop3Tier res.header.hop3Tier)
        (toCryptixHop4Preset res.header.preset)).phaseTable
        (hop4PubIoMap (toCryptixDigest64 res.header.innerVkDigest64)
          (toCryptixDigest64 res.header.claimDigest64)
          (toCryptixDigest64 res.hop3VkDigest64))
        (prodWhirVerConfigFor false (toCryptixHop3Tier res.header.hop3Tier)
          (toCryptixHop4Preset res.header.preset)).memSize maxSteps tape = some true →
      ¬ ChStuckOnTape tape)
    (hDag4b : ∀ tape maxSteps,
      Cryptix.CertiWHIR.Exec.TraceExtract.DagSatisfied dag4b tape.dagRegs →
      runWhirVerFsm (prodWhirVerConfigFor true (toCryptixHop3Tier res.header.hop3Tier)
        (toCryptixHop4Preset res.header.preset)).phaseTable
        (hop4PubIoMapOpt (toCryptixDigest64 res.header.innerVkDigest64)
          (toCryptixDigest64 res.header.claimDigest64)
          (toCryptixDigest64 res.hop3VkDigest64)
          (some (toCryptixDigest64 (deriveHop4aVkDigest64 res.header.preset
            res.header.innerVkDigest64 res.hop3VkDigest64))))
        (prodWhirVerConfigFor true (toCryptixHop3Tier res.header.hop3Tier)
          (toCryptixHop4Preset res.header.preset)).memSize maxSteps tape = some true →
      BridgedHop4aDagSpec
        (prodWhirVerConfigFor false (toCryptixHop3Tier res.header.hop3Tier)
          (toCryptixHop4Preset res.header.preset))
        (hop4M24TransParams (toCryptixHop4Preset res.header.preset))
        (toCryptixDigest64 res.header.innerVkDigest64)
        (toCryptixDigest64 res.header.claimDigest64)
        (toCryptixDigest64 res.hop3VkDigest64) tape.dagRegs)
    (hDag4a : ∀ tape maxSteps,
      Cryptix.CertiWHIR.Exec.TraceExtract.DagSatisfied dag4a tape.dagRegs →
      runWhirVerFsm (prodWhirVerConfigFor false (toCryptixHop3Tier res.header.hop3Tier)
        (toCryptixHop4Preset res.header.preset)).phaseTable
        (hop4PubIoMap (toCryptixDigest64 res.header.innerVkDigest64)
          (toCryptixDigest64 res.header.claimDigest64)
          (toCryptixDigest64 res.hop3VkDigest64))
        (prodWhirVerConfigFor false (toCryptixHop3Tier res.header.hop3Tier)
          (toCryptixHop4Preset res.header.preset)).memSize maxSteps tape = some true →
      DirectHop3DagSpec hop3Cfg (hop3TierParams (toCryptixHop3Tier res.header.hop3Tier))
        (toCryptixDigest64 res.header.innerVkDigest64)
        (toCryptixDigest64 res.header.claimDigest64) tape.dagRegs) :
    let ctx4b := hop4QromCtxForHeader res.header #[] #[]
    let cfg4b := prodWhirVerConfigFor true (toCryptixHop3Tier res.header.hop3Tier)
      (toCryptixHop4Preset res.header.preset)
    let cfg4a := prodWhirVerConfigFor false (toCryptixHop3Tier res.header.hop3Tier)
      (toCryptixHop4Preset res.header.preset)
    let vkC := toCryptixDigest64 res.header.innerVkDigest64
    let clC := toCryptixDigest64 res.header.claimDigest64
    let h3C := toCryptixDigest64 res.hop3VkDigest64
    let h4aC := toCryptixDigest64 (deriveHop4aVkDigest64 res.header.preset
      res.header.innerVkDigest64 res.hop3VkDigest64)
    let h3P := hop3TierParams (toCryptixHop3Tier res.header.hop3Tier)
    let preC := toCryptixHop4Preset res.header.preset
    (∃ (whirBody : ByteArray) (outer : OuterAirZkResult),
      WhirForgeZkWithWeightGen
        { ctx4b with evalPointArr := outer.zWhir, targetsArr := outer.targetsExt }
        outer.extraMask (fun _ : Unit => whirBody) ((), D)) ∨
    (∃ (outer : OuterAirZkResult)
      (WExt : Fin (2 ^ (ctx4b.p.logNumRows - 1)) → MacroRow Goldilocks)
      (gMask : Nat → Fp5Model)
      (wit : AirSectionZkWitness (whirOracleOfDbFor 5 D)
        evalWhirVerBankedAirResidual (evalWhirVer16LogupLeaves cfg4b.phaseTable) ctx4b.p
        (Hop4ZkMaskLayout.build ctx4b.p.logNumRows)
        (Cryptix.CertiWHIR.Hop4Air.hop4PubIoBytesOpt vkC clC h3C (some h4aC))
        (hop4WhirVerSignedPubEntriesOpt cfg4b vkC clC h3C (some h4aC)) outer)
      (y0 vDen0 : GoldilocksExt5)
      (chain : GkrZkChain 0 0 (gkrLayerSchedule (ctx4b.p.logNumRows + 2)).toList wit.gkrRecords.toList
        #[] y0 (wit.pubRat.mul vDen0) vDen0 wit.rLu wit.yFinal wit.vNum wit.vDen),
      BadWhirVerAirZkTranscript dag4b WExt gMask wit y0 vDen0 chain) ∨
    (hop3VkDigest64 h3P vkC = h3C ∧
      hop4aVkDigest64 preC vkC h3C = h4aC ∧
      (∃ hop4aEnv : ByteArray,
        verifyBoundHop4TransparentForWhirVerWith blake2bWhirOracle cfg4a
          (hop4M24TransParams preC) vkC clC h3C hop4aEnv = true) ∧
      ∃ (hop3Body : ByteArray) (zWhir targets : Array GoldilocksExt5),
        Cryptix.CertiWHIR.verifyTransparentMulti h3P zWhir targets hop3Body = true) := by
  obtain ⟨_, _, _, _, ⟨expectedVk, _, hvkEq, _, hh4aEq, _, _⟩, _, _,
    ⟨_, hh4PEq, _, _, _, _⟩, _, hver⟩ := verifyBoundWhirEnvelopeV2With_invariants hacc
  have hh4aSome : res.hop4aVkDigest64? =
      some (deriveHop4aVkDigest64 res.header.preset res.header.innerVkDigest64 res.hop3VkDigest64) := by
    rw [hh4aEq, hbrT, hvkEq]; rfl
  simp only [hzkT, ↓reduceIte, hh4aSome, Option.map_some, qromWhirVerHop4Backend,
    Option.isSome_some, hh4PEq] at hver
  let ctx4b := hop4QromCtxForHeader res.header #[] #[]
  have hctxOk : ctx4b.OK := hop4QromCtxForHeader_ok res.header #[] #[]
  have hctxP : ctx4b.p = hop4WhirParamsForHeader res.header := hop4QromCtxForHeader_p res.header #[] #[]
  have hctxR : ctx4b.numRounds = 5 := hop4QromCtxForHeader_numRounds res.header #[] #[]
  have ⟨_, hm27⟩ := hop4QromCtxForHeader_logNumRows_bounds res.header #[] #[]
  have h4aSound : ∀ tape maxSteps,
      Cryptix.CertiWHIR.Exec.TraceExtract.DagSatisfied dag4a tape.dagRegs →
      runWhirVerFsm (prodWhirVerConfigFor false (toCryptixHop3Tier res.header.hop3Tier)
        (toCryptixHop4Preset res.header.preset)).phaseTable
        (hop4PubIoMap (toCryptixDigest64 res.header.innerVkDigest64)
          (toCryptixDigest64 res.header.claimDigest64) (toCryptixDigest64 res.hop3VkDigest64))
        (prodWhirVerConfigFor false (toCryptixHop3Tier res.header.hop3Tier)
          (toCryptixHop4Preset res.header.preset)).memSize maxSteps tape = some true →
      hop3VkDigest64 (hop3TierParams (toCryptixHop3Tier res.header.hop3Tier))
        (toCryptixDigest64 res.header.innerVkDigest64) = toCryptixDigest64 res.hop3VkDigest64 ∧
      ∃ hop3Env : ByteArray,
        verifyBoundHop3TransparentForProgWith blake2bWhirOracle hop3Cfg
          (hop3TierParams (toCryptixHop3Tier res.header.hop3Tier))
          (toCryptixDigest64 res.header.innerVkDigest64)
          (toCryptixDigest64 res.header.claimDigest64) hop3Env = true :=
    fun tape maxSteps hdagSat hrun =>
      prodDirect_hScheduleSound (toCryptixHop3Tier res.header.hop3Tier)
        (toCryptixHop4Preset res.header.preset)
        (hNoStuck4a tape maxSteps hrun) h3CfgVal (hDag4a tape maxSteps hdagSat hrun) hrun
  have h4bSound : ∀ tape maxSteps,
      Cryptix.CertiWHIR.Exec.TraceExtract.DagSatisfied dag4b tape.dagRegs →
      runWhirVerFsm (prodWhirVerConfigFor true (toCryptixHop3Tier res.header.hop3Tier)
        (toCryptixHop4Preset res.header.preset)).phaseTable
        (hop4PubIoMapOpt (toCryptixDigest64 res.header.innerVkDigest64)
          (toCryptixDigest64 res.header.claimDigest64) (toCryptixDigest64 res.hop3VkDigest64)
          (some (toCryptixDigest64 (deriveHop4aVkDigest64 res.header.preset
            res.header.innerVkDigest64 res.hop3VkDigest64))))
        (prodWhirVerConfigFor true (toCryptixHop3Tier res.header.hop3Tier)
          (toCryptixHop4Preset res.header.preset)).memSize maxSteps tape = some true →
      hop3VkDigest64 (hop3TierParams (toCryptixHop3Tier res.header.hop3Tier))
        (toCryptixDigest64 res.header.innerVkDigest64) = toCryptixDigest64 res.hop3VkDigest64 ∧
      hop4aVkDigest64 (toCryptixHop4Preset res.header.preset)
        (toCryptixDigest64 res.header.innerVkDigest64) (toCryptixDigest64 res.hop3VkDigest64) =
        toCryptixDigest64 (deriveHop4aVkDigest64 res.header.preset
          res.header.innerVkDigest64 res.hop3VkDigest64) ∧
      ∃ (hop4aEnv : ByteArray)
        (_ : ChronWhirVerAirTrace
          (hop4PubIoMap (toCryptixDigest64 res.header.innerVkDigest64)
            (toCryptixDigest64 res.header.claimDigest64) (toCryptixDigest64 res.hop3VkDigest64))
          (prodWhirVerConfigFor false (toCryptixHop3Tier res.header.hop3Tier)
            (toCryptixHop4Preset res.header.preset)) dag4a),
        verifyBoundHop4TransparentForWhirVerWith blake2bWhirOracle
          (prodWhirVerConfigFor false (toCryptixHop3Tier res.header.hop3Tier)
            (toCryptixHop4Preset res.header.preset))
          (hop4M24TransParams (toCryptixHop4Preset res.header.preset))
          (toCryptixDigest64 res.header.innerVkDigest64)
          (toCryptixDigest64 res.header.claimDigest64)
          (toCryptixDigest64 res.hop3VkDigest64) hop4aEnv = true := by
    intro tape maxSteps hdagSat hrun
    obtain ⟨h4aVkEq, hop4aEnv, h4aAcc⟩ :=
      prodBridged_h4bSound (toCryptixHop3Tier res.header.hop3Tier)
        (toCryptixHop4Preset res.header.preset)
        (hNoStuck4b tape maxSteps hrun) (hDag4b tape maxSteps hdagSat hrun) hrun
    obtain ⟨T4a⟩ := hExtract4a hop4aEnv h4aAcc
    obtain ⟨tape4a, steps4a, hdag4aSat, hrun4a⟩ := chron_whirVerAir_sound T4a
    obtain ⟨h3VkEq, _⟩ := h4aSound tape4a (steps4a + 1) hdag4aSat hrun4a
    exact ⟨h3VkEq, h4aVkEq, hop4aEnv, T4a, h4aAcc⟩
  have hcast : ∀ (P : WhirParams) (R : Nat),
      P = ctx4b.p → R = ctx4b.numRounds →
      verifyBoundHop4ZkForWhirVerWith (whirOracleOfDbFor R D)
        (prodWhirVerConfigFor true (toCryptixHop3Tier res.header.hop3Tier) (toCryptixHop4Preset res.header.preset)) P
        (toCryptixDigest64 res.header.innerVkDigest64)
        (toCryptixDigest64 res.header.claimDigest64)
        (toCryptixDigest64 res.hop3VkDigest64)
        (envelope.extract whirHeaderV2Len envelope.size)
        (some (toCryptixDigest64 (deriveHop4aVkDigest64 res.header.preset
          res.header.innerVkDigest64 res.hop3VkDigest64))) = true →
      (∃ (whirBody : ByteArray) (outer : OuterAirZkResult),
        WhirForgeZkWithWeightGen
          { ctx4b with evalPointArr := outer.zWhir, targetsArr := outer.targetsExt }
          outer.extraMask (fun _ : Unit => whirBody) ((), D)) ∨
      (∃ (outer : OuterAirZkResult)
        (WExt : Fin (2 ^ (ctx4b.p.logNumRows - 1)) → MacroRow Goldilocks)
        (gMask : Nat → Fp5Model)
        (wit : AirSectionZkWitness (whirOracleOfDbFor R D)
          evalWhirVerBankedAirResidual
          (evalWhirVer16LogupLeaves
            (prodWhirVerConfigFor true (toCryptixHop3Tier res.header.hop3Tier) (toCryptixHop4Preset res.header.preset)).phaseTable)
          ctx4b.p
          (Hop4ZkMaskLayout.build ctx4b.p.logNumRows)
          (Cryptix.CertiWHIR.Hop4Air.hop4PubIoBytesOpt (toCryptixDigest64 res.header.innerVkDigest64)
            (toCryptixDigest64 res.header.claimDigest64) (toCryptixDigest64 res.hop3VkDigest64)
            (some (toCryptixDigest64 (deriveHop4aVkDigest64 res.header.preset
              res.header.innerVkDigest64 res.hop3VkDigest64))))
          (hop4WhirVerSignedPubEntriesOpt
            (prodWhirVerConfigFor true (toCryptixHop3Tier res.header.hop3Tier) (toCryptixHop4Preset res.header.preset))
            (toCryptixDigest64 res.header.innerVkDigest64)
            (toCryptixDigest64 res.header.claimDigest64) (toCryptixDigest64 res.hop3VkDigest64)
            (some (toCryptixDigest64 (deriveHop4aVkDigest64 res.header.preset
              res.header.innerVkDigest64 res.hop3VkDigest64)))) outer)
        (y0 vDen0 : GoldilocksExt5)
        (chain : GkrZkChain 0 0 (gkrLayerSchedule (ctx4b.p.logNumRows + 2)).toList wit.gkrRecords.toList
          #[] y0 (wit.pubRat.mul vDen0) vDen0 wit.rLu wit.yFinal wit.vNum wit.vDen),
        BadWhirVerAirZkTranscript dag4b WExt gMask wit y0 vDen0 chain) ∨
      (hop3VkDigest64 (hop3TierParams (toCryptixHop3Tier res.header.hop3Tier))
          (toCryptixDigest64 res.header.innerVkDigest64) = toCryptixDigest64 res.hop3VkDigest64 ∧
        hop4aVkDigest64 (toCryptixHop4Preset res.header.preset)
          (toCryptixDigest64 res.header.innerVkDigest64) (toCryptixDigest64 res.hop3VkDigest64) =
          toCryptixDigest64 (deriveHop4aVkDigest64 res.header.preset
            res.header.innerVkDigest64 res.hop3VkDigest64) ∧
        (∃ hop4aEnv : ByteArray,
          verifyBoundHop4TransparentForWhirVerWith blake2bWhirOracle
            (prodWhirVerConfigFor false (toCryptixHop3Tier res.header.hop3Tier)
              (toCryptixHop4Preset res.header.preset))
            (hop4M24TransParams (toCryptixHop4Preset res.header.preset))
            (toCryptixDigest64 res.header.innerVkDigest64)
            (toCryptixDigest64 res.header.claimDigest64)
            (toCryptixDigest64 res.hop3VkDigest64) hop4aEnv = true) ∧
        ∃ (hop3Body : ByteArray) (zWhir targets : Array GoldilocksExt5),
          Cryptix.CertiWHIR.verifyTransparentMulti (hop3TierParams (toCryptixHop3Tier res.header.hop3Tier))
            zWhir targets hop3Body = true) := by
    rintro _ _ rfl rfl hqa
    exact prod_hop4_bridge_zk_qrom_implies_verifyTransparentMulti
      (toCryptixHop3Tier res.header.hop3Tier) (toCryptixHop4Preset res.header.preset)
      (hop3Params := hop3TierParams (toCryptixHop3Tier res.header.hop3Tier))
      (hop3Cfg := hop3Cfg) hctxOk hm27 hSsa4b hDagOut4b hCfgLen4b hCfgDig4b hqa h4bSound h4aSound
  exact hcast (hop4WhirParamsForHeader res.header) 5 hctxP.symm hctxR.symm hver

/-! ## 5. `Hop 2.5` Narrow-Tiling Claim Binding & Injectivity (Red-Team A6) -/

private theorem byteArray_push_size (bs : ByteArray) (b : UInt8) :
    (bs.push b).size = bs.size + 1 :=
  Array.size_push b

private theorem byteOrZero_push_lt {bs : ByteArray} {b : UInt8} {k : Nat} (hk : k < bs.size) :
    Ix.Crypto.Blake2b512.byteOrZero (bs.push b) k = Ix.Crypto.Blake2b512.byteOrZero bs k := by
  unfold Ix.Crypto.Blake2b512.byteOrZero
  have hk' : k < (bs.push b).size := by rw [byteArray_push_size]; omega
  simp only [hk, hk', ↓reduceDIte]
  change (bs.data.push b)[k]'hk' = bs.data[k]'hk
  exact Array.getElem_push_lt hk

private theorem byteOrZero_push_eq (bs : ByteArray) (b : UInt8) :
    Ix.Crypto.Blake2b512.byteOrZero (bs.push b) bs.size = b := by
  unfold Ix.Crypto.Blake2b512.byteOrZero
  have hk' : bs.size < (bs.push b).size := by rw [byteArray_push_size]; omega
  simp only [hk', ↓reduceDIte]
  change (bs.data.push b)[bs.data.size]'hk' = b
  exact Array.getElem_push_eq

private theorem pushWord64_size (bs : ByteArray) (w : UInt64) :
    (Ix.Crypto.Blake2b512.pushWord64 bs w).size = bs.size + 8 := by
  unfold Ix.Crypto.Blake2b512.pushWord64
  simp only [byteArray_push_size]

private theorem byteOrZero_pushWord64_lt {bs : ByteArray} {w : UInt64} {k : Nat}
    (hk : k < bs.size) :
    Ix.Crypto.Blake2b512.byteOrZero (Ix.Crypto.Blake2b512.pushWord64 bs w) k =
      Ix.Crypto.Blake2b512.byteOrZero bs k := by
  unfold Ix.Crypto.Blake2b512.pushWord64
  repeat (rw [byteOrZero_push_lt (by simp only [byteArray_push_size]; omega)])
  exact byteOrZero_push_lt hk

private theorem byteOrZero_pushWord64_bytes (bs : ByteArray) (w : UInt64) :
    Ix.Crypto.Blake2b512.byteOrZero (Ix.Crypto.Blake2b512.pushWord64 bs w) bs.size = w.toUInt8 ∧
    Ix.Crypto.Blake2b512.byteOrZero (Ix.Crypto.Blake2b512.pushWord64 bs w) (bs.size + 1) = (w >>> 8).toUInt8 ∧
    Ix.Crypto.Blake2b512.byteOrZero (Ix.Crypto.Blake2b512.pushWord64 bs w) (bs.size + 2) = (w >>> 16).toUInt8 ∧
    Ix.Crypto.Blake2b512.byteOrZero (Ix.Crypto.Blake2b512.pushWord64 bs w) (bs.size + 3) = (w >>> 24).toUInt8 ∧
    Ix.Crypto.Blake2b512.byteOrZero (Ix.Crypto.Blake2b512.pushWord64 bs w) (bs.size + 4) = (w >>> 32).toUInt8 ∧
    Ix.Crypto.Blake2b512.byteOrZero (Ix.Crypto.Blake2b512.pushWord64 bs w) (bs.size + 5) = (w >>> 40).toUInt8 ∧
    Ix.Crypto.Blake2b512.byteOrZero (Ix.Crypto.Blake2b512.pushWord64 bs w) (bs.size + 6) = (w >>> 48).toUInt8 ∧
    Ix.Crypto.Blake2b512.byteOrZero (Ix.Crypto.Blake2b512.pushWord64 bs w) (bs.size + 7) = (w >>> 56).toUInt8 := by
  unfold Ix.Crypto.Blake2b512.pushWord64
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [byteOrZero_push_lt (by simp only [byteArray_push_size]; omega)]
    rw [byteOrZero_push_lt (by simp only [byteArray_push_size]; omega)]
    rw [byteOrZero_push_lt (by simp only [byteArray_push_size]; omega)]
    rw [byteOrZero_push_lt (by simp only [byteArray_push_size]; omega)]
    rw [byteOrZero_push_lt (by simp only [byteArray_push_size]; omega)]
    rw [byteOrZero_push_lt (by simp only [byteArray_push_size]; omega)]
    rw [byteOrZero_push_lt (by simp only [byteArray_push_size]; omega)]
    exact byteOrZero_push_eq _ _
  · rw [byteOrZero_push_lt (by simp only [byteArray_push_size]; omega)]
    rw [byteOrZero_push_lt (by simp only [byteArray_push_size]; omega)]
    rw [byteOrZero_push_lt (by simp only [byteArray_push_size]; omega)]
    rw [byteOrZero_push_lt (by simp only [byteArray_push_size]; omega)]
    rw [byteOrZero_push_lt (by simp only [byteArray_push_size]; omega)]
    rw [byteOrZero_push_lt (by simp only [byteArray_push_size]; omega)]
    simpa only [byteArray_push_size] using byteOrZero_push_eq (bs.push w.toUInt8) (w >>> 8).toUInt8
  · rw [byteOrZero_push_lt (by simp only [byteArray_push_size]; omega)]
    rw [byteOrZero_push_lt (by simp only [byteArray_push_size]; omega)]
    rw [byteOrZero_push_lt (by simp only [byteArray_push_size]; omega)]
    rw [byteOrZero_push_lt (by simp only [byteArray_push_size]; omega)]
    rw [byteOrZero_push_lt (by simp only [byteArray_push_size]; omega)]
    simpa only [byteArray_push_size, Nat.add_assoc] using
      byteOrZero_push_eq ((bs.push w.toUInt8).push (w >>> 8).toUInt8) (w >>> 16).toUInt8
  · rw [byteOrZero_push_lt (by simp only [byteArray_push_size]; omega)]
    rw [byteOrZero_push_lt (by simp only [byteArray_push_size]; omega)]
    rw [byteOrZero_push_lt (by simp only [byteArray_push_size]; omega)]
    rw [byteOrZero_push_lt (by simp only [byteArray_push_size]; omega)]
    simpa only [byteArray_push_size, Nat.add_assoc] using
      byteOrZero_push_eq (((bs.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8)
        (w >>> 24).toUInt8
  · rw [byteOrZero_push_lt (by simp only [byteArray_push_size]; omega)]
    rw [byteOrZero_push_lt (by simp only [byteArray_push_size]; omega)]
    rw [byteOrZero_push_lt (by simp only [byteArray_push_size]; omega)]
    simpa only [byteArray_push_size, Nat.add_assoc] using
      byteOrZero_push_eq
        ((((bs.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push (w >>> 24).toUInt8)
        (w >>> 32).toUInt8
  · rw [byteOrZero_push_lt (by simp only [byteArray_push_size]; omega)]
    rw [byteOrZero_push_lt (by simp only [byteArray_push_size]; omega)]
    simpa only [byteArray_push_size, Nat.add_assoc] using
      byteOrZero_push_eq
        (((((bs.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push
          (w >>> 24).toUInt8).push (w >>> 32).toUInt8)
        (w >>> 40).toUInt8
  · rw [byteOrZero_push_lt (by simp only [byteArray_push_size]; omega)]
    simpa only [byteArray_push_size, Nat.add_assoc] using
      byteOrZero_push_eq
        ((((((bs.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push
          (w >>> 24).toUInt8).push (w >>> 32).toUInt8).push (w >>> 40).toUInt8)
        (w >>> 48).toUInt8
  · simpa only [byteArray_push_size, Nat.add_assoc] using
      byteOrZero_push_eq
        (((((((bs.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push
          (w >>> 24).toUInt8).push (w >>> 32).toUInt8).push (w >>> 40).toUInt8).push (w >>> 48).toUInt8)
        (w >>> 56).toUInt8

private theorem uint64_byte_shift_bit (w : UInt64) (s : UInt64) (n k : Nat)
    (hs : s.toNat = n) (hn : n < 64) (hk : k < 64) :
    (((w >>> s).toUInt8.toUInt64 <<< s).toBitVec.getLsbD k) =
      (decide (n ≤ k) && decide (k < n + 8) && w.toBitVec.getLsbD k) := by
  have hmod : (s.toBitVec % 64).toNat = n := by
    rw [BitVec.toNat_umod]
    change s.toNat % 64 = n
    rw [hs]; exact Nat.mod_eq_of_lt hn
  simp only [UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
    UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8,
    BitVec.shiftLeft_eq', BitVec.ushiftRight_eq',
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    hmod]
  by_cases h1 : n ≤ k
  · have h2 : k - n < 64 := by omega
    have h3 : n + (k - n) = k := by omega
    have h4 : (k - n < 8) ↔ (k < n + 8) := by omega
    simp [hk, h1, h2, h3, h4]
  · simp [hk, h1]

private theorem uint64_reassemble_bytes (w : UInt64) :
    w.toUInt8.toUInt64
      ||| ((w >>> 8).toUInt8.toUInt64 <<< 8)
      ||| ((w >>> 16).toUInt8.toUInt64 <<< 16)
      ||| ((w >>> 24).toUInt8.toUInt64 <<< 24)
      ||| ((w >>> 32).toUInt8.toUInt64 <<< 32)
      ||| ((w >>> 40).toUInt8.toUInt64 <<< 40)
      ||| ((w >>> 48).toUInt8.toUInt64 <<< 48)
      ||| ((w >>> 56).toUInt8.toUInt64 <<< 56) = w := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [UInt64.toBitVec_or, BitVec.getLsbD_or,
    UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8, BitVec.getLsbD_setWidth,
    uint64_byte_shift_bit w 8 8 k rfl (by decide) hk,
    uint64_byte_shift_bit w 16 16 k rfl (by decide) hk,
    uint64_byte_shift_bit w 24 24 k rfl (by decide) hk,
    uint64_byte_shift_bit w 32 32 k rfl (by decide) hk,
    uint64_byte_shift_bit w 40 40 k rfl (by decide) hk,
    uint64_byte_shift_bit w 48 48 k rfl (by decide) hk,
    uint64_byte_shift_bit w 56 56 k rfl (by decide) hk]
  generalize w.toBitVec.getLsbD k = b
  cases b
  · simp
  · simp only [hk, decide_true, Bool.true_and, Bool.and_true, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    omega

private theorem foldl_pushWord64_size (ws : List UInt64) (acc : ByteArray) :
    (ws.foldl Ix.Crypto.Blake2b512.pushWord64 acc).size = acc.size + 8 * ws.length := by
  induction ws generalizing acc with
  | nil => simp
  | cons w tl ih =>
    simp only [List.foldl_cons, List.length_cons, ih, pushWord64_size]
    omega

private theorem byteOrZero_foldl_pushWord64_lt (ws : List UInt64) (acc : ByteArray) {k : Nat}
    (hk : k < acc.size) :
    Ix.Crypto.Blake2b512.byteOrZero (ws.foldl Ix.Crypto.Blake2b512.pushWord64 acc) k =
      Ix.Crypto.Blake2b512.byteOrZero acc k := by
  induction ws generalizing acc with
  | nil => rfl
  | cons w tl ih =>
    simp only [List.foldl_cons]
    rw [ih _ (by rw [pushWord64_size]; omega), byteOrZero_pushWord64_lt hk]

private theorem word64_foldl_pushWord64 (ws : List UInt64) (acc : ByteArray)
    (idx : Nat) (hidx : idx < ws.length) :
    Ix.Crypto.Blake2b512.word64 (ws.foldl Ix.Crypto.Blake2b512.pushWord64 acc) (acc.size + 8 * idx) =
      ws[idx]'hidx := by
  induction ws generalizing acc idx with
  | nil => cases hidx
  | cons w tl ih =>
    cases idx with
    | zero =>
      simp only [List.foldl_cons, Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero]
      unfold Ix.Crypto.Blake2b512.word64
      have hlt : ∀ j < 8, acc.size + j < (Ix.Crypto.Blake2b512.pushWord64 acc w).size := fun j hj => by
        rw [pushWord64_size]; omega
      rw [byteOrZero_foldl_pushWord64_lt tl _ (by rw [pushWord64_size]; omega),
          byteOrZero_foldl_pushWord64_lt tl _ (hlt 1 (by decide)),
          byteOrZero_foldl_pushWord64_lt tl _ (hlt 2 (by decide)),
          byteOrZero_foldl_pushWord64_lt tl _ (hlt 3 (by decide)),
          byteOrZero_foldl_pushWord64_lt tl _ (hlt 4 (by decide)),
          byteOrZero_foldl_pushWord64_lt tl _ (hlt 5 (by decide)),
          byteOrZero_foldl_pushWord64_lt tl _ (hlt 6 (by decide)),
          byteOrZero_foldl_pushWord64_lt tl _ (hlt 7 (by decide))]
      obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := byteOrZero_pushWord64_bytes acc w
      rw [b0, b1, b2, b3, b4, b5, b6, b7]
      exact uint64_reassemble_bytes w
    | succ j =>
      simp only [List.foldl_cons, List.getElem_cons_succ]
      have hstep := ih (Ix.Crypto.Blake2b512.pushWord64 acc w) j (Nat.lt_of_succ_lt_succ hidx)
      rw [pushWord64_size] at hstep
      simpa only [show acc.size + 8 + 8 * j = acc.size + 8 * (j + 1) by omega] using hstep

private theorem bytes_foldl_pushWord64 (ws : List UInt64) (acc : ByteArray)
    (idx : Nat) (hidx : idx < ws.length) :
    let out := ws.foldl Ix.Crypto.Blake2b512.pushWord64 acc
    let w := ws[idx]'hidx
    let off := acc.size + 8 * idx
    Ix.Crypto.Blake2b512.byteOrZero out off = w.toUInt8 ∧
    Ix.Crypto.Blake2b512.byteOrZero out (off + 1) = (w >>> 8).toUInt8 ∧
    Ix.Crypto.Blake2b512.byteOrZero out (off + 2) = (w >>> 16).toUInt8 ∧
    Ix.Crypto.Blake2b512.byteOrZero out (off + 3) = (w >>> 24).toUInt8 ∧
    Ix.Crypto.Blake2b512.byteOrZero out (off + 4) = (w >>> 32).toUInt8 ∧
    Ix.Crypto.Blake2b512.byteOrZero out (off + 5) = (w >>> 40).toUInt8 ∧
    Ix.Crypto.Blake2b512.byteOrZero out (off + 6) = (w >>> 48).toUInt8 ∧
    Ix.Crypto.Blake2b512.byteOrZero out (off + 7) = (w >>> 56).toUInt8 := by
  induction ws generalizing acc idx with
  | nil => cases hidx
  | cons w tl ih =>
    cases idx with
    | zero =>
      simp only [List.foldl_cons, Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero]
      have hlt : ∀ j < 8, acc.size + j < (Ix.Crypto.Blake2b512.pushWord64 acc w).size := fun j hj => by
        rw [pushWord64_size]; omega
      rw [byteOrZero_foldl_pushWord64_lt tl _ (by rw [pushWord64_size]; omega),
          byteOrZero_foldl_pushWord64_lt tl _ (hlt 1 (by decide)),
          byteOrZero_foldl_pushWord64_lt tl _ (hlt 2 (by decide)),
          byteOrZero_foldl_pushWord64_lt tl _ (hlt 3 (by decide)),
          byteOrZero_foldl_pushWord64_lt tl _ (hlt 4 (by decide)),
          byteOrZero_foldl_pushWord64_lt tl _ (hlt 5 (by decide)),
          byteOrZero_foldl_pushWord64_lt tl _ (hlt 6 (by decide)),
          byteOrZero_foldl_pushWord64_lt tl _ (hlt 7 (by decide))]
      exact byteOrZero_pushWord64_bytes acc w
    | succ j =>
      simp only [List.foldl_cons, List.getElem_cons_succ]
      have hstep := ih (Ix.Crypto.Blake2b512.pushWord64 acc w) j (Nat.lt_of_succ_lt_succ hidx)
      rw [pushWord64_size] at hstep
      simpa only [show acc.size + 8 + 8 * j = acc.size + 8 * (j + 1) by omega] using hstep

private theorem readU32LE_lt (bs : ByteArray) (off : Nat) :
    readU32LE bs off < 2 ^ 32 := by
  unfold readU32LE
  have h0 := (Ix.Crypto.Blake2b512.byteOrZero bs off).toNat_lt
  have h1 := (Ix.Crypto.Blake2b512.byteOrZero bs (off + 1)).toNat_lt
  have h2 := (Ix.Crypto.Blake2b512.byteOrZero bs (off + 2)).toNat_lt
  have h3 := (Ix.Crypto.Blake2b512.byteOrZero bs (off + 3)).toNat_lt
  omega

private theorem readU32LE_toUInt64_bytes (bs : ByteArray) (off : Nat) :
    let w := (readU32LE bs off).toUInt64
    w.toUInt8 = Ix.Crypto.Blake2b512.byteOrZero bs off ∧
    (w >>> 8).toUInt8 = Ix.Crypto.Blake2b512.byteOrZero bs (off + 1) ∧
    (w >>> 16).toUInt8 = Ix.Crypto.Blake2b512.byteOrZero bs (off + 2) ∧
    (w >>> 24).toUInt8 = Ix.Crypto.Blake2b512.byteOrZero bs (off + 3) ∧
    (w >>> 32).toUInt8 = 0 ∧
    (w >>> 40).toUInt8 = 0 ∧
    (w >>> 48).toUInt8 = 0 ∧
    (w >>> 56).toUInt8 = 0 := by
  have h0 := (Ix.Crypto.Blake2b512.byteOrZero bs off).toNat_lt
  have h1 := (Ix.Crypto.Blake2b512.byteOrZero bs (off + 1)).toNat_lt
  have h2 := (Ix.Crypto.Blake2b512.byteOrZero bs (off + 2)).toNat_lt
  have h3 := (Ix.Crypto.Blake2b512.byteOrZero bs (off + 3)).toNat_lt
  have hltSize : readU32LE bs off < UInt64.size := by
    have hlt := readU32LE_lt bs off
    change readU32LE bs off < 2 ^ 64
    omega
  have htoNat : (readU32LE bs off).toUInt64.toNat = readU32LE bs off := by
    rw [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hltSize]
  have hdiv : ∀ (s : UInt64) (n : Nat), s.toNat = n → n < 64 →
      (((readU32LE bs off).toUInt64 >>> s).toUInt8).toNat =
        (readU32LE bs off / 2 ^ n) % 256 := fun s n hs hn => by
    have hn64 : n % 64 = n := Nat.mod_eq_of_lt hn
    have hshift : ((readU32LE bs off).toUInt64 >>> s).toNat =
        readU32LE bs off / 2 ^ n := by
      rw [UInt64.toNat_shiftRight, htoNat, hs, hn64, Nat.shiftRight_eq_div_pow]
    rw [UInt64.toNat_toUInt8, hshift]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply UInt8.toNat_inj.mp
    rw [UInt64.toNat_toUInt8, htoNat]
    unfold readU32LE; omega
  · apply UInt8.toNat_inj.mp; rw [hdiv 8 8 rfl (by decide)]; unfold readU32LE; omega
  · apply UInt8.toNat_inj.mp; rw [hdiv 16 16 rfl (by decide)]; unfold readU32LE; omega
  · apply UInt8.toNat_inj.mp; rw [hdiv 24 24 rfl (by decide)]; unfold readU32LE; omega
  · apply UInt8.toNat_inj.mp; rw [hdiv 32 32 rfl (by decide)]; unfold readU32LE; simp; omega
  · apply UInt8.toNat_inj.mp; rw [hdiv 40 40 rfl (by decide)]; unfold readU32LE; simp; omega
  · apply UInt8.toNat_inj.mp; rw [hdiv 48 48 rfl (by decide)]; unfold readU32LE; simp; omega
  · apply UInt8.toNat_inj.mp; rw [hdiv 56 56 rfl (by decide)]; unfold readU32LE; simp; omega

private def hop25WordList (busCode : UInt64) (innerDigest : ByteArray) : List UInt64 :=
  [1, 20, busCode,
   (readU32LE innerDigest 0).toUInt64,  (readU32LE innerDigest 4).toUInt64,
   (readU32LE innerDigest 8).toUInt64,  (readU32LE innerDigest 12).toUInt64,
   (readU32LE innerDigest 16).toUInt64, (readU32LE innerDigest 20).toUInt64,
   (readU32LE innerDigest 24).toUInt64, (readU32LE innerDigest 28).toUInt64,
   (readU32LE innerDigest 32).toUInt64, (readU32LE innerDigest 36).toUInt64,
   (readU32LE innerDigest 40).toUInt64, (readU32LE innerDigest 44).toUInt64,
   (readU32LE innerDigest 48).toUInt64, (readU32LE innerDigest 52).toUInt64,
   (readU32LE innerDigest 56).toUInt64, (readU32LE innerDigest 60).toUInt64,
   0, 0, 0]

private theorem hop25WordList_getElem_u32 (busCode : UInt64) (innerDigest : ByteArray)
    (i : Fin 16) :
    (hop25WordList busCode innerDigest)[3 + i.val]'(by unfold hop25WordList; simp; omega) =
      (readU32LE innerDigest (4 * i.val)).toUInt64 := by
  fin_cases i <;> rfl

private theorem forIn_range16_push {α : Type} (step : α → UInt64 → α) (init : α)
    (g : Nat → UInt64) :
    (forIn [:16] init
      (fun i s => Except.ok (ForInStep.yield (step s (g i))) :
        Nat → α → Except String (ForInStep α))) =
    Except.ok ([g 0, g 1, g 2, g 3, g 4, g 5, g 6, g 7,
                g 8, g 9, g 10, g 11, g 12, g 13, g 14, g 15].foldl step init) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  rfl

private theorem foldl_hop25_wrap {α : Type} (step : α → UInt64 → α) (init : α)
    (busCode : UInt64) (g : Nat → UInt64) :
    step (step (step
      ([g 0, g 1, g 2, g 3, g 4, g 5, g 6, g 7,
        g 8, g 9, g 10, g 11, g 12, g 13, g 14, g 15].foldl step
          (step (step (step init 1) 20) busCode))
      0) 0) 0 =
    ([1, 20, busCode,
      g 0, g 1, g 2, g 3, g 4, g 5, g 6, g 7,
      g 8, g 9, g 10, g 11, g 12, g 13, g 14, g 15,
      0, 0, 0].foldl step init) := rfl

private theorem hop25NarrowClaimsBytes_eq_foldl
    {busCode : UInt64} {innerClaimsBytes out : ByteArray}
    (hok : hop25NarrowClaimsBytes busCode innerClaimsBytes = .ok out) :
    busCode ≠ 0 ∧ busCode.toNat < 0xFFFFFFFF00000001 ∧
    ∃ innerDigest : ByteArray,
      Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes innerClaimsBytes = .ok innerDigest ∧
      innerDigest.size = 64 ∧
      out = (hop25WordList busCode innerDigest).foldl Ix.Crypto.Blake2b512.pushWord64 ByteArray.empty := by
  unfold hop25NarrowClaimsBytes at hok
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hok
  by_cases hbus : (busCode == 0 || decide (busCode.toNat ≥ 0xFFFFFFFF00000001)) = true
  · simp [hbus] at hok
  · simp only [hbus, Bool.false_eq_true, ↓reduceIte] at hok
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hbus
    cases hdig : Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes innerClaimsBytes with
    | error e => simp [hdig] at hok
    | ok innerDigest =>
      simp only [hdig] at hok
      by_cases hsz : innerDigest.size ≠ 64
      · simp [hsz] at hok
      · have hsz64 : innerDigest.size = 64 := Decidable.of_not_not hsz
        simp only [hsz, ↓reduceIte] at hok
        refine ⟨hbus.1, by omega, innerDigest, rfl, hsz64, ?_⟩
        rw [forIn_range16_push Ix.Crypto.Blake2b512.pushWord64 _
          (fun i => (readU32LE innerDigest (4 * i)).toUInt64)] at hok
        dsimp only at hok
        rw [foldl_hop25_wrap Ix.Crypto.Blake2b512.pushWord64 ByteArray.empty busCode
          (fun i => (readU32LE innerDigest (4 * i)).toUInt64)] at hok
        have hlist : [1, 20, busCode,
            (readU32LE innerDigest (4 * 0)).toUInt64,  (readU32LE innerDigest (4 * 1)).toUInt64,
            (readU32LE innerDigest (4 * 2)).toUInt64,  (readU32LE innerDigest (4 * 3)).toUInt64,
            (readU32LE innerDigest (4 * 4)).toUInt64,  (readU32LE innerDigest (4 * 5)).toUInt64,
            (readU32LE innerDigest (4 * 6)).toUInt64,  (readU32LE innerDigest (4 * 7)).toUInt64,
            (readU32LE innerDigest (4 * 8)).toUInt64,  (readU32LE innerDigest (4 * 9)).toUInt64,
            (readU32LE innerDigest (4 * 10)).toUInt64, (readU32LE innerDigest (4 * 11)).toUInt64,
            (readU32LE innerDigest (4 * 12)).toUInt64, (readU32LE innerDigest (4 * 13)).toUInt64,
            (readU32LE innerDigest (4 * 14)).toUInt64, (readU32LE innerDigest (4 * 15)).toUInt64,
            0, 0, 0] = hop25WordList busCode innerDigest := rfl
        rw [hlist] at hok
        simp only [Except.ok.injEq] at hok
        exact hok.symm

/-- **Red-Team A6 (`Hop 2.5` Narrow-Tiling Bit-for-Bit Digest Binding,
`hop25NarrowClaimsBytes_ok_binds_digest64`):**
For ANY accepting `hop25NarrowClaimsBytes busCode innerClaimsBytes = .ok out`, proves:
1. `busCode ≠ 0` and `busCode.toNat < Goldilocks.order`,
2. Exact wire length `out.size = 176` (`22 × 8`-byte LE `u64` words: `[1, 20, busCode, w0..w15, 0, 0, 0]`),
3. `∃ innerDigest : ByteArray` with `v7ClaimDigest64OfBytes innerClaimsBytes = .ok innerDigest` and
   `innerDigest.size = 64`,
4. Header words `word64 out 0 = 1`, `word64 out 8 = 20`, `word64 out 16 = busCode`, and trailing
   padding words `word64 out 152 = 0`, `word64 out 160 = 0`, `word64 out 168 = 0`,
5. **Exact bit-for-bit binding of all 16 packed `u32` digest words:** for every `i : Fin 16`,
   - `word64 out (24 + 8 * i.val) = (readU32LE innerDigest (4 * i.val)).toUInt64`,
   - `readU32LE out (24 + 8 * i.val) = readU32LE innerDigest (4 * i.val)`,
   - every low byte `k : Fin 4` matches `byteOrZero out (24 + 8 * i.val + k.val) = byteOrZero innerDigest (4 * i.val + k.val)`
     and every high byte is zero (`byteOrZero out (24 + 8 * i.val + 4 + k.val) = 0`)! -/
theorem hop25NarrowClaimsBytes_ok_binds_digest64
    {busCode : UInt64} {innerClaimsBytes out : ByteArray}
    (hok : hop25NarrowClaimsBytes busCode innerClaimsBytes = .ok out) :
    busCode ≠ 0 ∧ busCode.toNat < 0xFFFFFFFF00000001 ∧
    out.size = 176 ∧
    ∃ innerDigest : ByteArray,
      Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes innerClaimsBytes = .ok innerDigest ∧
      innerDigest.size = 64 ∧
      Ix.Crypto.Blake2b512.word64 out 0 = 1 ∧
      Ix.Crypto.Blake2b512.word64 out 8 = 20 ∧
      Ix.Crypto.Blake2b512.word64 out 16 = busCode ∧
      (∀ i : Fin 16,
        Ix.Crypto.Blake2b512.word64 out (24 + 8 * i.val) = (readU32LE innerDigest (4 * i.val)).toUInt64 ∧
        readU32LE out (24 + 8 * i.val) = readU32LE innerDigest (4 * i.val) ∧
        (∀ k : Fin 4,
          Ix.Crypto.Blake2b512.byteOrZero out (24 + 8 * i.val + k.val) =
            Ix.Crypto.Blake2b512.byteOrZero innerDigest (4 * i.val + k.val) ∧
          Ix.Crypto.Blake2b512.byteOrZero out (24 + 8 * i.val + 4 + k.val) = 0)) ∧
      Ix.Crypto.Blake2b512.word64 out 152 = 0 ∧
      Ix.Crypto.Blake2b512.word64 out 160 = 0 ∧
      Ix.Crypto.Blake2b512.word64 out 168 = 0 := by
  obtain ⟨hbusNe, hbusLt, innerDigest, hdig, hsz64, hout⟩ := hop25NarrowClaimsBytes_eq_foldl hok
  rw [hout]
  have hlen : (hop25WordList busCode innerDigest).length = 22 := rfl
  have hsize : ((hop25WordList busCode innerDigest).foldl Ix.Crypto.Blake2b512.pushWord64 ByteArray.empty).size = 176 := by
    rw [foldl_pushWord64_size, hlen]; rfl
  refine ⟨hbusNe, hbusLt, hsize, innerDigest, hdig, hsz64, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact word64_foldl_pushWord64 (hop25WordList busCode innerDigest) ByteArray.empty 0 (by rw [hlen]; decide)
  · exact word64_foldl_pushWord64 (hop25WordList busCode innerDigest) ByteArray.empty 1 (by rw [hlen]; decide)
  · exact word64_foldl_pushWord64 (hop25WordList busCode innerDigest) ByteArray.empty 2 (by rw [hlen]; decide)
  · intro i
    have hi22 : 3 + i.val < (hop25WordList busCode innerDigest).length := by rw [hlen]; omega
    have hw := word64_foldl_pushWord64 (hop25WordList busCode innerDigest) ByteArray.empty (3 + i.val) hi22
    have hidxEq : ByteArray.empty.size + 8 * (3 + i.val) = 24 + 8 * i.val := by
      change 0 + 8 * (3 + i.val) = 24 + 8 * i.val; omega
    rw [hidxEq, hop25WordList_getElem_u32] at hw
    have hbs := bytes_foldl_pushWord64 (hop25WordList busCode innerDigest) ByteArray.empty (3 + i.val) hi22
    dsimp only at hbs
    rw [hidxEq, hop25WordList_getElem_u32] at hbs
    obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := hbs
    obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩ := readU32LE_toUInt64_bytes innerDigest (4 * i.val)
    rw [r0] at hb0; rw [r1] at hb1; rw [r2] at hb2; rw [r3] at hb3
    rw [r4] at hb4; rw [r5] at hb5; rw [r6] at hb6; rw [r7] at hb7
    refine ⟨hw, ?_, ?_⟩
    · unfold readU32LE; rw [hb0, hb1, hb2, hb3]
    · intro k
      fin_cases k
      · exact ⟨by simpa only [Nat.add_zero] using hb0, by simpa only [Nat.add_zero] using hb4⟩
      · exact ⟨hb1, by simpa only [Nat.add_assoc] using hb5⟩
      · exact ⟨hb2, by simpa only [Nat.add_assoc] using hb6⟩
      · exact ⟨hb3, by simpa only [Nat.add_assoc] using hb7⟩
  · exact word64_foldl_pushWord64 (hop25WordList busCode innerDigest) ByteArray.empty 19 (by rw [hlen]; decide)
  · exact word64_foldl_pushWord64 (hop25WordList busCode innerDigest) ByteArray.empty 20 (by rw [hlen]; decide)
  · exact word64_foldl_pushWord64 (hop25WordList busCode innerDigest) ByteArray.empty 21 (by rw [hlen]; decide)

/-- **Red-Team A6 (`Hop 2.5` Narrow-Tiling Claim Digest Injectivity,
`hop25NarrowClaimsBytes_injective_digest64`):**
Two inner claims `c1`, `c2` that encode to the same `Hop 2.5` narrow claim bytes `out`
(for ANY valid `busCode`, including the production `busCode = 1`) MUST have the EXACT SAME
64-byte inner claim digest (`v7ClaimDigest64OfBytes c1 = v7ClaimDigest64OfBytes c2`)! -/
theorem hop25NarrowClaimsBytes_injective_digest64
    {busCode : UInt64} {c1 c2 out : ByteArray}
    (h1 : hop25NarrowClaimsBytes busCode c1 = .ok out)
    (h2 : hop25NarrowClaimsBytes busCode c2 = .ok out) :
    Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes c1 =
      Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes c2 := by
  obtain ⟨_, _, _, d1, hd1, hsz1, _, _, _, hbytes1, _, _, _⟩ :=
    hop25NarrowClaimsBytes_ok_binds_digest64 h1
  obtain ⟨_, _, _, d2, hd2, hsz2, _, _, _, hbytes2, _, _, _⟩ :=
    hop25NarrowClaimsBytes_ok_binds_digest64 h2
  rw [hd1, hd2]
  congr 1
  apply ByteArray.ext
  apply Array.ext
  · change d1.size = d2.size; omega
  · intro j hj1 hj2
    have hj64 : j < 64 := by change j < d1.size at hj1; omega
    let i : Fin 16 := ⟨j / 4, by omega⟩
    let k : Fin 4 := ⟨j % 4, by omega⟩
    have hjk : 4 * i.val + k.val = j := by dsimp [i, k]; omega
    have hEq1 := ((hbytes1 i).2.2 k).1
    have hEq2 := ((hbytes2 i).2.2 k).1
    have hbz : Ix.Crypto.Blake2b512.byteOrZero d1 j = Ix.Crypto.Blake2b512.byteOrZero d2 j := by
      rw [← hjk, ← hEq1, hEq2]
    unfold Ix.Crypto.Blake2b512.byteOrZero at hbz
    have h1' : j < d1.size := hj1
    have h2' : j < d2.size := hj2
    simp only [h1', h2', ↓reduceDIte] at hbz
    exact hbz

/-- **Red-Team A6 (`Hop 2.5` Executed Bound Verifier Inner-Claim Digest Binding,
`verifyBoundWhirEnvelopeV2Bytes_hop25_binds_innerClaimDigest`):**

From an accepting `Hop 2.5` narrow-claim derivation `hop25NarrowClaimsBytes busCode innerClaimsBytes = .ok narrowClaimsBytes`
and an accepting call to the shipped pure-Lean zero-FFI Option D2 verifier
`verifyBoundWhirEnvelopeV2Bytes expectedInnerVkDigest64 narrowClaimsBytes envelope = .ok hdr`, proves:
1. `narrowClaimsBytes.size = 176` (`[1, 20, busCode, w0..w15, 0, 0, 0]`),
2. `∃ innerDigest narrowDigest : ByteArray` such that:
   - `v7ClaimDigest64OfBytes innerClaimsBytes = .ok innerDigest` (`innerDigest.size = 64`),
   - all 16 packed `u32` words in `narrowClaimsBytes` match `innerDigest` bit-for-bit,
   - `v7ClaimDigest64OfBytes narrowClaimsBytes = .ok narrowDigest` and
     `Digest64.ofBytes? narrowDigest = some hdr.claimDigest64` (binding the verified Option D2
     envelope header's `claimDigest64` to the exact `Hop 2.5` narrow claim derived from `innerDigest`),
   - **Injectivity:** any `c2` yielding the same `narrowClaimsBytes` satisfies
     `v7ClaimDigest64OfBytes c2 = .ok innerDigest`,
   - **Option 1A VK pin binding:** `∃ prog : PinnedAggrV7Program, hdr.innerVkDigest64 = prog.vkDigest64 ∧
     isPinnedAggrV7Vk64 hdr.innerVkDigest64 = true` (with `prog.isHop25 = true → prog = .hop25Tiling2V7A ∨ prog = .hop25Tiling2V7C`).

**Honest remaining boundary:** This theorem certifies the exact deterministic/injective wire-level
claim binding from `innerClaimsBytes → innerDigest → narrowClaimsBytes → hdr.claimDigest64` and
Option 1A VK pinning (`hop25-tiling2-v7-{a,c}-vk64`). Proving that the compiled
`FixedHopV7Full::verify_root` circuit itself accepts a `Hop 2.5` proof ONLY when an inner
`aggregation-v7-{a,c}` proof verifies for those unpacked 16 `u32` digest words remains an explicit
open circuit-refinement boundary. -/
theorem verifyBoundWhirEnvelopeV2Bytes_hop25_binds_innerClaimDigest
    {busCode : UInt64}
    {expectedInnerVkDigest64 innerClaimsBytes narrowClaimsBytes envelope : ByteArray}
    {hdr : Ix.Cert.Whir.WhirEnvelopeHeaderV2}
    (hHop25 : hop25NarrowClaimsBytes busCode innerClaimsBytes = .ok narrowClaimsBytes)
    (hacc : verifyBoundWhirEnvelopeV2Bytes expectedInnerVkDigest64 narrowClaimsBytes envelope = .ok hdr) :
    narrowClaimsBytes.size = 176 ∧
    (∃ prog : PinnedAggrV7Program,
      hdr.innerVkDigest64 = prog.vkDigest64 ∧
      isPinnedAggrV7Vk64 hdr.innerVkDigest64 = true ∧
      (prog.isHop25 = true → prog = .hop25Tiling2V7A ∨ prog = .hop25Tiling2V7C)) ∧
    ∃ innerDigest narrowDigest : ByteArray,
      Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes innerClaimsBytes = .ok innerDigest ∧
      innerDigest.size = 64 ∧
      (∀ i : Fin 16,
        Ix.Crypto.Blake2b512.word64 narrowClaimsBytes (24 + 8 * i.val) =
          (readU32LE innerDigest (4 * i.val)).toUInt64 ∧
        readU32LE narrowClaimsBytes (24 + 8 * i.val) = readU32LE innerDigest (4 * i.val)) ∧
      Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes narrowClaimsBytes = .ok narrowDigest ∧
      Ix.Crypto.Blake2b512.Digest64.ofBytes? narrowDigest = some hdr.claimDigest64 ∧
      (∀ c2 : ByteArray,
        hop25NarrowClaimsBytes busCode c2 = .ok narrowClaimsBytes →
        Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes c2 = .ok innerDigest) := by
  obtain ⟨_, _, hsz176, innerDigest, hdigInner, hsz64, _, _, _, hwords, _, _, _⟩ :=
    hop25NarrowClaimsBytes_ok_binds_digest64 hHop25
  obtain ⟨_, _, _, _, ⟨prog, hvkEq, hpin⟩, ⟨narrowDigest, hdigNarrow, hclOpt⟩, _⟩ :=
    verifyBoundWhirEnvelopeV2Bytes_accept_guards hacc
  refine ⟨hsz176, ⟨prog, hvkEq, hpin, ?_⟩,
    innerDigest, narrowDigest, hdigInner, hsz64,
    fun i => ⟨(hwords i).1, (hwords i).2.1⟩,
    hdigNarrow, hclOpt, fun c2 hc2 => ?_⟩
  · intro hh25
    cases prog <;> simp [PinnedAggrV7Program.isHop25] at hh25 ⊢
  · rw [← hdigInner]
    exact (hop25NarrowClaimsBytes_injective_digest64 hHop25 hc2).symm

/-! ## 6. Strict Axiom Audit Fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/-- info: 'Ix.Cert.Whir.BoundVerifierSound.all_prodWhirVerConfigs_phaseTableWellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.BoundVerifierSound.all_prodWhirVerConfigs_phaseTableWellFormed

/-- info: 'Ix.Cert.Whir.BoundVerifierSound.all_prodWhirVerConfigs_dagPushSafe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.BoundVerifierSound.all_prodWhirVerConfigs_dagPushSafe

/-- info: 'Ix.Cert.Whir.BoundVerifierSound.all_prodWhirVerConfigs_safe256_schedule_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.BoundVerifierSound.all_prodWhirVerConfigs_safe256_schedule_sound

/-- info: 'Ix.Cert.Whir.BoundVerifierSound.hop4QromCtxForHeader_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.BoundVerifierSound.hop4QromCtxForHeader_ok

/-- info: 'Ix.Cert.Whir.BoundVerifierSound.exec_whir_zk_with_weight_unindexed_hvzk_hop4_m23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.BoundVerifierSound.exec_whir_zk_with_weight_unindexed_hvzk_hop4_m23

/-- info: 'Ix.Cert.Whir.BoundVerifierSound.exec_whir_zk_with_weight_msbZero_unindexed_hvzk_hop4_m23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.BoundVerifierSound.exec_whir_zk_with_weight_msbZero_unindexed_hvzk_hop4_m23

/-- info: 'Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_transparent_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_transparent_sound

/-- info: 'Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2With_qrom_transparent_implies_hop3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2With_qrom_transparent_implies_hop3

/-- info: 'Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_zk_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_zk_sound

/-- info: 'Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_zk_hvzk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_zk_hvzk

/-- info: 'Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_zk_msbZero_hvzk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_zk_msbZero_hvzk

/-- info: 'Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2With_qrom_bridge_zk_implies_hop3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2With_qrom_bridge_zk_implies_hop3

/-- info: 'Ix.Cert.Whir.BoundVerifierSound.hop25NarrowClaimsBytes_ok_binds_digest64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.BoundVerifierSound.hop25NarrowClaimsBytes_ok_binds_digest64

/-- info: 'Ix.Cert.Whir.BoundVerifierSound.hop25NarrowClaimsBytes_injective_digest64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.BoundVerifierSound.hop25NarrowClaimsBytes_injective_digest64

/-- info: 'Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_hop25_binds_innerClaimDigest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_hop25_binds_innerClaimDigest

end Ix.Cert.Whir.BoundVerifierSound
