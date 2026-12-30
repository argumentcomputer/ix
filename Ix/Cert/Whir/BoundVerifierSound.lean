import Ix.Cert.Whir.BoundVerifier
import CryptixProofs.CertiWHIR.P3.WhirExt5Sound
import CryptixProofs.CertiWHIR.Exec.TraceExtract
import CryptixProofs.CertiWHIR.Exec.WhirVerScheduleSound

/-! # Executed Option D2 (`WHIR-in-WHIR`) Bound Verifier Soundness & HVZK (`Ix.Cert.Whir.BoundVerifierSound`)

Composes the shipped pure-Lean zero-FFI Option D2 / Option A (`m_4 = 23`, Path I `m = 24`)
bound verifier `Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes` directly with:

1. **`CryptixProofs.CertiWHIR.Exec.WhirVerScheduleSound`:**
   - All **9** production `(viaM24Bridge, Hop3Tier, Hop4Preset)` schedules in
     `Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor` satisfy `WhirVerConfig.isValid = true`
     (`prodWhirVerConfigFor_isValid`), `TraceExtract.phaseTableWellFormed`
     (`all_prodWhirVerConfigs_phaseTableWellFormed`), AND unconditional `safe256` schedule soundness
     with **ZERO `NoLeafAlias` hypothesis** (`prodDirect_schedule_sound`, `prodBridged_schedule_sound`,
     `safe256_direct_schedule_sound`, `safe256_bridged_schedule_sound`).
2. **`CryptixProofs.CertiWHIR.P3.WhirExt5Sound` & `Hop4AirSound` (Option A `m_4 = 23` + Path I `m = 24` + `m = 22` Reference):**
   - Exact Option A `m_4 = 23` QROM contexts (`hop4V7JM23ZkCtx`, `hop4Cdhz25M23ZkCtx`,
     `hop4V7JM23TransCtx`, `hop4Cdhz25M23TransCtx`) certified `.OK` directly from
     `Hop4AirSound.hop4*M23*Ladder_fullQrom259_ok`, unified with Path I `m = 24`
     (`hop4V7JM24TransCtx`, `hop4Cdhz25M24TransCtx`) in `hop4QromCtxForHeader hdr` matching
     `BoundVerifier.hop4WhirParamsForHeader hdr` literally (`(hop4QromCtxForHeader hdr e t).p = hop4WhirParamsForHeader hdr`)!
   - Full 5-round + terminal sumcheck 128-bit PQ QROM-Q1 forgery bound `≤ ((Q + Nv) / 2^128)^2 < 1`
     across EVERY Option A (`m_4 = 23`) and Path I (`m = 24`) mode, plus direct `m = 22` / `m = 24`
     reference composition with `exec_qrom_soundness_hop4_{v7J,cdhz25}_{zk,transparent,m24_transparent}_128`.
   - Full-view base-field (`GoldilocksField ↪ Fp5Model`) + full-`2N` `g_ext` + Round-`0..4` HVZK
     for BOTH Option A `m_4 = 23` (`tvDist = 0`, `q_0 * 2^3 + 1 = 521 ≤ 2^23`, `1/|Fp^5| ≤ 1/2^319`,
     `41/|Fp^5| ≤ 1/2^314`, `64 B`-salt Merkle hiding `≤ 1/2^355` on `L_0 = 2^29`) AND `m = 22`
     reference (`exec_whir_zk_hvzk_hop4_{v7J,cdhz25}`: `tvDist = 0`, `40/|Fp^5| ≤ 1/2^314`,
     `≤ 1/2^356` on `L_0 = 2^28`).
3. **`CryptixProofs.CertiWHIR.Exec.TraceExtract` (Boundary 1 + Boundary 2A End-to-End Composition):**
   - Headline executed transparent theorem **`verifyBoundWhirEnvelopeV2Bytes_transparent_sound`**
     (`F9 04`, `< 512,000 B`, pinned Option 1A VK, canonical claim binding, `cfg.isValid = true`,
     `phaseTableWellFormed`, exact `verifyBoundHop4TransparentForWhirVerWith blake2bWhirOracle = true`,
     `hop4TransNonWhirError < 2^-256`, Boundary 1/2A `WhirForgeTransparentGen ∨ BadWhirVerAirTransTranscript ∨
     ChStuckOnTape ∨ Hop 3 verifyBoundHop3TransparentForProgWith = true`, AND QROM-128 bound
     `≤ ((Q + Nv) / 2^128)^2 < 1`).
   - Headline executed ZK theorem **`verifyBoundWhirEnvelopeV2Bytes_zk_sound`** &
     **`verifyBoundWhirEnvelopeV2Bytes_zk_hvzk`** (`F9 05`, `< 560,000 B`, `m_4 = 23`, `64 B` leaf
     salts, pinned Option 1A VK, canonical claim binding, `cfg.isValid = true`, `phaseTableWellFormed`,
     exact `verifyBoundHop4ZkForWhirVerWith blake2bWhirOracle = true`, `hop4ZkNonWhirError < 2^-256`,
     Boundary 1/2A composition covering BOTH direct `Hop 4 → Hop 3` and bridged `Hop 4b → Hop 4a`,
     QROM-128 bound `≤ ((Q + Nv) / 2^128)^2 < 1`, AND full-view HVZK).
   - Direct QROM-backend corollaries **`verifyBoundWhirEnvelopeV2With_qrom_transparent_implies_hop3`**
     and **`verifyBoundWhirEnvelopeV2With_qrom_bridge_zk_implies_hop3`** composing directly with
     `TraceExtract.hop4_transparent_qrom_implies_verifyBoundHop3Transparent` and
     `TraceExtract.hop4_bridge_zk_qrom_implies_verifyTransparentMulti`.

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
open Cryptix.CertiWHIR.WhirMCA Cryptix.CertiWHIR.WhirZk Cryptix.CertiWHIR.Qrom
open Cryptix.CertiWHIR.P3.WhirExt5Sound
open Cryptix.CertiWHIR.Exec.Hop4AirSound
open Cryptix.CertiWHIR.Exec.TraceExtract
open Cryptix.CertiWHIR.Exec.WhirVerSchedule
open Cryptix.CertiWHIR.Exec.WhirVerScheduleSound
open scoped BigOperators

/-! ## 1. Production `WhirVerTables` Well-Formedness & `safe256` Schedule Soundness (All 9 Configs) -/

private def phaseEntryWfBool (e : PhaseEntry) : Bool :=
  decide (e.op < 39) &&
  decide (e.nxt < fsmHaltSentinel) &&
  (e.op != opChSplitU64 ||
    e.p0 == Goldilocks.ofNat splitModeU32 ||
    e.p0 == Goldilocks.ofNat splitModeByte ||
    e.p0 == Goldilocks.ofNat splitModeBit) &&
  (e.op != opChMrkMergeSib1 || e.p1 == 0 || e.p1 == 1)

private theorem phaseTableWellFormed_of_all {table : Array PhaseEntry}
    (hsz : table.size ≤ phaseLutSize) (hall : table.all phaseEntryWfBool = true) :
    phaseTableWellFormed table := by
  refine ⟨hsz, fun i hi => ?_⟩
  have hmem := Array.all_eq_true.mp hall i hi
  unfold phaseEntryWfBool at hmem
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hmem
  obtain ⟨⟨⟨hop, hnxt⟩, hsplit⟩, hmerge⟩ := hmem
  refine ⟨hop, hnxt, fun hs => ?_, fun hm => ?_⟩
  · rcases hsplit with ((hne | h1) | h2) | h3
    · exact absurd hs hne
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  · rcases hmerge with (hne | h0) | h1
    · exact absurd hm hne
    · exact Or.inl h0
    · exact Or.inr h1

private theorem array_all_append {α : Type} (p : α → Bool) (a b : Array α) :
    (a ++ b).all p = (a.all p && b.all p) := by
  rw [← Array.all_toList, ← Array.all_toList, ← Array.all_toList, Array.toList_append, List.all_append]

private theorem whirVerPhaseTable_direct_s1_wf :
    phaseTableWellFormed whirVerPhaseTable_direct_s1 :=
  phaseTableWellFormed_of_all
    (by rw [whirVerPhaseTable_direct_s1_size]; decide)
    (by
      unfold whirVerPhaseTable_direct_s1
      simp only [array_all_append, Bool.and_eq_true]
      repeat' constructor <;> decide +kernel)

private theorem whirVerPhaseTable_direct_s5_wf :
    phaseTableWellFormed whirVerPhaseTable_direct_s5 :=
  phaseTableWellFormed_of_all
    (by rw [whirVerPhaseTable_direct_s5_size]; decide)
    (by
      unfold whirVerPhaseTable_direct_s5
      simp only [array_all_append, Bool.and_eq_true]
      repeat' constructor <;> decide +kernel)

private theorem whirVerPhaseTable_direct_s8_wf :
    phaseTableWellFormed whirVerPhaseTable_direct_s8 :=
  phaseTableWellFormed_of_all
    (by rw [whirVerPhaseTable_direct_s8_size]; decide)
    (by
      unfold whirVerPhaseTable_direct_s8
      simp only [array_all_append, Bool.and_eq_true]
      repeat' constructor <;> decide +kernel)

private theorem whirVerPhaseTable_bridged_s1_v7J_wf :
    phaseTableWellFormed whirVerPhaseTable_bridged_s1_v7J :=
  phaseTableWellFormed_of_all
    (by rw [whirVerPhaseTable_bridged_s1_v7J_size]; decide)
    (by
      unfold whirVerPhaseTable_bridged_s1_v7J
      simp only [array_all_append, Bool.and_eq_true]
      repeat' constructor <;> decide +kernel)

/-- Kernel-checked: all **9** compiled production `(viaM24Bridge, Hop3Tier, Hop4Preset)` schedules
in `Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor` satisfy `TraceExtract.phaseTableWellFormed`
(valid opcodes `< 39`, valid next-state targets `< fsmHaltSentinel`, valid `splitMode` constants,
and valid sibling-side bits `∈ {0, 1}`). -/
theorem all_prodWhirVerConfigs_phaseTableWellFormed
    (viaBridge : Bool) (t : Ix.Cert.Whir.Hop3Tier) (p : Ix.Cert.Whir.Hop4Preset) :
    phaseTableWellFormed
      (prodWhirVerConfigFor viaBridge (toCryptixHop3Tier t) (toCryptixHop4Preset p)).phaseTable := by
  cases viaBridge
  · cases t <;> cases p
    · exact whirVerPhaseTable_direct_s8_wf
    · exact whirVerPhaseTable_direct_s8_wf
    · exact whirVerPhaseTable_direct_s1_wf
    · exact whirVerPhaseTable_direct_s1_wf
    · exact whirVerPhaseTable_direct_s5_wf
    · exact whirVerPhaseTable_direct_s5_wf
  · cases t <;> cases p <;> exact whirVerPhaseTable_bridged_s1_v7J_wf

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

/-- Exact Option A (`m_4 = 23`) `Hop 4` `v7-J` ZK QROM context matching `hop4V7JM23ZkParams`. -/
def hop4V7JM23ZkCtx (evalPointArr targetsArr : Array GoldilocksExt5) : WhirQromGenCtx :=
  ⟨hop4V7JM23ZkParams, hop4V7JM23ZkLadder.rounds, evalPointArr, targetsArr⟩

/-- Exact Option A (`m_4 = 23`) `Hop 4` `CDHZ25` ZK QROM context matching `hop4Cdhz25M23ZkParams`. -/
def hop4Cdhz25M23ZkCtx (evalPointArr targetsArr : Array GoldilocksExt5) : WhirQromGenCtx :=
  ⟨hop4Cdhz25M23ZkParams, hop4Cdhz25M23ZkLadder.rounds, evalPointArr, targetsArr⟩

/-- Exact Option A (`m_4 = 23`) `Hop 4` `v7-J` Transparent QROM context matching `hop4V7JM23TransParams`. -/
def hop4V7JM23TransCtx (evalPointArr targetsArr : Array GoldilocksExt5) : WhirQromGenCtx :=
  ⟨hop4V7JM23TransParams, hop4V7JM23TransLadder.rounds, evalPointArr, targetsArr⟩

/-- Exact Option A (`m_4 = 23`) `Hop 4` `CDHZ25` Transparent QROM context matching `hop4Cdhz25M23TransParams`. -/
def hop4Cdhz25M23TransCtx (evalPointArr targetsArr : Array GoldilocksExt5) : WhirQromGenCtx :=
  ⟨hop4Cdhz25M23TransParams, hop4Cdhz25M23TransLadder.rounds, evalPointArr, targetsArr⟩

private theorem mk_whirQromGenCtx_ok {p : WhirParams} {lad : WhirLadderCert}
    (hFull : lad.FullQrom259OK)
    (h1 : p.numCols = 20 ∧ p.foldingFactor = 3 ∧ p.oodSamples = 2 ∧
      2 ≤ p.numRounds ∧ p.numRounds ≤ 6 ∧ lad.rounds.length = p.numRounds ∧
      p.shapeValid = true)
    (e1 t1 : Array GoldilocksExt5)
    (h2 : let ctx := WhirQromGenCtx.mk p lad.rounds e1 t1
      2 ≤ ctx.fln ∧ ctx.fln ≤ 9 ∧ ctx.m0 = ctx.pAct.logNumRows ∧
      (∀ k < ctx.numRounds, ctx.pAct.queries[k]? = some (ctx.rcAt k).numQueries) ∧
      (∀ k < ctx.numRounds, 0 < (ctx.rcAt k).numQueries) ∧
      (∀ k < ctx.numRounds, (ctx.rcAt k).numQueries + 60 ≤ 192) ∧
      (∀ k < ctx.numRounds, 0 < (ctx.rcAt k).qpow) ∧
      (∀ k < ctx.numRounds, (ctx.rcAt k).qpow < 64) ∧
      (∀ k < ctx.numRounds, ctx.pAct.queryPowBits = (ctx.rcAt k).qpow) ∧
      (∀ k < ctx.numRounds, ctx.logDomAt k = ctx.logLeavesAt k + 3) ∧
      (∀ k < ctx.numRounds, ctx.logDomAt k ≤ 32) ∧
      (∀ k < ctx.numRounds, (ctx.rcAt k).cert.n = 2 ^ ctx.logDomAt k) ∧
      (∀ k < ctx.numRounds, (ctx.rcAt k).cert.d = 2 ^ ctx.mAt k) ∧
      (∀ k < ctx.numRounds, 3 ≤ (ctx.rcAt k).cert.κ) ∧
      (Finset.range ctx.numRounds).sum (fun k =>
        (ctx.rcAt k).numQueries * (2 * ctx.pAct.roundLeaves k + 2)) ≤ 31000) :
    (WhirQromGenCtx.mk p lad.rounds e1 t1).OK := by
  let ctx := WhirQromGenCtx.mk p lad.rounds e1 t1
  have hmem : ∀ k < ctx.numRounds, ctx.rcAt k ∈ lad.rounds := fun k hk => by
    have hlt : k < lad.rounds.length := by rw [h1.2.2.2.2.2.1]; exact hk
    have heq : ctx.rcAt k = lad.rounds[k]'hlt := by
      unfold WhirQromGenCtx.rcAt; simp [ctx, List.getD_eq_getElem?_getD, hlt]
    rw [heq]; exact List.getElem_mem hlt
  have hstep0 : (ctx.rcAt 0).step0OK259 := by
    cases hl : lad.rounds with
    | nil => exact absurd hl hFull.2.1
    | cons rc0 rest =>
      have h0eq : ctx.rcAt 0 = rc0 := by unfold WhirQromGenCtx.rcAt; simp [ctx, hl]
      rw [h0eq]; exact hFull.2.2.1 rc0 rest hl
  exact {
    numCols20 := h1.1, foldK3 := h1.2.1, ood2 := h1.2.2.1,
    numRoundsGe2 := h1.2.2.2.1, numRoundsLe6 := h1.2.2.2.2.1,
    rcsLen := h1.2.2.2.2.2.1, shapeOk := h1.2.2.2.2.2.2,
    flnPos := h2.1, flnLe9 := h2.2.1, m0EqAct := h2.2.2.1,
    qEq := h2.2.2.2.1, qPos := h2.2.2.2.2.1, qBound := h2.2.2.2.2.2.1,
    qpowPos := h2.2.2.2.2.2.2.1, qpowLt := h2.2.2.2.2.2.2.2.1,
    qpowEq := h2.2.2.2.2.2.2.2.2.1, domEq := h2.2.2.2.2.2.2.2.2.2.1,
    domLe32 := h2.2.2.2.2.2.2.2.2.2.2.1, nEq := h2.2.2.2.2.2.2.2.2.2.2.2.1,
    dEq := h2.2.2.2.2.2.2.2.2.2.2.2.2.1, κGe3 := h2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    qTotalBound := h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    step0Ok259 := hstep0,
    rcQromOk := fun k hk => (hFull.2.2.2 _ (hmem k hk)).2.1,
    sub1Ok259 := fun k hk => (hFull.2.2.2 _ (hmem k hk)).2.2.1,
    sub2Ok259 := fun k hk => (hFull.2.2.2 _ (hmem k hk)).2.2.2.1,
    sub3Ok259 := fun k hk => (hFull.2.2.2 _ (hmem k hk)).2.2.2.2.1,
    oodShiftOk259 := fun k hk => (hFull.2.2.2 _ (hmem k hk)).2.2.2.2.2 }

private theorem whirQromGenCtx_ok_subst_io {p : WhirParams} {rcs : List WhirMCA.WhirRoundCert}
    {e1 t1 e2 t2 : Array GoldilocksExt5}
    (h : (WhirQromGenCtx.mk p rcs e1 t1).OK) :
    (WhirQromGenCtx.mk p rcs e2 t2).OK :=
  { numCols20 := h.numCols20, foldK3 := h.foldK3, ood2 := h.ood2,
    numRoundsGe2 := h.numRoundsGe2, numRoundsLe6 := h.numRoundsLe6,
    rcsLen := h.rcsLen, shapeOk := h.shapeOk, flnPos := h.flnPos, flnLe9 := h.flnLe9,
    m0EqAct := h.m0EqAct, qEq := h.qEq, qPos := h.qPos, qBound := h.qBound,
    qpowPos := h.qpowPos, qpowLt := h.qpowLt, qpowEq := h.qpowEq, domEq := h.domEq,
    domLe32 := h.domLe32, nEq := h.nEq, dEq := h.dEq, κGe3 := h.κGe3,
    qTotalBound := h.qTotalBound, step0Ok259 := h.step0Ok259, rcQromOk := h.rcQromOk,
    sub1Ok259 := h.sub1Ok259, sub2Ok259 := h.sub2Ok259, sub3Ok259 := h.sub3Ok259,
    oodShiftOk259 := h.oodShiftOk259 }

theorem hop4V7JM23ZkCtx_ok (e t : Array GoldilocksExt5) : (hop4V7JM23ZkCtx e t).OK :=
  whirQromGenCtx_ok_subst_io <| mk_whirQromGenCtx_ok hop4V7JM23ZkLadder_fullQrom259_ok
    (by decide +kernel) #[] #[] (by decide +kernel)

theorem hop4Cdhz25M23ZkCtx_ok (e t : Array GoldilocksExt5) : (hop4Cdhz25M23ZkCtx e t).OK :=
  whirQromGenCtx_ok_subst_io <| mk_whirQromGenCtx_ok hop4Cdhz25M23ZkLadder_fullQrom259_ok
    (by decide +kernel) #[] #[] (by decide +kernel)

theorem hop4V7JM23TransCtx_ok (e t : Array GoldilocksExt5) : (hop4V7JM23TransCtx e t).OK :=
  whirQromGenCtx_ok_subst_io <| mk_whirQromGenCtx_ok hop4V7JM23TransLadder_fullQrom259_ok
    (by decide +kernel) #[] #[] (by decide +kernel)

theorem hop4Cdhz25M23TransCtx_ok (e t : Array GoldilocksExt5) : (hop4Cdhz25M23TransCtx e t).OK :=
  whirQromGenCtx_ok_subst_io <| mk_whirQromGenCtx_ok hop4Cdhz25M23TransLadder_fullQrom259_ok
    (by decide +kernel) #[] #[] (by decide +kernel)

/-- Uniform generalized QROM context matching `BoundVerifier.hop4WhirParamsForHeader hdr` literally
across all 6 executed Option A (`m_4 = 23`) + Path I (`m = 24`) `Hop 4` configurations. -/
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

/-! ## 3. Exact Option A (`m_4 = 23`) + `m = 22` Reference Full-Protocol ZK HVZK -/

private theorem whir_zook_hvzk_advantage_256_margin_29 {L N_RO : ℕ}
    (hL : L ≤ 2 ^ 29) (hN : N_RO ≤ 2 ^ 128) (opened : Finset (Fin L)) :
    (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 ≤ 1 / (2 : ℝ) ^ 355 := by
  have hu : (Finset.univ \ opened).card ≤ 2 ^ 29 := by
    calc (Finset.univ \ opened).card ≤ (Finset.univ : Finset (Fin L)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = L := Finset.card_fin L
      _ ≤ 2 ^ 29 := hL
  have hnum : (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) ≤ (2 : ℝ) ^ 157 := by
    have : N_RO * (Finset.univ \ opened).card ≤ 2 ^ 128 * 2 ^ 29 := Nat.mul_le_mul hN hu
    have hpow : (2 : ℕ) ^ 128 * 2 ^ 29 = 2 ^ 157 := by rw [← pow_add]
    rw [hpow] at this
    exact_mod_cast this
  calc (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512
      ≤ (2 : ℝ) ^ 157 / (2 : ℝ) ^ 512 := div_le_div_of_nonneg_right hnum (by positivity)
    _ = 1 / (2 : ℝ) ^ 355 := by
        rw [show (2 : ℝ) ^ 512 = (2 : ℝ) ^ 157 * (2 : ℝ) ^ 355 by rw [← pow_add]]
        field_simp

set_option maxRecDepth 4000 in
private theorem m23_rho_zero_and_draw_bounds :
    (((Finset.univ.filter fun r : Fp5Model => r = 0).card : ℝ) / (Fintype.card Fp5Model : ℝ) =
      (1 : ℝ) / (Fintype.card Fp5Model : ℝ)) ∧
    (1 : ℝ) / (Fintype.card Fp5Model : ℝ) ≤ 1 / (2 : ℝ) ^ 319 ∧
    ((41 : ℕ) : ℝ) / (Fintype.card Fp5Model : ℝ) ≤ 1 / (2 : ℝ) ^ 314 := by
  have hfilt : (Finset.univ.filter fun r : Fp5Model => r = 0) = {0} := by
    ext r; simp
  have hEq : (((Finset.univ.filter fun r : Fp5Model => r = 0).card : ℝ) /
      (Fintype.card Fp5Model : ℝ)) = (1 : ℝ) / (Fintype.card Fp5Model : ℝ) := by
    rw [hfilt, Finset.card_singleton, Nat.cast_one]
  have hcard : (Fintype.card Fp5Model : ℝ) = (Goldilocks.order : ℝ) ^ 5 := by
    rw [Fp5Model.card_fp5Model, Nat.cast_pow]
  have hP : (0 : ℝ) < (Goldilocks.order : ℝ) ^ 5 := by
    rw [← hcard]; exact_mod_cast Fintype.card_pos
  have hbase : 39 * (2 : ℝ) ^ 63 ≤ 20 * (Goldilocks.order : ℝ) := by
    unfold Goldilocks.order; norm_num
  have hpow5 : (39 * (2 : ℝ) ^ 63) ^ 5 ≤ (20 * (Goldilocks.order : ℝ)) ^ 5 :=
    pow_le_pow_left₀ (by positivity) hbase 5
  have h315 : ((2 : ℝ) ^ 63) ^ 5 = (2 : ℝ) ^ 315 := by rw [← pow_mul]
  rw [mul_pow, mul_pow, h315] at hpow5
  refine ⟨hEq, ?_, ?_⟩
  · have hT : (0 : ℝ) < (2 : ℝ) ^ 319 := pow_pos (by norm_num : (0 : ℝ) < 2) 319
    rw [hcard, div_le_div_iff₀ hP hT, one_mul, one_mul]
    have h319 : (2 : ℝ) ^ 319 = 16 * (2 : ℝ) ^ 315 := by
      rw [show (319 : ℕ) = 4 + 315 by decide, pow_add]; norm_num
    rw [h319]
    have hT315 : (0 : ℝ) < (2 : ℝ) ^ 315 := pow_pos (by norm_num : (0 : ℝ) < 2) 315
    have hcoeff : (16 : ℝ) * (20 : ℝ) ^ 5 ≤ (39 : ℝ) ^ 5 := by norm_num
    have hmul := mul_le_mul_of_nonneg_right hcoeff (le_of_lt hT315)
    have h20 : (0 : ℝ) < (20 : ℝ) ^ 5 := by positivity
    have hcomb : (20 : ℝ) ^ 5 * (16 * (2 : ℝ) ^ 315) ≤ (20 : ℝ) ^ 5 * (Goldilocks.order : ℝ) ^ 5 := by
      have hring : (20 : ℝ) ^ 5 * (16 * (2 : ℝ) ^ 315) = 16 * (20 : ℝ) ^ 5 * (2 : ℝ) ^ 315 := by
        rw [← mul_assoc, mul_comm ((20 : ℝ) ^ 5) 16]
      rw [hring]; exact hmul.trans hpow5
    exact le_of_mul_le_mul_left hcomb h20
  · have hT : (0 : ℝ) < (2 : ℝ) ^ 314 := pow_pos (by norm_num : (0 : ℝ) < 2) 314
    rw [hcard, div_le_div_iff₀ hP hT, one_mul]
    have h315' : (2 : ℝ) ^ 315 = 2 * (2 : ℝ) ^ 314 := by
      rw [show (315 : ℕ) = 1 + 314 by decide, pow_add]; norm_num
    rw [h315'] at hpow5
    have hcoeff : ((41 : ℕ) : ℝ) * (20 : ℝ) ^ 5 ≤ (39 : ℝ) ^ 5 * 2 := by norm_num
    have hmul := mul_le_mul_of_nonneg_right hcoeff (le_of_lt hT)
    have h20 : (0 : ℝ) < (20 : ℝ) ^ 5 := by positivity
    have hcomb : (20 : ℝ) ^ 5 * (((41 : ℕ) : ℝ) * (2 : ℝ) ^ 314) ≤ (20 : ℝ) ^ 5 * (Goldilocks.order : ℝ) ^ 5 := by
      have hring1 : (20 : ℝ) ^ 5 * (((41 : ℕ) : ℝ) * (2 : ℝ) ^ 314) = ((41 : ℕ) : ℝ) * (20 : ℝ) ^ 5 * (2 : ℝ) ^ 314 := by
        rw [← mul_assoc, mul_comm ((20 : ℝ) ^ 5) ((41 : ℕ) : ℝ)]
      have hring2 : (39 : ℝ) ^ 5 * 2 * (2 : ℝ) ^ 314 = (39 : ℝ) ^ 5 * (2 * (2 : ℝ) ^ 314) := mul_assoc _ _ _
      rw [hring1]; exact hmul.trans (by rwa [hring2])
    exact le_of_mul_le_mul_left hcomb h20

/-- **Exact Option A (`m_4 = 23`) `Hop 4` ZOOK MSB Full-Protocol HVZK (Both `v7-J` & `CDHZ25`):**
Directly covers the ACTUAL executed `BoundVerifier` ZK parameters `hop4ProdWhirParams preset true`
(`m = 23`, `C = 20`, `q_0 = 65`, `q_0 * 2^3 + 1 = 521 ≤ 2^23`, `260` antipodal pairs, `L_0 = 2^29`,
`64 B` leaf salts, `R = 5`, `fln_ext = 9`):
- Exact `tvDist = 0` over base-field `GoldilocksField ↪ Fp5Model` + full-`2N` `g_ext` + arbitrary
  deterministic Round-`0..4` downstream view `round1ToR`,
- Exact zero antipodal-average leakage across all `260` Round-0 pairs,
- `Pr[ρ = 0] = 1 / |Fp^5| ≤ 1 / 2^319` and `41` `Fp^5`-draw union ceiling `41 / |Fp^5| ≤ 1 / 2^314`,
- Unopened `64 B`-salted Round-0 Merkle hiding `≤ 1 / 2^355` for `L_0 = 2^29` and `N_RO ≤ 2^128`! -/
theorem exec_whir_zk_hvzk_hop4_m23
    (preset : Ix.Cert.Whir.Hop4Preset)
    {RestView : Type*} [Fintype RestView]
    {N_RO : ℕ} {Row Digest : Type}
    [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
    (hN : N_RO ≤ 2 ^ 128)
    (fs : Fin 20 → Fin (2 ^ 23) → GoldilocksField)
    {xs : Fin 521 → GoldilocksField} (hxs : Function.Injective xs) (hnz : ∀ i : Fin 521, xs i ≠ 0)
    {xsHalf : Fin 260 → GoldilocksField} (hxsH : Function.Injective xsHalf)
    (hnzH : ∀ i : Fin 260, xsHalf i ≠ 0) (hanti : ∀ i j : Fin 260, xsHalf i ≠ -xsHalf j)
    (wTarget : Fin (2 * 2 ^ 23) → Fp5Model)
    (hwLo : ∀ j : Fin (2 * 2 ^ 23), 2 ^ 23 ≤ j.val → wTarget j = 0)
    (tW γ : Fp5Model)
    (htW : tW = ∑ c : Fin 20, γ ^ c.val *
      ∑ a : Fin (2 ^ 23), wTarget ⟨a.val, by omega⟩ * Fp5Model.embedHom (fs c a))
    {ρ : Fp5Model} (hρ : ρ ≠ 0)
    (round1ToR : (Fin (2 * 2 ^ 23) → Fp5Model) → RestView)
    (depth : ℕ)
    (rows : Fin (2 ^ (hop4ProdWhirParams preset true).zkExtParams.roundLeaves 0) → Row)
    (opened : Finset (Fin (2 ^ (hop4ProdWhirParams preset true).zkExtParams.roundLeaves 0)))
    (D : SaltedMerkleView (2 ^ (hop4ProdWhirParams preset true).zkExtParams.roundLeaves 0)
        Row Salt64 Digest opened →
      OracleComp (SaltedMerkleAns (2 ^ (hop4ProdWhirParams preset true).zkExtParams.roundLeaves 0)
        Row Salt64 Digest) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    let p := hop4ProdWhirParams preset true
    p.zkSaltBytes = 64 ∧
    p.shapeValid = true ∧
    p.queries.headD 0 * 2 ^ p.foldingFactor + 1 = 521 ∧
    521 ≤ 2 ^ p.logNumRows ∧
    (∀ (f r : (Fin 23 → Bool) → Fp5Model) (z : Fin 23 → Fp5Model),
      Multilinear.mleEval (msbBlindVec f r) (Fin.snoc z 0) = Multilinear.mleEval f z) ∧
    (∀ c : Fin 20,
      IsUniformPushforward (fun r : Fin (2 ^ 23) → GoldilocksField => fun i : Fin 260 =>
        ((msbBlindPoly (2 ^ 23) (polyOfFin (fs c)) r).eval (xsHalf i) +
          (msbBlindPoly (2 ^ 23) (polyOfFin (fs c)) r).eval (-xsHalf i)) * (2 : GoldilocksField)⁻¹)) ∧
    tvDist
      (realZkAlgebraicView Fp5Model.embedHom fs xs wTarget γ ρ round1ToR)
      (fullZkAlgebraicView Fp5Model.embedHom xs wTarget tW γ ρ round1ToR) = 0 ∧
    (((Finset.univ.filter fun r : Fp5Model => r = 0).card : ℝ) / (Fintype.card Fp5Model : ℝ) =
        (1 : ℝ) / (Fintype.card Fp5Model : ℝ) ∧
      (1 : ℝ) / (Fintype.card Fp5Model : ℝ) ≤ 1 / (2 : ℝ) ^ 319) ∧
    ((41 : ℕ) : ℝ) / (Fintype.card Fp5Model : ℝ) ≤ 1 / (2 : ℝ) ^ 314 ∧
    |realSaltedMerkleGame depth rows opened D -
      idealSaltedMerkleGame depth opened (fun i => rows i.1) D| ≤ 1 / (2 : ℝ) ^ 355 := by
  have hL : 2 ^ (hop4ProdWhirParams preset true).zkExtParams.roundLeaves 0 ≤ 2 ^ 29 := by
    cases preset <;> decide +kernel
  have hzk := whir_zk_baseField_full_2N_hvzk Fp5Model.embedHom fs (by decide : 521 ≤ 2 ^ 23)
    hxs hnz wTarget hwLo tW γ htW hρ round1ToR depth rows opened D hD
  have hmar := whir_zook_hvzk_advantage_256_margin_29 hL hN opened
  have h2nz : (2 : GoldilocksField) ≠ 0 := by decide
  have ⟨hEq, h319, h314⟩ := m23_rho_zero_and_draw_bounds
  refine ⟨by cases preset <;> rfl, by cases preset <;> decide +kernel,
    by cases preset <;> rfl, by cases preset <;> decide +kernel,
    fun f r z => msbBlindVec_mle_extPoint f r z,
    fun c => msb_antipodal_avg_uniform (polyOfFin (fs c)) (by decide : 2 * 260 ≤ 2 ^ 23)
      h2nz hxsH hnzH hanti,
    hzk.1, ⟨hEq, h319⟩, h314, ?_⟩
  have h2 := hzk.2
  rw [hzk.1, zero_add] at h2
  exact h2.trans hmar

/-- Direct re-export of `WhirExt5Sound`'s `m = 22` reference Hop-4 ZK HVZK theorems
(`exec_whir_zk_hvzk_hop4_v7J` & `exec_whir_zk_hvzk_hop4_cdhz25`: `tvDist = 0`,
`40 / |Fp^5| ≤ 1 / 2^314`, `1 / |Fp^5| ≤ 1 / 2^319`, `64 B`-salt Merkle hiding `≤ 1 / 2^356`). -/
abbrev hop4_m22_v7J_zk_hvzk_ref := @exec_whir_zk_hvzk_hop4_v7J
abbrev hop4_m22_cdhz25_zk_hvzk_ref := @exec_whir_zk_hvzk_hop4_cdhz25

/-- Direct re-export of `WhirExt5Sound`'s `m = 22` & `m = 24` Hop-4 QROM-128 theorems. -/
abbrev hop4_m22_v7J_zk_qrom128_ref := @exec_qrom_soundness_hop4_v7J_zk_128
abbrev hop4_m22_cdhz25_zk_qrom128_ref := @exec_qrom_soundness_hop4_cdhz25_zk_128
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
3. **Boundary 1 + Boundary 2A `safe256` End-to-End Composition (ZERO `NoLeafAlias`!):**
   For any QROM database `D` accepting `(cfg, hop4Params, vkC, clC, h3C, innerBody)` under
   `whirOracleOfDbFor 5 D`, any SSA DAG `dag` matching `(cfg.dagLen, cfg.innerDagDigest64)`,
   and any valid `hop3Cfg`, unconditionally yields ONE of:
   - **WHIR PQ QROM Forgery (`WhirForgeTransparentGen`),**
   - **Non-WHIR AIR/GKR/LogUp/Shift/DAG Bad Event (`BadWhirVerAirTransTranscript ∨ ¬ WhirVerDagPushOk`),** OR
   - **Chronological `WhirVerAir` execution (`Cryptix.CertiWHIR.Exec.TraceExtract.DagSatisfied dag tape.dagRegs ∧ runWhirVerFsm = some true`)**
     which (under `DirectHop3DagSpec`) unconditionally certifies via `WhirVerScheduleSound.prodDirect_schedule_sound`
     that `hop3VkDigest64 (hop3TierParams hdr.hop3Tier) vkC = h3C` AND either `ChStuckOnTape tape`
     OR concrete `Hop 3` `verifyBoundHop3TransparentForProgWith blake2bWhirOracle hop3Cfg ... = true`!
4. **Unified Hash-Only 128-Bit PQ QROM-Q1 Forgery Bound (`≤ ((Q + Nv) / 2^128)^2 < 1`):**
   Holds for the exact executed `hop4QromCtxForHeader hdr evalPointArr targetsArr` (covering BOTH
   Option A `m_4 = 23` AND Path I `m = 24` via `exec_qrom_soundness_hop4_{v7J,cdhz25}_m24_transparent_128`
   / `qrom_soundness_whir_gen_transparent_128`)! -/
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
    -- (3) Boundary 1 + Boundary 2A `safe256` end-to-end reduction (ZERO `NoLeafAlias`!)
    (∀ (D : WhirQromX → Option WhirQromY) (dag : Array DagEntry) (hop3Cfg : CoreProgramConfig),
      DagEntriesSsa dag →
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
        BadWhirVerAirTransTranscript dag W wit den0 chain ∨ ¬ WhirVerDagPushOk W dag) ∨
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
  obtain ⟨hge, hltCap, _, _, hpin, hcl, _, ⟨hlogN, hnumCols, _, hsalt⟩, hnoBr, hcfgVal, htrAcc, _⟩ := hg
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
  intro D dag hop3Cfg hSsa hDagLen hDagDig hQromAcc
  have hcast : ∀ (cfg : WhirVerConfig) (P : WhirParams) (R : Nat),
      P = ctx.p → R = ctx.numRounds →
      phaseTableWellFormed cfg.phaseTable →
      cfg.dagLen = dag.size →
      cfg.innerDagDigest64 = dagDigest64With blake2bWhirOracle dag →
      verifyBoundHop4TransparentForWhirVerWith (whirOracleOfDbFor R D) cfg P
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
          evalWhirVerBankedAirResidual (evalWhirVer16LogupLeaves cfg.phaseTable) P
          (Cryptix.CertiWHIR.Hop4Air.hop4PubIoBytesOpt
            (toCryptixDigest64 hdr.innerVkDigest64) (toCryptixDigest64 hdr.claimDigest64)
            (toCryptixDigest64 (deriveHop3VkDigest64 hdr.hop3Tier hdr.innerVkDigest64)) none)
          (hop4WhirVerSignedPubEntriesOpt cfg
            (toCryptixDigest64 hdr.innerVkDigest64) (toCryptixDigest64 hdr.claimDigest64)
            (toCryptixDigest64 (deriveHop3VkDigest64 hdr.hop3Tier hdr.innerVkDigest64)) none) outer)
        (den0 : GoldilocksExt5)
        (chain : GkrTransChain 0 (gkrLayerSchedule (P.logNumRows + 2)).toList
          #[] (wit.pubRat.mul den0) den0 wit.rLu wit.vNum wit.vDen),
        BadWhirVerAirTransTranscript dag W wit den0 chain ∨ ¬ WhirVerDagPushOk W dag) ∨
      (∃ (tape : FsmTape) (steps : Nat),
        Cryptix.CertiWHIR.Exec.TraceExtract.DagSatisfied dag tape.dagRegs ∧
        runWhirVerFsm cfg.phaseTable
          (hop4PubIoMap (toCryptixDigest64 hdr.innerVkDigest64) (toCryptixDigest64 hdr.claimDigest64)
            (toCryptixDigest64 (deriveHop3VkDigest64 hdr.hop3Tier hdr.innerVkDigest64)))
          cfg.memSize (steps + 1) tape = some true) := by
    rintro cfg _ _ rfl rfl hwf hdl hdd hqa
    rcases hop4_transparent_qrom_end_to_end_soundness hctxOk hm27 dag hwf hSsa hdl hdd hqa
      with hForge | hBad | hTrace
    · exact Or.inl hForge
    · exact Or.inr (Or.inl hBad)
    · rcases hTrace with ⟨T⟩
      obtain ⟨tape, steps, hdagSat, hrun⟩ := chron_whirVerAir_sound T
      exact Or.inr (Or.inr ⟨tape, steps, hdagSat, hrun⟩)
  rcases hcast (prodWhirVerConfigFor false (toCryptixHop3Tier hdr.hop3Tier) (toCryptixHop4Preset hdr.preset))
      (hop4WhirParamsForHeader hdr) 5 hctxP.symm hctxR.symm hphWf hDagLen hDagDig hQromAcc
    with hForge | hBad | ⟨tape, steps, hdagSat, hrun⟩
  · exact Or.inl hForge
  · exact Or.inr (Or.inl hBad)
  · exact Or.inr (Or.inr ⟨tape, steps, hdagSat, hrun, fun h3Val h3Dag =>
      prodDirect_schedule_sound (toCryptixHop3Tier hdr.hop3Tier) (toCryptixHop4Preset hdr.preset)
        h3Val h3Dag hrun⟩)

/-- **Direct QROM-Backend Transparent `Hop 4 → Hop 3` Composition Corollary
(`verifyBoundWhirEnvelopeV2With_qrom_transparent_implies_hop3`):**
Composes `BoundVerifier.verifyBoundWhirEnvelopeV2With (qromWhirVerHop4Backend D 5)` directly with
`TraceExtract.hop4_transparent_qrom_implies_verifyBoundHop3Transparent` AND
`WhirVerScheduleSound.prodDirect_hScheduleSound` (discharging `hScheduleSound` and `NoLeafAlias`
unconditionally for all 3 production `Hop3Tier` tables!). -/
theorem verifyBoundWhirEnvelopeV2With_qrom_transparent_implies_hop3
    {D : WhirQromX → Option WhirQromY}
    {expectedInnerVkDigest64 claimsBytes envelope : ByteArray}
    {res : VerifiedWhirV2Envelope}
    (hacc : verifyBoundWhirEnvelopeV2With (qromWhirVerHop4Backend D 5)
      expectedInnerVkDigest64 claimsBytes envelope true = .ok res)
    (hzkF : res.header.zk = false)
    (dag : Array DagEntry) (hop3Cfg : CoreProgramConfig)
    (hSsa : DagEntriesSsa dag)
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
      BadWhirVerAirTransTranscript dag W wit den0 chain ∨ ¬ WhirVerDagPushOk W dag) ∨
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
  have hphWf := all_prodWhirVerConfigs_phaseTableWellFormed false res.header.hop3Tier res.header.preset
  have hcast : ∀ (cfg : WhirVerConfig) (P : WhirParams) (R : Nat),
      P = ctx.p → R = ctx.numRounds →
      phaseTableWellFormed cfg.phaseTable →
      cfg.dagLen = dag.size →
      cfg.innerDagDigest64 = dagDigest64With blake2bWhirOracle dag →
      verifyBoundHop4TransparentForWhirVerWith (whirOracleOfDbFor R D) cfg P
        (toCryptixDigest64 res.header.innerVkDigest64)
        (toCryptixDigest64 res.header.claimDigest64)
        (toCryptixDigest64 res.hop3VkDigest64)
        (envelope.extract whirHeaderV2Len envelope.size) none = true →
      (∀ tape maxSteps,
        Cryptix.CertiWHIR.Exec.TraceExtract.DagSatisfied dag tape.dagRegs →
        runWhirVerFsm cfg.phaseTable
          (hop4PubIoMap (toCryptixDigest64 res.header.innerVkDigest64)
            (toCryptixDigest64 res.header.claimDigest64) (toCryptixDigest64 res.hop3VkDigest64))
          cfg.memSize maxSteps tape = some true →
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
          evalWhirVerBankedAirResidual (evalWhirVer16LogupLeaves cfg.phaseTable) ctx.p
          (Cryptix.CertiWHIR.Hop4Air.hop4PubIoBytesOpt (toCryptixDigest64 res.header.innerVkDigest64)
            (toCryptixDigest64 res.header.claimDigest64) (toCryptixDigest64 res.hop3VkDigest64) none)
          (hop4WhirVerSignedPubEntriesOpt cfg (toCryptixDigest64 res.header.innerVkDigest64)
            (toCryptixDigest64 res.header.claimDigest64) (toCryptixDigest64 res.hop3VkDigest64) none) outer)
        (den0 : GoldilocksExt5)
        (chain : GkrTransChain 0 (gkrLayerSchedule (ctx.p.logNumRows + 2)).toList
          #[] (wit.pubRat.mul den0) den0 wit.rLu wit.vNum wit.vDen),
        BadWhirVerAirTransTranscript dag W wit den0 chain ∨ ¬ WhirVerDagPushOk W dag) ∨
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
    rintro cfg _ _ rfl rfl hwf hdl hdd hqa hsch
    exact hop4_transparent_qrom_implies_verifyBoundHop3Transparent
      (H3 := blake2bWhirOracle)
      (hop3Params := hop3TierParams (toCryptixHop3Tier res.header.hop3Tier))
      (hop3Cfg := hop3Cfg) hctxOk hm27 dag hwf hSsa hdl hdd hqa hsch
  exact hcast (prodWhirVerConfigFor false (toCryptixHop3Tier res.header.hop3Tier) (toCryptixHop4Preset res.header.preset))
    (hop4WhirParamsForHeader res.header) 5 hctxP.symm hctxR.symm hphWf hCfgLen hCfgDig hver
    (fun tape maxSteps hdagSat hrun =>
      prodDirect_hScheduleSound (toCryptixHop3Tier res.header.hop3Tier)
        (toCryptixHop4Preset res.header.preset)
        (hNoStuck tape maxSteps hrun) h3CfgVal (hDagSpec tape maxSteps hdagSat hrun) hrun)

set_option maxRecDepth 2000 in
/-- **Headline Executed Hiding ZK (`F9 05`) Option D2 Bound Verifier Soundness Theorem
(`verifyBoundWhirEnvelopeV2Bytes_zk_sound`):**

From ANY accepting call to the shipped pure-Lean zero-FFI verifier
`BoundVerifier.verifyBoundWhirEnvelopeV2Bytes expectedInnerVkDigest64 claimsBytes envelope = .ok hdr`
with `hdr.zk = true`, proves:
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
3. **Boundary 1 + Boundary 2A `safe256` End-to-End Composition (ZERO `NoLeafAlias`!):**
   Covers BOTH direct (`viaM24Bridge = false` → `Hop 3` via `prodDirect_schedule_sound`) AND
   bridged (`viaM24Bridge = true` → `Hop 4a` `m = 24` via `prodBridged_schedule_sound`)!
4. **Unified Hash-Only 128-Bit PQ QROM-Q1 Forgery Bound (`≤ ((Q + Nv) / 2^128)^2 < 1`):**
   Holds for the exact executed Option A `m_4 = 23` ZK context `hop4QromCtxForHeader hdr evalPointArr targetsArr`! -/
theorem verifyBoundWhirEnvelopeV2Bytes_zk_sound
    {expectedInnerVkDigest64 claimsBytes envelope : ByteArray}
    {hdr : Ix.Cert.Whir.WhirEnvelopeHeaderV2}
    (hacc : verifyBoundWhirEnvelopeV2Bytes expectedInnerVkDigest64 claimsBytes envelope = .ok hdr)
    (hzkT : hdr.zk = true)
    {W_aux : Type*} [Fintype W_aux]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeZkGen (hop4QromCtxForHeader hdr evalPointArr targetsArr)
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
    -- (3) Boundary 1 + Boundary 2A `safe256` end-to-end reduction (direct & bridged, ZERO `NoLeafAlias`!)
    (∀ (D : WhirQromX → Option WhirQromY) (dag : Array DagEntry),
      DagEntriesSsa dag →
      cfg.dagLen = dag.size →
      cfg.innerDagDigest64 = dagDigest64With blake2bWhirOracle dag →
      verifyBoundHop4ZkForWhirVerWith (whirOracleOfDbFor 5 D) cfg hop4Params
        vkC clC h3C innerBody h4aC? = true →
      (∃ (whirBody : ByteArray) (outer : OuterAirZkResult) (maskT : GoldilocksExt5),
        verifyWhirZkWithWeightWith (whirOracleOfDbFor 5 D) hop4Params
          outer.zWhir outer.targetsExt (some outer.extraMask) whirBody = some (outer.root0, maskT) ∧
        ¬ ExistsValidWhirZkWithWeightOpening D hop4Params (ctx.rcAt 0)
          outer.zWhir outer.targetsExt outer.extraMask outer.root0) ∨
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
        BadWhirVerAirZkTranscript dag WExt gMask wit y0 vDen0 chain ∨
          ¬ WhirVerDagPushOk (lowerHalfTrace (by have := wit.hm; omega) WExt) dag) ∨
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
    -- (4) Unified hash-only 128-bit PQ QROM-Q1 forgery bound
    measProb
      (WhirForgeZkGen ctx
        (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))
      (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) ≤
      ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 ∧
    measProb
      (WhirForgeZkGen ctx
        (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))
      (runVerifierInQromGen ctx proofOf hAdvU hψ0 Q Nv) < (1 : ℝ) := by
  have hg := verifyBoundWhirEnvelopeV2Bytes_accept_guards hacc
  obtain ⟨hge, hltCap, _, _, hpin, hcl, _, ⟨hlogN, hnumCols, _, hsalt⟩, _, hcfgVal, _, hzkAcc⟩ := hg
  have hlt560 : envelope.size < whirMaxEnvelopeBytes := by
    rw [hzkT] at hltCap; exact hltCap
  have hparamsEq : hop4WhirParamsForHeader hdr = hop4ProdWhirParams hdr.preset true := by
    unfold hop4WhirParamsForHeader
    simp [hzkT]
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
  let ctx := hop4QromCtxForHeader hdr evalPointArr targetsArr
  have hctxOk : ctx.OK := hop4QromCtxForHeader_ok hdr evalPointArr targetsArr
  have hctxP : ctx.p = hop4WhirParamsForHeader hdr := hop4QromCtxForHeader_p hdr evalPointArr targetsArr
  have hctxR : ctx.numRounds = 5 := hop4QromCtxForHeader_numRounds hdr evalPointArr targetsArr
  have hctxM : ctx.p.mode = .zk := by
    rw [hop4QromCtxForHeader_mode hdr evalPointArr targetsArr, hzkT]; rfl
  have ⟨hm5, hm27⟩ := hop4QromCtxForHeader_logNumRows_bounds hdr evalPointArr targetsArr
  have hnonWhir : hop4ZkNonWhirError (hop4WhirParamsForHeader hdr).logNumRows <
      1 / ((2 : ℝ) ^ 128) ^ 2 := by
    rw [← hctxP]; exact hop4ZkNonWhirError_lt_two_neg_256 hm5 hm27
  have hqrom := qrom_soundness_whir_gen_zk_128 hctxOk hctxM hAdvU hψ0 hNv hN proofOf
  refine ⟨hge, hlt560, hlog23, hcols20, hsalt64, hpin, hcl, hcfgVal', hphWf, hzkAcc',
    hnonWhir, ?_, hqrom.1, hqrom.2⟩
  intro D dag hSsa hDagLen hDagDig hQromAcc
  let h4aC? := (if hdr.viaM24Bridge then
      some (deriveHop4aVkDigest64 hdr.preset hdr.innerVkDigest64
        (deriveHop3VkDigest64 hdr.hop3Tier hdr.innerVkDigest64))
    else none).map toCryptixDigest64
  have hcast : ∀ (cfg : WhirVerConfig) (P : WhirParams) (R : Nat),
      P = ctx.p → R = ctx.numRounds →
      phaseTableWellFormed cfg.phaseTable →
      cfg.dagLen = dag.size →
      cfg.innerDagDigest64 = dagDigest64With blake2bWhirOracle dag →
      verifyBoundHop4ZkForWhirVerWith (whirOracleOfDbFor R D) cfg P
        (toCryptixDigest64 hdr.innerVkDigest64)
        (toCryptixDigest64 hdr.claimDigest64)
        (toCryptixDigest64 (deriveHop3VkDigest64 hdr.hop3Tier hdr.innerVkDigest64))
        (envelope.extract whirHeaderV2Len envelope.size) h4aC? = true →
      (∃ (whirBody : ByteArray) (outer : OuterAirZkResult) (maskT : GoldilocksExt5),
        verifyWhirZkWithWeightWith (whirOracleOfDbFor R D) P
          outer.zWhir outer.targetsExt (some outer.extraMask) whirBody = some (outer.root0, maskT) ∧
        ¬ ExistsValidWhirZkWithWeightOpening D P (ctx.rcAt 0)
          outer.zWhir outer.targetsExt outer.extraMask outer.root0) ∨
      (∃ (outer : OuterAirZkResult)
        (WExt : Fin (2 ^ (P.logNumRows - 1)) → MacroRow Goldilocks)
        (gMask : Nat → Fp5Model)
        (wit : AirSectionZkWitness (whirOracleOfDbFor R D)
          evalWhirVerBankedAirResidual (evalWhirVer16LogupLeaves cfg.phaseTable) P
          (Hop4ZkMaskLayout.build P.logNumRows)
          (Cryptix.CertiWHIR.Hop4Air.hop4PubIoBytesOpt
            (toCryptixDigest64 hdr.innerVkDigest64) (toCryptixDigest64 hdr.claimDigest64)
            (toCryptixDigest64 (deriveHop3VkDigest64 hdr.hop3Tier hdr.innerVkDigest64)) h4aC?)
          (hop4WhirVerSignedPubEntriesOpt cfg
            (toCryptixDigest64 hdr.innerVkDigest64) (toCryptixDigest64 hdr.claimDigest64)
            (toCryptixDigest64 (deriveHop3VkDigest64 hdr.hop3Tier hdr.innerVkDigest64)) h4aC?) outer)
        (y0 vDen0 : GoldilocksExt5)
        (chain : GkrZkChain 0 0 (gkrLayerSchedule (P.logNumRows + 2)).toList wit.gkrRecords.toList
          #[] y0 (wit.pubRat.mul vDen0) vDen0 wit.rLu wit.yFinal wit.vNum wit.vDen),
        BadWhirVerAirZkTranscript dag WExt gMask wit y0 vDen0 chain ∨
          ¬ WhirVerDagPushOk (lowerHalfTrace (by have := wit.hm; omega) WExt) dag) ∨
      (∃ (tape : FsmTape) (steps : Nat),
        Cryptix.CertiWHIR.Exec.TraceExtract.DagSatisfied dag tape.dagRegs ∧
        runWhirVerFsm cfg.phaseTable
          (hop4PubIoMapOpt (toCryptixDigest64 hdr.innerVkDigest64) (toCryptixDigest64 hdr.claimDigest64)
            (toCryptixDigest64 (deriveHop3VkDigest64 hdr.hop3Tier hdr.innerVkDigest64)) h4aC?)
          cfg.memSize (steps + 1) tape = some true) := by
    rintro cfg _ _ rfl rfl hwf hdl hdd hqa
    rcases hop4_zk_qrom_end_to_end_soundness hctxOk hm27 dag hwf hSsa hdl hdd hqa
      with hForge | hBad | hTrace
    · exact Or.inl hForge
    · exact Or.inr (Or.inl hBad)
    · rcases hTrace with ⟨T⟩
      obtain ⟨tape, steps, hdagSat, hrun⟩ := chron_whirVerAir_sound T
      exact Or.inr (Or.inr ⟨tape, steps, hdagSat, hrun⟩)
  rcases hcast (prodWhirVerConfigFor hdr.viaM24Bridge (toCryptixHop3Tier hdr.hop3Tier) (toCryptixHop4Preset hdr.preset))
      (hop4WhirParamsForHeader hdr) 5 hctxP.symm hctxR.symm hphWf hDagLen hDagDig hQromAcc
    with hForge | hBad | ⟨tape, steps, hdagSat, hrun⟩
  · exact Or.inl hForge
  · exact Or.inr (Or.inl hBad)
  · right; right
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

/-- **Headline Executed Hiding ZK (`F9 05`) HVZK Theorem (`verifyBoundWhirEnvelopeV2Bytes_zk_hvzk`):**
Pairs an accepted `F9 05` ZK call `verifyBoundWhirEnvelopeV2Bytes ... = .ok hdr` directly with
full-view base-field + full-`2N` HVZK on the ACTUAL executed Option A `m_4 = 23` parameters
(`tvDist = 0`, zero antipodal-average leakage across `260` pairs, `1 / |Fp^5| ≤ 1 / 2^319`,
`41 / |Fp^5| ≤ 1 / 2^314`, `64 B`-salt Merkle hiding `≤ 1 / 2^355`)! -/
theorem verifyBoundWhirEnvelopeV2Bytes_zk_hvzk
    {expectedInnerVkDigest64 claimsBytes envelope : ByteArray}
    {hdr : Ix.Cert.Whir.WhirEnvelopeHeaderV2}
    (hacc : verifyBoundWhirEnvelopeV2Bytes expectedInnerVkDigest64 claimsBytes envelope = .ok hdr)
    (hzkT : hdr.zk = true)
    {RestView : Type*} [Fintype RestView]
    {N_RO : ℕ} {Row Digest : Type}
    [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
    (hN : N_RO ≤ 2 ^ 128)
    (fs : Fin 20 → Fin (2 ^ 23) → GoldilocksField)
    {xs : Fin 521 → GoldilocksField} (hxs : Function.Injective xs) (hnz : ∀ i : Fin 521, xs i ≠ 0)
    {xsHalf : Fin 260 → GoldilocksField} (hxsH : Function.Injective xsHalf)
    (hnzH : ∀ i : Fin 260, xsHalf i ≠ 0) (hanti : ∀ i j : Fin 260, xsHalf i ≠ -xsHalf j)
    (wTarget : Fin (2 * 2 ^ 23) → Fp5Model)
    (hwLo : ∀ j : Fin (2 * 2 ^ 23), 2 ^ 23 ≤ j.val → wTarget j = 0)
    (tW γ : Fp5Model)
    (htW : tW = ∑ c : Fin 20, γ ^ c.val *
      ∑ a : Fin (2 ^ 23), wTarget ⟨a.val, by omega⟩ * Fp5Model.embedHom (fs c a))
    {ρ : Fp5Model} (hρ : ρ ≠ 0)
    (round1ToR : (Fin (2 * 2 ^ 23) → Fp5Model) → RestView)
    (depth : ℕ)
    (rows : Fin (2 ^ (hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0) → Row)
    (opened : Finset (Fin (2 ^ (hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0)))
    (D : SaltedMerkleView (2 ^ (hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0)
        Row Salt64 Digest opened →
      OracleComp (SaltedMerkleAns (2 ^ (hop4ProdWhirParams hdr.preset true).zkExtParams.roundLeaves 0)
        Row Salt64 Digest) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    envelope.size < whirMaxEnvelopeBytes ∧
    hdr.saltBytes = 64 ∧
    hop4WhirParamsForHeader hdr = hop4ProdWhirParams hdr.preset true ∧
    tvDist
      (realZkAlgebraicView Fp5Model.embedHom fs xs wTarget γ ρ round1ToR)
      (fullZkAlgebraicView Fp5Model.embedHom xs wTarget tW γ ρ round1ToR) = 0 ∧
    (1 : ℝ) / (Fintype.card Fp5Model : ℝ) ≤ 1 / (2 : ℝ) ^ 319 ∧
    ((41 : ℕ) : ℝ) / (Fintype.card Fp5Model : ℝ) ≤ 1 / (2 : ℝ) ^ 314 ∧
    |realSaltedMerkleGame depth rows opened D -
      idealSaltedMerkleGame depth opened (fun i => rows i.1) D| ≤ 1 / (2 : ℝ) ^ 355 := by
  have hg := verifyBoundWhirEnvelopeV2Bytes_accept_guards hacc
  obtain ⟨_, hltCap, _, _, _, _, _, ⟨_, _, _, hsalt⟩, _, _, _, _⟩ := hg
  have hlt560 : envelope.size < whirMaxEnvelopeBytes := by rw [hzkT] at hltCap; exact hltCap
  have hparamsEq : hop4WhirParamsForHeader hdr = hop4ProdWhirParams hdr.preset true := by
    unfold hop4WhirParamsForHeader; simp [hzkT]
  have hsalt64 : hdr.saltBytes = 64 := by
    have h64 : hdr.saltBytes.toNat = 64 := by
      rw [hsalt, hparamsEq]; cases hdr.preset <;> rfl
    exact UInt8.toNat_inj.mp h64
  have hhv := exec_whir_zk_hvzk_hop4_m23 hdr.preset hN fs hxs hnz hxsH hnzH hanti
    wTarget hwLo tW γ htW hρ round1ToR depth rows opened D hD
  exact ⟨hlt560, hsalt64, hparamsEq, hhv.2.2.2.2.2.2.1, hhv.2.2.2.2.2.2.2.1.2,
    hhv.2.2.2.2.2.2.2.2.1, hhv.2.2.2.2.2.2.2.2.2⟩

/-- **Direct QROM-Backend 2-Hop Bridged ZK (`Hop 4b ZK → Hop 4a m=24 Trans → Hop 3`) Composition Corollary
(`verifyBoundWhirEnvelopeV2With_qrom_bridge_zk_implies_hop3`):**
Composes `BoundVerifier.verifyBoundWhirEnvelopeV2With (qromWhirVerHop4Backend D 5)` (`viaM24Bridge = true`)
directly with `TraceExtract.hop4_bridge_zk_qrom_implies_verifyTransparentMulti` AND
`WhirVerScheduleSound.prodBridged_h4bSound` + `prodDirect_hScheduleSound` (discharging BOTH `h4bSound`
and `h4aSound` AND `NoLeafAlias` across all 6 bridged production schedules!). -/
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
    (∃ (whirBody : ByteArray) (outer : OuterAirZkResult) (maskT : GoldilocksExt5),
      verifyWhirZkWithWeightWith (whirOracleOfDbFor 5 D) ctx4b.p
        outer.zWhir outer.targetsExt (some outer.extraMask) whirBody = some (outer.root0, maskT) ∧
      ¬ ExistsValidWhirZkWithWeightOpening D ctx4b.p (ctx4b.rcAt 0)
        outer.zWhir outer.targetsExt outer.extraMask outer.root0) ∨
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
      BadWhirVerAirZkTranscript dag4b WExt gMask wit y0 vDen0 chain ∨
        ¬ WhirVerDagPushOk (lowerHalfTrace (by have := wit.hm; omega) WExt) dag4b) ∨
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
  have hphWf := all_prodWhirVerConfigs_phaseTableWellFormed true res.header.hop3Tier res.header.preset
  have hAcc' : verifyBoundHop4ZkForWhirVerWith (whirOracleOfDbFor ctx4b.numRounds D)
      (prodWhirVerConfigFor true (toCryptixHop3Tier res.header.hop3Tier) (toCryptixHop4Preset res.header.preset))
      ctx4b.p
      (toCryptixDigest64 res.header.innerVkDigest64)
      (toCryptixDigest64 res.header.claimDigest64)
      (toCryptixDigest64 res.hop3VkDigest64)
      (envelope.extract whirHeaderV2Len envelope.size)
      (some (toCryptixDigest64 (deriveHop4aVkDigest64 res.header.preset
        res.header.innerVkDigest64 res.hop3VkDigest64))) = true := by
    rwa [hctxR, hctxP]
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
  have hcast : ∀ (cfg4b : WhirVerConfig) (P : WhirParams) (R : Nat),
      P = ctx4b.p → R = ctx4b.numRounds →
      phaseTableWellFormed cfg4b.phaseTable →
      cfg4b.dagLen = dag4b.size →
      cfg4b.innerDagDigest64 = dagDigest64With blake2bWhirOracle dag4b →
      verifyBoundHop4ZkForWhirVerWith (whirOracleOfDbFor R D) cfg4b P
        (toCryptixDigest64 res.header.innerVkDigest64)
        (toCryptixDigest64 res.header.claimDigest64)
        (toCryptixDigest64 res.hop3VkDigest64)
        (envelope.extract whirHeaderV2Len envelope.size)
        (some (toCryptixDigest64 (deriveHop4aVkDigest64 res.header.preset
          res.header.innerVkDigest64 res.hop3VkDigest64))) = true →
      (∀ tape maxSteps,
        Cryptix.CertiWHIR.Exec.TraceExtract.DagSatisfied dag4b tape.dagRegs →
        runWhirVerFsm cfg4b.phaseTable
          (hop4PubIoMapOpt (toCryptixDigest64 res.header.innerVkDigest64)
            (toCryptixDigest64 res.header.claimDigest64) (toCryptixDigest64 res.hop3VkDigest64)
            (some (toCryptixDigest64 (deriveHop4aVkDigest64 res.header.preset
              res.header.innerVkDigest64 res.hop3VkDigest64))))
          cfg4b.memSize maxSteps tape = some true →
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
            (toCryptixDigest64 res.hop3VkDigest64) hop4aEnv = true) →
      (∃ (whirBody : ByteArray) (outer : OuterAirZkResult) (maskT : GoldilocksExt5),
        verifyWhirZkWithWeightWith (whirOracleOfDbFor R D) ctx4b.p
          outer.zWhir outer.targetsExt (some outer.extraMask) whirBody = some (outer.root0, maskT) ∧
        ¬ ExistsValidWhirZkWithWeightOpening D ctx4b.p (ctx4b.rcAt 0)
          outer.zWhir outer.targetsExt outer.extraMask outer.root0) ∨
      (∃ (outer : OuterAirZkResult)
        (WExt : Fin (2 ^ (ctx4b.p.logNumRows - 1)) → MacroRow Goldilocks)
        (gMask : Nat → Fp5Model)
        (wit : AirSectionZkWitness (whirOracleOfDbFor R D)
          evalWhirVerBankedAirResidual (evalWhirVer16LogupLeaves cfg4b.phaseTable) ctx4b.p
          (Hop4ZkMaskLayout.build ctx4b.p.logNumRows)
          (Cryptix.CertiWHIR.Hop4Air.hop4PubIoBytesOpt (toCryptixDigest64 res.header.innerVkDigest64)
            (toCryptixDigest64 res.header.claimDigest64) (toCryptixDigest64 res.hop3VkDigest64)
            (some (toCryptixDigest64 (deriveHop4aVkDigest64 res.header.preset
              res.header.innerVkDigest64 res.hop3VkDigest64))))
          (hop4WhirVerSignedPubEntriesOpt cfg4b (toCryptixDigest64 res.header.innerVkDigest64)
            (toCryptixDigest64 res.header.claimDigest64) (toCryptixDigest64 res.hop3VkDigest64)
            (some (toCryptixDigest64 (deriveHop4aVkDigest64 res.header.preset
              res.header.innerVkDigest64 res.hop3VkDigest64)))) outer)
        (y0 vDen0 : GoldilocksExt5)
        (chain : GkrZkChain 0 0 (gkrLayerSchedule (ctx4b.p.logNumRows + 2)).toList wit.gkrRecords.toList
          #[] y0 (wit.pubRat.mul vDen0) vDen0 wit.rLu wit.yFinal wit.vNum wit.vDen),
        BadWhirVerAirZkTranscript dag4b WExt gMask wit y0 vDen0 chain ∨
          ¬ WhirVerDagPushOk (lowerHalfTrace (by have := wit.hm; omega) WExt) dag4b) ∨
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
    rintro cfg4b _ _ rfl rfl hwf hdl hdd hqa h4bS
    exact hop4_bridge_zk_qrom_implies_verifyTransparentMulti
      (preset := toCryptixHop4Preset res.header.preset)
      (hop3Params := hop3TierParams (toCryptixHop3Tier res.header.hop3Tier))
      (hop3Cfg := hop3Cfg) hctxOk hm27 hwf hSsa4b hdl hdd hqa h4bS h4aSound
  exact hcast (prodWhirVerConfigFor true (toCryptixHop3Tier res.header.hop3Tier) (toCryptixHop4Preset res.header.preset))
    (hop4WhirParamsForHeader res.header) 5 hctxP.symm hctxR.symm hphWf hCfgLen4b hCfgDig4b hver h4bSound

/-! ## 5. Strict Axiom Audit Fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

/-- info: 'Ix.Cert.Whir.BoundVerifierSound.all_prodWhirVerConfigs_phaseTableWellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.BoundVerifierSound.all_prodWhirVerConfigs_phaseTableWellFormed

/-- info: 'Ix.Cert.Whir.BoundVerifierSound.all_prodWhirVerConfigs_safe256_schedule_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.BoundVerifierSound.all_prodWhirVerConfigs_safe256_schedule_sound

/-- info: 'Ix.Cert.Whir.BoundVerifierSound.hop4QromCtxForHeader_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.BoundVerifierSound.hop4QromCtxForHeader_ok

/-- info: 'Ix.Cert.Whir.BoundVerifierSound.exec_whir_zk_hvzk_hop4_m23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.BoundVerifierSound.exec_whir_zk_hvzk_hop4_m23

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

/-- info: 'Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2With_qrom_bridge_zk_implies_hop3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2With_qrom_bridge_zk_implies_hop3

end Ix.Cert.Whir.BoundVerifierSound
