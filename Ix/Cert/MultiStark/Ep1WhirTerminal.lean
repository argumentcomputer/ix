import Ix.Cert.MultiStark.Ep1ProfileSpec
import Ix.Cert.Whir.BoundVerifierSound
import Cryptix.CertiWHIR.VerifyZk
import Cryptix.CertiWHIR.Prover
import CryptixProofs.CertiWHIR.P3.WhirExt5Sound

/-! # Standalone `m=20` PCS & Bound Option D2 (`m=23`/`m=24`) WHIR Terminal Bridges (`Ix.Cert.MultiStark.Ep1WhirTerminal`)

Provides TWO clearly separated layers of `Cryptix.CertiWHIR` terminal verification & soundness:

1. **Standalone `m=20` PCS Entry Points (`verifyEp1WhirZkTerminal`, `verifyEp1WhirTransparentTerminal`) — NOT shipped Option D2 `v2`:**
   Directly invoke `Cryptix.CertiWHIR.VerifyZk.verifyZkMulti` / `verifyTransparentMulti` on standalone
   `m=20` PCS proofs (`[0xF9, 0x05, 0x00, 0x06]` / `[0xF9, 0x04, 0x00, 0x06]`, `v7JParams .zk` `479 KiB` /
   `cdhz25Params .zk` `489 KiB`, strictly `< 512,000 B` / `< 500 KiB`). These standalone PCS entry points
   do NOT verify the `141`-byte Option D2 `v2` envelope header (`WhirEnvelopeHeaderV2`), Option 1A pinned
   inner VK, claim digest binding, or outer `WhirVerAir` recursion; they cover the standalone `m=20` PCS layer
   and `P0-1.1` / `P0-1.2` / `P1-1.A` / `P1-1.B` regression witnesses (`CryptixProofs.CertiWHIR.P3.WhirExt5Sound`).
2. **Shipped Production Bound Option D2 `WHIR-in-WHIR` `v2` (`m=23`/`m=24`, `F9 04`/`F9 05`) Corollaries (Section 5):**
   For the shipped production bound Option D2 `v2` verifier (`Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes`
   over `Ix.Cert.Whir.EnvelopeV2` and `Cryptix.CertiWHIR.Hop4Air`, enforcing `< 512,000 B` for Transparent `F9 04`
   and `< 560,000 B` / `< 550 KiB` at Option A `m_4 = 23` for ZOOK MSB ZK `F9 05`), Section 5 re-exports the
   executed end-to-end soundness, `safe256` 9-config schedule & `checkDagPushSafe` soundness (ZERO `¬ WhirVerDagPushOk`),
   Boundary 1 + Boundary 2A `Hop 4 → Hop 3` composition, live `F9 05` `verifyWhirZkWithWeightWith` Option A `m=23`
   128-bit PQ QROM-Q1 forgery bounds, `hwLo`-free shipped unindexed-leaf (`UnindexedSaltedAns`) HVZK theorems, and
   `Hop 2.5` inner-claim digest binding directly from `Ix.Cert.Whir.BoundVerifierSound` and `WhirExt5Sound`.

1. **Standalone `m=20` PCS Verifier Entry Points (`verifyEp1WhirZkTerminal`, `verifyEp1WhirTransparentTerminal`):**
   Enforces exact `Ix 0.6.0` framing (`[0xF9, 0x05, 0x00, 0x06]` / `[0xF9, 0x04, 0x00, 0x06]`),
   strict `< 512,000 B` (`< 500 KiB`) standalone `m=20` PCS ceiling, `P0-1.1` strict ZOOK Fiat-Shamir
   order (`maskTarget` observed under `.whirSumcheck` before `zookRho` & `batchGamma`), `P0-1.2`
   unconditional MSB blinding (`p.zkExtParams`, `evalPoint.push 0`), and `64 B` leaf salts.
2. **End-to-End 128-bit PQ Unified QROM-Q1 Soundness, Constructive Non-Vacuity & Full-Protocol HVZK Bridges:**
   - `ep1WhirTerminal_oracle_hits_db`, `ep1WhirTerminal_v7J_transparent_nonvacuous`, &
     `ep1WhirTerminal_v7J_transparent_round1_to_term_nonvacuous` (`P0-1` unified hash-only oracle DB
     alignment + concrete collision-free non-vacuity witnesses via `whirForgeTransparent_nonvacuous`
     and `whir_exec_forge_transparent_round1_to_term_nonvacuous` at locked `v7JParams .transparent`)
   - `ep1WhirTerminal_v7J_zk_qrom_soundness_128` (`v7JParams .zk`, `[84, 61, 49, 41]`, `479 KiB`)
   - `ep1WhirTerminal_cdhz25_zk_qrom_soundness_128` (`cdhz25Params .zk`, `[86, 63, 50, 41]`, `489 KiB`)
   - `ep1WhirTerminal_v7J_transparent_qrom_soundness_128` (`v7JParams .transparent`, `[100, 70, 54, 44]`)
   - `ep1WhirTerminal_cdhz25_transparent_qrom_soundness_128` (`cdhz25Params .transparent`, `[106, 73, 56, 46]`)
   - `ep1WhirTerminal_v7J_zk_hvzk` & `ep1WhirTerminal_cdhz25_zk_hvzk` (`P1-1.B` base-field
     `GoldilocksField ↪ Fp5Model` + full-`2N` `g_ext` + arbitrary Round-`0..R` view with `tvDist = 0`,
     zero antipodal-average leakage, and `≤ 1 / 2^359` salted Merkle hiding!)
   - `ep1WhirTerminal_p011_forgery_soundness` (`P0-1.1` regression theorem)
   - `ep1WhirTerminal_p11a_rejects_short_seed` (`P1-1.A` explicit `zkSeed.size ≥ 32` fail-closed theorem)
3. **Executable Test Fixtures on Real Pure-Lean `Cryptix.CertiWHIR.Prover.proveZkMultiChecked` Proofs:**
   Exercised in `Tests.Ix.FormalProdGuards` (`formal-package-tests ix-formal-prod-guards`),
   verifying real small-domain ZOOK MSB proof acceptance (with explicit `32 B` `zkSeed`) AND
   fail-closed rejection of empty/short `zkSeed` (`< 32 B`), bad mode (`0x04`), bad version
   (`[0x01, 0x00]`), trailing byte, truncation, oversized proof, bit flips in
   `root_0`/`maskTarget`/leaf-salt, AND an explicit `P0-1.1` adaptive `maskTarget` forgery!

Zero `sorry`, zero `native_decide`, zero `bv_decide`, axioms strictly `⊆ [propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.Ep1WhirTerminal

open Polynomial Finset
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.Qrom Cryptix.CertiFRI.Zk
open Cryptix.CertiWHIR Cryptix.CertiWHIR.Exec.Refines Cryptix.CertiWHIR.Multilinear
open Cryptix.CertiWHIR.Sumcheck Cryptix.CertiWHIR.WhirMCA Cryptix.CertiWHIR.WhirRbr
open Cryptix.CertiWHIR.WhirZk Cryptix.CertiWHIR.Qrom Cryptix.CertiWHIR.P3.WhirExt5Sound

/-! ## 1. Locked Standalone `m=20` PCS `CertiWHIR` Terminal Presets -/

/-- Locked 128-bit PQ standalone `m=20` `Cryptix.CertiWHIR` PCS parameter families (`< 512,000 B`;
production bound Option D2 `m=23` envelopes enforce `< 512,000 B` Trans `F9 04` / `< 560,000 B` ZK `F9 05`). -/
inductive WhirTerminalPreset where
  /-- `v7-J` (`[84, 61, 49, 41]` standalone `m=20` PCS ZK = `479 KiB`, `[100, 70, 54, 44]` transparent = `425 KiB`). -/
  | v7J
  /-- `CDHZ25` (`[86, 63, 50, 41]` standalone `m=20` PCS ZK = `489 KiB`, `[106, 73, 56, 46]` transparent). -/
  | cdhz25
  deriving BEq, DecidableEq, Repr, Inhabited

namespace WhirTerminalPreset

/-- Hiding `v7-whir-128-zk` (`[0xF9, 0x05, 0x00, 0x06]`) parameters (`b0 = 6`, `64 B` leaf salt). -/
@[reducible] def zkParams : WhirTerminalPreset → WhirParams
  | .v7J    => v7JParams .zk
  | .cdhz25 => cdhz25Params .zk

/-- Transparent `v7-whir-128` (`[0xF9, 0x04, 0x00, 0x06]`) parameters (`b0 = 5`). -/
@[reducible] def transparentParams : WhirTerminalPreset → WhirParams
  | .v7J    => v7JParams .transparent
  | .cdhz25 => cdhz25Params .transparent

/-- Pure-`Nat` dyadic Johnson certificate (`(3/4) / 2^261`) for hiding ZK mode. -/
def zkCert : WhirTerminalPreset → WhirParamCert
  | .v7J    => v7JCert .zk
  | .cdhz25 => cdhz25Cert .zk

/-- Pure-`Nat` dyadic Johnson certificate (`(3/4) / 2^261`) for transparent mode. -/
def transparentCert : WhirTerminalPreset → WhirParamCert
  | .v7J    => v7JCert .transparent
  | .cdhz25 => cdhz25Cert .transparent

/-- Expected terminal ZOOK MSB proof size in KiB (`479 KiB` for `v7J`, `489 KiB` for `cdhz25`). -/
def expectedZkProofKiB : WhirTerminalPreset → Nat
  | .v7J    => ep1WhirV7JZkProofKiB
  | .cdhz25 => ep1WhirCdhz25ZkProofKiB

theorem zkCert_ok : ∀ pre : WhirTerminalPreset, pre.zkCert.checkOK = true
  | .v7J    => v7JCert_zk_ok
  | .cdhz25 => cdhz25Cert_zk_ok

theorem transparentCert_ok : ∀ pre : WhirTerminalPreset, pre.transparentCert.checkOK = true
  | .v7J    => v7JCert_transparent_ok
  | .cdhz25 => cdhz25Cert_transparent_ok

theorem expectedZkProofKiB_lt_500 :
    ∀ pre : WhirTerminalPreset, pre.expectedZkProofKiB < ep1WhirMaxProofKiB
  | .v7J    => by decide
  | .cdhz25 => by decide

end WhirTerminalPreset

/-! ## 2. Executable Standalone `m=20` PCS WHIR Terminal Verifiers (Not Shipped Option D2 `v2`) -/

/-- Generic size-capped standalone `m=20` PCS hiding `v7-whir-128-zk` (`[0xF9, 0x05, 0x00, 0x06]`)
verifier wrapping `Cryptix.CertiWHIR.verifyZkMulti` (standalone PCS only — NOT the shipped bound
Option D2 `v2` verifier `Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes`). Enforces
`proof.size ≤ maxBytes` (strict `< 500 KiB` at `maxBytes = ep1WhirMaxProofBytes`) before invoking `verifyZkMulti`. -/
def verifyEp1WhirZkWithParams (p : WhirParams) (maxBytes : Nat)
    (evalPoint targets : Array GoldilocksExt5) (proof : ByteArray) : Bool :=
  decide (proof.size ≤ maxBytes) &&
    Cryptix.CertiWHIR.verifyZkMulti p evalPoint targets proof

/-- **Standalone `m=20` PCS hiding ZOOK MSB verifier** (`[0xF9, 0x05, 0x00, 0x06]`) — covers
standalone `m=20` PCS only, **NOT** the shipped bound Option D2 `v2` (`m=23`, `F9 05`) verifier
(`Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes`, covered by `ep1WhirOptionD2_zk_sound`
and `ep1WhirOptionD2_zk_hvzk` in Section 5 below). Runs `Cryptix.CertiWHIR.verifyZkMulti` at
`preset.zkParams` (`v7JParams .zk` `479 KiB` or `cdhz25Params .zk` `489 KiB`) with the `≤ 512,000 B`
(`500 KiB`) standalone PCS cap. -/
def verifyEp1WhirZkTerminal (preset : WhirTerminalPreset)
    (evalPoint targets : Array GoldilocksExt5) (proof : ByteArray) : Bool :=
  verifyEp1WhirZkWithParams preset.zkParams ep1WhirMaxProofBytes evalPoint targets proof

/-- **Standalone `m=20` PCS transparent WHIR verifier** (`[0xF9, 0x04, 0x00, 0x06]`) — covers
standalone `m=20` PCS only, **NOT** the shipped bound Option D2 `v2` (`m=23`/`m=24`, `F9 04`) verifier
(`Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes`, covered by `ep1WhirOptionD2_transparent_sound`
in Section 5 below). Runs `Cryptix.CertiWHIR.verifyTransparentMulti` at `preset.transparentParams`
(`425 KiB`) with the `≤ 512,000 B` (`500 KiB`) standalone PCS cap. -/
def verifyEp1WhirTransparentTerminal (preset : WhirTerminalPreset)
    (evalPoint targets : Array GoldilocksExt5) (proof : ByteArray) : Bool :=
  decide (proof.size ≤ ep1WhirMaxProofBytes) &&
    Cryptix.CertiWHIR.verifyTransparentMulti preset.transparentParams evalPoint targets proof

/-! ## 3. Guard, Negative-Control, QROM-Q1 Soundness, and Full-View HVZK Theorems -/

/-- Every locked standalone `m=20` WHIR ZK PCS preset clears its dyadic Johnson `2^-261` certificate,
stays strictly `< 512,000 B` (`< 500 KiB`), uses `[0xF9, 0x05, 0x00, 0x06]`, `64 B` leaf salts,
and MSB-blinded `b0 = 6`. (Full bound Option D2 `m=23` `F9 05` envelopes are `< 560,000 B` / `< 550 KiB`.) -/
theorem ep1WhirTerminal_presets_under_500KiB :
    (WhirTerminalPreset.v7J.zkCert.checkOK = true ∧
     WhirTerminalPreset.v7J.zkParams.queries = [84, 61, 49, 41] ∧
     WhirTerminalPreset.v7J.expectedZkProofKiB = 479 ∧
     WhirTerminalPreset.v7J.expectedZkProofKiB < ep1WhirMaxProofKiB) ∧
    (WhirTerminalPreset.cdhz25.zkCert.checkOK = true ∧
     WhirTerminalPreset.cdhz25.zkParams.queries = [86, 63, 50, 41] ∧
     WhirTerminalPreset.cdhz25.expectedZkProofKiB = 489 ∧
     WhirTerminalPreset.cdhz25.expectedZkProofKiB < ep1WhirMaxProofKiB) ∧
    (Ep1ProfileSpec.ofProfile .zkWhir).meets128BitPq = true :=
  ⟨⟨v7JCert_zk_ok, rfl, rfl, by decide⟩,
   ⟨cdhz25Cert_zk_ok, rfl, rfl, by decide⟩,
   Ep1ProfileSpec.ep1Profile_all_meet_128pq .zkWhir⟩

/-- Accepting `verifyEp1WhirZkTerminal` enforces:
1. proof size `≤ 500 KiB` (`ep1WhirMaxProofBytes`),
2. exact `[0xF9, 0x05, 0x00, 0x06]` header, `64 B` leaf salts, `shapeValid = true`,
3. `P0-1.1` strict ZOOK FS order (`maskTarget` observed before `zookRho` and `batchGamma`),
4. `P0-1.2` unconditional MSB blinding (`verifyWhirCore` runs on `preset.zkParams.zkExtParams`
   at `evalPoint.push GoldilocksExt5.zero`). -/
theorem verifyEp1WhirZkTerminal_guards {preset : WhirTerminalPreset}
    {evalPoint targets : Array GoldilocksExt5} {proof : ByteArray}
    (hacc : verifyEp1WhirZkTerminal preset evalPoint targets proof = true) :
    proof.size ≤ ep1WhirMaxProofBytes ∧
    4 ≤ proof.size ∧
    proof[0]! = 0xF9 ∧ proof[1]! = 0x05 ∧ proof[2]! = 0x00 ∧ proof[3]! = 0x06 ∧
    Cryptix.CertiWHIR.verifyZkMulti preset.zkParams evalPoint targets proof = true ∧
    ∃ (cur3 : TwoCursor) (ch6 : V7Challenger) (claim0 : GoldilocksExt5)
      (root0 : Digest64) (zookRho batchGamma : GoldilocksExt5)
      (baseOods : Array (GoldilocksExt5 × GoldilocksExt5)) (combRand : GoldilocksExt5),
      Cryptix.CertiWHIR.verifyWhirCore preset.zkParams.zkExtParams cur3 ch6
        (evalPoint.push GoldilocksExt5.zero) claim0 root0 batchGamma baseOods combRand
        (some zookRho) = true := by
  unfold verifyEp1WhirZkTerminal verifyEp1WhirZkWithParams at hacc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hacc
  obtain ⟨hsz, hzk⟩ := hacc
  have hg := verifyZkMulti_guards hzk
  exact ⟨hsz, hg.2.2.2.2.2.1, hg.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.1,
    hg.2.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.2.1, hzk, hg.2.2.2.2.2.2.2.2.2.2⟩

/-- Negative control: `verifyEp1WhirZkTerminal` rejects any proof whose size exceeds `500 KiB`. -/
theorem verifyEp1WhirZkTerminal_rejects_oversized {preset : WhirTerminalPreset}
    {evalPoint targets : Array GoldilocksExt5} {proof : ByteArray}
    (hbig : ep1WhirMaxProofBytes < proof.size) :
    verifyEp1WhirZkTerminal preset evalPoint targets proof = false := by
  unfold verifyEp1WhirZkTerminal verifyEp1WhirZkWithParams
  have hf : decide (proof.size ≤ ep1WhirMaxProofBytes) = false :=
    decide_eq_false (Nat.not_le_of_lt hbig)
  simp [hf]

/-- Negative control: `verifyEp1WhirZkTerminal` rejects transparent `0x04` mode headers. -/
theorem verifyEp1WhirZkTerminal_rejects_transparent_header {preset : WhirTerminalPreset}
    {evalPoint targets : Array GoldilocksExt5} {proof : ByteArray}
    (h04 : proof[1]! = 0x04) :
    verifyEp1WhirZkTerminal preset evalPoint targets proof = false := by
  unfold verifyEp1WhirZkTerminal verifyEp1WhirZkWithParams
  rw [verifyZkMulti_rejects_transparent_header h04, Bool.and_false]

/-- Negative control: `verifyEp1WhirZkTerminal` rejects any non-`[0x00, 0x06]` `IxVersion`. -/
theorem verifyEp1WhirZkTerminal_rejects_bad_version {preset : WhirTerminalPreset}
    {evalPoint targets : Array GoldilocksExt5} {proof : ByteArray}
    (hbad : proof[2]! ≠ 0x00 ∨ proof[3]! ≠ 0x06) :
    verifyEp1WhirZkTerminal preset evalPoint targets proof = false := by
  by_cases hacc : verifyEp1WhirZkTerminal preset evalPoint targets proof = true
  · exfalso
    have hg := verifyEp1WhirZkTerminal_guards hacc
    rcases hbad with h2 | h3
    · exact h2 hg.2.2.2.2.1
    · exact h3 hg.2.2.2.2.2.1
  · exact Bool.eq_false_iff.mpr hacc

/-- Domain separation of all 25 `BLAKE2b-512` `Cryptix.CertiWHIR` / `v7` / `v7-zk` domains. -/
theorem ep1WhirTerminal_domain_separation :
    (∀ d : Blake2bDomain, d.isWhir = true → d.personalBytes.size = 16) ∧
    Function.Injective Blake2bDomain.initState ∧
    (∀ d1 d2 : Blake2bDomain, d1.isWhir = true → d2.isWhir = false →
      d1.initState ≠ d2.initState) ∧
    Blake2bDomain.whirLeaf.initState ≠ Blake2bDomain.whirZkLeaf.initState :=
  whir_exec_domain_separation

/-- Unified hash-only QROM DB alignment (`P0-1.B`): every `V7Challenger` and `whirMerkleHasherWith`
query executed by `verifyTransparentMultiWith` / `verifyZkMultiWith` hits the exact `.hash`/`.compress`
keys of `D : WhirQromX → Option WhirQromY`. -/
abbrev ep1WhirTerminal_oracle_hits_db := @whir_exec_oracle_hits_db

/-- Constructive collision-free non-vacuity (`P0-1.B`) for `WhirForgeTransparent` at locked
`v7JParams .transparent`: exhibits a concrete collision-free database `D`, `(evalPointArr, targetsArr)`,
and `proof` accepted by `verifyTransparentMultiWith (whirOracleOfDb D)` with no valid opening. -/
theorem ep1WhirTerminal_v7J_transparent_nonvacuous :
    ∃ (evalPointArr targetsArr : Array GoldilocksExt5) (proof : ByteArray)
      (D : WhirQromX → Option WhirQromY),
      ¬ DbHasCollision whirObs D ∧
      ∀ w : WhirQromX × Unit,
        WhirForgeTransparent (v7JTransCtx evalPointArr targetsArr) (fun _ => proof) (w, D) :=
  whirForgeTransparent_nonvacuous

/-- Constructive collision-free Round `1..3` / terminal forgery non-vacuity (`P0-1`) at locked
`v7JParams .transparent`, re-exporting `whir_exec_forge_transparent_round1_to_term_nonvacuous`. -/
theorem ep1WhirTerminal_v7J_transparent_round1_to_term_nonvacuous :
    ∃ (evalPointArr targetsArr : Array GoldilocksExt5) (proof : ByteArray)
      (D : WhirQromX → Option WhirQromY),
      ¬ DbHasCollision whirObs D ∧
      (∀ w : WhirQromX × Unit,
        WhirForgeTransparent (v7JTransCtx evalPointArr targetsArr) (fun _ => proof) (w, D)) ∧
      (∀ wt : (Fin 17 → Bool) → Fp5Model,
        ¬ ∃ P₁ ∈ dbRound1JohnsonList D nvP v7JRound1 V7Challenger.zeroDigest,
          GoldilocksExt5.toModel GoldilocksExt5.one = whirClaimSum wt (polyTable 17 P₁)) :=
  Cryptix.CertiWHIR.P3.WhirExt5Sound.whir_exec_forge_transparent_round1_to_term_nonvacuous

export Cryptix.CertiWHIR.P3.WhirExt5Sound (whir_exec_forge_transparent_round1_to_term_nonvacuous)

/-- **End-to-End Full 4-Round + Terminal 128-bit PQ Unified QROM-Q1 Soundness for Hop-4 Endpoint-1
`v7-J` ZOOK MSB (`479 KiB < 500 KiB`)**:
direct bridge from `Ep1WhirTerminal` to `CryptixProofs.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_verifyZkMulti_v7J_128`
over the unified hash-only QROM (`runVerifierInQrom`), covering ALL Rounds `0..3` + Terminal Sumcheck
forgeries with zero wrapper assumptions and certifying bound `(evalPointArr, targetsArr)`,
`P0-1.1` strict ZOOK FS order, and `P0-1.2` unconditional MSB blinding. -/
theorem ep1WhirTerminal_v7J_zk_qrom_soundness_128
    {W_aux : Type*} [Fintype W_aux]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeZk (v7JZkCtx evalPointArr targetsArr)
      (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))] :
    let proofS : VerState WhirQromX WhirQromY W_aux Nv → ByteArray := fun s => proofOf (verSavedAdv s)
    let Forge := WhirForgeZk (v7JZkCtx evalPointArr targetsArr) proofS
    (Ep1ProfileSpec.ofProfile .zkWhir).meets128BitPq = true ∧
    WhirTerminalPreset.v7J.expectedZkProofKiB < ep1WhirMaxProofKiB ∧
    measProb Forge
      (runVerifierInQrom (v7JZkCtx evalPointArr targetsArr) proofOf hAdvU hψ0 Q Nv) ≤
      ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 ∧
    measProb Forge
      (runVerifierInQrom (v7JZkCtx evalPointArr targetsArr) proofOf hAdvU hψ0 Q Nv) < (1 : ℝ) := by
  have hs := exec_qrom_soundness_verifyZkMulti_v7J_128 evalPointArr targetsArr hAdvU hψ0 hNv hN proofOf
  exact ⟨Ep1ProfileSpec.ep1Profile_all_meet_128pq .zkWhir,
    WhirTerminalPreset.expectedZkProofKiB_lt_500 .v7J,
    hs.2.2.2.1, hs.2.2.2.2⟩

/-- **End-to-End Full 4-Round + Terminal 128-bit PQ Unified QROM-Q1 Soundness for Hop-4 Endpoint-1
`CDHZ25` ZOOK MSB (`489 KiB < 500 KiB`)**:
direct bridge to `CryptixProofs.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_verifyZkMulti_cdhz25_128`
over `runVerifierInQrom`. -/
theorem ep1WhirTerminal_cdhz25_zk_qrom_soundness_128
    {W_aux : Type*} [Fintype W_aux]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeZk (cdhz25ZkCtx evalPointArr targetsArr)
      (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))] :
    let proofS : VerState WhirQromX WhirQromY W_aux Nv → ByteArray := fun s => proofOf (verSavedAdv s)
    let Forge := WhirForgeZk (cdhz25ZkCtx evalPointArr targetsArr) proofS
    (Ep1ProfileSpec.ofProfile .zkWhir).meets128BitPq = true ∧
    WhirTerminalPreset.cdhz25.expectedZkProofKiB < ep1WhirMaxProofKiB ∧
    measProb Forge
      (runVerifierInQrom (cdhz25ZkCtx evalPointArr targetsArr) proofOf hAdvU hψ0 Q Nv) ≤
      ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 := by
  have hs := exec_qrom_soundness_verifyZkMulti_cdhz25_128 evalPointArr targetsArr hAdvU hψ0 hNv hN proofOf
  exact ⟨Ep1ProfileSpec.ep1Profile_all_meet_128pq .zkWhir,
    WhirTerminalPreset.expectedZkProofKiB_lt_500 .cdhz25, hs.2⟩

/-- **End-to-End Full 4-Round + Terminal 128-bit PQ Unified QROM-Q1 Soundness for Hop-4 Endpoint-1
Transparent `v7-J` (`425 KiB < 500 KiB`)** over `runVerifierInQrom`. -/
theorem ep1WhirTerminal_v7J_transparent_qrom_soundness_128
    {W_aux : Type*} [Fintype W_aux]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeTransparent (v7JTransCtx evalPointArr targetsArr)
      (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))] :
    let proofS : VerState WhirQromX WhirQromY W_aux Nv → ByteArray := fun s => proofOf (verSavedAdv s)
    let Forge := WhirForgeTransparent (v7JTransCtx evalPointArr targetsArr) proofS
    (Ep1ProfileSpec.ofProfile .compact).meets128BitPq = true ∧
    measProb Forge
      (runVerifierInQrom (v7JTransCtx evalPointArr targetsArr) proofOf hAdvU hψ0 Q Nv) ≤
      ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 ∧
    measProb Forge
      (runVerifierInQrom (v7JTransCtx evalPointArr targetsArr) proofOf hAdvU hψ0 Q Nv) < (1 : ℝ) := by
  have hs := exec_qrom_soundness_verifyTransparentMulti_v7J_128 evalPointArr targetsArr
    hAdvU hψ0 hNv hN proofOf
  exact ⟨Ep1ProfileSpec.ep1Profile_all_meet_128pq .compact, hs.2.2.2.1, hs.2.2.2.2⟩

/-- **End-to-End Full 4-Round + Terminal 128-bit PQ Unified QROM-Q1 Soundness for Hop-4 Endpoint-1
Transparent `CDHZ25` (`[106, 73, 56, 46]`)** over `runVerifierInQrom`. -/
theorem ep1WhirTerminal_cdhz25_transparent_qrom_soundness_128
    {W_aux : Type*} [Fintype W_aux]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    {advU : ℕ → QState (WhirQromX × (WhirQromY × W_aux)) → QState (WhirQromX × (WhirQromY × W_aux))}
    (hAdvU : ∀ k, IsUnitary (advU k))
    {ψ0 : QState (WhirQromX × (WhirQromY × W_aux))} (hψ0 : IsUnitState ψ0)
    {Q Nv : ℕ} (hNv : whirVerifierQueryBound ≤ Nv) (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : (WhirQromX × (WhirQromY × W_aux)) → ByteArray)
    [DecidablePred (WhirForgeTransparent (cdhz25TransCtx evalPointArr targetsArr)
      (fun s : VerState WhirQromX WhirQromY W_aux Nv => proofOf (verSavedAdv s)))] :
    let proofS : VerState WhirQromX WhirQromY W_aux Nv → ByteArray := fun s => proofOf (verSavedAdv s)
    let Forge := WhirForgeTransparent (cdhz25TransCtx evalPointArr targetsArr) proofS
    (Ep1ProfileSpec.ofProfile .compact).meets128BitPq = true ∧
    measProb Forge
      (runVerifierInQrom (cdhz25TransCtx evalPointArr targetsArr) proofOf hAdvU hψ0 Q Nv) ≤
      ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 := by
  have hs := exec_qrom_soundness_verifyTransparentMulti_cdhz25_128 evalPointArr targetsArr
    hAdvU hψ0 hNv hN proofOf
  exact ⟨Ep1ProfileSpec.ep1Profile_all_meet_128pq .compact, hs.2⟩

/-- **Base-Field + Full-`2N` Full-Protocol Executable HVZK for Hop-4 Endpoint-1 `v7-J` ZOOK MSB
(`479 KiB < 500 KiB`, `P1-1.B`):**
direct bridge to `CryptixProofs.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_hvzk_v7J` (`tvDist = 0`
over base-field `GoldilocksField ↪ Fp5Model` + full-`2N` `g_ext` + arbitrary Round-`0..R` view,
strengthened `q_0 * 2^k + 1 = 673 ≤ 2^20` blinding budget, zero antipodal-average leakage, and
`≤ 1 / 2^359` salted Merkle hiding on `L_0 = 2^24` leaves). -/
theorem ep1WhirTerminal_v7J_zk_hvzk
    {RestView : Type*} [Fintype RestView]
    {N_RO : ℕ} {Row Digest : Type}
    [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
    (hN : N_RO ≤ 2 ^ 128)
    (fs : Fin 20 → Fin (2 ^ 20) → GoldilocksField)
    {xs : Fin 673 → GoldilocksField} (hxs : Function.Injective xs) (hnz : ∀ i : Fin 673, xs i ≠ 0)
    {xsHalf : Fin 336 → GoldilocksField} (hxsH : Function.Injective xsHalf)
    (hnzH : ∀ i : Fin 336, xsHalf i ≠ 0) (hanti : ∀ i j : Fin 336, xsHalf i ≠ -xsHalf j)
    (wTarget : Fin (2 * 2 ^ 20) → Fp5Model)
    (hwLo : ∀ j : Fin (2 * 2 ^ 20), 2 ^ 20 ≤ j.val → wTarget j = 0)
    (tW γ : Fp5Model)
    (htW : tW = ∑ c : Fin 20, γ ^ c.val *
      ∑ a : Fin (2 ^ 20), wTarget ⟨a.val, by omega⟩ * Fp5Model.embedHom (fs c a))
    {ρ : Fp5Model} (hρ : ρ ≠ 0)
    (round1ToR : (Fin (2 * 2 ^ 20) → Fp5Model) → RestView)
    (depth : ℕ) (rows : Fin (2 ^ (v7JParams .zk).zkExtParams.roundLeaves 0) → Row)
    (opened : Finset (Fin (2 ^ (v7JParams .zk).zkExtParams.roundLeaves 0)))
    (D : SaltedMerkleView (2 ^ (v7JParams .zk).zkExtParams.roundLeaves 0)
        Row Salt64 Digest opened →
      OracleComp (SaltedMerkleAns (2 ^ (v7JParams .zk).zkExtParams.roundLeaves 0)
        Row Salt64 Digest) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    (∀ c : Fin 20,
      IsUniformPushforward (fun r : Fin (2 ^ 20) → GoldilocksField => fun i : Fin 336 =>
        ((msbBlindPoly (2 ^ 20) (polyOfFin (fs c)) r).eval (xsHalf i) +
          (msbBlindPoly (2 ^ 20) (polyOfFin (fs c)) r).eval (-xsHalf i)) *
          (2 : GoldilocksField)⁻¹)) ∧
    tvDist
      (realZkAlgebraicView Fp5Model.embedHom fs xs wTarget γ ρ round1ToR)
      (fullZkAlgebraicView Fp5Model.embedHom xs wTarget tW γ ρ round1ToR) = 0 ∧
    |realSaltedMerkleGame depth rows opened D -
      idealSaltedMerkleGame depth opened (fun i => rows i.1) D| ≤ 1 / (2 : ℝ) ^ 359 := by
  have hz := exec_whir_zk_hvzk_v7J hN fs hxs hnz hxsH hnzH hanti wTarget hwLo tW γ htW hρ
    round1ToR depth rows opened D hD
  exact ⟨hz.2.2.2.2.2.2.1, hz.2.2.2.2.2.2.2.1, hz.2.2.2.2.2.2.2.2⟩

/-- **Base-Field + Full-`2N` Full-Protocol Executable HVZK for Hop-4 Endpoint-1 `CDHZ25` ZOOK MSB
(`489 KiB < 500 KiB`, `P1-1.B`)**: `q_0 * 2^k + 1 = 689 ≤ 2^20`, `tvDist = 0`, salted Merkle
hiding `≤ 1 / 2^359`. -/
theorem ep1WhirTerminal_cdhz25_zk_hvzk
    {RestView : Type*} [Fintype RestView]
    {N_RO : ℕ} {Row Digest : Type}
    [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
    (hN : N_RO ≤ 2 ^ 128)
    (fs : Fin 20 → Fin (2 ^ 20) → GoldilocksField)
    {xs : Fin 689 → GoldilocksField} (hxs : Function.Injective xs) (hnz : ∀ i : Fin 689, xs i ≠ 0)
    (wTarget : Fin (2 * 2 ^ 20) → Fp5Model)
    (hwLo : ∀ j : Fin (2 * 2 ^ 20), 2 ^ 20 ≤ j.val → wTarget j = 0)
    (tW γ : Fp5Model)
    (htW : tW = ∑ c : Fin 20, γ ^ c.val *
      ∑ a : Fin (2 ^ 20), wTarget ⟨a.val, by omega⟩ * Fp5Model.embedHom (fs c a))
    {ρ : Fp5Model} (hρ : ρ ≠ 0)
    (round1ToR : (Fin (2 * 2 ^ 20) → Fp5Model) → RestView)
    (depth : ℕ) (rows : Fin (2 ^ (cdhz25Params .zk).zkExtParams.roundLeaves 0) → Row)
    (opened : Finset (Fin (2 ^ (cdhz25Params .zk).zkExtParams.roundLeaves 0)))
    (D : SaltedMerkleView (2 ^ (cdhz25Params .zk).zkExtParams.roundLeaves 0)
        Row Salt64 Digest opened →
      OracleComp (SaltedMerkleAns (2 ^ (cdhz25Params .zk).zkExtParams.roundLeaves 0)
        Row Salt64 Digest) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    tvDist
      (realZkAlgebraicView Fp5Model.embedHom fs xs wTarget γ ρ round1ToR)
      (fullZkAlgebraicView Fp5Model.embedHom xs wTarget tW γ ρ round1ToR) = 0 ∧
    |realSaltedMerkleGame depth rows opened D -
      idealSaltedMerkleGame depth opened (fun i => rows i.1) D| ≤ 1 / (2 : ℝ) ^ 359 := by
  have hz := exec_whir_zk_hvzk_cdhz25 hN fs hxs hnz wTarget hwLo tW γ htW hρ
    round1ToR depth rows opened D hD
  exact ⟨hz.2.2.2.2.1, hz.2.2.2.2.2⟩

/-- **`P1-1.A` Explicit `zkSeed.size ≥ 32` Fail-Closed Theorem:**
both `Cryptix.CertiWHIR.Prover.proveZkMultiChecked` and `proveMulti` (in `.zk` mode) fail closed
on any seed with `seed.size < 32` or `zkSeed = none` (never silently falling back to zero-entropy
`ByteArray.empty`). -/
theorem ep1WhirTerminal_p11a_rejects_short_seed
    (p : WhirParams) (cols : Array (Array Goldilocks))
    (evalPoint : Array GoldilocksExt5) (useCutTree : Bool) :
    (∀ seed : ByteArray, seed.size < 32 →
      (Cryptix.CertiWHIR.Prover.proveZkMultiChecked p cols evalPoint seed useCutTree).isOk = false) ∧
    (p.mode = .zk →
      (Cryptix.CertiWHIR.Prover.proveMulti p cols evalPoint none useCutTree).isOk = false ∧
      ∀ seed : ByteArray, seed.size < 32 →
        (Cryptix.CertiWHIR.Prover.proveMulti p cols evalPoint (some seed) useCutTree).isOk = false) := by
  have hshort : ∀ seed : ByteArray, seed.size < 32 →
      (Cryptix.CertiWHIR.Prover.proveZkMultiChecked p cols evalPoint seed useCutTree).isOk = false := by
    intro seed hlt
    unfold Cryptix.CertiWHIR.Prover.proveZkMultiChecked Cryptix.CertiWHIR.Prover.validateZkSeed
      Cryptix.CertiWHIR.Prover.minZkSeedBytes
    simp [hlt, bind, Except.bind, Except.isOk, Except.toBool]
  refine ⟨hshort, fun hzk => ⟨?_, fun seed hlt => ?_⟩⟩
  · unfold Cryptix.CertiWHIR.Prover.proveMulti
    simp [hzk, Except.isOk, Except.toBool]
  · unfold Cryptix.CertiWHIR.Prover.proveMulti Cryptix.CertiWHIR.Prover.proveZkMultiChecked
      Cryptix.CertiWHIR.Prover.validateZkSeed Cryptix.CertiWHIR.Prover.minZkSeedBytes
    simp [hzk, hlt, bind, Except.bind, Except.isOk, Except.toBool]

/-- **`P0-1.1` Attack Regression Theorem** lifted directly into `Ep1WhirTerminal`:
under the fixed ZOOK FS order (`maskTarget` observed before `ρ`), the `P0-1.1` forgery
(`g ≡ 0`, false target `T*_0 ≠ f̃_0(zExt)`, honest `T_c = f̃_c(zExt)` for `c ≥ 1`) ALWAYS triggers
`stepBad (.batch 2) (.batch [f̃_0(zExt) - T*_0, -maskTarget]) ρ`! -/
theorem ep1WhirTerminal_p011_forgery_soundness {m numCols : ℕ} (hCpos : 0 < numCols)
    (v : Fin numCols → (Fin (m + 1) → Bool) → Fp5Model)
    (zExt : Fin (m + 1) → Fp5Model) (targets : Fin numCols → Fp5Model)
    (maskTarget ρ γ : Fp5Model)
    (hblinded : (∑ c : Fin numCols, Multilinear.mleEval (v c) zExt * γ ^ c.val) + 0 * ρ =
      (∑ c : Fin numCols, targets c * γ ^ c.val) + maskTarget * ρ)
    (hcol0_false : Multilinear.mleEval (v ⟨0, hCpos⟩) zExt ≠ targets ⟨0, hCpos⟩)
    (hrest_honest : ∀ c : Fin numCols, c.val ≠ 0 → Multilinear.mleEval (v c) zExt = targets c) :
    stepBad (.batch 2)
      (.batch [Multilinear.mleEval (v ⟨0, hCpos⟩) zExt - targets ⟨0, hCpos⟩, -maskTarget]) ρ :=
  whir_zook_p011_forgery_triggers_batch2 hCpos v zExt targets maskTarget ρ γ
    hblinded hcol0_false hrest_honest

/-! ## 4. Executable Test Fixtures (Real Pure-Lean Prover + Bad Mode / Version / Trailing / `P0-1.1` Forgery) -/

/-- Small-domain hiding ZOOK MSB parameters (`N = 2^6, C = 2, b0 = 2, k = 2, fln = 2, qpow = 2`)
for fast, real cryptographic `#guard` execution during `lake build`. -/
def smallTestZkParams : WhirParams :=
  { logNumRows := 6, numCols := 2, logBlowup0 := 2, foldingFactor := 2,
    domainShrink := 1, logFinalPolyLen := 2, oodSamples := 2, queryPowBits := 2,
    zkSaltBytes := 64, queries := [4, 3], mode := .zk, capHeight := 0 }

/-- Small-domain transparent WHIR parameters for `.compact` Hop-4 `#guard` checks. -/
def smallTestTransparentParams : WhirParams :=
  { smallTestZkParams with zkSaltBytes := 0, mode := .transparent }

private def synthTestBase (seed idx : Nat) : Goldilocks :=
  Goldilocks.ofNat ((seed * 6364136223846793005 + idx * 1442695040888963407 + 1234567) %
    Goldilocks.order)

private def synthTestExt5 (seed idx : Nat) : GoldilocksExt5 :=
  ⟨synthTestBase (seed + 1) (idx * 5), synthTestBase (seed + 2) (idx * 5 + 1),
   synthTestBase (seed + 3) (idx * 5 + 2), synthTestBase (seed + 4) (idx * 5 + 3),
   synthTestBase (seed + 5) (idx * 5 + 4)⟩

/-- Deterministic small-domain witness columns (`2 × 64` Goldilocks elements). -/
def smallTestCols : Array (Array Goldilocks) :=
  #[Array.ofFn (n := 64) (fun i => synthTestBase 11 i.val),
    Array.ofFn (n := 64) (fun i => synthTestBase 29 i.val)]

/-- Deterministic small-domain evaluation point (`6` `GoldilocksExt5` coordinates). -/
def smallTestEvalPoint : Array GoldilocksExt5 :=
  Array.ofFn (n := 6) (fun i => synthTestExt5 77 i.val)

/-- Explicit 32-byte (`256`-bit) deterministic test ZK seed satisfying `P1-1.A` (`zkSeed.size ≥ 32`). -/
def smallTestZkSeed : ByteArray :=
  "ep1-whir-terminal-zk-seed-256bit".toUTF8

/-- Real small-domain `v7-whir-128-zk` proof produced by `Cryptix.CertiWHIR.Prover.proveZkMultiChecked`
with explicit `32 B` `smallTestZkSeed` (`P1-1.A`). -/
def smallValidZkChecked : Except String Cryptix.CertiWHIR.Prover.WhirZkProofOutput :=
  Cryptix.CertiWHIR.Prover.proveZkMultiChecked smallTestZkParams smallTestCols smallTestEvalPoint
    smallTestZkSeed true

/-- Real small-domain `v7-whir-128-zk` proof (`Option` view of `smallValidZkChecked`). -/
def smallValidZkOutput : Option Cryptix.CertiWHIR.Prover.WhirZkProofOutput :=
  smallValidZkChecked.toOption

/-- Real small-domain transparent `v7-whir-128` proof produced by `Cryptix.CertiWHIR.Prover.proveTransparentMulti`. -/
def smallValidTransparentOutput : Option Cryptix.CertiWHIR.Prover.WhirProofOutput :=
  Cryptix.CertiWHIR.Prover.proveTransparentMulti smallTestTransparentParams smallTestCols
    smallTestEvalPoint true

/-- Flip bit 0 at byte offset `idx`. -/
def flipByteBit0 (bs : ByteArray) (idx : Nat) : ByteArray :=
  if h : idx < bs.size then bs.set idx (bs[idx]'h ^^^ 0x01) h else bs

/-- Construct an explicit `P0-1.1` adaptive `maskTarget` forgery against a real ZK proof:
1. Perturb `targets[0]` to `falseT0 = targets[0] + 1`,
2. Read the committed `root_0` at bytes `[4..68)` and compute the old-schedule pre-`maskTarget`
   challenge `guessedRho` before observing `maskTarget`,
3. Splice `forgedMaskTarget = guessedRho⁻¹ * (trueT0 - falseT0)` into bytes `[68..108)`.
Under the fixed `P0-1.1` FS order, observing `forgedMaskTarget` changes `zookRho` and fails closed! -/
def forgeP011Attack (p : WhirParams) (evalPoint targets : Array GoldilocksExt5)
    (validProof : ByteArray) : Array GoldilocksExt5 × ByteArray :=
  let trueT0 := targets.getD 0 GoldilocksExt5.zero
  let falseT0 := trueT0.add GoldilocksExt5.one
  let forgedTargets := if targets.size > 0 then targets.set! 0 falseT0 else targets
  let root0 := (Digest64.ofBytes? (validProof.extract 4 68)).getD default
  let ch0 := initWhirChallengerMulti p evalPoint forgedTargets
  let ch1 := ch0.observeDigest64 root0
  let (_, guessedRho) := (sampleChallengeExt5 ch1).getD (ch1, GoldilocksExt5.one)
  let forgedMaskTarget := guessedRho.inv.mul (trueT0.sub falseT0)
  let maskBytes := GoldilocksExt5.pushBytes ByteArray.empty forgedMaskTarget
  let forgedProof :=
    validProof.extract 0 68 ++ maskBytes ++ validProof.extract 108 validProof.size
  (forgedTargets, forgedProof)

-- Executable checks migrated to `Tests/Ix/FormalProdGuards.lean` (`Ep1WhirTerminalChecks`).

/-! ## 5. Shipped Bound Option D2 (`m=23`/`m=24`, `F9 04`/`F9 05`) Verifier Corollaries (`BoundVerifierSound` & `WhirExt5Sound`)

Theorems below cover the **shipped production Option D2 `v2` (`WHIR-in-WHIR`)** verifier
`Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes` (`m_4 = 23` Option A transparent &
live `F9 05` `verifyWhirZkWithWeightWith` ZK, and Path I `m = 24` transparent; `< 512,000 B`
`F9 04`, `< 560,000 B` `F9 05`), composing directly with `Ix.Cert.Whir.BoundVerifierSound` and
Wave H3a's Option A `m=23` `WhirExt5Sound` theorems! -/

/-- **Option D2 `safe256` 9-Config Production Schedule Soundness Corollary:**
Every `(viaM24Bridge, Hop3Tier, Hop4Preset)` production schedule in
`Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor` is valid, well-formed, and sound with
ZERO `NoLeafAlias` hypothesis (`Ix.Cert.Whir.BoundVerifierSound.all_prodWhirVerConfigs_safe256_schedule_sound`). -/
abbrev ep1WhirOptionD2_safe256_schedule_sound :=
  Ix.Cert.Whir.BoundVerifierSound.all_prodWhirVerConfigs_safe256_schedule_sound

/-- **Option D2 9-Config `checkDagPushSafe` Corollary (Zero `¬ WhirVerDagPushOk`):**
Every production `prodWhirVerConfigFor` schedule passes the 1-pass PCC `OP_CH_DAG_PUSH` safety
& single-assignment disjointness verifier (`Ix.Cert.Whir.BoundVerifierSound.all_prodWhirVerConfigs_dagPushSafe`). -/
abbrev ep1WhirOptionD2_dagPushSafe :=
  @Ix.Cert.Whir.BoundVerifierSound.all_prodWhirVerConfigs_dagPushSafe

/-- **Option D2 Transparent (`F9 04`, `m=23`/`m=24`, `< 512,000 B`) Executed Soundness Corollary:**
Composes shipped `Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes` (`hdr.zk = false`)
with pinned Option 1A VK + canonical claim binding, `WhirVerConfig.isValid`, `phaseTableWellFormed`,
`Hop4Air.verifyBoundHop4TransparentForWhirVerWith = true`, non-WHIR `< 2^-256` dominance,
Boundary 1/2A `Hop 4 → Hop 3` reduction (ZERO `¬ WhirVerDagPushOk`), and 128-bit PQ QROM-Q1 bound
`≤ ((Q + Nv) / 2^128)^2 < 1`. -/
abbrev ep1WhirOptionD2_transparent_sound :=
  @Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_transparent_sound

/-- **Option D2 Direct QROM Transparent `Hop 4 → Hop 3` Composition Corollary:**
Composes `BoundVerifier.verifyBoundWhirEnvelopeV2With (qromWhirVerHop4Backend D 5)` directly with
`TraceExtract.prod_hop4_transparent_qrom_implies_verifyBoundHop3Transparent` across all 3 `Hop3Tier` tables
(ZERO `¬ WhirVerDagPushOk`). -/
abbrev ep1WhirOptionD2_qrom_transparent_implies_hop3 :=
  @Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2With_qrom_transparent_implies_hop3

/-- **Option D2 Hiding ZK (`F9 05`, Option A `m=23`, `< 560,000 B`, `64 B` Salt) Executed Soundness Corollary:**
Composes shipped `Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes` (`hdr.zk = true`)
with pinned Option 1A VK + canonical claim binding, `WhirVerConfig.isValid`, `phaseTableWellFormed`,
`Hop4Air.verifyBoundHop4ZkForWhirVerWith = true`, non-WHIR `< 2^-256` dominance, Boundary 1/2A
direct (`Hop 4 → Hop 3`) & bridged (`Hop 4b → Hop 4a`) reduction (ZERO `¬ WhirVerDagPushOk`),
and live `F9 05` `WhirForgeZkWithWeightGen` 128-bit PQ QROM-Q1 bound `≤ ((Q + Nv) / 2^128)^2 < 1`
via `TraceExtract.prod_hop4_m23_zk_qrom_128_end_to_end_soundness`. -/
abbrev ep1WhirOptionD2_zk_sound :=
  @Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_zk_sound

/-- **Option D2 Hiding ZK (`F9 05`, Option A `m=23`, `64 B` Salt, `msbCoord ≠ 0`) `hwLo`-Free Unindexed HVZK Corollary:**
Composes accepted `F9 05` `verifyBoundWhirEnvelopeV2Bytes` directly with Wave H3a's `hwLo`-free
unindexed-leaf (`UnindexedSaltedAns`) `verifyWhirZkWithWeightWith` HVZK: exact `tvDist = 0` on
`SuffixKerSurj`, bad-`evalPoint` & expected algebraic `tvDist ≤ 1/2^315`, `1/|Fp^5| ≤ 1/2^319`,
and shipped unindexed `64 B`-salt Merkle hiding `≤ 1/2^354` on `L_0 = 2^29`. -/
abbrev ep1WhirOptionD2_zk_hvzk :=
  @Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_zk_hvzk

/-- **Option D2 Hiding ZK (`F9 05`, Option A `m=23`, `64 B` Salt, `msbCoord = 0`) `hwLo`-Free Unindexed HVZK Corollary:**
Unconditional exact algebraic `tvDist = 0` + shipped unindexed `64 B`-salt Merkle hiding `≤ 1/2^354`. -/
abbrev ep1WhirOptionD2_zk_msbZero_hvzk :=
  @Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_zk_msbZero_hvzk

/-- **Option D2 Bridged QROM ZK (`Hop 4b ZK → Hop 4a m=24 Trans → Hop 3`) Composition Corollary:**
Composes `BoundVerifier.verifyBoundWhirEnvelopeV2With (qromWhirVerHop4Backend D 5)` (`viaM24Bridge = true`)
directly with `TraceExtract.prod_hop4_bridge_zk_qrom_implies_verifyTransparentMulti` across all 6 bridged
schedules (live `WhirForgeZkWithWeightGen`, ZERO `¬ WhirVerDagPushOk`). -/
abbrev ep1WhirOptionD2_qrom_bridge_zk_implies_hop3 :=
  @Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2With_qrom_bridge_zk_implies_hop3

/-- **Option D2 `Hop 2.5` Executed Inner-Claim Digest Binding Corollary:**
Composes `BoundVerifier.hop25NarrowClaimsBytes` bit-for-bit `u32`-word packing & digest injectivity
with `verifyBoundWhirEnvelopeV2Bytes` Option 1A VK pinning and `claimDigest64` binding. -/
abbrev ep1WhirOptionD2_hop25_binds_innerClaimDigest :=
  @Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_hop25_binds_innerClaimDigest

/-- Direct Option A (`m_4 = 23`) `v7-J` live `F9 05` `verifyWhirZkWithWeightWith` QROM-128 capstone. -/
abbrev ep1WhirOptionD2_m23_v7J_zk_with_weight_qrom128 :=
  @Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_m23_zk_with_weight_128

/-- Direct Option A (`m_4 = 23`) `CDHZ25` live `F9 05` `verifyWhirZkWithWeightWith` QROM-128 capstone. -/
abbrev ep1WhirOptionD2_m23_cdhz25_zk_with_weight_qrom128 :=
  @Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_m23_zk_with_weight_128

/-- Direct Option A (`m_4 = 23`) `v7-J` live `F9 05` `verifyWhirZkWithWeightWith` `hwLo`-free unindexed HVZK. -/
abbrev ep1WhirOptionD2_m23_v7J_zk_with_weight_hvzk :=
  @Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_with_weight_unindexed_hvzk_hop4_v7J_m23

/-- Direct Option A (`m_4 = 23`) `CDHZ25` live `F9 05` `verifyWhirZkWithWeightWith` `hwLo`-free unindexed HVZK. -/
abbrev ep1WhirOptionD2_m23_cdhz25_zk_with_weight_hvzk :=
  @Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_with_weight_unindexed_hvzk_hop4_cdhz25_m23

/-! ## Strict Axiom Fences -/

/-- info: 'Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirTerminal_presets_under_500KiB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1WhirTerminal_presets_under_500KiB

/-- info: 'Ix.Cert.MultiStark.Ep1WhirTerminal.verifyEp1WhirZkTerminal_guards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1WhirZkTerminal_guards

/-- info: 'Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirTerminal_oracle_hits_db' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1WhirTerminal_oracle_hits_db

/-- info: 'Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirTerminal_v7J_transparent_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1WhirTerminal_v7J_transparent_nonvacuous

/-- info: 'Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirTerminal_v7J_transparent_round1_to_term_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1WhirTerminal_v7J_transparent_round1_to_term_nonvacuous

/-- info: 'Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirTerminal_v7J_zk_qrom_soundness_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1WhirTerminal_v7J_zk_qrom_soundness_128

/-- info: 'Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirTerminal_cdhz25_zk_qrom_soundness_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1WhirTerminal_cdhz25_zk_qrom_soundness_128

/-- info: 'Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirTerminal_v7J_transparent_qrom_soundness_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1WhirTerminal_v7J_transparent_qrom_soundness_128

/-- info: 'Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirTerminal_cdhz25_transparent_qrom_soundness_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1WhirTerminal_cdhz25_transparent_qrom_soundness_128

/-- info: 'Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirTerminal_v7J_zk_hvzk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1WhirTerminal_v7J_zk_hvzk

/-- info: 'Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirTerminal_cdhz25_zk_hvzk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1WhirTerminal_cdhz25_zk_hvzk

/-- info: 'Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirTerminal_p011_forgery_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1WhirTerminal_p011_forgery_soundness

/-- info: 'Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirTerminal_p11a_rejects_short_seed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1WhirTerminal_p11a_rejects_short_seed

/-- info: 'Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirOptionD2_safe256_schedule_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1WhirOptionD2_safe256_schedule_sound

/-- info: 'Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirOptionD2_dagPushSafe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1WhirOptionD2_dagPushSafe

/-- info: 'Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirOptionD2_transparent_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1WhirOptionD2_transparent_sound

/-- info: 'Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirOptionD2_qrom_transparent_implies_hop3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1WhirOptionD2_qrom_transparent_implies_hop3

/-- info: 'Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirOptionD2_zk_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1WhirOptionD2_zk_sound

/-- info: 'Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirOptionD2_zk_hvzk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1WhirOptionD2_zk_hvzk

/-- info: 'Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirOptionD2_zk_msbZero_hvzk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1WhirOptionD2_zk_msbZero_hvzk

/-- info: 'Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirOptionD2_qrom_bridge_zk_implies_hop3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1WhirOptionD2_qrom_bridge_zk_implies_hop3

/-- info: 'Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirOptionD2_hop25_binds_innerClaimDigest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1WhirOptionD2_hop25_binds_innerClaimDigest

/-- info: 'Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirOptionD2_m23_v7J_zk_with_weight_qrom128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1WhirOptionD2_m23_v7J_zk_with_weight_qrom128

/-- info: 'Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirOptionD2_m23_cdhz25_zk_with_weight_qrom128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1WhirOptionD2_m23_cdhz25_zk_with_weight_qrom128

/-- info: 'Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirOptionD2_m23_v7J_zk_with_weight_hvzk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1WhirOptionD2_m23_v7J_zk_with_weight_hvzk

/-- info: 'Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirOptionD2_m23_cdhz25_zk_with_weight_hvzk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1WhirOptionD2_m23_cdhz25_zk_with_weight_hvzk

end Ix.Cert.MultiStark.Ep1WhirTerminal
