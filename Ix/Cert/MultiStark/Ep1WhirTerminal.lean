import Ix.Cert.MultiStark.Ep1ProfileSpec
import Cryptix.CertiWHIR.VerifyZk
import Cryptix.CertiWHIR.Prover
import CryptixProofs.CertiWHIR.P3.WhirExt5Sound

/-! # Hop-4 `Cryptix.CertiWHIR` ZOOK MSB `<500 KiB` Terminal Endpoint-1 (`Ix.Cert.MultiStark.Ep1WhirTerminal`)

Bridges Endpoint-1 Hop-4 terminal verification directly to `Cryptix.CertiWHIR.VerifyZk.verifyZkMulti`
(`[0xF9, 0x05, 0x00, 0x06]`, `v7JParams .zk` `479 KiB` / `cdhz25Params .zk` `489 KiB`, strictly
`< 500 KiB`) and `CryptixProofs.CertiWHIR.P3.WhirExt5Sound` soundness & full-view HVZK theorems:

1. **Terminal Verifier Entry Points (`verifyEp1WhirZkTerminal`, `verifyEp1WhirTransparentTerminal`):**
   Enforces exact `Ix 0.6.0` framing (`[0xF9, 0x05, 0x00, 0x06]` / `[0xF9, 0x04, 0x00, 0x06]`),
   strict `< 500 KiB` (`512,000` B) terminal proof size ceiling, `P0-1.1` strict ZOOK Fiat-Shamir
   order (`maskTarget` observed under `.whirSumcheck` before `zookRho` & `batchGamma`), `P0-1.2`
   unconditional MSB blinding (`p.zkExtParams`, `evalPoint.push 0`), and `64 B` leaf salts.
2. **End-to-End 128-bit PQ QROM-Q1 Soundness & Full-View HVZK Bridges:**
   - `ep1WhirTerminal_v7J_zk_qrom_soundness_128` (`v7JParams .zk`, `[84, 61, 49, 41]`, `479 KiB`)
   - `ep1WhirTerminal_cdhz25_zk_qrom_soundness_128` (`cdhz25Params .zk`, `[86, 63, 50, 41]`, `489 KiB`)
   - `ep1WhirTerminal_v7J_transparent_qrom_soundness_128` (`v7JParams .transparent`, `[100, 70, 54, 44]`)
   - `ep1WhirTerminal_v7J_zk_hvzk` & `ep1WhirTerminal_cdhz25_zk_hvzk` (`tvDist = 0` joint Round-0
     MSB + ZOOK sumcheck view, zero antipodal-average leakage, `≤ 1 / 2^359` salted Merkle hiding!)
   - `ep1WhirTerminal_p011_forgery_soundness` (`P0-1.1` regression theorem)
3. **Executable `#guard` Tests on Real Pure-Lean `Cryptix.CertiWHIR.Prover.proveZkMulti` Proofs:**
   Verifies real small-domain ZOOK MSB proof acceptance AND fail-closed rejection of bad mode
   (`0x04`), bad version (`[0x01, 0x00]`), trailing byte, truncation, oversized proof, bit flips
   in `root_0`/`maskTarget`/leaf-salt, AND an explicit `P0-1.1` adaptive `maskTarget` forgery!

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

/-! ## 1. Locked `< 500 KiB` Hop-4 `CertiWHIR` Terminal Presets -/

/-- Locked 128-bit PQ Hop-4 `Cryptix.CertiWHIR` parameter families (`< 500 KiB` terminal). -/
inductive WhirTerminalPreset where
  /-- `v7-J` (`[84, 61, 49, 41]` ZK = `479 KiB`, `[100, 70, 54, 44]` transparent = `425 KiB`). -/
  | v7J
  /-- `CDHZ25` (`[86, 63, 50, 41]` ZK = `489 KiB`, `[106, 73, 56, 46]` transparent). -/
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

/-! ## 2. Executable Hop-4 Endpoint-1 WHIR Terminal Verifiers -/

/-- Generic size-capped hiding `v7-whir-128-zk` (`[0xF9, 0x05, 0x00, 0x06]`) terminal verifier
wrapping `Cryptix.CertiWHIR.verifyZkMulti`. Enforces `proof.size ≤ maxBytes` (strict `< 500 KiB`
at `maxBytes = ep1WhirMaxProofBytes`) before invoking `verifyZkMulti`. -/
def verifyEp1WhirZkWithParams (p : WhirParams) (maxBytes : Nat)
    (evalPoint targets : Array GoldilocksExt5) (proof : ByteArray) : Bool :=
  decide (proof.size ≤ maxBytes) &&
    Cryptix.CertiWHIR.verifyZkMulti p evalPoint targets proof

/-- **Production Hop-4 Endpoint-1 hiding ZOOK MSB terminal verifier** (`[0xF9, 0x05, 0x00, 0x06]`):
runs `Cryptix.CertiWHIR.verifyZkMulti` at `preset.zkParams` (`v7JParams .zk` `479 KiB` or
`cdhz25Params .zk` `489 KiB`) with the strict `≤ 500 KiB` (`512,000` B) terminal proof cap. -/
def verifyEp1WhirZkTerminal (preset : WhirTerminalPreset)
    (evalPoint targets : Array GoldilocksExt5) (proof : ByteArray) : Bool :=
  verifyEp1WhirZkWithParams preset.zkParams ep1WhirMaxProofBytes evalPoint targets proof

/-- **Production Hop-4 Endpoint-1 transparent WHIR terminal verifier** (`[0xF9, 0x04, 0x00, 0x06]`):
runs `Cryptix.CertiWHIR.verifyTransparentMulti` at `preset.transparentParams` (`425 KiB`) with
the strict `≤ 500 KiB` (`512,000` B) terminal proof cap. -/
def verifyEp1WhirTransparentTerminal (preset : WhirTerminalPreset)
    (evalPoint targets : Array GoldilocksExt5) (proof : ByteArray) : Bool :=
  decide (proof.size ≤ ep1WhirMaxProofBytes) &&
    Cryptix.CertiWHIR.verifyTransparentMulti preset.transparentParams evalPoint targets proof

/-! ## 3. Guard, Negative-Control, QROM-Q1 Soundness, and Full-View HVZK Theorems -/

/-- Every locked Hop-4 WHIR ZK preset clears its dyadic Johnson `2^-261` certificate, stays strictly
`< 500 KiB`, uses `[0xF9, 0x05, 0x00, 0x06]`, `64 B` leaf salts, and MSB-blinded `b0 = 6`. -/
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

/-- **End-to-End 128-bit PQ QROM-Q1 Soundness for Hop-4 Endpoint-1 `v7-J` ZOOK MSB (`479 KiB < 500 KiB`)**:
direct bridge from `Ep1WhirTerminal` to `CryptixProofs.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_verifyZkMulti_v7J_128`. -/
theorem ep1WhirTerminal_v7J_zk_qrom_soundness_128
    {W : Type*} [Fintype W]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    (evalPoint : Fin 20 → Fp5Model) (targets : Fin 20 → Fp5Model)
    {V : WhirQromX v7JZkWhirLadder → WhirQromY v7JZkWhirLadder → QState W → QState W}
    (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (WhirQromX v7JZkWhirLadder × W)
      (WhirQromX v7JZkWhirLadder) (WhirQromY v7JZkWhirLadder))
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : COState (WhirQromX v7JZkWhirLadder × W)
      (WhirQromX v7JZkWhirLadder) (WhirQromY v7JZkWhirLadder) → ByteArray)
    [DecidablePred (WhirForgeZk v7JZkWhirLadder v7JZkRound0
      [v7JZkRound1, v7JZkRound2, v7JZkRound3] rfl WhirTerminalPreset.v7J.zkParams
      evalPointArr targetsArr evalPoint targets proofOf)] :
    let Forge := WhirForgeZk v7JZkWhirLadder v7JZkRound0
      [v7JZkRound1, v7JZkRound2, v7JZkRound3] rfl WhirTerminalPreset.v7J.zkParams
      evalPointArr targetsArr evalPoint targets proofOf
    (Ep1ProfileSpec.ofProfile .zkWhir).meets128BitPq = true ∧
    WhirTerminalPreset.v7J.expectedZkProofKiB < ep1WhirMaxProofKiB ∧
    measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 ∧
    measProb Forge (runAlg alg (Q + Nv)) < (1 : ℝ) := by
  have hs := exec_qrom_soundness_verifyZkMulti_v7J_128 evalPointArr targetsArr evalPoint targets
    hV alg hO hN proofOf
  exact ⟨Ep1ProfileSpec.ep1Profile_all_meet_128pq .zkWhir,
    WhirTerminalPreset.expectedZkProofKiB_lt_500 .v7J,
    hs.2.2.2.1, hs.2.2.2.2⟩

/-- **End-to-End 128-bit PQ QROM-Q1 Soundness for Hop-4 Endpoint-1 `CDHZ25` ZOOK MSB (`489 KiB < 500 KiB`)**:
direct bridge to `CryptixProofs.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_verifyZkMulti_cdhz25_128`. -/
theorem ep1WhirTerminal_cdhz25_zk_qrom_soundness_128
    {W : Type*} [Fintype W]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    (evalPoint : Fin 20 → Fp5Model) (targets : Fin 20 → Fp5Model)
    {V : WhirQromX cdhz25ZkWhirLadder → WhirQromY cdhz25ZkWhirLadder → QState W → QState W}
    (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (WhirQromX cdhz25ZkWhirLadder × W)
      (WhirQromX cdhz25ZkWhirLadder) (WhirQromY cdhz25ZkWhirLadder))
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : COState (WhirQromX cdhz25ZkWhirLadder × W)
      (WhirQromX cdhz25ZkWhirLadder) (WhirQromY cdhz25ZkWhirLadder) → ByteArray)
    [DecidablePred (WhirForgeZk cdhz25ZkWhirLadder cdhz25ZkRound0
      [cdhz25ZkRound1, cdhz25ZkRound2, cdhz25ZkRound3] rfl WhirTerminalPreset.cdhz25.zkParams
      evalPointArr targetsArr evalPoint targets proofOf)] :
    let Forge := WhirForgeZk cdhz25ZkWhirLadder cdhz25ZkRound0
      [cdhz25ZkRound1, cdhz25ZkRound2, cdhz25ZkRound3] rfl WhirTerminalPreset.cdhz25.zkParams
      evalPointArr targetsArr evalPoint targets proofOf
    (Ep1ProfileSpec.ofProfile .zkWhir).meets128BitPq = true ∧
    WhirTerminalPreset.cdhz25.expectedZkProofKiB < ep1WhirMaxProofKiB ∧
    measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 := by
  have hs := exec_qrom_soundness_verifyZkMulti_cdhz25_128 evalPointArr targetsArr evalPoint targets
    hV alg hO hN proofOf
  exact ⟨Ep1ProfileSpec.ep1Profile_all_meet_128pq .zkWhir,
    WhirTerminalPreset.expectedZkProofKiB_lt_500 .cdhz25, hs.2⟩

/-- **End-to-End 128-bit PQ QROM-Q1 Soundness for Hop-4 Endpoint-1 Transparent `v7-J` (`425 KiB < 500 KiB`)**. -/
theorem ep1WhirTerminal_v7J_transparent_qrom_soundness_128
    {W : Type*} [Fintype W]
    (evalPointArr targetsArr : Array GoldilocksExt5)
    (evalPoint : Fin 20 → Fp5Model) (targets : Fin 20 → Fp5Model)
    {V : WhirQromX v7JWhirLadder → WhirQromY v7JWhirLadder → QState W → QState W}
    (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (WhirQromX v7JWhirLadder × W)
      (WhirQromX v7JWhirLadder) (WhirQromY v7JWhirLadder))
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (proofOf : COState (WhirQromX v7JWhirLadder × W)
      (WhirQromX v7JWhirLadder) (WhirQromY v7JWhirLadder) → ByteArray)
    [DecidablePred (WhirForgeTransparent v7JWhirLadder v7JRound0
      [v7JRound1, v7JRound2, v7JRound3] rfl WhirTerminalPreset.v7J.transparentParams
      evalPointArr targetsArr evalPoint targets proofOf)] :
    let Forge := WhirForgeTransparent v7JWhirLadder v7JRound0
      [v7JRound1, v7JRound2, v7JRound3] rfl WhirTerminalPreset.v7J.transparentParams
      evalPointArr targetsArr evalPoint targets proofOf
    (Ep1ProfileSpec.ofProfile .compact).meets128BitPq = true ∧
    measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 ∧
    measProb Forge (runAlg alg (Q + Nv)) < (1 : ℝ) := by
  have hs := exec_qrom_soundness_verifyTransparentMulti_v7J_128 evalPointArr targetsArr
    evalPoint targets hV alg hO hN proofOf
  exact ⟨Ep1ProfileSpec.ep1Profile_all_meet_128pq .compact, hs.2.2.2.1, hs.2.2.2.2⟩

/-- **Full-View Executable HVZK for Hop-4 Endpoint-1 `v7-J` ZOOK MSB (`479 KiB < 500 KiB`)**:
direct bridge to `CryptixProofs.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_hvzk_v7J` (`tvDist = 0`
on the joint `(C = 20 × 672 Round-0 MSB openings, ZOOK sumcheck)` view, zero antipodal-average
leakage, and `≤ 1 / 2^359` salted Merkle hiding on `L_0 = 2^24` leaves). -/
theorem ep1WhirTerminal_v7J_zk_hvzk
    {m d N_RO : ℕ} {Row Digest : Type}
    [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
    (hN : N_RO ≤ 2 ^ 128)
    (fs : Fin 20 → Polynomial Fp5Model)
    {xs : Fin 672 → Fp5Model} (hxs : Function.Injective xs) (hnz : ∀ i : Fin 672, xs i ≠ 0)
    {xsHalf : Fin 336 → Fp5Model} (hxsH : Function.Injective xsHalf)
    (hnzH : ∀ i : Fin 336, xsHalf i ≠ 0) (hanti : ∀ i j : Fin 336, xsHalf i ≠ -xsHalf j)
    {ρ : Fp5Model} (hρ : ρ ≠ 0) (wit : ZookView Fp5Model m d)
    (depth : ℕ) (rows : Fin (2 ^ (v7JParams .zk).zkExtParams.roundLeaves 0) → Row)
    (opened : Finset (Fin (2 ^ (v7JParams .zk).zkExtParams.roundLeaves 0)))
    (D : SaltedMerkleView (2 ^ (v7JParams .zk).zkExtParams.roundLeaves 0)
        Row Salt64 Digest opened →
      OracleComp (SaltedMerkleAns (2 ^ (v7JParams .zk).zkExtParams.roundLeaves 0)
        Row Salt64 Digest) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    (∀ c : Fin 20,
      IsUniformPushforward (fun r : Fin (2 ^ 20) → Fp5Model => fun i : Fin 336 =>
        ((msbBlindPoly (2 ^ 20) (fs c) r).eval (xsHalf i) +
          (msbBlindPoly (2 ^ 20) (fs c) r).eval (-xsHalf i)) * (2 : Fp5Model)⁻¹)) ∧
    tvDist
      (fun q : (Fin 20 → Fin (2 ^ 20) → Fp5Model) × ZookView Fp5Model m d =>
        (fun c : Fin 20 => fun i : Fin 672 => (msbBlindPoly (2 ^ 20) (fs c) (q.1 c)).eval (xs i),
         zookRealView ρ wit q.2))
      (fun q : (Fin 20 → Fin 672 → Fp5Model) × ZookView Fp5Model m d =>
        (q.1, zookSimView (F := Fp5Model) (m := m) (d := d) q.2)) = 0 ∧
    |realSaltedMerkleGame depth rows opened D -
      idealSaltedMerkleGame depth opened (fun i => rows i.1) D| ≤ 1 / (2 : ℝ) ^ 359 := by
  have hz := exec_whir_zk_hvzk_v7J hN fs hxs hnz hxsH hnzH hanti hρ wit depth rows opened D hD
  exact ⟨hz.2.2.2.2.2.2.1, hz.2.2.2.2.2.2.2.1, hz.2.2.2.2.2.2.2.2⟩

/-- **Full-View Executable HVZK for Hop-4 Endpoint-1 `CDHZ25` ZOOK MSB (`489 KiB < 500 KiB`)**. -/
theorem ep1WhirTerminal_cdhz25_zk_hvzk
    {m d N_RO : ℕ} {Row Digest : Type}
    [DecidableEq Row] [DecidableEq Digest] [Fintype Digest] [Nonempty Digest]
    (hN : N_RO ≤ 2 ^ 128)
    (fs : Fin 20 → Polynomial Fp5Model)
    {xs : Fin 688 → Fp5Model} (hxs : Function.Injective xs) (hnz : ∀ i : Fin 688, xs i ≠ 0)
    {ρ : Fp5Model} (hρ : ρ ≠ 0) (wit : ZookView Fp5Model m d)
    (depth : ℕ) (rows : Fin (2 ^ (cdhz25Params .zk).zkExtParams.roundLeaves 0) → Row)
    (opened : Finset (Fin (2 ^ (cdhz25Params .zk).zkExtParams.roundLeaves 0)))
    (D : SaltedMerkleView (2 ^ (cdhz25Params .zk).zkExtParams.roundLeaves 0)
        Row Salt64 Digest opened →
      OracleComp (SaltedMerkleAns (2 ^ (cdhz25Params .zk).zkExtParams.roundLeaves 0)
        Row Salt64 Digest) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    tvDist
      (fun q : (Fin 20 → Fin (2 ^ 20) → Fp5Model) × ZookView Fp5Model m d =>
        (fun c : Fin 20 => fun i : Fin 688 => (msbBlindPoly (2 ^ 20) (fs c) (q.1 c)).eval (xs i),
         zookRealView ρ wit q.2))
      (fun q : (Fin 20 → Fin 688 → Fp5Model) × ZookView Fp5Model m d =>
        (q.1, zookSimView (F := Fp5Model) (m := m) (d := d) q.2)) = 0 ∧
    |realSaltedMerkleGame depth rows opened D -
      idealSaltedMerkleGame depth opened (fun i => rows i.1) D| ≤ 1 / (2 : ℝ) ^ 359 := by
  have hz := exec_whir_zk_hvzk_cdhz25 hN fs hxs hnz hρ wit depth rows opened D hD
  exact ⟨hz.2.2.2.1, hz.2.2.2.2⟩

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

/-! ## 4. Executable `#guard` Tests (Real Pure-Lean Prover + Bad Mode / Version / Trailing / `P0-1.1` Forgery) -/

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

/-- Real small-domain `v7-whir-128-zk` proof produced by `Cryptix.CertiWHIR.Prover.proveZkMulti`. -/
def smallValidZkOutput : Option Cryptix.CertiWHIR.Prover.WhirZkProofOutput :=
  Cryptix.CertiWHIR.Prover.proveZkMulti smallTestZkParams smallTestCols smallTestEvalPoint
    "ep1-whir-terminal-zk-seed".toUTF8 true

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

-- 1. Real ZOOK MSB `[0xF9, 0x05, 0x00, 0x06]` proof accepts AND satisfies `< 500 KiB` cap
#guard match smallValidZkOutput with
  | some out =>
    out.proof.extract 0 4 == Cryptix.CertiWHIR.zkHeaderPrefix &&
    verifyEp1WhirZkWithParams smallTestZkParams ep1WhirMaxProofBytes
      smallTestEvalPoint out.targets out.proof
  | none => false

-- 2. Real transparent `[0xF9, 0x04, 0x00, 0x06]` proof accepts
#guard match smallValidTransparentOutput with
  | some out =>
    out.proof.extract 0 4 == Cryptix.CertiWHIR.transparentHeaderPrefix &&
    Cryptix.CertiWHIR.verifyTransparentMulti smallTestTransparentParams
      smallTestEvalPoint out.targets out.proof
  | none => false

-- 3. Bad mode byte (`0x04` instead of `0x05`) rejected fail-closed
#guard match smallValidZkOutput with
  | some out =>
    let badMode := out.proof.set! 1 0x04
    !verifyEp1WhirZkWithParams smallTestZkParams ep1WhirMaxProofBytes
      smallTestEvalPoint out.targets badMode
  | none => false

-- 4. Bad IxVersion (`[0x01, 0x00]` instead of `[0x00, 0x06]`) rejected fail-closed
#guard match smallValidZkOutput with
  | some out =>
    let badVer := (out.proof.set! 2 0x01).set! 3 0x00
    !verifyEp1WhirZkWithParams smallTestZkParams ep1WhirMaxProofBytes
      smallTestEvalPoint out.targets badVer
  | none => false

-- 5. Trailing byte (`proof.push 0x00`) rejected fail-closed (`front == back`)
#guard match smallValidZkOutput with
  | some out =>
    !verifyEp1WhirZkWithParams smallTestZkParams ep1WhirMaxProofBytes
      smallTestEvalPoint out.targets (out.proof.push 0x00)
  | none => false

-- 6. Truncated proof rejected fail-closed
#guard match smallValidZkOutput with
  | some out =>
    !verifyEp1WhirZkWithParams smallTestZkParams ep1WhirMaxProofBytes
      smallTestEvalPoint out.targets (out.proof.extract 0 (out.proof.size - 1))
  | none => false

-- 7. Oversized proof (`maxBytes = proof.size - 1`) rejected fail-closed
#guard match smallValidZkOutput with
  | some out =>
    !verifyEp1WhirZkWithParams smallTestZkParams (out.proof.size - 1)
      smallTestEvalPoint out.targets out.proof
  | none => false

-- 8. Bit flips in `root_0` (byte 4), `maskTarget` (byte 68), and back-cursor Merkle/salt (last byte) rejected
#guard match smallValidZkOutput with
  | some out =>
    !verifyEp1WhirZkWithParams smallTestZkParams ep1WhirMaxProofBytes
      smallTestEvalPoint out.targets (flipByteBit0 out.proof 4) &&
    !verifyEp1WhirZkWithParams smallTestZkParams ep1WhirMaxProofBytes
      smallTestEvalPoint out.targets (flipByteBit0 out.proof 68) &&
    !verifyEp1WhirZkWithParams smallTestZkParams ep1WhirMaxProofBytes
      smallTestEvalPoint out.targets (flipByteBit0 out.proof (out.proof.size - 1))
  | none => false

-- 9. Explicit `P0-1.1` forgery (false target + adaptive `maskTarget` against pre-observation `zookRho`) rejected!
#guard match smallValidZkOutput with
  | some out =>
    let (forgedTargets, forgedProof) :=
      forgeP011Attack smallTestZkParams smallTestEvalPoint out.targets out.proof
    !verifyEp1WhirZkWithParams smallTestZkParams ep1WhirMaxProofBytes
      smallTestEvalPoint forgedTargets forgedProof
  | none => false

/-! ## Strict Axiom Fences -/

/-- info: 'Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirTerminal_presets_under_500KiB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1WhirTerminal_presets_under_500KiB

/-- info: 'Ix.Cert.MultiStark.Ep1WhirTerminal.verifyEp1WhirZkTerminal_guards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1WhirZkTerminal_guards

/-- info: 'Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirTerminal_v7J_zk_qrom_soundness_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1WhirTerminal_v7J_zk_qrom_soundness_128

/-- info: 'Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirTerminal_cdhz25_zk_qrom_soundness_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1WhirTerminal_cdhz25_zk_qrom_soundness_128

/-- info: 'Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirTerminal_v7J_zk_hvzk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1WhirTerminal_v7J_zk_hvzk

/-- info: 'Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirTerminal_cdhz25_zk_hvzk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1WhirTerminal_cdhz25_zk_hvzk

/-- info: 'Ix.Cert.MultiStark.Ep1WhirTerminal.ep1WhirTerminal_p011_forgery_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1WhirTerminal_p011_forgery_soundness

end Ix.Cert.MultiStark.Ep1WhirTerminal
