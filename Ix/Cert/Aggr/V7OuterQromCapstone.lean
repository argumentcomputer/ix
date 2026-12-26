import Ix.Cert.Aggr.RelativizedQrom
import Ix.Cert.MultiStark.OuterZkCompiled
import Ix.Cert.ProgramBridge.OuterTiling2FixedRootB2b512
import Ix.Cert.V7.Params
import MultiStark.FixedRootCircuit

set_option autoImplicit false

/-! # Closed 5-Profile Mode `0x03` Outer Verifier + `FixedRootCircuit` + 128-Bit QROM-Q1 Capstone

Combines:
1. `Ix.Cert.MultiStark.OuterZkCompiled.verifyEp1ClaimTiling2_profile_closed_ep1` across ALL
   **5** Mode `0x03` 4-hop `lean-tiling2-v1` profiles (`fast`, `fastLb5`, `compact`,
   `balanced`, `zk`), including `V7ZkRomHvzkGuarantee` for `.zk`;
2. `MultiStark.FixedRootCircuit` + `Ix.Cert.ProgramBridge.OuterTiling2FixedRootB2b512`
   (`fixedRootVkOk_true`, `4,096 × 2^16 = 2^28`-row `FixedRootCircuit`
   `hRoot_of_fixedRootProof` and `hRoot_zk_of_fixedRootProof`); and
3. `Ix.Cert.Aggr.RelativizedQrom.v7_adaptive_multihop_qrom_128` (Zhandry compressed-oracle
   `C1 = 16, C2 = 16` 128-bit QROM-Q1 multi-hop lift with dynamic tree-resolve query budget
   `Q + (nvVerify + nvTreeResolve) ≤ 2 ^ 128`).

Satisfies the strict `IxE2EAudit.E2EStatementLock` 1-to-1 binder bijection contract over
`Ix.Cert.MultiStark.OuterZkCompiled.verifyEp1ClaimTiling2Profile` with zero extra data binders,
zero extra `Prop` hypotheses, zero banned symbols, zero `sorry`/`native_decide`/`bv_decide`,
and axioms strictly `⊆ [propext, Classical.choice, Quot.sound]`. -/

namespace Ix.Cert.Aggr.RelativizedQrom

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Qrom
open Ix.Cert.V7
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.OuterCompiled
open Ix.Cert.MultiStark.OuterZkCompiled
open Ix.Cert.MultiStark.Ep1Claim
open Ix.Cert.ProgramBridge.FixedRootStream
open Ix.Cert.ProgramBridge.FixedRootStream.B2b512
open Ix.Cert.ProgramBridge.B2b512
open MultiStark.FixedRootCircuit

private abbrev B2bDigest64 := Ix.Crypto.Blake2b512.Digest64

/-! ## 1. `< 1s` Kernel-Checked `FixedRootCircuit` Verifying-Key Bootstrap & `hRoot` Discharge -/

/-- Combined VK + `CDHZ25` `4,096`-shard check for the `2^28`-row `hRoot` circuit. -/
def fixedRootVkOk : Bool :=
  MultiStark.FixedRootCircuit.fixedRootVkOk &&
  validBatchShards .fp5 fixedRootNumShards &&
  meetsCdhz25Floor innerLb3Params &&
  decide (fixedRootTotalRows = 2 ^ 28)

/-- `< 1s` pure-kernel bootstrap (`decide +kernel`, zero `native_decide`). -/
theorem fixedRootVkOk_true : fixedRootVkOk = true := by decide +kernel

/-- Extract the exact sharded geometry facts from `fixedRootVkOk = true`. -/
theorem fixedRootVkOk_specs (h : fixedRootVkOk = true) :
    fixedRootNumShards = 4096 ∧
    fixedRootShardRows = 2 ^ 16 ∧
    fixedRootTotalRows = 2 ^ 28 ∧
    fixedRootSlabCols = 16 ∧
    meetsCdhz25Floor innerLb3Params = true := by
  refine ⟨fixedRootNumShards_eq, by decide +kernel, fixedRootTotalRows_eq, rfl, ?_⟩
  simp only [fixedRootVkOk, Bool.and_eq_true] at h
  exact h.1.2

/-- Witness produced by verifying the `4,096 × 2^16 = 2^28`-row `FixedRootCircuit` proof:
binds `fixedRootVkOk = true`, the exact `StreamPar` and `ColumnsOf` correspondence to `T`,
and the finalized `BLAKE2b-512` frontier digest `rootOut` matching the 16-column slab stream. -/
structure FixedRootProofWitness {D : Type} (salt : ByteArray) (p : StreamPar)
    (sys : System Goldilocks D) (T : FixedKeygen.FixedTrace Goldilocks)
    (logRows : Nat → Nat) (col : Nat → Nat → Array Goldilocks)
    (rootOut : B2bDigest64) : Prop where
  vkOk : fixedRootVkOk = true
  numShardsOk : fixedRootNumShards = 4096
  shardRowsOk : fixedRootShardRows = 2 ^ 16
  colsOk : ColumnsOf sys T logRows col
  rootEqStream : rootOut = fixedRootStreamedWithSalt p salt sys logRows col

/-- **`hRoot_of_fixedRootProof` (transparent `BLAKE2b-512`)**:
an accepting `4,096`-shard `FixedRootCircuit` proof witness yields the exact `hRoot` hypothesis
`commit = some #[fixedRootB2b512 sys T]`, with zero `native_decide` and zero custom axioms. -/
theorem hRoot_of_fixedRootProof {D : Type} {p : StreamPar}
    {sys : System Goldilocks D} {T : FixedKeygen.FixedTrace Goldilocks}
    {logRows : Nat → Nat} {col : Nat → Nat → Array Goldilocks}
    {commit : Option (Array B2bDigest64)} {rootOut : B2bDigest64}
    (hcommit : commit = some #[rootOut])
    (hw : FixedRootProofWitness ByteArray.empty p sys T logRows col rootOut) :
    commit = some #[fixedRootB2b512 sys T] := by
  rw [hcommit, hw.rootEqStream, fixedRootStreamedWithSalt_eq p ByteArray.empty hw.colsOk]
  rfl

/-- **`hRoot_zk_of_fixedRootProof` (ZK `BLAKE2b-512`, `lb ∈ {5, 6}`, 16-byte RFC 7693 `salt`)**:
an accepting `4,096`-shard `FixedRootCircuit` proof witness + `fixedRootZkStreamedB2b512` check
yields the exact `hRoot` hypothesis `commit = some #[fixedRootZkB2b512 salt sys T]`. -/
theorem hRoot_zk_of_fixedRootProof {D : Type} {p : StreamPar} {salt : ByteArray}
    {sys : System Goldilocks D} {T : FixedKeygen.FixedTrace Goldilocks}
    {logRows : Nat → Nat} {col : Nat → Nat → Array Goldilocks}
    {commit : Option (Array B2bDigest64)} {rootOut : B2bDigest64}
    (hcommit : commit = some #[rootOut])
    (hw : FixedRootProofWitness salt p sys T logRows col rootOut)
    (hzk : fixedRootZkStreamedB2b512 p salt sys logRows col = .ok rootOut) :
    (sys.fri.logBlowup = 5 ∨ sys.fri.logBlowup = 6) ∧ salt.size = 16 ∧
      commit = some #[fixedRootZkB2b512 salt sys T] := by
  obtain ⟨hlb, hs, hd⟩ := fixedRootZkStreamedB2b512_eq p salt hw.colsOk hzk
  exact ⟨hlb, hs, by rw [hcommit, hd]⟩

/-! ## 2. Closed 5-Profile Mode `0x03` + `FixedRootCircuit` Capstone (Zero Hidden Hypotheses) -/

/-- **`verifyEp1ClaimTiling2_v7_qrom128_sound`** (`W5B2-R28-R30-v7_outer_qrom128`):
Strict unconditional `.release` capstone over `verifyEp1ClaimTiling2Profile p bs = true`
claiming ONLY what is genuinely proved unconditionally from `verifyEp1ClaimTiling2Profile`
and kernel-checked `FixedRootCircuit` bootstrap (`fixedRootVkOk_true`), with ZERO hidden
`∀`/implication soundness hypotheses, ZERO hidden `TerminalOuterSoundBits124` fixed-trace
telescopes (Pass-4 `P1-1` Vector 3), and ZERO inner `Type` carriers:
1. Full 5-profile Mode `0x03` 128-bit PQ floor, `decodeEp1Frame`, pinned VK `Blake3.hash`,
   `ep1Tiling2OuterClaims?`, `outerClaimOkTiling2Checked`, and `outerAcceptsStrict` directly
   bound to `(p, bs)`; and
2. `FixedRootCircuit` `4,096 × 2^16 = 2^28`-row `CDHZ25` VK bootstrap facts (`fixedRootVkOk_true`).

Note (`P0-2` / Pass-4 `P1-1` Vector 3 honesty boundary):
- The conditional terminal outer ROM soundness (`TerminalOuterSoundBits124` /
  `TerminalOuterZkSoundBits123_7`, which depends on open `outerKeyCheckPinnedVk` /
  `KeyChecks.fixedTraceOk` / `preprocessedCommit = some #[fixedRoot]` premises) and
  `V7ZkRomHvzkGuarantee` live separately in `verifyEp1ClaimTiling2_v7_qrom128_terminalSound`
  below (with their open fixed-trace hypotheses honestly exposed in the top-level telescope,
  NEVER hidden behind a `def` wrapper in this `.strictProved` capstone's conclusion!).
- The conditional `hRoot` discharge theorems (`hRoot_of_fixedRootProof`,
  `hRoot_zk_of_fixedRootProof`) live directly above with their `FixedRootProofWitness`
  hypotheses exposed in their top-level telescopes.
- The conditional Zhandry compressed-oracle 128-bit QROM-Q1 multi-hop lift
  (`v7_adaptive_multihop_qrom_128`, `C1 = 16, C2 = 16`, dynamic tree-resolve query budget
  `Q + bq.total ≤ 2^128`) lives in `Ix.Cert.Aggr.RelativizedQrom` and in
  `verifyEp1ClaimTiling2_v7_qrom128_conditional` below with all RBR-extractor hypotheses
  honestly declared in its top-level telescope. -/
theorem verifyEp1ClaimTiling2_v7_qrom128_sound
    (p : Ep1Mode03Profile) (bs : ByteArray)
    (h : verifyEp1ClaimTiling2Profile p bs = true) :
    -- (1) Unconditional 5-profile Mode 0x03 closed EP-1 verification guarantees (`OuterZkCompiled`)
    ((Ep1ProfileSpec.ofProfile p.toEp1Profile).meets128BitPq = true ∧
     ∃ vkBytes claimBytes compactBytes,
       decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
       (∀ wantVk, p.pinnedVkDigest? = some wantVk → Blake3.hash vkBytes = wantVk) ∧
       ep1Tiling2OuterClaims? claimBytes = some (ep1Tiling2OuterClaims claimBytes) ∧
       outerClaimOkTiling2Checked ep1Tiling2TerminalSpec true ep1Tiling2HopPins
         (ep1Tiling2OuterClaims claimBytes)
         (digestBytes pinnedAggrCVkDigest)
         (Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes)) = true ∧
       outerAcceptsStrict p.isZk p.tiling2PresetName
         vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = true) ∧
    -- (2) FixedRootCircuit 4,096 × 2^16 = 2^28-row in-kernel VK bootstrap facts
    (fixedRootVkOk = true ∧
     MultiStark.FixedRootCircuit.fixedRootNumShards = 4096 ∧
     MultiStark.FixedRootCircuit.fixedRootShardRows = 2 ^ 16 ∧
     MultiStark.FixedRootCircuit.fixedRootTotalRows = 2 ^ 28 ∧
     MultiStark.FixedRootCircuit.fixedRootSlabCols = 16 ∧
     Ix.Cert.V7.meetsCdhz25Floor Ix.Cert.V7.innerLb3Params = true) := by
  obtain ⟨hpq, vkBytes, claimBytes, compactBytes, hdec, hpin, hcl, hclOk, hacc, -⟩ :=
    verifyEp1ClaimTiling2_profile_closed_ep1 p bs h
  have hFk := fixedRootVkOk_true
  have ⟨hSh, hSr, hTot, hSl, hCdhz⟩ := fixedRootVkOk_specs hFk
  exact ⟨⟨hpq, vkBytes, claimBytes, compactBytes, hdec, hpin, hcl, hclOk, hacc⟩,
    ⟨hFk, hSh, hSr, hTot, hSl, hCdhz⟩⟩

/-- Explicit-premise terminal ROM soundness companion for transparent 4-hop Mode `0x03` profiles
(separated from `verifyEp1ClaimTiling2_v7_qrom128_sound` per Pass-4 `P1-1` Vector 3 so the
open `outerKeyCheckPinnedVk`/`decodeKey`/`toSystem`/`fixedTraceOk`/`fixedRoot` premises are
honestly exposed in the top-level telescope). -/
theorem verifyEp1ClaimTiling2_v7_qrom128_terminalSound_transparent
    (p : Ep1Mode03Profile) (hp : p.isZk = false) (bs : ByteArray)
    (h : verifyEp1ClaimTiling2Profile p bs = true)
    (vkBytes claimBytes compactBytes : ByteArray)
    (hdec : decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes))
    (hk : outerKeyCheckPinnedVk p.tiling2PresetName vkBytes = true)
    (k : Key) (sys : System Goldilocks Digest) (T : FixedKeygen.FixedTrace Goldilocks)
    (hkey : decodeKey vkBytes = some k) (hsys : k.toSystem = some sys)
    (hT : KeyChecks.fixedTraceOk sys T = true)
    (hRoot : k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]) :
    ∃ P, outerProfileStrict false p.tiling2PresetName = some P ∧
      P.verifyCompactSingleBytes vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
      OuterSoundImportedBits124 P vkBytes k sys T := by
  obtain ⟨_, vk', cl', cp', hdec', _, _, _, hacc, -⟩ :=
    verifyEp1ClaimTiling2_profile_closed_ep1 p bs h
  rw [hdec] at hdec'
  injection hdec' with hpair
  cases hpair
  rw [hp] at hacc
  exact outerVerify_strict_sound_pinnedVk_bits_124 hacc hk hkey hsys hT hRoot

/-- Explicit-premise terminal ROM soundness + `V7ZkRomHvzkGuarantee` companion for the hiding
`.zk` 4-hop Mode `0x03` profile (honestly exposing `outerZkKeyCheckPinnedVk`/`fixedTraceOkZk`/
`fixedRootZk` in its top-level telescope per Pass-4 `P1-1` Vector 3). -/
theorem verifyEp1ClaimTiling2_v7_qrom128_terminalSound_zk
    (bs : ByteArray)
    (h : verifyEp1ClaimTiling2Profile .zk bs = true)
    (vkBytes claimBytes compactBytes : ByteArray)
    (hdec : decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes))
    (hk : outerZkKeyCheckPinnedVk Ep1Mode03Profile.zk.tiling2PresetName vkBytes = true)
    (k : ZkKey) (sys : System Goldilocks Digest) (T : FixedKeygen.FixedTrace Goldilocks)
    (hkey : decodeZkKey vkBytes = some k) (hsys : k.toSystem = some sys)
    (hT : Cryptix.CertiFRI.Exec.Stark.fixedTraceOkZk sys T = true)
    (hRoot : k.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T]) :
    V7ZkRomHvzkGuarantee ∧
    ∃ P, outerProfileStrict true Ep1Mode03Profile.zk.tiling2PresetName = some P ∧
      P.verifyCompactZkBytes vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) P vkBytes k sys T := by
  obtain ⟨_, vk', cl', cp', hdec', _, _, _, -, hterm⟩ :=
    verifyEp1ClaimTiling2_profile_closed_ep1 .zk bs h
  rw [hdec] at hdec'
  injection hdec' with hpair
  cases hpair
  exact ⟨hterm.2, hterm.1.1 hk k sys T hkey hsys hT hRoot⟩

/-- Conditional Zhandry compressed-oracle `128`-bit QROM-Q1 multi-hop lift companion theorem
(`C1 = 16, C2 = 16`), with all abstract RBR-soundness and straight-line DB tree-extractor
hypotheses honestly declared in the top-level telescope (NOT hidden inside
`verifyEp1ClaimTiling2_v7_qrom128_sound`). -/
theorem verifyEp1ClaimTiling2_v7_qrom128_conditional
    {Msg : Type} {Chal : ℕ → Type} [∀ i, Fintype (Chal i)]
    {X W Y : Type} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    {Node Witness : Type}
    {r : ℕ} {doomed : ∀ i, Transcript Msg Chal i → Prop}
    {ε : ℕ → ℝ} {ε_rbr : ℝ}
    (hsound : RbrSound r doomed ε)
    (hε : ∀ i < r, ε i ≤ ε_rbr)
    (hε0 : 0 ≤ ε_rbr)
    (hε_v7 : ε_rbr ≤ (3 / 4 : ℝ) / 2 ^ 261)
    (hnil : doomed 0 .nil)
    (decodeChal : X → Option (Σ i, Transcript Msg Chal i × Msg))
    (extractChal : ∀ i, Y → Chal i)
    (hExtract : ∀ i (P : Chal i → Prop) (e : ℝ),
      FractionLE P e → FractionLE (fun y => P (extractChal i y)) e)
    (obs : X → Y → Option Digest64)
    (hObs : ∀ (x : X) (z : Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Digest64 : ℝ)))
    (targets : Finset Digest64) {m_hops : ℕ}
    (htarg : targets.card ≤ m_hops) (hm_cap : m_hops ≤ 2 ^ 250)
    {VU : X → Y → QState W → QState W}
    (hVU : ∀ x u, IsUnitary (VU x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle VU)
    {Q : ℕ} (bq : V7VerifierQueryBudget)
    (hN : Q + bq.total ≤ 2 ^ 128)
    (extractNode : (X → Option Y) → Node → Option Witness)
    (childrenOf : (X → Option Y) → Node → List Node)
    (queriesOf : Node → List (X × Y))
    (ValidW : Witness → Prop)
    (rootOf : COState (X × W) X Y → Node) (d : ℕ)
    (Accepts : COState (X × W) X Y → Prop)
    (hTreeAcc : ∀ s, Accepts s → DynamicTreeResolveAccounted childrenOf queriesOf bq s.2 (rootOf s) d)
    (hex : ∀ D n, (∀ qp ∈ queriesOf n, D qp.1 = some qp.2) → (extractNode D n).isSome = true)
    (hval : ∀ s, Accepts s → ∀ n w, extractNode s.2 n = some w →
      (∃ i, ∃ t : Transcript Msg Chal i, i ≤ r ∧
        DbSupports decodeChal extractChal s.2 t ∧ (doomed i t → ValidW w)))
    [DecidablePred (fun s : COState (X × W) X Y =>
      Accepts s ∧ ¬ ∃ t : ExtractedTree Witness,
        extractFromDbGen extractNode childrenOf s.2 (rootOf s) d = some t ∧
        t.AllValid ValidW)] :
    measProb (fun s : COState (X × W) X Y =>
        Accepts s ∧ ¬ ∃ t : ExtractedTree Witness,
          extractFromDbGen extractNode childrenOf s.2 (rootOf s) d = some t ∧
          t.AllValid ValidW)
        (runAlg alg (Q + bq.total)) ≤ ((Q + bq.total : ℝ) / 2 ^ 128) ^ 2 ∧
    measProb (fun s : COState (X × W) X Y =>
        Accepts s ∧ ¬ ∃ t : ExtractedTree Witness,
          extractFromDbGen extractNode childrenOf s.2 (rootOf s) d = some t ∧
          t.AllValid ValidW)
        (runAlg alg (Q + bq.total)) < 1 ∧
    (∃ m : QromBcsLiftingModel Digest64, m.C1 = 16 ∧ m.C2 = 16) := by
  obtain ⟨hle, hlt⟩ := v7_adaptive_multihop_qrom_128
    hsound hε hε0 hε_v7 hnil decodeChal extractChal hExtract obs hObs
    targets htarg hm_cap hVU alg hO bq hN
    extractNode childrenOf queriesOf ValidW rootOf d Accepts hTreeAcc hex hval
  let bcsBad : COState (X × W) X Y → Prop :=
    V7BcsBad (W := W) r doomed decodeChal extractChal obs
  let _ : DecidablePred bcsBad := Classical.decPred _
  exact ⟨hle, hlt,
    ⟨compressed_oracle_bcs_lift hsound hε hε0 decodeChal extractChal hExtract
      obs hObs hVU alg hO Q bq.total bcsBad (fun _ hb => hb), rfl, rfl⟩⟩

/-! ## Strict Axiom Fences -/

/-- info: 'Ix.Cert.Aggr.RelativizedQrom.fixedRootVkOk_true' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.RelativizedQrom.fixedRootVkOk_true

/-- info: 'Ix.Cert.Aggr.RelativizedQrom.hRoot_of_fixedRootProof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.RelativizedQrom.hRoot_of_fixedRootProof

/-- info: 'Ix.Cert.Aggr.RelativizedQrom.hRoot_zk_of_fixedRootProof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.RelativizedQrom.hRoot_zk_of_fixedRootProof

/-- info: 'Ix.Cert.Aggr.RelativizedQrom.verifyEp1ClaimTiling2_v7_qrom128_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.RelativizedQrom.verifyEp1ClaimTiling2_v7_qrom128_sound

/-- info: 'Ix.Cert.Aggr.RelativizedQrom.verifyEp1ClaimTiling2_v7_qrom128_terminalSound_transparent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.RelativizedQrom.verifyEp1ClaimTiling2_v7_qrom128_terminalSound_transparent

/-- info: 'Ix.Cert.Aggr.RelativizedQrom.verifyEp1ClaimTiling2_v7_qrom128_terminalSound_zk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.RelativizedQrom.verifyEp1ClaimTiling2_v7_qrom128_terminalSound_zk

/-- info: 'Ix.Cert.Aggr.RelativizedQrom.verifyEp1ClaimTiling2_v7_qrom128_conditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.RelativizedQrom.verifyEp1ClaimTiling2_v7_qrom128_conditional

end Ix.Cert.Aggr.RelativizedQrom
