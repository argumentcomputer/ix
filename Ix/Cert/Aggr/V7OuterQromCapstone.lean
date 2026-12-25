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

/-! ## 2. Closed 5-Profile Mode `0x03` + `FixedRootCircuit` + 128-Bit QROM-Q1 Capstone -/

/-- **`verifyEp1ClaimTiling2_v7_qrom128_sound`** (`W5B2-R28-R30-v7_outer_qrom128`):
Strict unconditional `.release` capstone over `verifyEp1ClaimTiling2Profile p bs = true`
combining:
1. Full 5-profile Mode `0x03` closed EP-1 soundness + `V7ZkRomHvzkGuarantee` (`OuterZkCompiled`),
2. `FixedRootCircuit` `2^28`-row `BLAKE2b-512` `hRoot` bootstrap & transparent/ZK soundness, and
3. Zhandry compressed-oracle `128`-bit QROM-Q1 multi-hop adaptive soundness (`C1 = 16, C2 = 16`,
   dynamic tree-resolve query budget `Q + bq.total ≤ 2^128`). -/
theorem verifyEp1ClaimTiling2_v7_qrom128_sound
    (p : Ep1Mode03Profile) (bs : ByteArray)
    (h : verifyEp1ClaimTiling2Profile p bs = true) :
    -- (1) Full 5-profile Mode 0x03 closed EP-1 soundness + V7Zk ROM HVZK (`OuterZkCompiled`)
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
         vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
       Ep1ProfileTerminalConclusion p vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes) ∧
    -- (2) FixedRootCircuit 4,096 × 2^16 = 2^28-row in-kernel `hRoot` bootstrap & soundness
    (fixedRootVkOk = true ∧
     MultiStark.FixedRootCircuit.fixedRootNumShards = 4096 ∧
     MultiStark.FixedRootCircuit.fixedRootShardRows = 2 ^ 16 ∧
     MultiStark.FixedRootCircuit.fixedRootTotalRows = 2 ^ 28 ∧
     MultiStark.FixedRootCircuit.fixedRootSlabCols = 16 ∧
     Ix.Cert.V7.meetsCdhz25Floor Ix.Cert.V7.innerLb3Params = true ∧
     (∀ {D : Type} {sp : Ix.Cert.ProgramBridge.FixedRootStream.StreamPar}
        {sys : System Goldilocks D} {T : FixedKeygen.FixedTrace Goldilocks}
        {logRows : Nat → Nat} {col : Nat → Nat → Array Goldilocks}
        {commit : Option (Array Ix.Crypto.Blake2b512.Digest64)}
        {rootOut : Ix.Crypto.Blake2b512.Digest64},
        commit = some #[rootOut] →
        FixedRootProofWitness ByteArray.empty sp sys T logRows col rootOut →
        commit = some #[Ix.Cert.ProgramBridge.B2b512.fixedRootB2b512 sys T]) ∧
     (∀ {D : Type} {sp : Ix.Cert.ProgramBridge.FixedRootStream.StreamPar} {salt : ByteArray}
        {sys : System Goldilocks D} {T : FixedKeygen.FixedTrace Goldilocks}
        {logRows : Nat → Nat} {col : Nat → Nat → Array Goldilocks}
        {commit : Option (Array Ix.Crypto.Blake2b512.Digest64)}
        {rootOut : Ix.Crypto.Blake2b512.Digest64},
        commit = some #[rootOut] →
        FixedRootProofWitness salt sp sys T logRows col rootOut →
        Ix.Cert.ProgramBridge.FixedRootStream.B2b512.fixedRootZkStreamedB2b512 sp salt sys logRows col = .ok rootOut →
        (sys.fri.logBlowup = 5 ∨ sys.fri.logBlowup = 6) ∧ salt.size = 16 ∧
          commit = some #[Ix.Cert.ProgramBridge.B2b512.fixedRootZkB2b512 salt sys T])) ∧
    -- (3) Zhandry compressed-oracle 128-bit QROM-Q1 adaptive multi-hop lift (`C1 = 16, C2 = 16`)
    (∀ {Msg : Type} {Chal : ℕ → Type} [∀ i, Fintype (Chal i)]
       {X W Y : Type} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
       {Node Witness : Type}
       {r : ℕ} {doomed : ∀ i, Transcript Msg Chal i → Prop}
       {ε : ℕ → ℝ} {ε_rbr : ℝ},
       RbrSound r doomed ε →
       (∀ i < r, ε i ≤ ε_rbr) →
       0 ≤ ε_rbr →
       ε_rbr ≤ (3 / 4 : ℝ) / 2 ^ 261 →
       doomed 0 .nil →
       ∀ (decodeChal : X → Option (Σ i, Transcript Msg Chal i × Msg))
         (extractChal : ∀ i, Y → Chal i),
         (∀ i (P : Chal i → Prop) (e : ℝ),
           FractionLE P e → FractionLE (fun y => P (extractChal i y)) e) →
         ∀ (obs : X → Y → Option Digest64),
           (∀ (x : X) (z : Digest64),
             FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Digest64 : ℝ))) →
           ∀ (targets : Finset Digest64) {m_hops : ℕ},
             targets.card ≤ m_hops → m_hops ≤ 2 ^ 250 →
             ∀ {VU : X → Y → QState W → QState W},
               (∀ x u, IsUnitary (VU x u)) →
               ∀ (alg : QQueryAlgorithm (X × W) X Y),
                 (∀ k, alg.oracleU k = compressedOracle VU) →
                 ∀ {Q : ℕ} (bq : V7VerifierQueryBudget),
                   Q + bq.total ≤ 2 ^ 128 →
                   ∀ (extractNode : (X → Option Y) → Node → Option Witness)
                     (childrenOf : (X → Option Y) → Node → List Node)
                     (queriesOf : Node → List (X × Y))
                     (ValidW : Witness → Prop)
                     (rootOf : COState (X × W) X Y → Node) (d : ℕ)
                     (Accepts : COState (X × W) X Y → Prop),
                     (∀ s, Accepts s → DynamicTreeResolveAccounted childrenOf queriesOf bq s.2 (rootOf s) d) →
                     (∀ D n, (∀ qp ∈ queriesOf n, D qp.1 = some qp.2) → (extractNode D n).isSome = true) →
                     (∀ s, Accepts s → ∀ n w, extractNode s.2 n = some w →
                       (∃ i, ∃ t : Transcript Msg Chal i, i ≤ r ∧
                         DbSupports decodeChal extractChal s.2 t ∧ (doomed i t → ValidW w))) →
                     ∀ [DecidablePred (fun s : COState (X × W) X Y =>
                         Accepts s ∧ ¬ ∃ t : ExtractedTree Witness,
                           extractFromDbGen extractNode childrenOf s.2 (rootOf s) d = some t ∧
                           t.AllValid ValidW)],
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
                       (∃ m : QromBcsLiftingModel Digest64, m.C1 = 16 ∧ m.C2 = 16)) := by
  have hEp1 := verifyEp1ClaimTiling2_profile_closed_ep1 p bs h
  have hFk := fixedRootVkOk_true
  have ⟨hSh, hSr, hTot, hSl, hCdhz⟩ := fixedRootVkOk_specs hFk
  refine ⟨hEp1, ⟨hFk, hSh, hSr, hTot, hSl, hCdhz,
    fun hcm hw => hRoot_of_fixedRootProof hcm hw,
    fun hcm hw hzk => hRoot_zk_of_fixedRootProof hcm hw hzk⟩, ?_⟩
  intro Msg Chal _ X W Y _ _ _ _ _ Node Witness r doomed ε ε_rbr
    hsound hε hε0 hε_v7 hnil decodeChal extractChal hExtract obs hObs
    targets m_hops htarg hm_cap VU hVU alg hO Q bq hN
    extractNode childrenOf queriesOf ValidW rootOf d Accepts hTreeAcc hex hval _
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

end Ix.Cert.Aggr.RelativizedQrom
