import IxCCAiur.Compression.ChainModels
import Mathlib.Data.Fintype.Pigeonhole

/-! # Audit: closed-existential escape clauses are vacuous

An earlier form of the compiled L3 chain theorems (`l3_ixcc_compiled_chain_sound_bn254`,
`l3_ixcc_compiled_chain_sound_bls12381`, and their `linked_evalAbi` corollaries) concluded
`Escape ∨ Chain`, where the escape predicate contained the disjunct
`∃ a b : List UInt8, Blake3Collision a b` ("some BLAKE3 collision exists"). BLAKE3 maps the
infinite type of byte lists to 32-byte digests, so that disjunct is a theorem
(`exists_blake3Collision`), the escape predicate holds outright, and the conclusion follows from
`Or.inl` without any hypothesis. Those theorems were removed; the chain is now stated as a
probability bound over one run (`RunChain.l3_run_chain_sound_bn254`), whose escape events
name the byte strings the run produced.

This file keeps the finding checkable: `EscapeBN254` and `EscapeBLS12381` are copies of the
removed escape predicates, and `escapeBN254_holds`, `escapeBLS12381_holds` prove them for all
arguments. An escape clause carries information only if it names values produced by the run.

It also records two findings about the form of assumptions:

* `not_blake3CollisionResistant_all`: collision resistance of a fixed hash against the class of
  all adversaries is false, so the adversary class of `Blake3CollisionResistant` must be read
  as a time bound.
* `perfectExtraction_false_of_computationally_sound`: a hypothesis "every accepted proof has a
  witness" (`PerfectExtraction`), as in the superseded deterministic chains, is false for an
  argument that is knowledge sound only against feasible adversaries.

The axiom pins and signature locks at the end fix the restated headline theorems.
-/

set_option autoImplicit false

namespace IxCCAiur.Compression.ChainAudit

open Ix.Cert.AiurCompression
open Ix.Cert.Compression.Foreign (BN254Fr)
open Ix.Cert.Compression.OuterRelation (BilinearPairing)
open Ix.Cert.Compression.Bls12381.Field (BLS12381Fr)
open Ix.Cert.Compression.Bls12381.OuterRelation (Bls12381BilinearPairing)
open IxCCAiur.Compression.KzgPairingSpec (KzgBlake3Collision)
open IxCCAiur.Compression.EndToEndChain

/-- BLAKE3 has a collision on byte lists. -/
theorem exists_blake3Collision : ∃ a b : List UInt8, Blake3Collision a b := by
  let f : List UInt8 → (Fin 32 → Fin 256) := fun l i =>
    ⟨((Blake3.Pure.digest l)[i]).toNat, UInt8.toNat_lt _⟩
  obtain ⟨a, b, hne, hfab⟩ := Finite.exists_ne_map_eq_of_infinite f
  refine ⟨a, b, hne, Vector.ext fun i hi => ?_⟩
  have h := congrFun hfab ⟨i, hi⟩
  simp only [f, Fin.mk.injEq] at h
  exact UInt8.toNat_inj.mp h

/-- The escape predicate of the removed BN254 chain theorem. -/
def EscapeBN254 {sha256 : List UInt8 → List UInt8} {bp : BilinearPairing}
    {vk : AiurScsVerifyingKey bp sha256} {stmtLow stmtHigh : Nat}
    (acc : AiurScsOuterAccepted vk stmtLow stmtHigh) : Prop :=
  Sha256Collision sha256 acc.provenScsBytes vk.scsBytes ∨
  Sha256Collision sha256 acc.provenPairingBytes vk.pairingBytes ∨
  (∃ a b : KzgWire.ByteList, KzgBlake3Collision a b) ∨
  (∃ a b : List UInt8, Blake3Collision a b) ∨
  (∃ (w₂ : BN254Fr) (prevAcc cur₂ : bp.G1 × bp.G1),
    bn254DeferredVal bp vk.expectedSpec.anchors (bn254FoldStep bp w₂ prevAcc cur₂) = 1 ∧
    (Finset.univ.filter fun w' : BN254Fr =>
      bn254DeferredVal bp vk.expectedSpec.anchors (bn254FoldStep bp w' prevAcc cur₂) = 1).card ≤ 1)

/-- The escape predicate of the removed BLS12-381 chain theorem. -/
def EscapeBLS12381 {bp : Bls12381BilinearPairing} (anchors : bp.G2 × bp.G2) : Prop :=
  (∃ a b : KzgWire.ByteList, KzgBlake3Collision a b) ∨
  (∃ a b : List UInt8, Blake3Collision a b) ∨
  (∃ (w₂ : BLS12381Fr) (prevAcc cur₂ : bp.G1 × bp.G1),
    BlsPairInSubgroup bp prevAcc ∧
    BlsPairInSubgroup bp cur₂ ∧
    bls12381DeferredVal bp anchors (bls12381FoldStep bp w₂ prevAcc cur₂) = 1 ∧
    (Finset.univ.filter fun w' : BLS12381Fr =>
      bls12381DeferredVal bp anchors (bls12381FoldStep bp w' prevAcc cur₂) = 1).card ≤ 1)

/-- The BN254 escape predicate holds for every accepted outer proof. -/
theorem escapeBN254_holds {sha256 : List UInt8 → List UInt8} {bp : BilinearPairing}
    {vk : AiurScsVerifyingKey bp sha256} {stmtLow stmtHigh : Nat}
    (acc : AiurScsOuterAccepted vk stmtLow stmtHigh) : EscapeBN254 acc :=
  Or.inr (Or.inr (Or.inr (Or.inl exists_blake3Collision)))

/-- The BLS12-381 escape predicate holds for all anchors. -/
theorem escapeBLS12381_holds {bp : Bls12381BilinearPairing} (anchors : bp.G2 × bp.G2) :
    EscapeBLS12381 anchors :=
  Or.inr (Or.inl exists_blake3Collision)

/-! ## Collision resistance of a fixed hash against all adversaries is false -/

open Ix.Cert.Crypto in
/-- `Blake3CollisionResistant` fails for the class of all adversaries with any error below `1`:
the constant adversary that outputs a collision (which exists, `exists_blake3Collision`) wins
on every sample point. The class must be read as a bound on running time. -/
theorem not_blake3CollisionResistant_all {Ω : Type} [Fintype Ω] [Nonempty Ω] (S : Setting Ω)
    {ε : ℝ} (hε : ε < 1) : ¬ RunChain.Blake3CollisionResistant S (fun _ => True) ε := by
  obtain ⟨a, b, h⟩ := exists_blake3Collision
  intro hR
  have h1 := hR (Adversary.const (a, b)) trivial
  simp only [Adversary.output_const] at h1
  rw [prob_eq_one_of_forall fun _ => h] at h1
  linarith

/-! ## Perfect extraction is false for computationally sound arguments

The superseded chain theorems (`EndToEndChain.l3_loweredStark_chain_sound_bn254`,
`Ix.Cert.AiurCompression.aiur_compression_l3_bn254_sound`) take as hypotheses structure fields
of the form "every accepted proof has a witness" (`PerfectExtraction`). An argument that is
sound only against feasible adversaries has accepted proofs without witnesses, so for it these
fields are false. The toy argument below is knowledge sound with error `0` against every
adversary that does not output its one accepted proof, yet `PerfectExtraction` fails for it. -/

open Ix.Cert.Crypto in
/-- The `∀`-field form of extraction: every accepted proof of a statement has a witness. -/
def PerfectExtraction {Ω : Type} (K : KsSpec Ω) : Prop :=
  ∀ ω x π, K.verify ω x π → ∃ w, K.rel ω x w

open Ix.Cert.Crypto in
/-- A toy argument: proofs are booleans, the verifier accepts `true`, and no statement has a
witness. -/
def toyTrapdoorSpec (Ω : Type) (S : Setting Ω) : KsSpec Ω where
  setting := S
  Stmt := Unit
  Proof := Bool
  Rep := Unit
  Wit := Unit
  verify _ _ π := π = true
  repValid _ _ := True
  rel _ _ _ := False

open Ix.Cert.Crypto in
/-- The adversaries that never output the accepted proof (standing in for the feasible ones). -/
def ToyFeasible {Ω : Type} (S : Setting Ω) (A : (toyTrapdoorSpec Ω S).Adv) : Prop :=
  ∀ ω, (A.output ω).2.1 = false

open Ix.Cert.Crypto in
/-- **Perfect extraction fails for a computationally sound argument.** The toy argument is
knowledge sound with error `0` against `ToyFeasible`, and `PerfectExtraction` is false for it. -/
theorem perfectExtraction_false_of_computationally_sound {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (S : Setting Ω) :
    KnowledgeSoundAgainst (toyTrapdoorSpec Ω S) (ToyFeasible S) 0 ∧
      ¬ PerfectExtraction (toyTrapdoorSpec Ω S) := by
  refine ⟨fun A hA _ => ⟨fun _ => (), (prob_eq_zero_of_forall_not fun ω h => ?_).le⟩, ?_⟩
  · have hv : (A.output ω).2.1 = true := h.1
    rw [hA ω] at hv
    exact Bool.false_ne_true hv
  · intro h
    obtain ⟨_, hw⟩ := h (Classical.arbitrary Ω) () true rfl
    exact hw

/-! ## Axiom pins for the run-indexed chain -/

/-- info: 'IxCCAiur.Compression.ChainAudit.escapeBN254_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.ChainAudit.escapeBN254_holds

/-- info: 'IxCCAiur.Compression.ChainAudit.escapeBLS12381_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.ChainAudit.escapeBLS12381_holds

/-- info: 'IxCCAiur.Compression.ChainAudit.exists_blake3Collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.ChainAudit.exists_blake3Collision

/-- info: 'IxCCAiur.Compression.RunChain.l3_run_chain_sound_bn254' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.RunChain.l3_run_chain_sound_bn254

/-- info: 'IxCCAiur.Compression.RunChain.l3_run_chain_sound_bn254_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.RunChain.l3_run_chain_sound_bn254_bits

/-- info: 'IxCCAiur.Compression.RunChain.Bls.l3_run_chain_sound_bls12381' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.RunChain.Bls.l3_run_chain_sound_bls12381

/-- info: 'IxCCAiur.Compression.RunChain.Bls.l3_run_chain_sound_bls12381_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.RunChain.Bls.l3_run_chain_sound_bls12381_bits

/-- info: 'IxCCAiur.Compression.ShplonkStageKs.shplonk_stage_knowledgeSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.ShplonkStageKs.shplonk_stage_knowledgeSound

/-- info: 'IxCCAiur.Compression.RunChain.ks43BN254_knowledgeSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.RunChain.ks43BN254_knowledgeSound

/-- info: 'IxCCAiur.Compression.RunChain.ks32BN254_knowledgeSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.RunChain.ks32BN254_knowledgeSound

/-- info: 'IxCCAiur.Compression.ShplonkAgm.verifyPacked_agm_extract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.ShplonkAgm.verifyPacked_agm_extract

/-- info: 'IxCCAiur.Compression.TerminalChain.verifyV1_terminal_to_stage4_bn254' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.TerminalChain.verifyV1_terminal_to_stage4_bn254

/-- info: 'IxCCAiur.Compression.RunChain.run_chain_core_bn254' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.RunChain.run_chain_core_bn254

/-- info: 'IxCCAiur.Compression.RunChain.Bls.run_chain_core_bls12381' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.RunChain.Bls.run_chain_core_bls12381

/-- info: 'IxCCAiur.Compression.ShplonkStageKs.shplonk_stage_extract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.ShplonkStageKs.shplonk_stage_extract

/-- info: 'IxCCAiur.Compression.ChainModels.bn254_chain_assumptions_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.ChainModels.bn254_chain_assumptions_consistent

/-- info: 'IxCCAiur.Compression.ChainModels.bn254_chain_assumptions_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.ChainModels.bn254_chain_assumptions_honest

/-- info: 'IxCCAiur.Compression.ChainModels.bls12381_chain_assumptions_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.ChainModels.bls12381_chain_assumptions_consistent

/-- info: 'IxCCAiur.Compression.ChainModels.bls12381_chain_assumptions_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.ChainModels.bls12381_chain_assumptions_honest

/-- info: 'IxCCAiur.Compression.ChainAudit.perfectExtraction_false_of_computationally_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.ChainAudit.perfectExtraction_false_of_computationally_sound

/-- info: 'IxCCAiur.Compression.ChainAudit.not_blake3CollisionResistant_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.ChainAudit.not_blake3CollisionResistant_all

/-! ## Signature locks

The printed statements of the restated headline theorems and of the heuristic assumptions,
with every proof and deep term printed in full. -/

set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 100000000
set_option pp.funBinderTypes true
set_option pp.fieldNotation false

/--
info: @RunChain.l3_run_chain_sound_bn254 : ∀ {Ω : Type} [inst : Fintype Ω] {sha256 : List UInt8 → List UInt8}
  {key : AiurScsTerminalKey sha256} {arg : TerminalArgument Ω} (P : RunChain.ChainParamsBN254)
  (anch :
    Ix.Cert.Crypto.Setting.SRS (TerminalArgument.setting arg) →
      BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P) × BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P))
  (g : BilinearPairing.G1 (RunChain.ChainParamsBN254.bp P)) (τOf : Ω → BN254Fr),
  ManifestPinned sha256 (RunChain.ChainParamsBN254.manifest P) →
    KzgPackedPure.FinalConfig.policyDigest (RunChain.ChainParamsBN254.cfg P) =
        KzgWire.blake3HashWords
          (KzgPairingSpec.uint8ListToByteList
            (PackedPolicy.encode (StageManifest.policy (RunChain.ChainParamsBN254.manifest P)))) →
      RunChain.CompilerBridgesBN254 key arg P anch →
        ∀
          (hHonest :
            ∀ (ω : Ω),
              ShplonkAgm.HonestAnchors (RunChain.ChainParamsBN254.bp P) g
                (anch (Ix.Cert.Crypto.Setting.srs (TerminalArgument.setting arg) ω)) (τOf ω))
          {PS : Ix.Cert.Crypto.KzgAgm.PairingSetting BN254Fr} {D : ℕ}
          (Kz : Ix.Cert.Crypto.KzgAgm.KzgSetting (TerminalArgument.setting arg) PS D),
          (∀ (ω : Ω), Ix.Cert.Crypto.KzgAgm.KzgSetting.τOf Kz ω = τOf ω) →
            ∀
              {BudQ :
                ℕ →
                  (Ix.Cert.Crypto.Setting.SRS (TerminalArgument.setting arg) →
                      Ix.Cert.Crypto.OracleComp (Ix.Cert.Crypto.Setting.Q (TerminalArgument.setting arg))
                        (Ix.Cert.Crypto.Setting.R (TerminalArgument.setting arg)) BN254Fr) →
                    Prop}
              {εQ : ℕ → ℝ},
              Ix.Cert.Crypto.KzgAgm.QDlogHard Kz BudQ εQ →
                ∀
                  {𝒜T :
                    Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                        (Vector UInt8 32 × List UInt8 × TerminalArgument.Rep arg) →
                      Prop}
                  {εT : ℝ},
                  PlonkBsb22KnowledgeSound key arg 𝒜T εT →
                    ∀
                      {𝒜43 :
                        Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                            (RunChain.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr)) →
                          Prop}
                      {εI43 : ℝ},
                      ShplonkStageKs.ShplonkIopKnowledgeSound
                          (RunChain.ks43BN254 (TerminalArgument.setting arg) P anch g τOf)
                          (RunChain.view43BN254 (TerminalArgument.setting arg) P anch g τOf hHonest) 𝒜43 εI43 →
                        ∀
                          {𝒜32 :
                            Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                                (RunChain.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr)) →
                              Prop}
                          {εI32 : ℝ},
                          ShplonkStageKs.ShplonkIopKnowledgeSound
                              (RunChain.ks32BN254 (TerminalArgument.setting arg) P anch g τOf)
                              (RunChain.view32BN254 (TerminalArgument.setting arg) P anch g τOf hHonest) 𝒜32 εI32 →
                            ∀
                              {𝒜21 :
                                Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                                    ((List UInt8 × List UInt8) × List UInt8 × Unit) →
                                  Prop}
                              {ε21 : ℝ},
                              RunChain.Stage21KnowledgeSound (TerminalArgument.setting arg) P 𝒜21 ε21 →
                                ∀
                                  {𝒜R :
                                    Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                                        ((List UInt8 × List UInt8) × List UInt8 × Unit) →
                                      Prop}
                                  {εR : ℝ},
                                  RunChain.RootKnowledgeSound (TerminalArgument.setting arg) P 𝒜R εR →
                                    ∀
                                      {𝒜K :
                                        Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                                            (KzgWire.ByteList × KzgWire.ByteList) →
                                          Prop}
                                      {εK : ℝ},
                                      RunChain.KzgBlake3CollisionResistant (TerminalArgument.setting arg) 𝒜K εK →
                                        ∀
                                          {𝒜B :
                                            Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                                                (List UInt8 × List UInt8) →
                                              Prop}
                                          {εB : ℝ},
                                          RunChain.Blake3CollisionResistant (TerminalArgument.setting arg) 𝒜B εB →
                                            ∀
                                              {𝒜F :
                                                Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                                                    (Option RunChain.FoldQuery) →
                                                  Prop}
                                              {εF : ℝ},
                                              RunChain.FoldChallengeBoundBN254 (TerminalArgument.setting arg)
                                                  (RunChain.ChainParamsBN254.bp P) (RunChain.ChainParamsBN254.M P) anch
                                                  𝒜F εF →
                                                ∀
                                                  (rep43 rep32 :
                                                    Ix.Cert.Crypto.Setting.SRS (TerminalArgument.setting arg) →
                                                      List UInt8 × List UInt8 × TerminalArgument.Rep arg →
                                                        KzgWire.G1Point → Polynomial BN254Fr)
                                                  {𝒜 :
                                                    Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                                                        (List UInt8 × List UInt8 × TerminalArgument.Rep arg) →
                                                      Prop},
                                                  RunChain.ChainClosureBN254 P anch rep43 rep32 𝒜 𝒜T 𝒜43 𝒜32 𝒜21 𝒜R 𝒜K
                                                      𝒜B 𝒜F →
                                                    ∀ (tQ43 tQ32 : ℕ),
                                                      (∀
                                                          (A :
                                                            Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                                                              (List UInt8 × List UInt8 × TerminalArgument.Rep arg)),
                                                          𝒜 A →
                                                            BudQ tQ43
                                                              (Ix.Cert.Crypto.Adversary.run
                                                                (ShplonkStageKs.rootReduction Kz
                                                                  (RunChain.view43BN254 (TerminalArgument.setting arg) P
                                                                    anch g τOf hHonest)
                                                                  (RunChain.adv43 P anch rep43 A)))) →
                                                        (∀
                                                            (A :
                                                              Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                                                                (List UInt8 × List UInt8 × TerminalArgument.Rep arg)),
                                                            𝒜 A →
                                                              BudQ tQ32
                                                                (Ix.Cert.Crypto.Adversary.run
                                                                  (ShplonkStageKs.rootReduction Kz
                                                                    (RunChain.view32BN254 (TerminalArgument.setting arg)
                                                                      P anch g τOf hHonest)
                                                                    (RunChain.adv32 P anch rep32 A)))) →
                                                          ∀
                                                            (A :
                                                              Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                                                                (List UInt8 × List UInt8 × TerminalArgument.Rep arg)),
                                                            𝒜 A →
                                                              (∀ (ω : Ω),
                                                                  TerminalArgument.repValid arg ω
                                                                    (Ix.Cert.Crypto.Adversary.output
                                                                      (RunChain.advTerminal P A) ω)) →
                                                                (∀ (ω : Ω) (Q : KzgWire.G1Point),
                                                                    ShplonkAgm.AgmRep (RunChain.ChainParamsBN254.M P) g
                                                                      (τOf ω) Q
                                                                      (rep43
                                                                        (Ix.Cert.Crypto.Setting.srs
                                                                          (TerminalArgument.setting arg) ω)
                                                                        (Ix.Cert.Crypto.Adversary.output A ω) Q)) →
                                                                  (∀ (ω : Ω) (Q : KzgWire.G1Point),
                                                                      ShplonkAgm.AgmRep (RunChain.ChainParamsBN254.M P)
                                                                        g (τOf ω) Q
                                                                        (rep32
                                                                          (Ix.Cert.Crypto.Setting.srs
                                                                            (TerminalArgument.setting arg) ω)
                                                                          (Ix.Cert.Crypto.Adversary.output A ω) Q)) →
                                                                    (Ix.Cert.Crypto.prob fun (ω : Ω) =>
                                                                        TerminalArgument.plonkVerify arg ω
                                                                            (AiurScsTerminalKey.vkBytes key)
                                                                            (terminalPublics
                                                                              (StatementPolicy.terminalDigest
                                                                                (RunChain.ChainParamsBN254.pol P)
                                                                                (StageManifest.rootKeyPin
                                                                                  (RunChain.ChainParamsBN254.manifest
                                                                                    P))
                                                                                (Prod.fst
                                                                                  (Ix.Cert.Crypto.Adversary.output A
                                                                                    ω))))
                                                                            (Prod.fst
                                                                              (Prod.snd
                                                                                (Ix.Cert.Crypto.Adversary.output A
                                                                                  ω))) ∧
                                                                          ¬RunChain.L3RunConclusionBN254 P
                                                                              (anch
                                                                                (Ix.Cert.Crypto.Setting.srs
                                                                                  (TerminalArgument.setting arg) ω))
                                                                              (Prod.fst
                                                                                (Ix.Cert.Crypto.Adversary.output A
                                                                                  ω))) ≤
                                                                      εQ tQ43 + εQ tQ32 + εT + εI43 + εI32 + ε21 + εR +
                                                                            εK +
                                                                          εB +
                                                                        εF
-/
#guard_msgs in
#check @IxCCAiur.Compression.RunChain.l3_run_chain_sound_bn254

/--
info: @RunChain.l3_run_chain_sound_bn254_bits : ∀ {Ω : Type} [inst : Fintype Ω] {sha256 : List UInt8 → List UInt8}
  {key : AiurScsTerminalKey sha256} {arg : TerminalArgument Ω} (P : RunChain.ChainParamsBN254)
  (anch :
    Ix.Cert.Crypto.Setting.SRS (TerminalArgument.setting arg) →
      BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P) × BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P))
  (g : BilinearPairing.G1 (RunChain.ChainParamsBN254.bp P)) (τOf : Ω → BN254Fr),
  ManifestPinned sha256 (RunChain.ChainParamsBN254.manifest P) →
    KzgPackedPure.FinalConfig.policyDigest (RunChain.ChainParamsBN254.cfg P) =
        KzgWire.blake3HashWords
          (KzgPairingSpec.uint8ListToByteList
            (PackedPolicy.encode (StageManifest.policy (RunChain.ChainParamsBN254.manifest P)))) →
      RunChain.CompilerBridgesBN254 key arg P anch →
        ∀
          (hHonest :
            ∀ (ω : Ω),
              ShplonkAgm.HonestAnchors (RunChain.ChainParamsBN254.bp P) g
                (anch (Ix.Cert.Crypto.Setting.srs (TerminalArgument.setting arg) ω)) (τOf ω))
          {PS : Ix.Cert.Crypto.KzgAgm.PairingSetting BN254Fr} {D : ℕ}
          (Kz : Ix.Cert.Crypto.KzgAgm.KzgSetting (TerminalArgument.setting arg) PS D),
          (∀ (ω : Ω), Ix.Cert.Crypto.KzgAgm.KzgSetting.τOf Kz ω = τOf ω) →
            ∀
              {BudQ :
                ℕ →
                  (Ix.Cert.Crypto.Setting.SRS (TerminalArgument.setting arg) →
                      Ix.Cert.Crypto.OracleComp (Ix.Cert.Crypto.Setting.Q (TerminalArgument.setting arg))
                        (Ix.Cert.Crypto.Setting.R (TerminalArgument.setting arg)) BN254Fr) →
                    Prop},
              (Ix.Cert.Crypto.KzgAgm.QDlogHard Kz BudQ fun (t : ℕ) => ↑t / 2 ^ 100) →
                ∀
                  {𝒜T :
                    Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                        (Vector UInt8 32 × List UInt8 × TerminalArgument.Rep arg) →
                      Prop}
                  {εT : ℝ},
                  PlonkBsb22KnowledgeSound key arg 𝒜T εT →
                    ∀
                      {𝒜43 :
                        Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                            (RunChain.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr)) →
                          Prop}
                      {εI43 : ℝ},
                      ShplonkStageKs.ShplonkIopKnowledgeSound
                          (RunChain.ks43BN254 (TerminalArgument.setting arg) P anch g τOf)
                          (RunChain.view43BN254 (TerminalArgument.setting arg) P anch g τOf hHonest) 𝒜43 εI43 →
                        ∀
                          {𝒜32 :
                            Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                                (RunChain.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr)) →
                              Prop}
                          {εI32 : ℝ},
                          ShplonkStageKs.ShplonkIopKnowledgeSound
                              (RunChain.ks32BN254 (TerminalArgument.setting arg) P anch g τOf)
                              (RunChain.view32BN254 (TerminalArgument.setting arg) P anch g τOf hHonest) 𝒜32 εI32 →
                            ∀
                              {𝒜21 :
                                Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                                    ((List UInt8 × List UInt8) × List UInt8 × Unit) →
                                  Prop}
                              {ε21 : ℝ},
                              RunChain.Stage21KnowledgeSound (TerminalArgument.setting arg) P 𝒜21 ε21 →
                                ∀
                                  {𝒜R :
                                    Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                                        ((List UInt8 × List UInt8) × List UInt8 × Unit) →
                                      Prop}
                                  {εR : ℝ},
                                  RunChain.RootKnowledgeSound (TerminalArgument.setting arg) P 𝒜R εR →
                                    ∀
                                      {𝒜K :
                                        Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                                            (KzgWire.ByteList × KzgWire.ByteList) →
                                          Prop}
                                      {εK : ℝ},
                                      RunChain.KzgBlake3CollisionResistant (TerminalArgument.setting arg) 𝒜K εK →
                                        ∀
                                          {𝒜B :
                                            Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                                                (List UInt8 × List UInt8) →
                                              Prop}
                                          {εB : ℝ},
                                          RunChain.Blake3CollisionResistant (TerminalArgument.setting arg) 𝒜B εB →
                                            ∀
                                              {𝒜F :
                                                Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                                                    (Option RunChain.FoldQuery) →
                                                  Prop}
                                              {εF : ℝ},
                                              RunChain.FoldChallengeBoundBN254 (TerminalArgument.setting arg)
                                                  (RunChain.ChainParamsBN254.bp P) (RunChain.ChainParamsBN254.M P) anch
                                                  𝒜F εF →
                                                ∀
                                                  (rep43 rep32 :
                                                    Ix.Cert.Crypto.Setting.SRS (TerminalArgument.setting arg) →
                                                      List UInt8 × List UInt8 × TerminalArgument.Rep arg →
                                                        KzgWire.G1Point → Polynomial BN254Fr)
                                                  {𝒜 :
                                                    Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                                                        (List UInt8 × List UInt8 × TerminalArgument.Rep arg) →
                                                      Prop},
                                                  RunChain.ChainClosureBN254 P anch rep43 rep32 𝒜 𝒜T 𝒜43 𝒜32 𝒜21 𝒜R 𝒜K
                                                      𝒜B 𝒜F →
                                                    ∀ (tQ43 tQ32 : ℕ),
                                                      (∀
                                                          (A :
                                                            Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                                                              (List UInt8 × List UInt8 × TerminalArgument.Rep arg)),
                                                          𝒜 A →
                                                            BudQ tQ43
                                                              (Ix.Cert.Crypto.Adversary.run
                                                                (ShplonkStageKs.rootReduction Kz
                                                                  (RunChain.view43BN254 (TerminalArgument.setting arg) P
                                                                    anch g τOf hHonest)
                                                                  (RunChain.adv43 P anch rep43 A)))) →
                                                        (∀
                                                            (A :
                                                              Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                                                                (List UInt8 × List UInt8 × TerminalArgument.Rep arg)),
                                                            𝒜 A →
                                                              BudQ tQ32
                                                                (Ix.Cert.Crypto.Adversary.run
                                                                  (ShplonkStageKs.rootReduction Kz
                                                                    (RunChain.view32BN254 (TerminalArgument.setting arg)
                                                                      P anch g τOf hHonest)
                                                                    (RunChain.adv32 P anch rep32 A)))) →
                                                          ∀
                                                            (A :
                                                              Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                                                                (List UInt8 × List UInt8 × TerminalArgument.Rep arg)),
                                                            𝒜 A →
                                                              (∀ (ω : Ω),
                                                                  TerminalArgument.repValid arg ω
                                                                    (Ix.Cert.Crypto.Adversary.output
                                                                      (RunChain.advTerminal P A) ω)) →
                                                                (∀ (ω : Ω) (Q : KzgWire.G1Point),
                                                                    ShplonkAgm.AgmRep (RunChain.ChainParamsBN254.M P) g
                                                                      (τOf ω) Q
                                                                      (rep43
                                                                        (Ix.Cert.Crypto.Setting.srs
                                                                          (TerminalArgument.setting arg) ω)
                                                                        (Ix.Cert.Crypto.Adversary.output A ω) Q)) →
                                                                  (∀ (ω : Ω) (Q : KzgWire.G1Point),
                                                                      ShplonkAgm.AgmRep (RunChain.ChainParamsBN254.M P)
                                                                        g (τOf ω) Q
                                                                        (rep32
                                                                          (Ix.Cert.Crypto.Setting.srs
                                                                            (TerminalArgument.setting arg) ω)
                                                                          (Ix.Cert.Crypto.Adversary.output A ω) Q)) →
                                                                    (Ix.Cert.Crypto.prob fun (ω : Ω) =>
                                                                        TerminalArgument.plonkVerify arg ω
                                                                            (AiurScsTerminalKey.vkBytes key)
                                                                            (terminalPublics
                                                                              (StatementPolicy.terminalDigest
                                                                                (RunChain.ChainParamsBN254.pol P)
                                                                                (StageManifest.rootKeyPin
                                                                                  (RunChain.ChainParamsBN254.manifest
                                                                                    P))
                                                                                (Prod.fst
                                                                                  (Ix.Cert.Crypto.Adversary.output A
                                                                                    ω))))
                                                                            (Prod.fst
                                                                              (Prod.snd
                                                                                (Ix.Cert.Crypto.Adversary.output A
                                                                                  ω))) ∧
                                                                          ¬RunChain.L3RunConclusionBN254 P
                                                                              (anch
                                                                                (Ix.Cert.Crypto.Setting.srs
                                                                                  (TerminalArgument.setting arg) ω))
                                                                              (Prod.fst
                                                                                (Ix.Cert.Crypto.Adversary.output A
                                                                                  ω))) ≤
                                                                      (↑tQ43 + ↑tQ32) / 2 ^ 100 +
                                                                          (εT + εI43 + εI32 + ε21 + εR) +
                                                                        (εK + εB + εF)
-/
#guard_msgs in
#check @IxCCAiur.Compression.RunChain.l3_run_chain_sound_bn254_bits

/--
info: @RunChain.Bls.l3_run_chain_sound_bls12381 : ∀ {Ω : Type} [inst : Fintype Ω] {sha256 : List UInt8 → List UInt8}
  {key : RunChain.Bls.AiurScsTerminalKeyBls sha256} {arg : RunChain.Bls.TerminalArgumentBls Ω}
  (P : RunChain.Bls.ChainParamsBLS12381)
  (anch :
    Ix.Cert.Crypto.Setting.SRS (RunChain.Bls.TerminalArgumentBls.setting arg) →
      Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P) ×
        Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P))
  (g : Bls12381BilinearPairing.G1 (RunChain.Bls.ChainParamsBLS12381.bp P)) (τOf : Ω → BLS12381Fr),
  ManifestPinned sha256 (RunChain.Bls.ChainParamsBLS12381.manifest P) →
    KzgPackedPure.FinalConfig.policyDigest (RunChain.Bls.ChainParamsBLS12381.cfg P) =
        KzgWire.blake3HashWords
          (KzgPairingSpec.uint8ListToByteList
            (PackedPolicy.encode (StageManifest.policy (RunChain.Bls.ChainParamsBLS12381.manifest P)))) →
      RunChain.Bls.CompilerBridgesBLS12381 key arg P anch →
        ∀
          {𝒜T :
            Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                (Vector UInt8 32 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg) →
              Prop}
          {εT : ℝ},
          RunChain.Bls.PlonkBsb22KnowledgeSoundBls key arg 𝒜T εT →
            ∀
              {𝒜43 :
                Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                    (RunChain.Bls.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr)) →
                  Prop}
              {ε43 : ℝ},
              RunChain.Bls.Stage43KnowledgeSoundBLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf 𝒜43
                  ε43 →
                ∀
                  {𝒜32 :
                    Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                        (RunChain.Bls.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr)) →
                      Prop}
                  {ε32 : ℝ},
                  RunChain.Bls.Stage32KnowledgeSoundBLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf
                      𝒜32 ε32 →
                    ∀
                      {𝒜21 :
                        Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                            ((List UInt8 × List UInt8) × List UInt8 × Unit) →
                          Prop}
                      {ε21 : ℝ},
                      RunChain.Bls.Stage21KnowledgeSound (RunChain.Bls.TerminalArgumentBls.setting arg) P 𝒜21 ε21 →
                        ∀
                          {𝒜R :
                            Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                ((List UInt8 × List UInt8) × List UInt8 × Unit) →
                              Prop}
                          {εR : ℝ},
                          RunChain.Bls.RootKnowledgeSound (RunChain.Bls.TerminalArgumentBls.setting arg) P 𝒜R εR →
                            ∀
                              {𝒜K :
                                Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                    (KzgWire.ByteList × KzgWire.ByteList) →
                                  Prop}
                              {εK : ℝ},
                              RunChain.KzgBlake3CollisionResistant (RunChain.Bls.TerminalArgumentBls.setting arg) 𝒜K
                                  εK →
                                ∀
                                  {𝒜B :
                                    Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                        (List UInt8 × List UInt8) →
                                      Prop}
                                  {εB : ℝ},
                                  RunChain.Blake3CollisionResistant (RunChain.Bls.TerminalArgumentBls.setting arg) 𝒜B
                                      εB →
                                    ∀
                                      {𝒜F :
                                        Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                            (Option RunChain.FoldQuery) →
                                          Prop}
                                      {εF : ℝ},
                                      RunChain.Bls.FoldChallengeBoundBLS12381
                                          (RunChain.Bls.TerminalArgumentBls.setting arg)
                                          (RunChain.Bls.ChainParamsBLS12381.bp P) (RunChain.Bls.ChainParamsBLS12381.M P)
                                          anch 𝒜F εF →
                                        ∀
                                          (rep43 rep32 :
                                            Ix.Cert.Crypto.Setting.SRS (RunChain.Bls.TerminalArgumentBls.setting arg) →
                                              List UInt8 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg →
                                                KzgWire.G1Point → Polynomial BLS12381Fr)
                                          {𝒜 :
                                            Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                (List UInt8 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg) →
                                              Prop},
                                          RunChain.Bls.ChainClosureBLS12381 P anch rep43 rep32 𝒜 𝒜T 𝒜43 𝒜32 𝒜21 𝒜R 𝒜K 𝒜B
                                              𝒜F →
                                            ∀
                                              (A :
                                                Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                  (List UInt8 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg)),
                                              𝒜 A →
                                                (∀ (ω : Ω),
                                                    RunChain.Bls.TerminalArgumentBls.repValid arg ω
                                                      (Ix.Cert.Crypto.Adversary.output (RunChain.Bls.advTerminal P A)
                                                        ω)) →
                                                  (∀ (ω : Ω) (Q : KzgWire.G1Point),
                                                      RunChain.Bls.AgmRepBls (RunChain.Bls.ChainParamsBLS12381.M P) g
                                                        (τOf ω) Q
                                                        (rep43
                                                          (Ix.Cert.Crypto.Setting.srs
                                                            (RunChain.Bls.TerminalArgumentBls.setting arg) ω)
                                                          (Ix.Cert.Crypto.Adversary.output A ω) Q)) →
                                                    (∀ (ω : Ω) (Q : KzgWire.G1Point),
                                                        RunChain.Bls.AgmRepBls (RunChain.Bls.ChainParamsBLS12381.M P) g
                                                          (τOf ω) Q
                                                          (rep32
                                                            (Ix.Cert.Crypto.Setting.srs
                                                              (RunChain.Bls.TerminalArgumentBls.setting arg) ω)
                                                            (Ix.Cert.Crypto.Adversary.output A ω) Q)) →
                                                      (Ix.Cert.Crypto.prob fun (ω : Ω) =>
                                                          RunChain.Bls.TerminalArgumentBls.plonkVerify arg ω
                                                              (RunChain.Bls.AiurScsTerminalKeyBls.vkBytes key)
                                                              (RunChain.Bls.terminalPublicsBls
                                                                (StatementPolicy.terminalDigest
                                                                  (RunChain.Bls.ChainParamsBLS12381.pol P)
                                                                  (StageManifest.rootKeyPin
                                                                    (RunChain.Bls.ChainParamsBLS12381.manifest P))
                                                                  (Prod.fst (Ix.Cert.Crypto.Adversary.output A ω))))
                                                              (Prod.fst
                                                                (Prod.snd (Ix.Cert.Crypto.Adversary.output A ω))) ∧
                                                            ¬RunChain.Bls.L3RunConclusionBLS12381 P
                                                                (anch
                                                                  (Ix.Cert.Crypto.Setting.srs
                                                                    (RunChain.Bls.TerminalArgumentBls.setting arg) ω))
                                                                (Prod.fst (Ix.Cert.Crypto.Adversary.output A ω))) ≤
                                                        εT + ε43 + ε32 + ε21 + εR + εK + εB + εF
-/
#guard_msgs in
#check @IxCCAiur.Compression.RunChain.Bls.l3_run_chain_sound_bls12381

/--
info: @RunChain.Bls.l3_run_chain_sound_bls12381_bits : ∀ {Ω : Type} [inst : Fintype Ω] {sha256 : List UInt8 → List UInt8}
  {key : RunChain.Bls.AiurScsTerminalKeyBls sha256} {arg : RunChain.Bls.TerminalArgumentBls Ω}
  (P : RunChain.Bls.ChainParamsBLS12381)
  (anch :
    Ix.Cert.Crypto.Setting.SRS (RunChain.Bls.TerminalArgumentBls.setting arg) →
      Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P) ×
        Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P))
  (g : Bls12381BilinearPairing.G1 (RunChain.Bls.ChainParamsBLS12381.bp P)) (τOf : Ω → BLS12381Fr),
  ManifestPinned sha256 (RunChain.Bls.ChainParamsBLS12381.manifest P) →
    KzgPackedPure.FinalConfig.policyDigest (RunChain.Bls.ChainParamsBLS12381.cfg P) =
        KzgWire.blake3HashWords
          (KzgPairingSpec.uint8ListToByteList
            (PackedPolicy.encode (StageManifest.policy (RunChain.Bls.ChainParamsBLS12381.manifest P)))) →
      RunChain.Bls.CompilerBridgesBLS12381 key arg P anch →
        ∀
          {𝒜T :
            Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                (Vector UInt8 32 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg) →
              Prop}
          {εT : ℝ},
          RunChain.Bls.PlonkBsb22KnowledgeSoundBls key arg 𝒜T εT →
            ∀
              {𝒜43 :
                Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                    (RunChain.Bls.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr)) →
                  Prop}
              {tQ43 : ℕ} {εI43 : ℝ},
              RunChain.Bls.Stage43KnowledgeSoundBLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf 𝒜43
                  (↑tQ43 / 2 ^ 113 + εI43) →
                ∀
                  {𝒜32 :
                    Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                        (RunChain.Bls.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr)) →
                      Prop}
                  {tQ32 : ℕ} {εI32 : ℝ},
                  RunChain.Bls.Stage32KnowledgeSoundBLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf
                      𝒜32 (↑tQ32 / 2 ^ 113 + εI32) →
                    ∀
                      {𝒜21 :
                        Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                            ((List UInt8 × List UInt8) × List UInt8 × Unit) →
                          Prop}
                      {ε21 : ℝ},
                      RunChain.Bls.Stage21KnowledgeSound (RunChain.Bls.TerminalArgumentBls.setting arg) P 𝒜21 ε21 →
                        ∀
                          {𝒜R :
                            Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                ((List UInt8 × List UInt8) × List UInt8 × Unit) →
                              Prop}
                          {εR : ℝ},
                          RunChain.Bls.RootKnowledgeSound (RunChain.Bls.TerminalArgumentBls.setting arg) P 𝒜R εR →
                            ∀
                              {𝒜K :
                                Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                    (KzgWire.ByteList × KzgWire.ByteList) →
                                  Prop}
                              {εK : ℝ},
                              RunChain.KzgBlake3CollisionResistant (RunChain.Bls.TerminalArgumentBls.setting arg) 𝒜K
                                  εK →
                                ∀
                                  {𝒜B :
                                    Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                        (List UInt8 × List UInt8) →
                                      Prop}
                                  {εB : ℝ},
                                  RunChain.Blake3CollisionResistant (RunChain.Bls.TerminalArgumentBls.setting arg) 𝒜B
                                      εB →
                                    ∀
                                      {𝒜F :
                                        Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                            (Option RunChain.FoldQuery) →
                                          Prop}
                                      {εF : ℝ},
                                      RunChain.Bls.FoldChallengeBoundBLS12381
                                          (RunChain.Bls.TerminalArgumentBls.setting arg)
                                          (RunChain.Bls.ChainParamsBLS12381.bp P) (RunChain.Bls.ChainParamsBLS12381.M P)
                                          anch 𝒜F εF →
                                        ∀
                                          (rep43 rep32 :
                                            Ix.Cert.Crypto.Setting.SRS (RunChain.Bls.TerminalArgumentBls.setting arg) →
                                              List UInt8 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg →
                                                KzgWire.G1Point → Polynomial BLS12381Fr)
                                          {𝒜 :
                                            Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                (List UInt8 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg) →
                                              Prop},
                                          RunChain.Bls.ChainClosureBLS12381 P anch rep43 rep32 𝒜 𝒜T 𝒜43 𝒜32 𝒜21 𝒜R 𝒜K 𝒜B
                                              𝒜F →
                                            ∀
                                              (A :
                                                Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                  (List UInt8 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg)),
                                              𝒜 A →
                                                (∀ (ω : Ω),
                                                    RunChain.Bls.TerminalArgumentBls.repValid arg ω
                                                      (Ix.Cert.Crypto.Adversary.output (RunChain.Bls.advTerminal P A)
                                                        ω)) →
                                                  (∀ (ω : Ω) (Q : KzgWire.G1Point),
                                                      RunChain.Bls.AgmRepBls (RunChain.Bls.ChainParamsBLS12381.M P) g
                                                        (τOf ω) Q
                                                        (rep43
                                                          (Ix.Cert.Crypto.Setting.srs
                                                            (RunChain.Bls.TerminalArgumentBls.setting arg) ω)
                                                          (Ix.Cert.Crypto.Adversary.output A ω) Q)) →
                                                    (∀ (ω : Ω) (Q : KzgWire.G1Point),
                                                        RunChain.Bls.AgmRepBls (RunChain.Bls.ChainParamsBLS12381.M P) g
                                                          (τOf ω) Q
                                                          (rep32
                                                            (Ix.Cert.Crypto.Setting.srs
                                                              (RunChain.Bls.TerminalArgumentBls.setting arg) ω)
                                                            (Ix.Cert.Crypto.Adversary.output A ω) Q)) →
                                                      (Ix.Cert.Crypto.prob fun (ω : Ω) =>
                                                          RunChain.Bls.TerminalArgumentBls.plonkVerify arg ω
                                                              (RunChain.Bls.AiurScsTerminalKeyBls.vkBytes key)
                                                              (RunChain.Bls.terminalPublicsBls
                                                                (StatementPolicy.terminalDigest
                                                                  (RunChain.Bls.ChainParamsBLS12381.pol P)
                                                                  (StageManifest.rootKeyPin
                                                                    (RunChain.Bls.ChainParamsBLS12381.manifest P))
                                                                  (Prod.fst (Ix.Cert.Crypto.Adversary.output A ω))))
                                                              (Prod.fst
                                                                (Prod.snd (Ix.Cert.Crypto.Adversary.output A ω))) ∧
                                                            ¬RunChain.Bls.L3RunConclusionBLS12381 P
                                                                (anch
                                                                  (Ix.Cert.Crypto.Setting.srs
                                                                    (RunChain.Bls.TerminalArgumentBls.setting arg) ω))
                                                                (Prod.fst (Ix.Cert.Crypto.Adversary.output A ω))) ≤
                                                        (↑tQ43 + ↑tQ32) / 2 ^ 113 + (εT + εI43 + εI32 + ε21 + εR) +
                                                          (εK + εB + εF)
-/
#guard_msgs in
#check @IxCCAiur.Compression.RunChain.Bls.l3_run_chain_sound_bls12381_bits

/--
info: @ShplonkStageKs.shplonk_stage_knowledgeSound : ∀ {bp : BilinearPairing} {Ω : Type} [inst : Fintype Ω]
  (K : Ix.Cert.Crypto.KsSpec Ω) {M : KzgPairingSpec.BN254G1Model bp} (V : ShplonkStageKs.ShplonkView K bp M)
  {P : Ix.Cert.Crypto.KzgAgm.PairingSetting BN254Fr} {D : ℕ}
  (Kz : Ix.Cert.Crypto.KzgAgm.KzgSetting (Ix.Cert.Crypto.KsSpec.setting K) P D),
  (∀ (ω : Ω), Ix.Cert.Crypto.KzgAgm.KzgSetting.τOf Kz ω = ShplonkStageKs.ShplonkView.τOf V ω) →
    ∀
      {BudQ :
        ℕ →
          (Ix.Cert.Crypto.Setting.SRS (Ix.Cert.Crypto.KsSpec.setting K) →
              Ix.Cert.Crypto.OracleComp (Ix.Cert.Crypto.Setting.Q (Ix.Cert.Crypto.KsSpec.setting K))
                (Ix.Cert.Crypto.Setting.R (Ix.Cert.Crypto.KsSpec.setting K)) BN254Fr) →
            Prop}
      {εQ : ℕ → ℝ},
      Ix.Cert.Crypto.KzgAgm.QDlogHard Kz BudQ εQ →
        ∀ {𝒜 : Ix.Cert.Crypto.KsSpec.Adv K → Prop} {εI : ℝ},
          ShplonkStageKs.ShplonkIopKnowledgeSound K V 𝒜 εI →
            ∀ (tQ : ℕ),
              (∀ (A : Ix.Cert.Crypto.KsSpec.Adv K),
                  𝒜 A → BudQ tQ (Ix.Cert.Crypto.Adversary.run (ShplonkStageKs.rootReduction Kz V A))) →
                Ix.Cert.Crypto.KnowledgeSoundAgainst K 𝒜 (εQ tQ + εI)
-/
#guard_msgs in
#check @IxCCAiur.Compression.ShplonkStageKs.shplonk_stage_knowledgeSound

/--
info: @RunChain.ks43BN254_knowledgeSound : ∀ {Ω : Type} [inst : Fintype Ω] (S : Ix.Cert.Crypto.Setting Ω)
  (P : RunChain.ChainParamsBN254)
  (anch :
    Ix.Cert.Crypto.Setting.SRS S →
      BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P) × BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P))
  (g : BilinearPairing.G1 (RunChain.ChainParamsBN254.bp P)) (τOf : Ω → BN254Fr)
  (hHonest :
    ∀ (ω : Ω),
      ShplonkAgm.HonestAnchors (RunChain.ChainParamsBN254.bp P) g (anch (Ix.Cert.Crypto.Setting.srs S ω)) (τOf ω))
  {PS : Ix.Cert.Crypto.KzgAgm.PairingSetting BN254Fr} {D : ℕ} (Kz : Ix.Cert.Crypto.KzgAgm.KzgSetting S PS D),
  (∀ (ω : Ω), Ix.Cert.Crypto.KzgAgm.KzgSetting.τOf Kz ω = τOf ω) →
    ∀
      {BudQ :
        ℕ →
          (Ix.Cert.Crypto.Setting.SRS S →
              Ix.Cert.Crypto.OracleComp (Ix.Cert.Crypto.Setting.Q S) (Ix.Cert.Crypto.Setting.R S) BN254Fr) →
            Prop}
      {εQ : ℕ → ℝ},
      Ix.Cert.Crypto.KzgAgm.QDlogHard Kz BudQ εQ →
        ∀ {𝒜 : RunChain.StageClass (RunChain.ks43BN254 S P anch g τOf)} {εI : ℝ},
          ShplonkStageKs.ShplonkIopKnowledgeSound (RunChain.ks43BN254 S P anch g τOf)
              (RunChain.view43BN254 S P anch g τOf hHonest) 𝒜 εI →
            ∀ (tQ : ℕ),
              (∀ (A : Ix.Cert.Crypto.KsSpec.Adv (RunChain.ks43BN254 S P anch g τOf)),
                  𝒜 A →
                    BudQ tQ
                      (Ix.Cert.Crypto.Adversary.run
                        (ShplonkStageKs.rootReduction Kz (RunChain.view43BN254 S P anch g τOf hHonest) A))) →
                RunChain.Stage43KnowledgeSoundBN254 S P anch g τOf 𝒜 (εQ tQ + εI)
-/
#guard_msgs in
#check @IxCCAiur.Compression.RunChain.ks43BN254_knowledgeSound

/--
info: @RunChain.ks32BN254_knowledgeSound : ∀ {Ω : Type} [inst : Fintype Ω] (S : Ix.Cert.Crypto.Setting Ω)
  (P : RunChain.ChainParamsBN254)
  (anch :
    Ix.Cert.Crypto.Setting.SRS S →
      BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P) × BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P))
  (g : BilinearPairing.G1 (RunChain.ChainParamsBN254.bp P)) (τOf : Ω → BN254Fr)
  (hHonest :
    ∀ (ω : Ω),
      ShplonkAgm.HonestAnchors (RunChain.ChainParamsBN254.bp P) g (anch (Ix.Cert.Crypto.Setting.srs S ω)) (τOf ω))
  {PS : Ix.Cert.Crypto.KzgAgm.PairingSetting BN254Fr} {D : ℕ} (Kz : Ix.Cert.Crypto.KzgAgm.KzgSetting S PS D),
  (∀ (ω : Ω), Ix.Cert.Crypto.KzgAgm.KzgSetting.τOf Kz ω = τOf ω) →
    ∀
      {BudQ :
        ℕ →
          (Ix.Cert.Crypto.Setting.SRS S →
              Ix.Cert.Crypto.OracleComp (Ix.Cert.Crypto.Setting.Q S) (Ix.Cert.Crypto.Setting.R S) BN254Fr) →
            Prop}
      {εQ : ℕ → ℝ},
      Ix.Cert.Crypto.KzgAgm.QDlogHard Kz BudQ εQ →
        ∀ {𝒜 : RunChain.StageClass (RunChain.ks32BN254 S P anch g τOf)} {εI : ℝ},
          ShplonkStageKs.ShplonkIopKnowledgeSound (RunChain.ks32BN254 S P anch g τOf)
              (RunChain.view32BN254 S P anch g τOf hHonest) 𝒜 εI →
            ∀ (tQ : ℕ),
              (∀ (A : Ix.Cert.Crypto.KsSpec.Adv (RunChain.ks32BN254 S P anch g τOf)),
                  𝒜 A →
                    BudQ tQ
                      (Ix.Cert.Crypto.Adversary.run
                        (ShplonkStageKs.rootReduction Kz (RunChain.view32BN254 S P anch g τOf hHonest) A))) →
                RunChain.Stage32KnowledgeSoundBN254 S P anch g τOf 𝒜 (εQ tQ + εI)
-/
#guard_msgs in
#check @IxCCAiur.Compression.RunChain.ks32BN254_knowledgeSound

/--
info: def Ix.Cert.Crypto.KnowledgeSoundAgainst : {Ω : Type} →
  [Fintype Ω] → (K : Ix.Cert.Crypto.KsSpec Ω) → (Ix.Cert.Crypto.KsSpec.Adv K → Prop) → ℝ → Prop :=
fun {Ω : Type} [Fintype Ω] (K : Ix.Cert.Crypto.KsSpec Ω) (𝒜 : Ix.Cert.Crypto.KsSpec.Adv K → Prop) (ε : ℝ) =>
  ∀ (A : Ix.Cert.Crypto.KsSpec.Adv K),
    𝒜 A →
      Ix.Cert.Crypto.KsSpec.Algebraic K A →
        ∃ (E :
          Ix.Cert.Crypto.KsSpec.Stmt K × Ix.Cert.Crypto.KsSpec.Proof K × Ix.Cert.Crypto.KsSpec.Rep K →
            Ix.Cert.Crypto.KsSpec.Wit K),
          Ix.Cert.Crypto.prob (Ix.Cert.Crypto.KsSpec.FailEvent K A E) ≤ ε
-/
#guard_msgs in
#print Ix.Cert.Crypto.KnowledgeSoundAgainst

/--
info: def Ix.Cert.AiurCompression.PlonkBsb22KnowledgeSound : {Ω : Type} →
  [Fintype Ω] →
    {sha256 : List UInt8 → List UInt8} →
      (key : AiurScsTerminalKey sha256) →
        (arg : TerminalArgument Ω) → (Ix.Cert.Crypto.KsSpec.Adv (terminalKsSpec key arg) → Prop) → ℝ → Prop :=
fun {Ω : Type} [Fintype Ω] {sha256 : List UInt8 → List UInt8} (key : AiurScsTerminalKey sha256)
    (arg : TerminalArgument Ω) (𝒜 : Ix.Cert.Crypto.KsSpec.Adv (terminalKsSpec key arg) → Prop) (ε : ℝ) =>
  Ix.Cert.Crypto.KnowledgeSoundAgainst (terminalKsSpec key arg) 𝒜 ε
-/
#guard_msgs in
#print Ix.Cert.AiurCompression.PlonkBsb22KnowledgeSound

/--
info: def IxCCAiur.Compression.RunChain.Bls.PlonkBsb22KnowledgeSoundBls : {Ω : Type} →
  [Fintype Ω] →
    {sha256 : List UInt8 → List UInt8} →
      (key : RunChain.Bls.AiurScsTerminalKeyBls sha256) →
        (arg : RunChain.Bls.TerminalArgumentBls Ω) →
          (Ix.Cert.Crypto.KsSpec.Adv (RunChain.Bls.terminalKsSpecBls key arg) → Prop) → ℝ → Prop :=
fun {Ω : Type} [Fintype Ω] {sha256 : List UInt8 → List UInt8} (key : RunChain.Bls.AiurScsTerminalKeyBls sha256)
    (arg : RunChain.Bls.TerminalArgumentBls Ω)
    (𝒜 : Ix.Cert.Crypto.KsSpec.Adv (RunChain.Bls.terminalKsSpecBls key arg) → Prop) (ε : ℝ) =>
  Ix.Cert.Crypto.KnowledgeSoundAgainst (RunChain.Bls.terminalKsSpecBls key arg) 𝒜 ε
-/
#guard_msgs in
#print IxCCAiur.Compression.RunChain.Bls.PlonkBsb22KnowledgeSoundBls

/--
info: def IxCCAiur.Compression.ShplonkStageKs.ShplonkIopKnowledgeSound : {bp : BilinearPairing} →
  {Ω : Type} →
    [Fintype Ω] →
      (K : Ix.Cert.Crypto.KsSpec Ω) →
        {M : KzgPairingSpec.BN254G1Model bp} →
          ShplonkStageKs.ShplonkView K bp M → (Ix.Cert.Crypto.KsSpec.Adv K → Prop) → ℝ → Prop :=
fun {bp : BilinearPairing} {Ω : Type} [Fintype Ω] (K : Ix.Cert.Crypto.KsSpec Ω) {M : KzgPairingSpec.BN254G1Model bp}
    (V : ShplonkStageKs.ShplonkView K bp M) (𝒜 : Ix.Cert.Crypto.KsSpec.Adv K → Prop) (ε : ℝ) =>
  ∀ (A : Ix.Cert.Crypto.KsSpec.Adv K),
    𝒜 A →
      Ix.Cert.Crypto.KsSpec.Algebraic K A →
        ∃ (E :
          Ix.Cert.Crypto.KsSpec.Stmt K × Ix.Cert.Crypto.KsSpec.Proof K × Ix.Cert.Crypto.KsSpec.Rep K →
            Ix.Cert.Crypto.KsSpec.Wit K),
          (Ix.Cert.Crypto.prob fun (ω : Ω) =>
              Ix.Cert.Crypto.KsSpec.verify K ω (Prod.fst (Ix.Cert.Crypto.Adversary.output A ω))
                  (Prod.fst (Prod.snd (Ix.Cert.Crypto.Adversary.output A ω))) ∧
                ShplonkStageKs.ShplonkView.poly V (Ix.Cert.Crypto.Adversary.output A ω) = 0 ∧
                  ¬Ix.Cert.Crypto.KsSpec.rel K ω (Prod.fst (Ix.Cert.Crypto.Adversary.output A ω))
                      (E (Ix.Cert.Crypto.Adversary.output A ω))) ≤
            ε
-/
#guard_msgs in
#print IxCCAiur.Compression.ShplonkStageKs.ShplonkIopKnowledgeSound

/--
info: def IxCCAiur.Compression.RunChain.Stage43KnowledgeSoundBN254 : {Ω : Type} →
  [Fintype Ω] →
    (S : Ix.Cert.Crypto.Setting Ω) →
      (P : RunChain.ChainParamsBN254) →
        (anch :
            Ix.Cert.Crypto.Setting.SRS S →
              BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P) ×
                BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P)) →
          (g : BilinearPairing.G1 (RunChain.ChainParamsBN254.bp P)) →
            (τOf : Ω → BN254Fr) → RunChain.StageClass (RunChain.ks43BN254 S P anch g τOf) → ℝ → Prop :=
fun {Ω : Type} [Fintype Ω] (S : Ix.Cert.Crypto.Setting Ω) (P : RunChain.ChainParamsBN254)
    (anch :
      Ix.Cert.Crypto.Setting.SRS S →
        BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P) × BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P))
    (g : BilinearPairing.G1 (RunChain.ChainParamsBN254.bp P)) (τOf : Ω → BN254Fr)
    (𝒜 : RunChain.StageClass (RunChain.ks43BN254 S P anch g τOf)) (ε : ℝ) =>
  Ix.Cert.Crypto.KnowledgeSoundAgainst (RunChain.ks43BN254 S P anch g τOf) 𝒜 ε
-/
#guard_msgs in
#print IxCCAiur.Compression.RunChain.Stage43KnowledgeSoundBN254

/--
info: def IxCCAiur.Compression.RunChain.Stage32KnowledgeSoundBN254 : {Ω : Type} →
  [Fintype Ω] →
    (S : Ix.Cert.Crypto.Setting Ω) →
      (P : RunChain.ChainParamsBN254) →
        (anch :
            Ix.Cert.Crypto.Setting.SRS S →
              BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P) ×
                BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P)) →
          (g : BilinearPairing.G1 (RunChain.ChainParamsBN254.bp P)) →
            (τOf : Ω → BN254Fr) → RunChain.StageClass (RunChain.ks32BN254 S P anch g τOf) → ℝ → Prop :=
fun {Ω : Type} [Fintype Ω] (S : Ix.Cert.Crypto.Setting Ω) (P : RunChain.ChainParamsBN254)
    (anch :
      Ix.Cert.Crypto.Setting.SRS S →
        BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P) × BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P))
    (g : BilinearPairing.G1 (RunChain.ChainParamsBN254.bp P)) (τOf : Ω → BN254Fr)
    (𝒜 : RunChain.StageClass (RunChain.ks32BN254 S P anch g τOf)) (ε : ℝ) =>
  Ix.Cert.Crypto.KnowledgeSoundAgainst (RunChain.ks32BN254 S P anch g τOf) 𝒜 ε
-/
#guard_msgs in
#print IxCCAiur.Compression.RunChain.Stage32KnowledgeSoundBN254

/--
info: def IxCCAiur.Compression.RunChain.Stage21KnowledgeSound : {Ω : Type} →
  [Fintype Ω] →
    (S : Ix.Cert.Crypto.Setting Ω) →
      (P : RunChain.ChainParamsBN254) → RunChain.StageClass (RunChain.ks21 S P) → ℝ → Prop :=
fun {Ω : Type} [Fintype Ω] (S : Ix.Cert.Crypto.Setting Ω) (P : RunChain.ChainParamsBN254)
    (𝒜 : RunChain.StageClass (RunChain.ks21 S P)) (ε : ℝ) =>
  Ix.Cert.Crypto.KnowledgeSoundAgainst (RunChain.ks21 S P) 𝒜 ε
-/
#guard_msgs in
#print IxCCAiur.Compression.RunChain.Stage21KnowledgeSound

/--
info: def IxCCAiur.Compression.RunChain.RootKnowledgeSound : {Ω : Type} →
  [Fintype Ω] →
    (S : Ix.Cert.Crypto.Setting Ω) →
      (P : RunChain.ChainParamsBN254) → RunChain.StageClass (RunChain.ksRoot S P) → ℝ → Prop :=
fun {Ω : Type} [Fintype Ω] (S : Ix.Cert.Crypto.Setting Ω) (P : RunChain.ChainParamsBN254)
    (𝒜 : RunChain.StageClass (RunChain.ksRoot S P)) (ε : ℝ) =>
  Ix.Cert.Crypto.KnowledgeSoundAgainst (RunChain.ksRoot S P) 𝒜 ε
-/
#guard_msgs in
#print IxCCAiur.Compression.RunChain.RootKnowledgeSound

/--
info: def IxCCAiur.Compression.RunChain.Bls.Stage43KnowledgeSoundBLS12381 : {Ω : Type} →
  [Fintype Ω] →
    (S : Ix.Cert.Crypto.Setting Ω) →
      (P : RunChain.Bls.ChainParamsBLS12381) →
        (anch :
            Ix.Cert.Crypto.Setting.SRS S →
              Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P) ×
                Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P)) →
          (g : Bls12381BilinearPairing.G1 (RunChain.Bls.ChainParamsBLS12381.bp P)) →
            (τOf : Ω → BLS12381Fr) → RunChain.Bls.StageClass (RunChain.Bls.ks43BLS12381 S P anch g τOf) → ℝ → Prop :=
fun {Ω : Type} [Fintype Ω] (S : Ix.Cert.Crypto.Setting Ω) (P : RunChain.Bls.ChainParamsBLS12381)
    (anch :
      Ix.Cert.Crypto.Setting.SRS S →
        Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P) ×
          Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P))
    (g : Bls12381BilinearPairing.G1 (RunChain.Bls.ChainParamsBLS12381.bp P)) (τOf : Ω → BLS12381Fr)
    (𝒜 : RunChain.Bls.StageClass (RunChain.Bls.ks43BLS12381 S P anch g τOf)) (ε : ℝ) =>
  Ix.Cert.Crypto.KnowledgeSoundAgainst (RunChain.Bls.ks43BLS12381 S P anch g τOf) 𝒜 ε
-/
#guard_msgs in
#print IxCCAiur.Compression.RunChain.Bls.Stage43KnowledgeSoundBLS12381

/--
info: def IxCCAiur.Compression.RunChain.Bls.Stage32KnowledgeSoundBLS12381 : {Ω : Type} →
  [Fintype Ω] →
    (S : Ix.Cert.Crypto.Setting Ω) →
      (P : RunChain.Bls.ChainParamsBLS12381) →
        (anch :
            Ix.Cert.Crypto.Setting.SRS S →
              Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P) ×
                Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P)) →
          (g : Bls12381BilinearPairing.G1 (RunChain.Bls.ChainParamsBLS12381.bp P)) →
            (τOf : Ω → BLS12381Fr) → RunChain.Bls.StageClass (RunChain.Bls.ks32BLS12381 S P anch g τOf) → ℝ → Prop :=
fun {Ω : Type} [Fintype Ω] (S : Ix.Cert.Crypto.Setting Ω) (P : RunChain.Bls.ChainParamsBLS12381)
    (anch :
      Ix.Cert.Crypto.Setting.SRS S →
        Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P) ×
          Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P))
    (g : Bls12381BilinearPairing.G1 (RunChain.Bls.ChainParamsBLS12381.bp P)) (τOf : Ω → BLS12381Fr)
    (𝒜 : RunChain.Bls.StageClass (RunChain.Bls.ks32BLS12381 S P anch g τOf)) (ε : ℝ) =>
  Ix.Cert.Crypto.KnowledgeSoundAgainst (RunChain.Bls.ks32BLS12381 S P anch g τOf) 𝒜 ε
-/
#guard_msgs in
#print IxCCAiur.Compression.RunChain.Bls.Stage32KnowledgeSoundBLS12381

/--
info: def IxCCAiur.Compression.RunChain.Bls.Stage21KnowledgeSound : {Ω : Type} →
  [Fintype Ω] →
    (S : Ix.Cert.Crypto.Setting Ω) →
      (P : RunChain.Bls.ChainParamsBLS12381) → RunChain.Bls.StageClass (RunChain.Bls.ks21 S P) → ℝ → Prop :=
fun {Ω : Type} [Fintype Ω] (S : Ix.Cert.Crypto.Setting Ω) (P : RunChain.Bls.ChainParamsBLS12381)
    (𝒜 : RunChain.Bls.StageClass (RunChain.Bls.ks21 S P)) (ε : ℝ) =>
  Ix.Cert.Crypto.KnowledgeSoundAgainst (RunChain.Bls.ks21 S P) 𝒜 ε
-/
#guard_msgs in
#print IxCCAiur.Compression.RunChain.Bls.Stage21KnowledgeSound

/--
info: def IxCCAiur.Compression.RunChain.Bls.RootKnowledgeSound : {Ω : Type} →
  [Fintype Ω] →
    (S : Ix.Cert.Crypto.Setting Ω) →
      (P : RunChain.Bls.ChainParamsBLS12381) → RunChain.Bls.StageClass (RunChain.Bls.ksRoot S P) → ℝ → Prop :=
fun {Ω : Type} [Fintype Ω] (S : Ix.Cert.Crypto.Setting Ω) (P : RunChain.Bls.ChainParamsBLS12381)
    (𝒜 : RunChain.Bls.StageClass (RunChain.Bls.ksRoot S P)) (ε : ℝ) =>
  Ix.Cert.Crypto.KnowledgeSoundAgainst (RunChain.Bls.ksRoot S P) 𝒜 ε
-/
#guard_msgs in
#print IxCCAiur.Compression.RunChain.Bls.RootKnowledgeSound

/--
info: def IxCCAiur.Compression.RunChain.Blake3CollisionResistant : {Ω : Type} →
  [Fintype Ω] →
    (S : Ix.Cert.Crypto.Setting Ω) → (Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8) → Prop) → ℝ → Prop :=
fun {Ω : Type} [Fintype Ω] (S : Ix.Cert.Crypto.Setting Ω)
    (𝒜 : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8) → Prop) (ε : ℝ) =>
  ∀ (B : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8)),
    𝒜 B →
      (Ix.Cert.Crypto.prob fun (ω : Ω) =>
          Blake3Collision (Prod.fst (Ix.Cert.Crypto.Adversary.output B ω))
            (Prod.snd (Ix.Cert.Crypto.Adversary.output B ω))) ≤
        ε
-/
#guard_msgs in
#print IxCCAiur.Compression.RunChain.Blake3CollisionResistant

/--
info: def IxCCAiur.Compression.RunChain.KzgBlake3CollisionResistant : {Ω : Type} →
  [Fintype Ω] →
    (S : Ix.Cert.Crypto.Setting Ω) →
      (Ix.Cert.Crypto.Adversary S (KzgWire.ByteList × KzgWire.ByteList) → Prop) → ℝ → Prop :=
fun {Ω : Type} [Fintype Ω] (S : Ix.Cert.Crypto.Setting Ω)
    (𝒜 : Ix.Cert.Crypto.Adversary S (KzgWire.ByteList × KzgWire.ByteList) → Prop) (ε : ℝ) =>
  ∀ (B : Ix.Cert.Crypto.Adversary S (KzgWire.ByteList × KzgWire.ByteList)),
    𝒜 B →
      (Ix.Cert.Crypto.prob fun (ω : Ω) =>
          KzgBlake3Collision (Prod.fst (Ix.Cert.Crypto.Adversary.output B ω))
            (Prod.snd (Ix.Cert.Crypto.Adversary.output B ω))) ≤
        ε
-/
#guard_msgs in
#print IxCCAiur.Compression.RunChain.KzgBlake3CollisionResistant

/--
info: def IxCCAiur.Compression.RunChain.FoldChallengeBoundBN254 : {Ω : Type} →
  [Fintype Ω] →
    (S : Ix.Cert.Crypto.Setting Ω) →
      (bp : BilinearPairing) →
        KzgPairingSpec.BN254G1Model bp →
          (Ix.Cert.Crypto.Setting.SRS S → BilinearPairing.G2 bp × BilinearPairing.G2 bp) →
            (Ix.Cert.Crypto.Adversary S (Option RunChain.FoldQuery) → Prop) → ℝ → Prop :=
fun {Ω : Type} [Fintype Ω] (S : Ix.Cert.Crypto.Setting Ω) (bp : BilinearPairing) (M : KzgPairingSpec.BN254G1Model bp)
    (anch : Ix.Cert.Crypto.Setting.SRS S → BilinearPairing.G2 bp × BilinearPairing.G2 bp)
    (𝒜 : Ix.Cert.Crypto.Adversary S (Option RunChain.FoldQuery) → Prop) (ε : ℝ) =>
  ∀ (B : Ix.Cert.Crypto.Adversary S (Option RunChain.FoldQuery)),
    𝒜 B →
      (Ix.Cert.Crypto.prob fun (ω : Ω) =>
          ∃ (x : RunChain.FoldQuery),
            Ix.Cert.Crypto.Adversary.output B ω = some x ∧
              RunChain.FoldBadBN254 bp M (anch (Ix.Cert.Crypto.Setting.srs S ω)) x) ≤
        ε
-/
#guard_msgs in
#print IxCCAiur.Compression.RunChain.FoldChallengeBoundBN254

/--
info: def IxCCAiur.Compression.RunChain.Bls.FoldChallengeBoundBLS12381 : {Ω : Type} →
  [Fintype Ω] →
    (S : Ix.Cert.Crypto.Setting Ω) →
      (bp : Bls12381BilinearPairing) →
        KzgPairingSpec.BLS12381G1Model bp →
          (Ix.Cert.Crypto.Setting.SRS S → Bls12381BilinearPairing.G2 bp × Bls12381BilinearPairing.G2 bp) →
            (Ix.Cert.Crypto.Adversary S (Option RunChain.FoldQuery) → Prop) → ℝ → Prop :=
fun {Ω : Type} [Fintype Ω] (S : Ix.Cert.Crypto.Setting Ω) (bp : Bls12381BilinearPairing)
    (M : KzgPairingSpec.BLS12381G1Model bp)
    (anch : Ix.Cert.Crypto.Setting.SRS S → Bls12381BilinearPairing.G2 bp × Bls12381BilinearPairing.G2 bp)
    (𝒜 : Ix.Cert.Crypto.Adversary S (Option RunChain.FoldQuery) → Prop) (ε : ℝ) =>
  ∀ (B : Ix.Cert.Crypto.Adversary S (Option RunChain.FoldQuery)),
    𝒜 B →
      (Ix.Cert.Crypto.prob fun (ω : Ω) =>
          ∃ (x : RunChain.FoldQuery),
            Ix.Cert.Crypto.Adversary.output B ω = some x ∧
              RunChain.Bls.FoldBadBLS12381 bp M (anch (Ix.Cert.Crypto.Setting.srs S ω)) x) ≤
        ε
-/
#guard_msgs in
#print IxCCAiur.Compression.RunChain.Bls.FoldChallengeBoundBLS12381

/--
info: structure IxCCAiur.Compression.RunChain.ChainClosureBN254 {Ω : Type} {S : Ix.Cert.Crypto.Setting Ω} {R : Type}
  (P : RunChain.ChainParamsBN254)
  (anch :
    Ix.Cert.Crypto.Setting.SRS S →
      BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P) × BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P))
  (rep43 rep32 : Ix.Cert.Crypto.Setting.SRS S → List UInt8 × List UInt8 × R → KzgWire.G1Point → Polynomial BN254Fr)
  (𝒜 : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R) → Prop)
  (𝒜T : Ix.Cert.Crypto.Adversary S (Vector UInt8 32 × List UInt8 × R) → Prop)
  (𝒜43 : Ix.Cert.Crypto.Adversary S (RunChain.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr)) → Prop)
  (𝒜32 : Ix.Cert.Crypto.Adversary S (RunChain.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr)) → Prop)
  (𝒜21 𝒜R : Ix.Cert.Crypto.Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit) → Prop)
  (𝒜K : Ix.Cert.Crypto.Adversary S (KzgWire.ByteList × KzgWire.ByteList) → Prop)
  (𝒜B : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8) → Prop)
  (𝒜F : Ix.Cert.Crypto.Adversary S (Option RunChain.FoldQuery) → Prop) : Prop
number of parameters: 16
fields:
  IxCCAiur.Compression.RunChain.ChainClosureBN254.terminal : ∀
      (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R)), 𝒜 A → 𝒜T (RunChain.advTerminal P A)
  IxCCAiur.Compression.RunChain.ChainClosureBN254.stage43 : ∀
      (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R)), 𝒜 A → 𝒜43 (RunChain.adv43 P anch rep43 A)
  IxCCAiur.Compression.RunChain.ChainClosureBN254.stage32 : ∀
      (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R)), 𝒜 A → 𝒜32 (RunChain.adv32 P anch rep32 A)
  IxCCAiur.Compression.RunChain.ChainClosureBN254.stage21 : ∀
      (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R)), 𝒜 A → 𝒜21 (RunChain.adv21 P A)
  IxCCAiur.Compression.RunChain.ChainClosureBN254.root : ∀
      (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R)), 𝒜 A → 𝒜R (RunChain.advRoot P A)
  IxCCAiur.Compression.RunChain.ChainClosureBN254.kzgCollision : ∀
      (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R)), 𝒜 A → 𝒜K (RunChain.advKzg P anch A)
  IxCCAiur.Compression.RunChain.ChainClosureBN254.blake3Collision : ∀
      (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R)), 𝒜 A → 𝒜B (RunChain.advBlake3 P A)
  IxCCAiur.Compression.RunChain.ChainClosureBN254.fold : ∀
      (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R)), 𝒜 A → 𝒜F (RunChain.advFold P anch A)
constructor:
  IxCCAiur.Compression.RunChain.ChainClosureBN254.mk {Ω : Type} {S : Ix.Cert.Crypto.Setting Ω} {R : Type}
    {P : RunChain.ChainParamsBN254}
    {anch :
      Ix.Cert.Crypto.Setting.SRS S →
        BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P) × BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P)}
    {rep43 rep32 : Ix.Cert.Crypto.Setting.SRS S → List UInt8 × List UInt8 × R → KzgWire.G1Point → Polynomial BN254Fr}
    {𝒜 : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R) → Prop}
    {𝒜T : Ix.Cert.Crypto.Adversary S (Vector UInt8 32 × List UInt8 × R) → Prop}
    {𝒜43 : Ix.Cert.Crypto.Adversary S (RunChain.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr)) → Prop}
    {𝒜32 : Ix.Cert.Crypto.Adversary S (RunChain.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr)) → Prop}
    {𝒜21 𝒜R : Ix.Cert.Crypto.Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit) → Prop}
    {𝒜K : Ix.Cert.Crypto.Adversary S (KzgWire.ByteList × KzgWire.ByteList) → Prop}
    {𝒜B : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8) → Prop}
    {𝒜F : Ix.Cert.Crypto.Adversary S (Option RunChain.FoldQuery) → Prop}
    (terminal : ∀ (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R)), 𝒜 A → 𝒜T (RunChain.advTerminal P A))
    (stage43 :
      ∀ (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R)), 𝒜 A → 𝒜43 (RunChain.adv43 P anch rep43 A))
    (stage32 :
      ∀ (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R)), 𝒜 A → 𝒜32 (RunChain.adv32 P anch rep32 A))
    (stage21 : ∀ (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R)), 𝒜 A → 𝒜21 (RunChain.adv21 P A))
    (root : ∀ (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R)), 𝒜 A → 𝒜R (RunChain.advRoot P A))
    (kzgCollision :
      ∀ (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R)), 𝒜 A → 𝒜K (RunChain.advKzg P anch A))
    (blake3Collision :
      ∀ (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R)), 𝒜 A → 𝒜B (RunChain.advBlake3 P A))
    (fold : ∀ (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R)), 𝒜 A → 𝒜F (RunChain.advFold P anch A)) :
    RunChain.ChainClosureBN254 P anch rep43 rep32 𝒜 𝒜T 𝒜43 𝒜32 𝒜21 𝒜R 𝒜K 𝒜B 𝒜F
-/
#guard_msgs in
#print IxCCAiur.Compression.RunChain.ChainClosureBN254

/--
info: structure IxCCAiur.Compression.RunChain.Bls.ChainClosureBLS12381 {Ω : Type} {S : Ix.Cert.Crypto.Setting Ω} {R : Type}
  (P : RunChain.Bls.ChainParamsBLS12381)
  (anch :
    Ix.Cert.Crypto.Setting.SRS S →
      Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P) ×
        Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P))
  (rep43 rep32 : Ix.Cert.Crypto.Setting.SRS S → List UInt8 × List UInt8 × R → KzgWire.G1Point → Polynomial BLS12381Fr)
  (𝒜 : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R) → Prop)
  (𝒜T : Ix.Cert.Crypto.Adversary S (Vector UInt8 32 × List UInt8 × R) → Prop)
  (𝒜43 :
    Ix.Cert.Crypto.Adversary S (RunChain.Bls.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr)) → Prop)
  (𝒜32 :
    Ix.Cert.Crypto.Adversary S (RunChain.Bls.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr)) → Prop)
  (𝒜21 𝒜R : Ix.Cert.Crypto.Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit) → Prop)
  (𝒜K : Ix.Cert.Crypto.Adversary S (KzgWire.ByteList × KzgWire.ByteList) → Prop)
  (𝒜B : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8) → Prop)
  (𝒜F : Ix.Cert.Crypto.Adversary S (Option RunChain.FoldQuery) → Prop) : Prop
number of parameters: 16
fields:
  IxCCAiur.Compression.RunChain.Bls.ChainClosureBLS12381.terminal : ∀
      (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R)), 𝒜 A → 𝒜T (RunChain.Bls.advTerminal P A)
  IxCCAiur.Compression.RunChain.Bls.ChainClosureBLS12381.stage43 : ∀
      (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R)), 𝒜 A → 𝒜43 (RunChain.Bls.adv43 P anch rep43 A)
  IxCCAiur.Compression.RunChain.Bls.ChainClosureBLS12381.stage32 : ∀
      (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R)), 𝒜 A → 𝒜32 (RunChain.Bls.adv32 P anch rep32 A)
  IxCCAiur.Compression.RunChain.Bls.ChainClosureBLS12381.stage21 : ∀
      (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R)), 𝒜 A → 𝒜21 (RunChain.Bls.adv21 P A)
  IxCCAiur.Compression.RunChain.Bls.ChainClosureBLS12381.root : ∀
      (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R)), 𝒜 A → 𝒜R (RunChain.Bls.advRoot P A)
  IxCCAiur.Compression.RunChain.Bls.ChainClosureBLS12381.kzgCollision : ∀
      (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R)), 𝒜 A → 𝒜K (RunChain.Bls.advKzg P anch A)
  IxCCAiur.Compression.RunChain.Bls.ChainClosureBLS12381.blake3Collision : ∀
      (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R)), 𝒜 A → 𝒜B (RunChain.Bls.advBlake3 P A)
  IxCCAiur.Compression.RunChain.Bls.ChainClosureBLS12381.fold : ∀
      (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R)), 𝒜 A → 𝒜F (RunChain.Bls.advFold P anch A)
constructor:
  IxCCAiur.Compression.RunChain.Bls.ChainClosureBLS12381.mk {Ω : Type} {S : Ix.Cert.Crypto.Setting Ω} {R : Type}
    {P : RunChain.Bls.ChainParamsBLS12381}
    {anch :
      Ix.Cert.Crypto.Setting.SRS S →
        Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P) ×
          Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P)}
    {rep43 rep32 : Ix.Cert.Crypto.Setting.SRS S → List UInt8 × List UInt8 × R → KzgWire.G1Point → Polynomial BLS12381Fr}
    {𝒜 : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R) → Prop}
    {𝒜T : Ix.Cert.Crypto.Adversary S (Vector UInt8 32 × List UInt8 × R) → Prop}
    {𝒜43 :
      Ix.Cert.Crypto.Adversary S (RunChain.Bls.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr)) → Prop}
    {𝒜32 :
      Ix.Cert.Crypto.Adversary S (RunChain.Bls.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr)) → Prop}
    {𝒜21 𝒜R : Ix.Cert.Crypto.Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit) → Prop}
    {𝒜K : Ix.Cert.Crypto.Adversary S (KzgWire.ByteList × KzgWire.ByteList) → Prop}
    {𝒜B : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8) → Prop}
    {𝒜F : Ix.Cert.Crypto.Adversary S (Option RunChain.FoldQuery) → Prop}
    (terminal :
      ∀ (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R)), 𝒜 A → 𝒜T (RunChain.Bls.advTerminal P A))
    (stage43 :
      ∀ (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R)), 𝒜 A → 𝒜43 (RunChain.Bls.adv43 P anch rep43 A))
    (stage32 :
      ∀ (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R)), 𝒜 A → 𝒜32 (RunChain.Bls.adv32 P anch rep32 A))
    (stage21 : ∀ (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R)), 𝒜 A → 𝒜21 (RunChain.Bls.adv21 P A))
    (root : ∀ (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R)), 𝒜 A → 𝒜R (RunChain.Bls.advRoot P A))
    (kzgCollision :
      ∀ (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R)), 𝒜 A → 𝒜K (RunChain.Bls.advKzg P anch A))
    (blake3Collision :
      ∀ (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R)), 𝒜 A → 𝒜B (RunChain.Bls.advBlake3 P A))
    (fold :
      ∀ (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R)), 𝒜 A → 𝒜F (RunChain.Bls.advFold P anch A)) :
    RunChain.Bls.ChainClosureBLS12381 P anch rep43 rep32 𝒜 𝒜T 𝒜43 𝒜32 𝒜21 𝒜R 𝒜K 𝒜B 𝒜F
-/
#guard_msgs in
#print IxCCAiur.Compression.RunChain.Bls.ChainClosureBLS12381

/--
info: structure IxCCAiur.Compression.RunChain.CompilerBridgesBN254 {Ω : Type} {sha256 : List UInt8 → List UInt8}
  (key : AiurScsTerminalKey sha256) (arg : TerminalArgument Ω) (P : RunChain.ChainParamsBN254)
  (anch :
    Ix.Cert.Crypto.Setting.SRS (TerminalArgument.setting arg) →
      BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P) × BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P)) :
  Prop
number of parameters: 6
fields:
  IxCCAiur.Compression.RunChain.CompilerBridgesBN254.terminalToStage4 : ∀ (ω : Ω),
      TerminalChain.TerminalToStage4BN254 key (RunChain.ChainParamsBN254.bp P) (RunChain.ChainParamsBN254.M P)
        (anch (Ix.Cert.Crypto.Setting.srs (TerminalArgument.setting arg) ω)) (RunChain.ChainParamsBN254.cfg P)
        (TerminalArgument.bsb22 arg ω)
constructor:
  IxCCAiur.Compression.RunChain.CompilerBridgesBN254.mk {Ω : Type} {sha256 : List UInt8 → List UInt8}
    {key : AiurScsTerminalKey sha256} {arg : TerminalArgument Ω} {P : RunChain.ChainParamsBN254}
    {anch :
      Ix.Cert.Crypto.Setting.SRS (TerminalArgument.setting arg) →
        BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P) × BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P)}
    (terminalToStage4 :
      ∀ (ω : Ω),
        TerminalChain.TerminalToStage4BN254 key (RunChain.ChainParamsBN254.bp P) (RunChain.ChainParamsBN254.M P)
          (anch (Ix.Cert.Crypto.Setting.srs (TerminalArgument.setting arg) ω)) (RunChain.ChainParamsBN254.cfg P)
          (TerminalArgument.bsb22 arg ω)) :
    RunChain.CompilerBridgesBN254 key arg P anch
-/
#guard_msgs in
#print IxCCAiur.Compression.RunChain.CompilerBridgesBN254

/--
info: structure IxCCAiur.Compression.RunChain.Bls.CompilerBridgesBLS12381 {Ω : Type} {sha256 : List UInt8 → List UInt8}
  (key : RunChain.Bls.AiurScsTerminalKeyBls sha256) (arg : RunChain.Bls.TerminalArgumentBls Ω)
  (P : RunChain.Bls.ChainParamsBLS12381)
  (anch :
    Ix.Cert.Crypto.Setting.SRS (RunChain.Bls.TerminalArgumentBls.setting arg) →
      Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P) ×
        Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P)) :
  Prop
number of parameters: 6
fields:
  IxCCAiur.Compression.RunChain.Bls.CompilerBridgesBLS12381.terminalToStage4 : ∀ (ω : Ω),
      RunChain.Bls.TerminalToStage4BLS12381 key (RunChain.Bls.ChainParamsBLS12381.bp P)
        (RunChain.Bls.ChainParamsBLS12381.M P)
        (anch (Ix.Cert.Crypto.Setting.srs (RunChain.Bls.TerminalArgumentBls.setting arg) ω))
        (RunChain.Bls.ChainParamsBLS12381.cfg P) (RunChain.Bls.TerminalArgumentBls.bsb22 arg ω)
constructor:
  IxCCAiur.Compression.RunChain.Bls.CompilerBridgesBLS12381.mk {Ω : Type} {sha256 : List UInt8 → List UInt8}
    {key : RunChain.Bls.AiurScsTerminalKeyBls sha256} {arg : RunChain.Bls.TerminalArgumentBls Ω}
    {P : RunChain.Bls.ChainParamsBLS12381}
    {anch :
      Ix.Cert.Crypto.Setting.SRS (RunChain.Bls.TerminalArgumentBls.setting arg) →
        Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P) ×
          Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P)}
    (terminalToStage4 :
      ∀ (ω : Ω),
        RunChain.Bls.TerminalToStage4BLS12381 key (RunChain.Bls.ChainParamsBLS12381.bp P)
          (RunChain.Bls.ChainParamsBLS12381.M P)
          (anch (Ix.Cert.Crypto.Setting.srs (RunChain.Bls.TerminalArgumentBls.setting arg) ω))
          (RunChain.Bls.ChainParamsBLS12381.cfg P) (RunChain.Bls.TerminalArgumentBls.bsb22 arg ω)) :
    RunChain.Bls.CompilerBridgesBLS12381 key arg P anch
-/
#guard_msgs in
#print IxCCAiur.Compression.RunChain.Bls.CompilerBridgesBLS12381


end IxCCAiur.Compression.ChainAudit
