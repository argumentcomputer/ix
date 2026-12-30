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

The axiom pins and signature locks at the end fix the restated headline theorems. For both
curves (BN254 and BLS12-381) they fix the shape of the SHPLONK stages: the `q`-DLOG reduction
`ShplonkStageKs.rootReduction` is a definition, its correctness `rootReduction_correct` is
proved with no hypothesis about running time, `q`-DLOG hardness (`QDlogHard`) is assumed, and
the budget statements `hRed43`, `hRed32` are the only assumptions about running time, since
Lean cannot express running time.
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

/-- info: 'IxCCAiur.Compression.ShplonkAgm.ShplonkCurve.shplonkPolyOf_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.ShplonkAgm.ShplonkCurve.shplonkPolyOf_root

/-- info: 'IxCCAiur.Compression.ShplonkStageKs.rootReduction_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.ShplonkStageKs.rootReduction_correct

/-- info: 'IxCCAiur.Compression.ShplonkStageKs.shplonk_stage_fail_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.ShplonkStageKs.shplonk_stage_fail_le

/-- info: 'IxCCAiur.Compression.ShplonkTerms.verifyPacked_terms_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.ShplonkTerms.verifyPacked_terms_sound

/-- info: 'IxCCAiur.Compression.ShplonkStageKs.not_qdlog_and_budget_of_binding_break' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.ShplonkStageKs.not_qdlog_and_budget_of_binding_break

/-- info: 'IxCCAiur.Compression.ShplonkStageKs.not_shplonkIopKnowledgeSound_of_false_accept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.ShplonkStageKs.not_shplonkIopKnowledgeSound_of_false_accept

/-- info: 'IxCCAiur.Compression.RunChain.Bls.ks43BLS12381_knowledgeSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.RunChain.Bls.ks43BLS12381_knowledgeSound

/-- info: 'IxCCAiur.Compression.RunChain.Bls.ks32BLS12381_knowledgeSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.RunChain.Bls.ks32BLS12381_knowledgeSound

/-- info: 'IxCCAiur.Compression.ChainModels.not_qdlog_and_budget43_bn254' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.ChainModels.not_qdlog_and_budget43_bn254

/-- info: 'IxCCAiur.Compression.ChainModels.not_qdlog_and_budget32_bn254' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.ChainModels.not_qdlog_and_budget32_bn254

/-- info: 'IxCCAiur.Compression.ChainModels.not_qdlog_and_budget43_bls12381' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.ChainModels.not_qdlog_and_budget43_bls12381

/-- info: 'IxCCAiur.Compression.ChainModels.not_qdlog_and_budget32_bls12381' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.ChainModels.not_qdlog_and_budget32_bls12381

/-- info: 'IxCCAiur.Compression.ChainModels.not_shplonkIop43_of_false_accept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.ChainModels.not_shplonkIop43_of_false_accept

/-- info: 'IxCCAiur.Compression.ChainModels.not_shplonkIop32_of_false_accept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.ChainModels.not_shplonkIop32_of_false_accept

/-- info: 'IxCCAiur.Compression.ChainModels.not_shplonkIop43Bls_of_false_accept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.ChainModels.not_shplonkIop43Bls_of_false_accept

/-- info: 'IxCCAiur.Compression.ChainModels.not_shplonkIop32Bls_of_false_accept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.ChainModels.not_shplonkIop32Bls_of_false_accept

/-- info: 'IxCCAiur.Compression.ChainModels.honestAnchorsBls_toy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.ChainModels.honestAnchorsBls_toy

/-- info: 'Ix.Cert.Crypto.KzgAgm.kzgRootFinder_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Crypto.KzgAgm.kzgRootFinder_unique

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

/-- info: 'IxCCAiur.Compression.ChainModels.not_closure_all_extractors_43_bn254' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.ChainModels.not_closure_all_extractors_43_bn254

/-- info: 'IxCCAiur.Compression.RunChain.not_claimsBindingPinned_true' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.RunChain.not_claimsBindingPinned_true

/-- info: 'IxCCAiur.Compression.RunChain.rootChildrenOf_of_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.RunChain.rootChildrenOf_of_rel

/-- info: 'IxCCAiur.Compression.RunChain.Bls.rootChildrenOf_of_rel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.RunChain.Bls.rootChildrenOf_of_rel

/-! The data the composed adversaries compute from the extractors' outputs uses no
`Classical.choice`. (The composed adversaries themselves mention `BN254Fr[X]` in their types,
whose Mathlib ring structure depends on `Classical.choice`.) -/

/-- info: 'IxCCAiur.Compression.RunChain.advFold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.RunChain.advFold

/-- info: 'IxCCAiur.Compression.RunChain.pickPair' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.RunChain.pickPair

/-- info: 'IxCCAiur.Compression.RunChain.kzgPairsOf' depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.RunChain.kzgPairsOf

/-- info: 'IxCCAiur.Compression.RunChain.blakePairsOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.RunChain.blakePairsOf

/-- info: 'IxCCAiur.Compression.RunChain.rootBytesOf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.RunChain.rootBytesOf

/-- info: 'IxCCAiur.Compression.RunChain.d4Of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.RunChain.d4Of

/-- info: 'IxCCAiur.Compression.RunChain.Bls.advFold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.RunChain.Bls.advFold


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
      ∀ (dec4 : (ℕ → BN254Fr) → RunChain.Data4),
        RunChain.CompilerBridgesBN254 key arg P anch dec4 →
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
                  ∀ {𝒜T : Ix.Cert.Crypto.KsSpec.Adv (terminalKsSpec key arg) → Prop}
                    {ℰT : Ix.Cert.Crypto.KsSpec.ExtClass (terminalKsSpec key arg)} {εT : ℝ},
                    TerminalChain.PlonkBsb22KnowledgeSoundWith key arg 𝒜T ℰT εT →
                      ∀ {𝒜43 : RunChain.StageClass (RunChain.ks43BN254 (TerminalArgument.setting arg) P anch g τOf)}
                        {ℰ43 :
                          Ix.Cert.Crypto.KsSpec.ExtClass
                            (RunChain.ks43BN254 (TerminalArgument.setting arg) P anch g τOf)}
                        {εI43 : ℝ},
                        ShplonkStageKs.ShplonkIopKnowledgeSound
                            (RunChain.ks43BN254 (TerminalArgument.setting arg) P anch g τOf)
                            (RunChain.view43BN254 (TerminalArgument.setting arg) P anch g τOf hHonest) 𝒜43 ℰ43 εI43 →
                          ∀ {𝒜32 : RunChain.StageClass (RunChain.ks32BN254 (TerminalArgument.setting arg) P anch g τOf)}
                            {ℰ32 :
                              Ix.Cert.Crypto.KsSpec.ExtClass
                                (RunChain.ks32BN254 (TerminalArgument.setting arg) P anch g τOf)}
                            {εI32 : ℝ},
                            ShplonkStageKs.ShplonkIopKnowledgeSound
                                (RunChain.ks32BN254 (TerminalArgument.setting arg) P anch g τOf)
                                (RunChain.view32BN254 (TerminalArgument.setting arg) P anch g τOf hHonest) 𝒜32 ℰ32
                                εI32 →
                              ∀ {𝒜21 : RunChain.StageClass (RunChain.ks21 (TerminalArgument.setting arg) P)}
                                {ℰ21 : Ix.Cert.Crypto.KsSpec.ExtClass (RunChain.ks21 (TerminalArgument.setting arg) P)}
                                {ε21 : ℝ},
                                RunChain.Stage21KnowledgeSound (TerminalArgument.setting arg) P 𝒜21 ℰ21 ε21 →
                                  ∀ {𝒜R : RunChain.StageClass (RunChain.ksRoot (TerminalArgument.setting arg) P)}
                                    {ℰR :
                                      Ix.Cert.Crypto.KsSpec.ExtClass (RunChain.ksRoot (TerminalArgument.setting arg) P)}
                                    {εR : ℝ},
                                    RunChain.RootKnowledgeSound (TerminalArgument.setting arg) P 𝒜R ℰR εR →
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
                                                    (RunChain.ChainParamsBN254.bp P) (RunChain.ChainParamsBN254.M P)
                                                    anch 𝒜F εF →
                                                  ∀
                                                    (rep43 :
                                                      Ix.Cert.Crypto.Setting.SRS (TerminalArgument.setting arg) →
                                                        List UInt8 × List UInt8 × TerminalArgument.Rep arg →
                                                          RunChain.Data4 → KzgWire.G1Point → Polynomial BN254Fr)
                                                    (rep32 :
                                                      Ix.Cert.Crypto.Setting.SRS (TerminalArgument.setting arg) →
                                                        List UInt8 × List UInt8 × TerminalArgument.Rep arg →
                                                          RunChain.Data3 → KzgWire.G1Point → Polynomial BN254Fr)
                                                    {𝒜 :
                                                      Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                                                          (List UInt8 × List UInt8 × TerminalArgument.Rep arg) →
                                                        Prop},
                                                    RunChain.ChainClosureBN254 P dec4 rep43 rep32 𝒜 𝒜T ℰT 𝒜43 ℰ43 𝒜32
                                                        ℰ32 𝒜21 ℰ21 𝒜R 𝒜K 𝒜B 𝒜F →
                                                      ∀ (tA tET tE43 : ℕ) (rc43 rc32 : ShplonkStageKs.ReductionCost),
                                                        (∀
                                                            (A' :
                                                              Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                                                                (List UInt8 × List UInt8 × TerminalArgument.Rep arg))
                                                            (ET : Ix.Cert.Crypto.KsSpec.Ext (terminalKsSpec key arg)),
                                                            𝒜 A' →
                                                              ℰT (RunChain.advTerminal P A') ET →
                                                                BudQ (RunChain.budget43 tA tET rc43 D)
                                                                  (Ix.Cert.Crypto.Adversary.run
                                                                    (ShplonkStageKs.rootReduction Kz
                                                                      (RunChain.view43BN254
                                                                        (TerminalArgument.setting arg) P anch g τOf
                                                                        hHonest)
                                                                      (RunChain.adv43 P dec4 rep43 A' ET)))) →
                                                          (∀
                                                              (A' :
                                                                Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                                                                  (List UInt8 × List UInt8 × TerminalArgument.Rep arg))
                                                              (ET : Ix.Cert.Crypto.KsSpec.Ext (terminalKsSpec key arg))
                                                              (E43 :
                                                                Ix.Cert.Crypto.KsSpec.Ext
                                                                  (RunChain.ks43BN254 (TerminalArgument.setting arg) P
                                                                    anch g τOf)),
                                                              𝒜 A' →
                                                                ℰT (RunChain.advTerminal P A') ET →
                                                                  ℰ43 (RunChain.adv43 P dec4 rep43 A' ET) E43 →
                                                                    BudQ (RunChain.budget32 tA tET tE43 rc32 D)
                                                                      (Ix.Cert.Crypto.Adversary.run
                                                                        (ShplonkStageKs.rootReduction Kz
                                                                          (RunChain.view32BN254
                                                                            (TerminalArgument.setting arg) P anch g τOf
                                                                            hHonest)
                                                                          (RunChain.adv32 P dec4 rep43 rep32 A' ET
                                                                            E43)))) →
                                                            ∀
                                                              (A :
                                                                Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                                                                  (List UInt8 × List UInt8 × TerminalArgument.Rep arg)),
                                                              𝒜 A →
                                                                (∀ (ω : Ω),
                                                                    TerminalArgument.repValid arg ω
                                                                      (Ix.Cert.Crypto.Adversary.output
                                                                        (RunChain.advTerminal P A) ω)) →
                                                                  (∀
                                                                      (ET :
                                                                        Ix.Cert.Crypto.KsSpec.Ext
                                                                          (terminalKsSpec key arg)),
                                                                      ℰT (RunChain.advTerminal P A) ET →
                                                                        ∀ (ω : Ω) (Q : KzgWire.G1Point),
                                                                          ShplonkAgm.AgmRep
                                                                            (RunChain.ChainParamsBN254.M P) g (τOf ω) Q
                                                                            (rep43
                                                                              (Ix.Cert.Crypto.Setting.srs
                                                                                (TerminalArgument.setting arg) ω)
                                                                              (Ix.Cert.Crypto.Adversary.output A ω)
                                                                              (RunChain.d4Of P dec4 ET
                                                                                (Ix.Cert.Crypto.Adversary.output A ω))
                                                                              Q)) →
                                                                    (∀
                                                                        (ET :
                                                                          Ix.Cert.Crypto.KsSpec.Ext
                                                                            (terminalKsSpec key arg))
                                                                        (E43 :
                                                                          Ix.Cert.Crypto.KsSpec.Ext
                                                                            (RunChain.ks43BN254
                                                                              (TerminalArgument.setting arg) P anch g
                                                                              τOf)),
                                                                        ℰT (RunChain.advTerminal P A) ET →
                                                                          ℰ43 (RunChain.adv43 P dec4 rep43 A ET) E43 →
                                                                            ∀ (ω : Ω) (Q : KzgWire.G1Point),
                                                                              ShplonkAgm.AgmRep
                                                                                (RunChain.ChainParamsBN254.M P) g
                                                                                (τOf ω) Q
                                                                                (rep32
                                                                                  (Ix.Cert.Crypto.Setting.srs
                                                                                    (TerminalArgument.setting arg) ω)
                                                                                  (Ix.Cert.Crypto.Adversary.output A ω)
                                                                                  (RunChain.d3Of P dec4 rep43 ET E43
                                                                                    (Ix.Cert.Crypto.Setting.srs
                                                                                      (TerminalArgument.setting arg) ω)
                                                                                    (Ix.Cert.Crypto.Adversary.output A
                                                                                      ω))
                                                                                  Q)) →
                                                                      ∃ (ET :
                                                                        Ix.Cert.Crypto.KsSpec.Ext
                                                                          (terminalKsSpec key arg))
                                                                        (E43 :
                                                                        Ix.Cert.Crypto.KsSpec.Ext
                                                                          (RunChain.ks43BN254
                                                                            (TerminalArgument.setting arg) P anch g
                                                                            τOf))
                                                                        (E32 :
                                                                        Ix.Cert.Crypto.KsSpec.Ext
                                                                          (RunChain.ks32BN254
                                                                            (TerminalArgument.setting arg) P anch g
                                                                            τOf))
                                                                        (E21 :
                                                                        Ix.Cert.Crypto.KsSpec.Ext
                                                                          (RunChain.ks21 (TerminalArgument.setting arg)
                                                                            P))
                                                                        (ER :
                                                                        Ix.Cert.Crypto.KsSpec.Ext
                                                                          (RunChain.ksRoot
                                                                            (TerminalArgument.setting arg) P)),
                                                                        ℰT (RunChain.advTerminal P A) ET ∧
                                                                          ℰ43 (RunChain.adv43 P dec4 rep43 A ET) E43 ∧
                                                                            ℰ32
                                                                                (RunChain.adv32 P dec4 rep43 rep32 A ET
                                                                                  E43)
                                                                                E32 ∧
                                                                              ℰ21
                                                                                  (RunChain.adv21 P dec4 rep43 rep32 A
                                                                                    ET E43 E32)
                                                                                  E21 ∧
                                                                                ℰR
                                                                                    (RunChain.advRoot P dec4 rep43 rep32
                                                                                      A ET E43 E32 E21)
                                                                                    ER ∧
                                                                                  (Ix.Cert.Crypto.prob fun (ω : Ω) =>
                                                                                      TerminalArgument.plonkVerify arg ω
                                                                                          (AiurScsTerminalKey.vkBytes
                                                                                            key)
                                                                                          (terminalPublics
                                                                                            (StatementPolicy.terminalDigest
                                                                                              (RunChain.ChainParamsBN254.pol
                                                                                                P)
                                                                                              (StageManifest.rootKeyPin
                                                                                                (RunChain.ChainParamsBN254.manifest
                                                                                                  P))
                                                                                              (Prod.fst
                                                                                                (Ix.Cert.Crypto.Adversary.output
                                                                                                  A ω))))
                                                                                          (Prod.fst
                                                                                            (Prod.snd
                                                                                              (Ix.Cert.Crypto.Adversary.output
                                                                                                A ω))) ∧
                                                                                        ¬RunChain.L3RunConclusionBN254 P
                                                                                            (anch
                                                                                              (Ix.Cert.Crypto.Setting.srs
                                                                                                (TerminalArgument.setting
                                                                                                  arg)
                                                                                                ω))
                                                                                            (Prod.fst
                                                                                              (Ix.Cert.Crypto.Adversary.output
                                                                                                A ω))) ≤
                                                                                    εQ
                                                                                                        (RunChain.budget43
                                                                                                          tA tET rc43
                                                                                                          D) +
                                                                                                      εQ
                                                                                                        (RunChain.budget32
                                                                                                          tA tET tE43
                                                                                                          rc32 D) +
                                                                                                    εT +
                                                                                                  εI43 +
                                                                                                εI32 +
                                                                                              ε21 +
                                                                                            εR +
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
      ∀ (dec4 : (ℕ → BN254Fr) → RunChain.Data4),
        RunChain.CompilerBridgesBN254 key arg P anch dec4 →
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
                  ∀ {𝒜T : Ix.Cert.Crypto.KsSpec.Adv (terminalKsSpec key arg) → Prop}
                    {ℰT : Ix.Cert.Crypto.KsSpec.ExtClass (terminalKsSpec key arg)} {εT : ℝ},
                    TerminalChain.PlonkBsb22KnowledgeSoundWith key arg 𝒜T ℰT εT →
                      ∀ {𝒜43 : RunChain.StageClass (RunChain.ks43BN254 (TerminalArgument.setting arg) P anch g τOf)}
                        {ℰ43 :
                          Ix.Cert.Crypto.KsSpec.ExtClass
                            (RunChain.ks43BN254 (TerminalArgument.setting arg) P anch g τOf)}
                        {εI43 : ℝ},
                        ShplonkStageKs.ShplonkIopKnowledgeSound
                            (RunChain.ks43BN254 (TerminalArgument.setting arg) P anch g τOf)
                            (RunChain.view43BN254 (TerminalArgument.setting arg) P anch g τOf hHonest) 𝒜43 ℰ43 εI43 →
                          ∀ {𝒜32 : RunChain.StageClass (RunChain.ks32BN254 (TerminalArgument.setting arg) P anch g τOf)}
                            {ℰ32 :
                              Ix.Cert.Crypto.KsSpec.ExtClass
                                (RunChain.ks32BN254 (TerminalArgument.setting arg) P anch g τOf)}
                            {εI32 : ℝ},
                            ShplonkStageKs.ShplonkIopKnowledgeSound
                                (RunChain.ks32BN254 (TerminalArgument.setting arg) P anch g τOf)
                                (RunChain.view32BN254 (TerminalArgument.setting arg) P anch g τOf hHonest) 𝒜32 ℰ32
                                εI32 →
                              ∀ {𝒜21 : RunChain.StageClass (RunChain.ks21 (TerminalArgument.setting arg) P)}
                                {ℰ21 : Ix.Cert.Crypto.KsSpec.ExtClass (RunChain.ks21 (TerminalArgument.setting arg) P)}
                                {ε21 : ℝ},
                                RunChain.Stage21KnowledgeSound (TerminalArgument.setting arg) P 𝒜21 ℰ21 ε21 →
                                  ∀ {𝒜R : RunChain.StageClass (RunChain.ksRoot (TerminalArgument.setting arg) P)}
                                    {ℰR :
                                      Ix.Cert.Crypto.KsSpec.ExtClass (RunChain.ksRoot (TerminalArgument.setting arg) P)}
                                    {εR : ℝ},
                                    RunChain.RootKnowledgeSound (TerminalArgument.setting arg) P 𝒜R ℰR εR →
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
                                                    (RunChain.ChainParamsBN254.bp P) (RunChain.ChainParamsBN254.M P)
                                                    anch 𝒜F εF →
                                                  ∀
                                                    (rep43 :
                                                      Ix.Cert.Crypto.Setting.SRS (TerminalArgument.setting arg) →
                                                        List UInt8 × List UInt8 × TerminalArgument.Rep arg →
                                                          RunChain.Data4 → KzgWire.G1Point → Polynomial BN254Fr)
                                                    (rep32 :
                                                      Ix.Cert.Crypto.Setting.SRS (TerminalArgument.setting arg) →
                                                        List UInt8 × List UInt8 × TerminalArgument.Rep arg →
                                                          RunChain.Data3 → KzgWire.G1Point → Polynomial BN254Fr)
                                                    {𝒜 :
                                                      Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                                                          (List UInt8 × List UInt8 × TerminalArgument.Rep arg) →
                                                        Prop},
                                                    RunChain.ChainClosureBN254 P dec4 rep43 rep32 𝒜 𝒜T ℰT 𝒜43 ℰ43 𝒜32
                                                        ℰ32 𝒜21 ℰ21 𝒜R 𝒜K 𝒜B 𝒜F →
                                                      ∀ (tA tET tE43 : ℕ) (rc43 rc32 : ShplonkStageKs.ReductionCost),
                                                        (∀
                                                            (A' :
                                                              Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                                                                (List UInt8 × List UInt8 × TerminalArgument.Rep arg))
                                                            (ET : Ix.Cert.Crypto.KsSpec.Ext (terminalKsSpec key arg)),
                                                            𝒜 A' →
                                                              ℰT (RunChain.advTerminal P A') ET →
                                                                BudQ (RunChain.budget43 tA tET rc43 D)
                                                                  (Ix.Cert.Crypto.Adversary.run
                                                                    (ShplonkStageKs.rootReduction Kz
                                                                      (RunChain.view43BN254
                                                                        (TerminalArgument.setting arg) P anch g τOf
                                                                        hHonest)
                                                                      (RunChain.adv43 P dec4 rep43 A' ET)))) →
                                                          (∀
                                                              (A' :
                                                                Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                                                                  (List UInt8 × List UInt8 × TerminalArgument.Rep arg))
                                                              (ET : Ix.Cert.Crypto.KsSpec.Ext (terminalKsSpec key arg))
                                                              (E43 :
                                                                Ix.Cert.Crypto.KsSpec.Ext
                                                                  (RunChain.ks43BN254 (TerminalArgument.setting arg) P
                                                                    anch g τOf)),
                                                              𝒜 A' →
                                                                ℰT (RunChain.advTerminal P A') ET →
                                                                  ℰ43 (RunChain.adv43 P dec4 rep43 A' ET) E43 →
                                                                    BudQ (RunChain.budget32 tA tET tE43 rc32 D)
                                                                      (Ix.Cert.Crypto.Adversary.run
                                                                        (ShplonkStageKs.rootReduction Kz
                                                                          (RunChain.view32BN254
                                                                            (TerminalArgument.setting arg) P anch g τOf
                                                                            hHonest)
                                                                          (RunChain.adv32 P dec4 rep43 rep32 A' ET
                                                                            E43)))) →
                                                            ∀
                                                              (A :
                                                                Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                                                                  (List UInt8 × List UInt8 × TerminalArgument.Rep arg)),
                                                              𝒜 A →
                                                                (∀ (ω : Ω),
                                                                    TerminalArgument.repValid arg ω
                                                                      (Ix.Cert.Crypto.Adversary.output
                                                                        (RunChain.advTerminal P A) ω)) →
                                                                  (∀
                                                                      (ET :
                                                                        Ix.Cert.Crypto.KsSpec.Ext
                                                                          (terminalKsSpec key arg)),
                                                                      ℰT (RunChain.advTerminal P A) ET →
                                                                        ∀ (ω : Ω) (Q : KzgWire.G1Point),
                                                                          ShplonkAgm.AgmRep
                                                                            (RunChain.ChainParamsBN254.M P) g (τOf ω) Q
                                                                            (rep43
                                                                              (Ix.Cert.Crypto.Setting.srs
                                                                                (TerminalArgument.setting arg) ω)
                                                                              (Ix.Cert.Crypto.Adversary.output A ω)
                                                                              (RunChain.d4Of P dec4 ET
                                                                                (Ix.Cert.Crypto.Adversary.output A ω))
                                                                              Q)) →
                                                                    (∀
                                                                        (ET :
                                                                          Ix.Cert.Crypto.KsSpec.Ext
                                                                            (terminalKsSpec key arg))
                                                                        (E43 :
                                                                          Ix.Cert.Crypto.KsSpec.Ext
                                                                            (RunChain.ks43BN254
                                                                              (TerminalArgument.setting arg) P anch g
                                                                              τOf)),
                                                                        ℰT (RunChain.advTerminal P A) ET →
                                                                          ℰ43 (RunChain.adv43 P dec4 rep43 A ET) E43 →
                                                                            ∀ (ω : Ω) (Q : KzgWire.G1Point),
                                                                              ShplonkAgm.AgmRep
                                                                                (RunChain.ChainParamsBN254.M P) g
                                                                                (τOf ω) Q
                                                                                (rep32
                                                                                  (Ix.Cert.Crypto.Setting.srs
                                                                                    (TerminalArgument.setting arg) ω)
                                                                                  (Ix.Cert.Crypto.Adversary.output A ω)
                                                                                  (RunChain.d3Of P dec4 rep43 ET E43
                                                                                    (Ix.Cert.Crypto.Setting.srs
                                                                                      (TerminalArgument.setting arg) ω)
                                                                                    (Ix.Cert.Crypto.Adversary.output A
                                                                                      ω))
                                                                                  Q)) →
                                                                      ∃ (ET :
                                                                        Ix.Cert.Crypto.KsSpec.Ext
                                                                          (terminalKsSpec key arg))
                                                                        (E43 :
                                                                        Ix.Cert.Crypto.KsSpec.Ext
                                                                          (RunChain.ks43BN254
                                                                            (TerminalArgument.setting arg) P anch g
                                                                            τOf))
                                                                        (E32 :
                                                                        Ix.Cert.Crypto.KsSpec.Ext
                                                                          (RunChain.ks32BN254
                                                                            (TerminalArgument.setting arg) P anch g
                                                                            τOf))
                                                                        (E21 :
                                                                        Ix.Cert.Crypto.KsSpec.Ext
                                                                          (RunChain.ks21 (TerminalArgument.setting arg)
                                                                            P))
                                                                        (ER :
                                                                        Ix.Cert.Crypto.KsSpec.Ext
                                                                          (RunChain.ksRoot
                                                                            (TerminalArgument.setting arg) P)),
                                                                        ℰT (RunChain.advTerminal P A) ET ∧
                                                                          ℰ43 (RunChain.adv43 P dec4 rep43 A ET) E43 ∧
                                                                            ℰ32
                                                                                (RunChain.adv32 P dec4 rep43 rep32 A ET
                                                                                  E43)
                                                                                E32 ∧
                                                                              ℰ21
                                                                                  (RunChain.adv21 P dec4 rep43 rep32 A
                                                                                    ET E43 E32)
                                                                                  E21 ∧
                                                                                ℰR
                                                                                    (RunChain.advRoot P dec4 rep43 rep32
                                                                                      A ET E43 E32 E21)
                                                                                    ER ∧
                                                                                  (Ix.Cert.Crypto.prob fun (ω : Ω) =>
                                                                                      TerminalArgument.plonkVerify arg ω
                                                                                          (AiurScsTerminalKey.vkBytes
                                                                                            key)
                                                                                          (terminalPublics
                                                                                            (StatementPolicy.terminalDigest
                                                                                              (RunChain.ChainParamsBN254.pol
                                                                                                P)
                                                                                              (StageManifest.rootKeyPin
                                                                                                (RunChain.ChainParamsBN254.manifest
                                                                                                  P))
                                                                                              (Prod.fst
                                                                                                (Ix.Cert.Crypto.Adversary.output
                                                                                                  A ω))))
                                                                                          (Prod.fst
                                                                                            (Prod.snd
                                                                                              (Ix.Cert.Crypto.Adversary.output
                                                                                                A ω))) ∧
                                                                                        ¬RunChain.L3RunConclusionBN254 P
                                                                                            (anch
                                                                                              (Ix.Cert.Crypto.Setting.srs
                                                                                                (TerminalArgument.setting
                                                                                                  arg)
                                                                                                ω))
                                                                                            (Prod.fst
                                                                                              (Ix.Cert.Crypto.Adversary.output
                                                                                                A ω))) ≤
                                                                                    (↑(RunChain.budget43 tA tET rc43
                                                                                                D) +
                                                                                            ↑(RunChain.budget32 tA tET
                                                                                                tE43 rc32 D)) /
                                                                                          2 ^ 100 +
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
  ManifestPinnedFor OuterPairingCurve.bls12381 sha256 (RunChain.Bls.ChainParamsBLS12381.manifest P) →
    KzgPackedPure.FinalConfig.policyDigest (RunChain.Bls.ChainParamsBLS12381.cfg P) =
        KzgWire.blake3HashWords
          (KzgPairingSpec.uint8ListToByteList
            (PackedPolicy.encode (StageManifest.policy (RunChain.Bls.ChainParamsBLS12381.manifest P)))) →
      ∀ (dec4 : (ℕ → BLS12381Fr) → RunChain.Bls.Data4),
        RunChain.Bls.CompilerBridgesBLS12381 key arg P anch dec4 →
          ∀
            (hHonest :
              ∀ (ω : Ω),
                ShplonkAgm.HonestAnchorsBls (RunChain.Bls.ChainParamsBLS12381.bp P) g
                  (anch (Ix.Cert.Crypto.Setting.srs (RunChain.Bls.TerminalArgumentBls.setting arg) ω)) (τOf ω))
            {PS : Ix.Cert.Crypto.KzgAgm.PairingSetting BLS12381Fr} {D : ℕ}
            (Kz : Ix.Cert.Crypto.KzgAgm.KzgSetting (RunChain.Bls.TerminalArgumentBls.setting arg) PS D),
            (∀ (ω : Ω), Ix.Cert.Crypto.KzgAgm.KzgSetting.τOf Kz ω = τOf ω) →
              ∀
                {BudQ :
                  ℕ →
                    (Ix.Cert.Crypto.Setting.SRS (RunChain.Bls.TerminalArgumentBls.setting arg) →
                        Ix.Cert.Crypto.OracleComp
                          (Ix.Cert.Crypto.Setting.Q (RunChain.Bls.TerminalArgumentBls.setting arg))
                          (Ix.Cert.Crypto.Setting.R (RunChain.Bls.TerminalArgumentBls.setting arg)) BLS12381Fr) →
                      Prop}
                {εQ : ℕ → ℝ},
                Ix.Cert.Crypto.KzgAgm.QDlogHard Kz BudQ εQ →
                  ∀ {𝒜T : Ix.Cert.Crypto.KsSpec.Adv (RunChain.Bls.terminalKsSpecBls key arg) → Prop}
                    {ℰT : Ix.Cert.Crypto.KsSpec.ExtClass (RunChain.Bls.terminalKsSpecBls key arg)} {εT : ℝ},
                    RunChain.Bls.PlonkBsb22KnowledgeSoundBls key arg 𝒜T ℰT εT →
                      ∀
                        {𝒜43 :
                          RunChain.Bls.StageClass
                            (RunChain.Bls.ks43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)}
                        {ℰ43 :
                          Ix.Cert.Crypto.KsSpec.ExtClass
                            (RunChain.Bls.ks43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)}
                        {εI43 : ℝ},
                        ShplonkStageKs.ShplonkIopKnowledgeSound
                            (RunChain.Bls.ks43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)
                            (RunChain.Bls.view43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf
                              hHonest)
                            𝒜43 ℰ43 εI43 →
                          ∀
                            {𝒜32 :
                              RunChain.Bls.StageClass
                                (RunChain.Bls.ks32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)}
                            {ℰ32 :
                              Ix.Cert.Crypto.KsSpec.ExtClass
                                (RunChain.Bls.ks32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)}
                            {εI32 : ℝ},
                            ShplonkStageKs.ShplonkIopKnowledgeSound
                                (RunChain.Bls.ks32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)
                                (RunChain.Bls.view32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf
                                  hHonest)
                                𝒜32 ℰ32 εI32 →
                              ∀
                                {𝒜21 :
                                  RunChain.Bls.StageClass
                                    (RunChain.Bls.ks21 (RunChain.Bls.TerminalArgumentBls.setting arg) P)}
                                {ℰ21 :
                                  Ix.Cert.Crypto.KsSpec.ExtClass
                                    (RunChain.Bls.ks21 (RunChain.Bls.TerminalArgumentBls.setting arg) P)}
                                {ε21 : ℝ},
                                RunChain.Bls.Stage21KnowledgeSound (RunChain.Bls.TerminalArgumentBls.setting arg) P 𝒜21
                                    ℰ21 ε21 →
                                  ∀
                                    {𝒜R :
                                      RunChain.Bls.StageClass
                                        (RunChain.Bls.ksRoot (RunChain.Bls.TerminalArgumentBls.setting arg) P)}
                                    {ℰR :
                                      Ix.Cert.Crypto.KsSpec.ExtClass
                                        (RunChain.Bls.ksRoot (RunChain.Bls.TerminalArgumentBls.setting arg) P)}
                                    {εR : ℝ},
                                    RunChain.Bls.RootKnowledgeSound (RunChain.Bls.TerminalArgumentBls.setting arg) P 𝒜R
                                        ℰR εR →
                                      ∀
                                        {𝒜K :
                                          Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                              (KzgWire.ByteList × KzgWire.ByteList) →
                                            Prop}
                                        {εK : ℝ},
                                        RunChain.KzgBlake3CollisionResistant
                                            (RunChain.Bls.TerminalArgumentBls.setting arg) 𝒜K εK →
                                          ∀
                                            {𝒜B :
                                              Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                  (List UInt8 × List UInt8) →
                                                Prop}
                                            {εB : ℝ},
                                            RunChain.Blake3CollisionResistant
                                                (RunChain.Bls.TerminalArgumentBls.setting arg) 𝒜B εB →
                                              ∀
                                                {𝒜F :
                                                  Ix.Cert.Crypto.Adversary
                                                      (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                      (Option RunChain.FoldQuery) →
                                                    Prop}
                                                {εF : ℝ},
                                                RunChain.Bls.FoldChallengeBoundBLS12381
                                                    (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                    (RunChain.Bls.ChainParamsBLS12381.bp P)
                                                    (RunChain.Bls.ChainParamsBLS12381.M P) anch 𝒜F εF →
                                                  ∀
                                                    (rep43 :
                                                      Ix.Cert.Crypto.Setting.SRS
                                                          (RunChain.Bls.TerminalArgumentBls.setting arg) →
                                                        List UInt8 ×
                                                            List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg →
                                                          RunChain.Bls.Data4 → KzgWire.G1Point → Polynomial BLS12381Fr)
                                                    (rep32 :
                                                      Ix.Cert.Crypto.Setting.SRS
                                                          (RunChain.Bls.TerminalArgumentBls.setting arg) →
                                                        List UInt8 ×
                                                            List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg →
                                                          RunChain.Bls.Data3 → KzgWire.G1Point → Polynomial BLS12381Fr)
                                                    {𝒜 :
                                                      Ix.Cert.Crypto.Adversary
                                                          (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                          (List UInt8 ×
                                                            List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg) →
                                                        Prop},
                                                    RunChain.Bls.ChainClosureBLS12381 P dec4 rep43 rep32 𝒜 𝒜T ℰT 𝒜43 ℰ43
                                                        𝒜32 ℰ32 𝒜21 ℰ21 𝒜R 𝒜K 𝒜B 𝒜F →
                                                      ∀ (tA tET tE43 : ℕ) (rc43 rc32 : ShplonkStageKs.ReductionCost),
                                                        (∀
                                                            (A' :
                                                              Ix.Cert.Crypto.Adversary
                                                                (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                                (List UInt8 ×
                                                                  List UInt8 ×
                                                                    RunChain.Bls.TerminalArgumentBls.Rep arg))
                                                            (ET :
                                                              Ix.Cert.Crypto.KsSpec.Ext
                                                                (RunChain.Bls.terminalKsSpecBls key arg)),
                                                            𝒜 A' →
                                                              ℰT (RunChain.Bls.advTerminal P A') ET →
                                                                BudQ (RunChain.budget43 tA tET rc43 D)
                                                                  (Ix.Cert.Crypto.Adversary.run
                                                                    (ShplonkStageKs.rootReduction Kz
                                                                      (RunChain.Bls.view43BLS12381
                                                                        (RunChain.Bls.TerminalArgumentBls.setting arg) P
                                                                        anch g τOf hHonest)
                                                                      (RunChain.Bls.adv43 P dec4 rep43 A' ET)))) →
                                                          (∀
                                                              (A' :
                                                                Ix.Cert.Crypto.Adversary
                                                                  (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                                  (List UInt8 ×
                                                                    List UInt8 ×
                                                                      RunChain.Bls.TerminalArgumentBls.Rep arg))
                                                              (ET :
                                                                Ix.Cert.Crypto.KsSpec.Ext
                                                                  (RunChain.Bls.terminalKsSpecBls key arg))
                                                              (E43 :
                                                                Ix.Cert.Crypto.KsSpec.Ext
                                                                  (RunChain.Bls.ks43BLS12381
                                                                    (RunChain.Bls.TerminalArgumentBls.setting arg) P
                                                                    anch g τOf)),
                                                              𝒜 A' →
                                                                ℰT (RunChain.Bls.advTerminal P A') ET →
                                                                  ℰ43 (RunChain.Bls.adv43 P dec4 rep43 A' ET) E43 →
                                                                    BudQ (RunChain.budget32 tA tET tE43 rc32 D)
                                                                      (Ix.Cert.Crypto.Adversary.run
                                                                        (ShplonkStageKs.rootReduction Kz
                                                                          (RunChain.Bls.view32BLS12381
                                                                            (RunChain.Bls.TerminalArgumentBls.setting
                                                                              arg)
                                                                            P anch g τOf hHonest)
                                                                          (RunChain.Bls.adv32 P dec4 rep43 rep32 A' ET
                                                                            E43)))) →
                                                            ∀
                                                              (A :
                                                                Ix.Cert.Crypto.Adversary
                                                                  (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                                  (List UInt8 ×
                                                                    List UInt8 ×
                                                                      RunChain.Bls.TerminalArgumentBls.Rep arg)),
                                                              𝒜 A →
                                                                (∀ (ω : Ω),
                                                                    RunChain.Bls.TerminalArgumentBls.repValid arg ω
                                                                      (Ix.Cert.Crypto.Adversary.output
                                                                        (RunChain.Bls.advTerminal P A) ω)) →
                                                                  (∀
                                                                      (ET :
                                                                        Ix.Cert.Crypto.KsSpec.Ext
                                                                          (RunChain.Bls.terminalKsSpecBls key arg)),
                                                                      ℰT (RunChain.Bls.advTerminal P A) ET →
                                                                        ∀ (ω : Ω) (Q : KzgWire.G1Point),
                                                                          RunChain.Bls.AgmRepBls
                                                                            (RunChain.Bls.ChainParamsBLS12381.M P) g
                                                                            (τOf ω) Q
                                                                            (rep43
                                                                              (Ix.Cert.Crypto.Setting.srs
                                                                                (RunChain.Bls.TerminalArgumentBls.setting
                                                                                  arg)
                                                                                ω)
                                                                              (Ix.Cert.Crypto.Adversary.output A ω)
                                                                              (RunChain.Bls.d4Of P dec4 ET
                                                                                (Ix.Cert.Crypto.Adversary.output A ω))
                                                                              Q)) →
                                                                    (∀
                                                                        (ET :
                                                                          Ix.Cert.Crypto.KsSpec.Ext
                                                                            (RunChain.Bls.terminalKsSpecBls key arg))
                                                                        (E43 :
                                                                          Ix.Cert.Crypto.KsSpec.Ext
                                                                            (RunChain.Bls.ks43BLS12381
                                                                              (RunChain.Bls.TerminalArgumentBls.setting
                                                                                arg)
                                                                              P anch g τOf)),
                                                                        ℰT (RunChain.Bls.advTerminal P A) ET →
                                                                          ℰ43 (RunChain.Bls.adv43 P dec4 rep43 A ET)
                                                                              E43 →
                                                                            ∀ (ω : Ω) (Q : KzgWire.G1Point),
                                                                              RunChain.Bls.AgmRepBls
                                                                                (RunChain.Bls.ChainParamsBLS12381.M P) g
                                                                                (τOf ω) Q
                                                                                (rep32
                                                                                  (Ix.Cert.Crypto.Setting.srs
                                                                                    (RunChain.Bls.TerminalArgumentBls.setting
                                                                                      arg)
                                                                                    ω)
                                                                                  (Ix.Cert.Crypto.Adversary.output A ω)
                                                                                  (RunChain.Bls.d3Of P dec4 rep43 ET E43
                                                                                    (Ix.Cert.Crypto.Setting.srs
                                                                                      (RunChain.Bls.TerminalArgumentBls.setting
                                                                                        arg)
                                                                                      ω)
                                                                                    (Ix.Cert.Crypto.Adversary.output A
                                                                                      ω))
                                                                                  Q)) →
                                                                      ∃ (ET :
                                                                        Ix.Cert.Crypto.KsSpec.Ext
                                                                          (RunChain.Bls.terminalKsSpecBls key arg))
                                                                        (E43 :
                                                                        Ix.Cert.Crypto.KsSpec.Ext
                                                                          (RunChain.Bls.ks43BLS12381
                                                                            (RunChain.Bls.TerminalArgumentBls.setting
                                                                              arg)
                                                                            P anch g τOf))
                                                                        (E32 :
                                                                        Ix.Cert.Crypto.KsSpec.Ext
                                                                          (RunChain.Bls.ks32BLS12381
                                                                            (RunChain.Bls.TerminalArgumentBls.setting
                                                                              arg)
                                                                            P anch g τOf))
                                                                        (E21 :
                                                                        Ix.Cert.Crypto.KsSpec.Ext
                                                                          (RunChain.Bls.ks21
                                                                            (RunChain.Bls.TerminalArgumentBls.setting
                                                                              arg)
                                                                            P))
                                                                        (ER :
                                                                        Ix.Cert.Crypto.KsSpec.Ext
                                                                          (RunChain.Bls.ksRoot
                                                                            (RunChain.Bls.TerminalArgumentBls.setting
                                                                              arg)
                                                                            P)),
                                                                        ℰT (RunChain.Bls.advTerminal P A) ET ∧
                                                                          ℰ43 (RunChain.Bls.adv43 P dec4 rep43 A ET)
                                                                              E43 ∧
                                                                            ℰ32
                                                                                (RunChain.Bls.adv32 P dec4 rep43 rep32 A
                                                                                  ET E43)
                                                                                E32 ∧
                                                                              ℰ21
                                                                                  (RunChain.Bls.adv21 P dec4 rep43 rep32
                                                                                    A ET E43 E32)
                                                                                  E21 ∧
                                                                                ℰR
                                                                                    (RunChain.Bls.advRoot P dec4 rep43
                                                                                      rep32 A ET E43 E32 E21)
                                                                                    ER ∧
                                                                                  (Ix.Cert.Crypto.prob fun (ω : Ω) =>
                                                                                      RunChain.Bls.TerminalArgumentBls.plonkVerify
                                                                                          arg ω
                                                                                          (RunChain.Bls.AiurScsTerminalKeyBls.vkBytes
                                                                                            key)
                                                                                          (RunChain.Bls.terminalPublicsBls
                                                                                            (StatementPolicy.terminalDigest
                                                                                              (RunChain.Bls.ChainParamsBLS12381.pol
                                                                                                P)
                                                                                              (StageManifest.rootKeyPin
                                                                                                (RunChain.Bls.ChainParamsBLS12381.manifest
                                                                                                  P))
                                                                                              (Prod.fst
                                                                                                (Ix.Cert.Crypto.Adversary.output
                                                                                                  A ω))))
                                                                                          (Prod.fst
                                                                                            (Prod.snd
                                                                                              (Ix.Cert.Crypto.Adversary.output
                                                                                                A ω))) ∧
                                                                                        ¬RunChain.Bls.L3RunConclusionBLS12381
                                                                                            P
                                                                                            (anch
                                                                                              (Ix.Cert.Crypto.Setting.srs
                                                                                                (RunChain.Bls.TerminalArgumentBls.setting
                                                                                                  arg)
                                                                                                ω))
                                                                                            (Prod.fst
                                                                                              (Ix.Cert.Crypto.Adversary.output
                                                                                                A ω))) ≤
                                                                                    εQ
                                                                                                        (RunChain.budget43
                                                                                                          tA tET rc43
                                                                                                          D) +
                                                                                                      εQ
                                                                                                        (RunChain.budget32
                                                                                                          tA tET tE43
                                                                                                          rc32 D) +
                                                                                                    εT +
                                                                                                  εI43 +
                                                                                                εI32 +
                                                                                              ε21 +
                                                                                            εR +
                                                                                          εK +
                                                                                        εB +
                                                                                      εF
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
  ManifestPinnedFor OuterPairingCurve.bls12381 sha256 (RunChain.Bls.ChainParamsBLS12381.manifest P) →
    KzgPackedPure.FinalConfig.policyDigest (RunChain.Bls.ChainParamsBLS12381.cfg P) =
        KzgWire.blake3HashWords
          (KzgPairingSpec.uint8ListToByteList
            (PackedPolicy.encode (StageManifest.policy (RunChain.Bls.ChainParamsBLS12381.manifest P)))) →
      ∀ (dec4 : (ℕ → BLS12381Fr) → RunChain.Bls.Data4),
        RunChain.Bls.CompilerBridgesBLS12381 key arg P anch dec4 →
          ∀
            (hHonest :
              ∀ (ω : Ω),
                ShplonkAgm.HonestAnchorsBls (RunChain.Bls.ChainParamsBLS12381.bp P) g
                  (anch (Ix.Cert.Crypto.Setting.srs (RunChain.Bls.TerminalArgumentBls.setting arg) ω)) (τOf ω))
            {PS : Ix.Cert.Crypto.KzgAgm.PairingSetting BLS12381Fr} {D : ℕ}
            (Kz : Ix.Cert.Crypto.KzgAgm.KzgSetting (RunChain.Bls.TerminalArgumentBls.setting arg) PS D),
            (∀ (ω : Ω), Ix.Cert.Crypto.KzgAgm.KzgSetting.τOf Kz ω = τOf ω) →
              ∀
                {BudQ :
                  ℕ →
                    (Ix.Cert.Crypto.Setting.SRS (RunChain.Bls.TerminalArgumentBls.setting arg) →
                        Ix.Cert.Crypto.OracleComp
                          (Ix.Cert.Crypto.Setting.Q (RunChain.Bls.TerminalArgumentBls.setting arg))
                          (Ix.Cert.Crypto.Setting.R (RunChain.Bls.TerminalArgumentBls.setting arg)) BLS12381Fr) →
                      Prop},
                (Ix.Cert.Crypto.KzgAgm.QDlogHard Kz BudQ fun (t : ℕ) => ↑t / 2 ^ 113) →
                  ∀ {𝒜T : Ix.Cert.Crypto.KsSpec.Adv (RunChain.Bls.terminalKsSpecBls key arg) → Prop}
                    {ℰT : Ix.Cert.Crypto.KsSpec.ExtClass (RunChain.Bls.terminalKsSpecBls key arg)} {εT : ℝ},
                    RunChain.Bls.PlonkBsb22KnowledgeSoundBls key arg 𝒜T ℰT εT →
                      ∀
                        {𝒜43 :
                          RunChain.Bls.StageClass
                            (RunChain.Bls.ks43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)}
                        {ℰ43 :
                          Ix.Cert.Crypto.KsSpec.ExtClass
                            (RunChain.Bls.ks43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)}
                        {εI43 : ℝ},
                        ShplonkStageKs.ShplonkIopKnowledgeSound
                            (RunChain.Bls.ks43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)
                            (RunChain.Bls.view43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf
                              hHonest)
                            𝒜43 ℰ43 εI43 →
                          ∀
                            {𝒜32 :
                              RunChain.Bls.StageClass
                                (RunChain.Bls.ks32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)}
                            {ℰ32 :
                              Ix.Cert.Crypto.KsSpec.ExtClass
                                (RunChain.Bls.ks32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)}
                            {εI32 : ℝ},
                            ShplonkStageKs.ShplonkIopKnowledgeSound
                                (RunChain.Bls.ks32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)
                                (RunChain.Bls.view32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf
                                  hHonest)
                                𝒜32 ℰ32 εI32 →
                              ∀
                                {𝒜21 :
                                  RunChain.Bls.StageClass
                                    (RunChain.Bls.ks21 (RunChain.Bls.TerminalArgumentBls.setting arg) P)}
                                {ℰ21 :
                                  Ix.Cert.Crypto.KsSpec.ExtClass
                                    (RunChain.Bls.ks21 (RunChain.Bls.TerminalArgumentBls.setting arg) P)}
                                {ε21 : ℝ},
                                RunChain.Bls.Stage21KnowledgeSound (RunChain.Bls.TerminalArgumentBls.setting arg) P 𝒜21
                                    ℰ21 ε21 →
                                  ∀
                                    {𝒜R :
                                      RunChain.Bls.StageClass
                                        (RunChain.Bls.ksRoot (RunChain.Bls.TerminalArgumentBls.setting arg) P)}
                                    {ℰR :
                                      Ix.Cert.Crypto.KsSpec.ExtClass
                                        (RunChain.Bls.ksRoot (RunChain.Bls.TerminalArgumentBls.setting arg) P)}
                                    {εR : ℝ},
                                    RunChain.Bls.RootKnowledgeSound (RunChain.Bls.TerminalArgumentBls.setting arg) P 𝒜R
                                        ℰR εR →
                                      ∀
                                        {𝒜K :
                                          Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                              (KzgWire.ByteList × KzgWire.ByteList) →
                                            Prop}
                                        {εK : ℝ},
                                        RunChain.KzgBlake3CollisionResistant
                                            (RunChain.Bls.TerminalArgumentBls.setting arg) 𝒜K εK →
                                          ∀
                                            {𝒜B :
                                              Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                  (List UInt8 × List UInt8) →
                                                Prop}
                                            {εB : ℝ},
                                            RunChain.Blake3CollisionResistant
                                                (RunChain.Bls.TerminalArgumentBls.setting arg) 𝒜B εB →
                                              ∀
                                                {𝒜F :
                                                  Ix.Cert.Crypto.Adversary
                                                      (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                      (Option RunChain.FoldQuery) →
                                                    Prop}
                                                {εF : ℝ},
                                                RunChain.Bls.FoldChallengeBoundBLS12381
                                                    (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                    (RunChain.Bls.ChainParamsBLS12381.bp P)
                                                    (RunChain.Bls.ChainParamsBLS12381.M P) anch 𝒜F εF →
                                                  ∀
                                                    (rep43 :
                                                      Ix.Cert.Crypto.Setting.SRS
                                                          (RunChain.Bls.TerminalArgumentBls.setting arg) →
                                                        List UInt8 ×
                                                            List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg →
                                                          RunChain.Bls.Data4 → KzgWire.G1Point → Polynomial BLS12381Fr)
                                                    (rep32 :
                                                      Ix.Cert.Crypto.Setting.SRS
                                                          (RunChain.Bls.TerminalArgumentBls.setting arg) →
                                                        List UInt8 ×
                                                            List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg →
                                                          RunChain.Bls.Data3 → KzgWire.G1Point → Polynomial BLS12381Fr)
                                                    {𝒜 :
                                                      Ix.Cert.Crypto.Adversary
                                                          (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                          (List UInt8 ×
                                                            List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg) →
                                                        Prop},
                                                    RunChain.Bls.ChainClosureBLS12381 P dec4 rep43 rep32 𝒜 𝒜T ℰT 𝒜43 ℰ43
                                                        𝒜32 ℰ32 𝒜21 ℰ21 𝒜R 𝒜K 𝒜B 𝒜F →
                                                      ∀ (tA tET tE43 : ℕ) (rc43 rc32 : ShplonkStageKs.ReductionCost),
                                                        (∀
                                                            (A' :
                                                              Ix.Cert.Crypto.Adversary
                                                                (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                                (List UInt8 ×
                                                                  List UInt8 ×
                                                                    RunChain.Bls.TerminalArgumentBls.Rep arg))
                                                            (ET :
                                                              Ix.Cert.Crypto.KsSpec.Ext
                                                                (RunChain.Bls.terminalKsSpecBls key arg)),
                                                            𝒜 A' →
                                                              ℰT (RunChain.Bls.advTerminal P A') ET →
                                                                BudQ (RunChain.budget43 tA tET rc43 D)
                                                                  (Ix.Cert.Crypto.Adversary.run
                                                                    (ShplonkStageKs.rootReduction Kz
                                                                      (RunChain.Bls.view43BLS12381
                                                                        (RunChain.Bls.TerminalArgumentBls.setting arg) P
                                                                        anch g τOf hHonest)
                                                                      (RunChain.Bls.adv43 P dec4 rep43 A' ET)))) →
                                                          (∀
                                                              (A' :
                                                                Ix.Cert.Crypto.Adversary
                                                                  (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                                  (List UInt8 ×
                                                                    List UInt8 ×
                                                                      RunChain.Bls.TerminalArgumentBls.Rep arg))
                                                              (ET :
                                                                Ix.Cert.Crypto.KsSpec.Ext
                                                                  (RunChain.Bls.terminalKsSpecBls key arg))
                                                              (E43 :
                                                                Ix.Cert.Crypto.KsSpec.Ext
                                                                  (RunChain.Bls.ks43BLS12381
                                                                    (RunChain.Bls.TerminalArgumentBls.setting arg) P
                                                                    anch g τOf)),
                                                              𝒜 A' →
                                                                ℰT (RunChain.Bls.advTerminal P A') ET →
                                                                  ℰ43 (RunChain.Bls.adv43 P dec4 rep43 A' ET) E43 →
                                                                    BudQ (RunChain.budget32 tA tET tE43 rc32 D)
                                                                      (Ix.Cert.Crypto.Adversary.run
                                                                        (ShplonkStageKs.rootReduction Kz
                                                                          (RunChain.Bls.view32BLS12381
                                                                            (RunChain.Bls.TerminalArgumentBls.setting
                                                                              arg)
                                                                            P anch g τOf hHonest)
                                                                          (RunChain.Bls.adv32 P dec4 rep43 rep32 A' ET
                                                                            E43)))) →
                                                            ∀
                                                              (A :
                                                                Ix.Cert.Crypto.Adversary
                                                                  (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                                  (List UInt8 ×
                                                                    List UInt8 ×
                                                                      RunChain.Bls.TerminalArgumentBls.Rep arg)),
                                                              𝒜 A →
                                                                (∀ (ω : Ω),
                                                                    RunChain.Bls.TerminalArgumentBls.repValid arg ω
                                                                      (Ix.Cert.Crypto.Adversary.output
                                                                        (RunChain.Bls.advTerminal P A) ω)) →
                                                                  (∀
                                                                      (ET :
                                                                        Ix.Cert.Crypto.KsSpec.Ext
                                                                          (RunChain.Bls.terminalKsSpecBls key arg)),
                                                                      ℰT (RunChain.Bls.advTerminal P A) ET →
                                                                        ∀ (ω : Ω) (Q : KzgWire.G1Point),
                                                                          RunChain.Bls.AgmRepBls
                                                                            (RunChain.Bls.ChainParamsBLS12381.M P) g
                                                                            (τOf ω) Q
                                                                            (rep43
                                                                              (Ix.Cert.Crypto.Setting.srs
                                                                                (RunChain.Bls.TerminalArgumentBls.setting
                                                                                  arg)
                                                                                ω)
                                                                              (Ix.Cert.Crypto.Adversary.output A ω)
                                                                              (RunChain.Bls.d4Of P dec4 ET
                                                                                (Ix.Cert.Crypto.Adversary.output A ω))
                                                                              Q)) →
                                                                    (∀
                                                                        (ET :
                                                                          Ix.Cert.Crypto.KsSpec.Ext
                                                                            (RunChain.Bls.terminalKsSpecBls key arg))
                                                                        (E43 :
                                                                          Ix.Cert.Crypto.KsSpec.Ext
                                                                            (RunChain.Bls.ks43BLS12381
                                                                              (RunChain.Bls.TerminalArgumentBls.setting
                                                                                arg)
                                                                              P anch g τOf)),
                                                                        ℰT (RunChain.Bls.advTerminal P A) ET →
                                                                          ℰ43 (RunChain.Bls.adv43 P dec4 rep43 A ET)
                                                                              E43 →
                                                                            ∀ (ω : Ω) (Q : KzgWire.G1Point),
                                                                              RunChain.Bls.AgmRepBls
                                                                                (RunChain.Bls.ChainParamsBLS12381.M P) g
                                                                                (τOf ω) Q
                                                                                (rep32
                                                                                  (Ix.Cert.Crypto.Setting.srs
                                                                                    (RunChain.Bls.TerminalArgumentBls.setting
                                                                                      arg)
                                                                                    ω)
                                                                                  (Ix.Cert.Crypto.Adversary.output A ω)
                                                                                  (RunChain.Bls.d3Of P dec4 rep43 ET E43
                                                                                    (Ix.Cert.Crypto.Setting.srs
                                                                                      (RunChain.Bls.TerminalArgumentBls.setting
                                                                                        arg)
                                                                                      ω)
                                                                                    (Ix.Cert.Crypto.Adversary.output A
                                                                                      ω))
                                                                                  Q)) →
                                                                      ∃ (ET :
                                                                        Ix.Cert.Crypto.KsSpec.Ext
                                                                          (RunChain.Bls.terminalKsSpecBls key arg))
                                                                        (E43 :
                                                                        Ix.Cert.Crypto.KsSpec.Ext
                                                                          (RunChain.Bls.ks43BLS12381
                                                                            (RunChain.Bls.TerminalArgumentBls.setting
                                                                              arg)
                                                                            P anch g τOf))
                                                                        (E32 :
                                                                        Ix.Cert.Crypto.KsSpec.Ext
                                                                          (RunChain.Bls.ks32BLS12381
                                                                            (RunChain.Bls.TerminalArgumentBls.setting
                                                                              arg)
                                                                            P anch g τOf))
                                                                        (E21 :
                                                                        Ix.Cert.Crypto.KsSpec.Ext
                                                                          (RunChain.Bls.ks21
                                                                            (RunChain.Bls.TerminalArgumentBls.setting
                                                                              arg)
                                                                            P))
                                                                        (ER :
                                                                        Ix.Cert.Crypto.KsSpec.Ext
                                                                          (RunChain.Bls.ksRoot
                                                                            (RunChain.Bls.TerminalArgumentBls.setting
                                                                              arg)
                                                                            P)),
                                                                        ℰT (RunChain.Bls.advTerminal P A) ET ∧
                                                                          ℰ43 (RunChain.Bls.adv43 P dec4 rep43 A ET)
                                                                              E43 ∧
                                                                            ℰ32
                                                                                (RunChain.Bls.adv32 P dec4 rep43 rep32 A
                                                                                  ET E43)
                                                                                E32 ∧
                                                                              ℰ21
                                                                                  (RunChain.Bls.adv21 P dec4 rep43 rep32
                                                                                    A ET E43 E32)
                                                                                  E21 ∧
                                                                                ℰR
                                                                                    (RunChain.Bls.advRoot P dec4 rep43
                                                                                      rep32 A ET E43 E32 E21)
                                                                                    ER ∧
                                                                                  (Ix.Cert.Crypto.prob fun (ω : Ω) =>
                                                                                      RunChain.Bls.TerminalArgumentBls.plonkVerify
                                                                                          arg ω
                                                                                          (RunChain.Bls.AiurScsTerminalKeyBls.vkBytes
                                                                                            key)
                                                                                          (RunChain.Bls.terminalPublicsBls
                                                                                            (StatementPolicy.terminalDigest
                                                                                              (RunChain.Bls.ChainParamsBLS12381.pol
                                                                                                P)
                                                                                              (StageManifest.rootKeyPin
                                                                                                (RunChain.Bls.ChainParamsBLS12381.manifest
                                                                                                  P))
                                                                                              (Prod.fst
                                                                                                (Ix.Cert.Crypto.Adversary.output
                                                                                                  A ω))))
                                                                                          (Prod.fst
                                                                                            (Prod.snd
                                                                                              (Ix.Cert.Crypto.Adversary.output
                                                                                                A ω))) ∧
                                                                                        ¬RunChain.Bls.L3RunConclusionBLS12381
                                                                                            P
                                                                                            (anch
                                                                                              (Ix.Cert.Crypto.Setting.srs
                                                                                                (RunChain.Bls.TerminalArgumentBls.setting
                                                                                                  arg)
                                                                                                ω))
                                                                                            (Prod.fst
                                                                                              (Ix.Cert.Crypto.Adversary.output
                                                                                                A ω))) ≤
                                                                                    (↑(RunChain.budget43 tA tET rc43
                                                                                                D) +
                                                                                            ↑(RunChain.budget32 tA tET
                                                                                                tE43 rc32 D)) /
                                                                                          2 ^ 113 +
                                                                                        (εT + εI43 + εI32 + ε21 + εR) +
                                                                                      (εK + εB + εF)
-/
#guard_msgs in
#check @IxCCAiur.Compression.RunChain.Bls.l3_run_chain_sound_bls12381_bits

/--
info: @ShplonkStageKs.shplonk_stage_knowledgeSound : ∀ {r : ℕ} [hr : Fact (Nat.Prime r)] {Ω : Type} [inst : Fintype Ω]
  (K : Ix.Cert.Crypto.KsSpec Ω) {C : ShplonkAgm.ShplonkCurve r} (V : ShplonkStageKs.ShplonkView K C)
  {P : Ix.Cert.Crypto.KzgAgm.PairingSetting (ZMod r)} {D : ℕ}
  (Kz : Ix.Cert.Crypto.KzgAgm.KzgSetting (Ix.Cert.Crypto.KsSpec.setting K) P D),
  (∀ (ω : Ω), Ix.Cert.Crypto.KzgAgm.KzgSetting.τOf Kz ω = ShplonkStageKs.ShplonkView.τOf V ω) →
    ∀
      {BudQ :
        ℕ →
          (Ix.Cert.Crypto.Setting.SRS (Ix.Cert.Crypto.KsSpec.setting K) →
              Ix.Cert.Crypto.OracleComp (Ix.Cert.Crypto.Setting.Q (Ix.Cert.Crypto.KsSpec.setting K))
                (Ix.Cert.Crypto.Setting.R (Ix.Cert.Crypto.KsSpec.setting K)) (ZMod r)) →
            Prop}
      {εQ : ℕ → ℝ},
      Ix.Cert.Crypto.KzgAgm.QDlogHard Kz BudQ εQ →
        ∀ {𝒜 : Ix.Cert.Crypto.KsSpec.Adv K → Prop} {ℰ : Ix.Cert.Crypto.KsSpec.ExtClass K} {εI : ℝ},
          ShplonkStageKs.ShplonkIopKnowledgeSound K V 𝒜 ℰ εI →
            ∀ (tQ : ℕ),
              (∀ (A : Ix.Cert.Crypto.KsSpec.Adv K),
                  𝒜 A → BudQ tQ (Ix.Cert.Crypto.Adversary.run (ShplonkStageKs.rootReduction Kz V A))) →
                Ix.Cert.Crypto.KnowledgeSoundWith K 𝒜 ℰ (εQ tQ + εI)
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
        ∀ {𝒜 : RunChain.StageClass (RunChain.ks43BN254 S P anch g τOf)}
          {ℰ : Ix.Cert.Crypto.KsSpec.ExtClass (RunChain.ks43BN254 S P anch g τOf)} {εI : ℝ},
          ShplonkStageKs.ShplonkIopKnowledgeSound (RunChain.ks43BN254 S P anch g τOf)
              (RunChain.view43BN254 S P anch g τOf hHonest) 𝒜 ℰ εI →
            ∀ (tQ : ℕ),
              (∀ (A : Ix.Cert.Crypto.KsSpec.Adv (RunChain.ks43BN254 S P anch g τOf)),
                  𝒜 A →
                    BudQ tQ
                      (Ix.Cert.Crypto.Adversary.run
                        (ShplonkStageKs.rootReduction Kz (RunChain.view43BN254 S P anch g τOf hHonest) A))) →
                RunChain.Stage43KnowledgeSoundBN254 S P anch g τOf 𝒜 ℰ (εQ tQ + εI)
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
        ∀ {𝒜 : RunChain.StageClass (RunChain.ks32BN254 S P anch g τOf)}
          {ℰ : Ix.Cert.Crypto.KsSpec.ExtClass (RunChain.ks32BN254 S P anch g τOf)} {εI : ℝ},
          ShplonkStageKs.ShplonkIopKnowledgeSound (RunChain.ks32BN254 S P anch g τOf)
              (RunChain.view32BN254 S P anch g τOf hHonest) 𝒜 ℰ εI →
            ∀ (tQ : ℕ),
              (∀ (A : Ix.Cert.Crypto.KsSpec.Adv (RunChain.ks32BN254 S P anch g τOf)),
                  𝒜 A →
                    BudQ tQ
                      (Ix.Cert.Crypto.Adversary.run
                        (ShplonkStageKs.rootReduction Kz (RunChain.view32BN254 S P anch g τOf hHonest) A))) →
                RunChain.Stage32KnowledgeSoundBN254 S P anch g τOf 𝒜 ℰ (εQ tQ + εI)
-/
#guard_msgs in
#check @IxCCAiur.Compression.RunChain.ks32BN254_knowledgeSound

/--
info: @RunChain.Bls.ks43BLS12381_knowledgeSound : ∀ {Ω : Type} [inst : Fintype Ω] (S : Ix.Cert.Crypto.Setting Ω)
  (P : RunChain.Bls.ChainParamsBLS12381)
  (anch :
    Ix.Cert.Crypto.Setting.SRS S →
      Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P) ×
        Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P))
  (g : Bls12381BilinearPairing.G1 (RunChain.Bls.ChainParamsBLS12381.bp P)) (τOf : Ω → BLS12381Fr)
  (hHonest :
    ∀ (ω : Ω),
      ShplonkAgm.HonestAnchorsBls (RunChain.Bls.ChainParamsBLS12381.bp P) g (anch (Ix.Cert.Crypto.Setting.srs S ω))
        (τOf ω))
  {PS : Ix.Cert.Crypto.KzgAgm.PairingSetting BLS12381Fr} {D : ℕ} (Kz : Ix.Cert.Crypto.KzgAgm.KzgSetting S PS D),
  (∀ (ω : Ω), Ix.Cert.Crypto.KzgAgm.KzgSetting.τOf Kz ω = τOf ω) →
    ∀
      {BudQ :
        ℕ →
          (Ix.Cert.Crypto.Setting.SRS S →
              Ix.Cert.Crypto.OracleComp (Ix.Cert.Crypto.Setting.Q S) (Ix.Cert.Crypto.Setting.R S) BLS12381Fr) →
            Prop}
      {εQ : ℕ → ℝ},
      Ix.Cert.Crypto.KzgAgm.QDlogHard Kz BudQ εQ →
        ∀ {𝒜 : RunChain.Bls.StageClass (RunChain.Bls.ks43BLS12381 S P anch g τOf)}
          {ℰ : Ix.Cert.Crypto.KsSpec.ExtClass (RunChain.Bls.ks43BLS12381 S P anch g τOf)} {εI : ℝ},
          ShplonkStageKs.ShplonkIopKnowledgeSound (RunChain.Bls.ks43BLS12381 S P anch g τOf)
              (RunChain.Bls.view43BLS12381 S P anch g τOf hHonest) 𝒜 ℰ εI →
            ∀ (tQ : ℕ),
              (∀ (A : Ix.Cert.Crypto.KsSpec.Adv (RunChain.Bls.ks43BLS12381 S P anch g τOf)),
                  𝒜 A →
                    BudQ tQ
                      (Ix.Cert.Crypto.Adversary.run
                        (ShplonkStageKs.rootReduction Kz (RunChain.Bls.view43BLS12381 S P anch g τOf hHonest) A))) →
                Ix.Cert.Crypto.KnowledgeSoundWith (RunChain.Bls.ks43BLS12381 S P anch g τOf) 𝒜 ℰ (εQ tQ + εI)
-/
#guard_msgs in
#check @IxCCAiur.Compression.RunChain.Bls.ks43BLS12381_knowledgeSound

/--
info: @RunChain.Bls.ks32BLS12381_knowledgeSound : ∀ {Ω : Type} [inst : Fintype Ω] (S : Ix.Cert.Crypto.Setting Ω)
  (P : RunChain.Bls.ChainParamsBLS12381)
  (anch :
    Ix.Cert.Crypto.Setting.SRS S →
      Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P) ×
        Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P))
  (g : Bls12381BilinearPairing.G1 (RunChain.Bls.ChainParamsBLS12381.bp P)) (τOf : Ω → BLS12381Fr)
  (hHonest :
    ∀ (ω : Ω),
      ShplonkAgm.HonestAnchorsBls (RunChain.Bls.ChainParamsBLS12381.bp P) g (anch (Ix.Cert.Crypto.Setting.srs S ω))
        (τOf ω))
  {PS : Ix.Cert.Crypto.KzgAgm.PairingSetting BLS12381Fr} {D : ℕ} (Kz : Ix.Cert.Crypto.KzgAgm.KzgSetting S PS D),
  (∀ (ω : Ω), Ix.Cert.Crypto.KzgAgm.KzgSetting.τOf Kz ω = τOf ω) →
    ∀
      {BudQ :
        ℕ →
          (Ix.Cert.Crypto.Setting.SRS S →
              Ix.Cert.Crypto.OracleComp (Ix.Cert.Crypto.Setting.Q S) (Ix.Cert.Crypto.Setting.R S) BLS12381Fr) →
            Prop}
      {εQ : ℕ → ℝ},
      Ix.Cert.Crypto.KzgAgm.QDlogHard Kz BudQ εQ →
        ∀ {𝒜 : RunChain.Bls.StageClass (RunChain.Bls.ks32BLS12381 S P anch g τOf)}
          {ℰ : Ix.Cert.Crypto.KsSpec.ExtClass (RunChain.Bls.ks32BLS12381 S P anch g τOf)} {εI : ℝ},
          ShplonkStageKs.ShplonkIopKnowledgeSound (RunChain.Bls.ks32BLS12381 S P anch g τOf)
              (RunChain.Bls.view32BLS12381 S P anch g τOf hHonest) 𝒜 ℰ εI →
            ∀ (tQ : ℕ),
              (∀ (A : Ix.Cert.Crypto.KsSpec.Adv (RunChain.Bls.ks32BLS12381 S P anch g τOf)),
                  𝒜 A →
                    BudQ tQ
                      (Ix.Cert.Crypto.Adversary.run
                        (ShplonkStageKs.rootReduction Kz (RunChain.Bls.view32BLS12381 S P anch g τOf hHonest) A))) →
                Ix.Cert.Crypto.KnowledgeSoundWith (RunChain.Bls.ks32BLS12381 S P anch g τOf) 𝒜 ℰ (εQ tQ + εI)
-/
#guard_msgs in
#check @IxCCAiur.Compression.RunChain.Bls.ks32BLS12381_knowledgeSound

/--
info: def IxCCAiur.Compression.ShplonkStageKs.rootReduction : {r : ℕ} →
  [hr : Fact (Nat.Prime r)] →
    {Ω : Type} →
      {K : Ix.Cert.Crypto.KsSpec Ω} →
        {C : ShplonkAgm.ShplonkCurve r} →
          {P : Ix.Cert.Crypto.KzgAgm.PairingSetting (ZMod r)} →
            {D : ℕ} →
              Ix.Cert.Crypto.KzgAgm.KzgSetting (Ix.Cert.Crypto.KsSpec.setting K) P D →
                ShplonkStageKs.ShplonkView K C →
                  Ix.Cert.Crypto.Adversary (Ix.Cert.Crypto.KsSpec.setting K)
                      (Ix.Cert.Crypto.KsSpec.Stmt K × Ix.Cert.Crypto.KsSpec.Proof K × Ix.Cert.Crypto.KsSpec.Rep K) →
                    Ix.Cert.Crypto.Adversary (Ix.Cert.Crypto.KsSpec.setting K) (ZMod r) :=
fun {r : ℕ} [Fact (Nat.Prime r)] {Ω : Type} {K : Ix.Cert.Crypto.KsSpec Ω} {C : ShplonkAgm.ShplonkCurve r}
    {P : Ix.Cert.Crypto.KzgAgm.PairingSetting (ZMod r)} {D : ℕ}
    (Kz : Ix.Cert.Crypto.KzgAgm.KzgSetting (Ix.Cert.Crypto.KsSpec.setting K) P D) (V : ShplonkStageKs.ShplonkView K C)
    (A :
      Ix.Cert.Crypto.Adversary (Ix.Cert.Crypto.KsSpec.setting K)
        (Ix.Cert.Crypto.KsSpec.Stmt K × Ix.Cert.Crypto.KsSpec.Proof K × Ix.Cert.Crypto.KsSpec.Rep K)) =>
  Ix.Cert.Crypto.Adversary.post A
    fun (s : Ix.Cert.Crypto.Setting.SRS (Ix.Cert.Crypto.KsSpec.setting K))
      (o : Ix.Cert.Crypto.KsSpec.Stmt K × Ix.Cert.Crypto.KsSpec.Proof K × Ix.Cert.Crypto.KsSpec.Rep K) =>
    Ix.Cert.Crypto.KzgAgm.kzgRootFinder (cast (ShplonkStageKs.rootReduction._proof_1 Kz) s)
      (ShplonkStageKs.ShplonkView.poly V o)
-/
#guard_msgs in
#print IxCCAiur.Compression.ShplonkStageKs.rootReduction

/--
info: @ShplonkStageKs.rootReduction_correct : ∀ {r : ℕ} [hr : Fact (Nat.Prime r)] {Ω : Type} {K : Ix.Cert.Crypto.KsSpec Ω}
  {C : ShplonkAgm.ShplonkCurve r} (V : ShplonkStageKs.ShplonkView K C)
  {P : Ix.Cert.Crypto.KzgAgm.PairingSetting (ZMod r)} {D : ℕ}
  (Kz : Ix.Cert.Crypto.KzgAgm.KzgSetting (Ix.Cert.Crypto.KsSpec.setting K) P D),
  (∀ (ω : Ω), Ix.Cert.Crypto.KzgAgm.KzgSetting.τOf Kz ω = ShplonkStageKs.ShplonkView.τOf V ω) →
    ∀
      (A :
        Ix.Cert.Crypto.Adversary (Ix.Cert.Crypto.KsSpec.setting K)
          (Ix.Cert.Crypto.KsSpec.Stmt K × Ix.Cert.Crypto.KsSpec.Proof K × Ix.Cert.Crypto.KsSpec.Rep K))
      (ω : Ω),
      Ix.Cert.Crypto.KsSpec.verify K ω (Prod.fst (Ix.Cert.Crypto.Adversary.output A ω))
          (Prod.fst (Prod.snd (Ix.Cert.Crypto.Adversary.output A ω))) →
        Ix.Cert.Crypto.KsSpec.repValid K ω (Ix.Cert.Crypto.Adversary.output A ω) →
          ShplonkStageKs.ShplonkView.poly V (Ix.Cert.Crypto.Adversary.output A ω) ≠ 0 →
            Ix.Cert.Crypto.Adversary.output (ShplonkStageKs.rootReduction Kz V A) ω =
              Ix.Cert.Crypto.KzgAgm.KzgSetting.τOf Kz ω
-/
#guard_msgs in
#check @IxCCAiur.Compression.ShplonkStageKs.rootReduction_correct

/--
info: @ShplonkStageKs.shplonk_stage_fail_le : ∀ {r : ℕ} [hr : Fact (Nat.Prime r)] {Ω : Type} [inst : Fintype Ω]
  (K : Ix.Cert.Crypto.KsSpec Ω) {C : ShplonkAgm.ShplonkCurve r} (V : ShplonkStageKs.ShplonkView K C)
  {P : Ix.Cert.Crypto.KzgAgm.PairingSetting (ZMod r)} {D : ℕ}
  (Kz : Ix.Cert.Crypto.KzgAgm.KzgSetting (Ix.Cert.Crypto.KsSpec.setting K) P D),
  (∀ (ω : Ω), Ix.Cert.Crypto.KzgAgm.KzgSetting.τOf Kz ω = ShplonkStageKs.ShplonkView.τOf V ω) →
    ∀ (A : Ix.Cert.Crypto.KsSpec.Adv K),
      Ix.Cert.Crypto.KsSpec.Algebraic K A →
        ∀ (E : Ix.Cert.Crypto.KsSpec.Ext K),
          Ix.Cert.Crypto.prob (Ix.Cert.Crypto.KsSpec.FailEvent K A E) ≤
            (Ix.Cert.Crypto.prob fun (ω : Ω) =>
                Ix.Cert.Crypto.Adversary.output (ShplonkStageKs.rootReduction Kz V A) ω =
                  Ix.Cert.Crypto.KzgAgm.KzgSetting.τOf Kz ω) +
              Ix.Cert.Crypto.prob fun (ω : Ω) =>
                Ix.Cert.Crypto.KsSpec.verify K ω (Prod.fst (Ix.Cert.Crypto.Adversary.output A ω))
                    (Prod.fst (Prod.snd (Ix.Cert.Crypto.Adversary.output A ω))) ∧
                  ShplonkStageKs.ShplonkView.poly V (Ix.Cert.Crypto.Adversary.output A ω) = 0 ∧
                    ¬Ix.Cert.Crypto.KsSpec.rel K ω (Prod.fst (Ix.Cert.Crypto.Adversary.output A ω))
                        (E (Ix.Cert.Crypto.Adversary.output A ω))
-/
#guard_msgs in
#check @IxCCAiur.Compression.ShplonkStageKs.shplonk_stage_fail_le

/--
info: @ShplonkStageKs.not_qdlog_and_budget_of_binding_break : ∀ {r : ℕ} [hr : Fact (Nat.Prime r)] {Ω : Type}
  [inst : Fintype Ω] [Nonempty Ω] (K : Ix.Cert.Crypto.KsSpec Ω) {C : ShplonkAgm.ShplonkCurve r}
  (V : ShplonkStageKs.ShplonkView K C) {P : Ix.Cert.Crypto.KzgAgm.PairingSetting (ZMod r)} {D : ℕ}
  (Kz : Ix.Cert.Crypto.KzgAgm.KzgSetting (Ix.Cert.Crypto.KsSpec.setting K) P D),
  (∀ (ω : Ω), Ix.Cert.Crypto.KzgAgm.KzgSetting.τOf Kz ω = ShplonkStageKs.ShplonkView.τOf V ω) →
    ∀
      {BudQ :
        ℕ →
          (Ix.Cert.Crypto.Setting.SRS (Ix.Cert.Crypto.KsSpec.setting K) →
              Ix.Cert.Crypto.OracleComp (Ix.Cert.Crypto.Setting.Q (Ix.Cert.Crypto.KsSpec.setting K))
                (Ix.Cert.Crypto.Setting.R (Ix.Cert.Crypto.KsSpec.setting K)) (ZMod r)) →
            Prop}
      {εQ : ℕ → ℝ} (tQ : ℕ),
      εQ tQ < 1 →
        ∀ (A : Ix.Cert.Crypto.KsSpec.Adv K),
          Ix.Cert.Crypto.KsSpec.Algebraic K A →
            (∀ (ω : Ω),
                Ix.Cert.Crypto.KsSpec.verify K ω (Prod.fst (Ix.Cert.Crypto.Adversary.output A ω))
                  (Prod.fst (Prod.snd (Ix.Cert.Crypto.Adversary.output A ω)))) →
              (∀ (ω : Ω), ShplonkStageKs.ShplonkView.poly V (Ix.Cert.Crypto.Adversary.output A ω) ≠ 0) →
                ¬(Ix.Cert.Crypto.KzgAgm.QDlogHard Kz BudQ εQ ∧
                    BudQ tQ (Ix.Cert.Crypto.Adversary.run (ShplonkStageKs.rootReduction Kz V A)))
-/
#guard_msgs in
#check @IxCCAiur.Compression.ShplonkStageKs.not_qdlog_and_budget_of_binding_break

/--
info: @ChainModels.not_qdlog_and_budget43_bn254 : ∀ {Ω : Type} [inst : Fintype Ω] (S : Ix.Cert.Crypto.Setting Ω)
  (P : RunChain.ChainParamsBN254)
  (anch :
    Ix.Cert.Crypto.Setting.SRS S →
      BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P) × BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P))
  (g : BilinearPairing.G1 (RunChain.ChainParamsBN254.bp P)) (τOf : Ω → BN254Fr)
  (hHonest :
    ∀ (ω : Ω),
      ShplonkAgm.HonestAnchors (RunChain.ChainParamsBN254.bp P) g (anch (Ix.Cert.Crypto.Setting.srs S ω)) (τOf ω))
  [Nonempty Ω] {PS : Ix.Cert.Crypto.KzgAgm.PairingSetting BN254Fr} {D : ℕ}
  (Kz : Ix.Cert.Crypto.KzgAgm.KzgSetting S PS D),
  (∀ (ω : Ω), Ix.Cert.Crypto.KzgAgm.KzgSetting.τOf Kz ω = τOf ω) →
    ∀
      {BudQ :
        ℕ →
          (Ix.Cert.Crypto.Setting.SRS S →
              Ix.Cert.Crypto.OracleComp (Ix.Cert.Crypto.Setting.Q S) (Ix.Cert.Crypto.Setting.R S) BN254Fr) →
            Prop}
      {εQ : ℕ → ℝ} (tQ : ℕ),
      εQ tQ < 1 →
        ∀ (A : Ix.Cert.Crypto.KsSpec.Adv (RunChain.ks43BN254 S P anch g τOf)),
          Ix.Cert.Crypto.KsSpec.Algebraic (RunChain.ks43BN254 S P anch g τOf) A →
            (∀ (ω : Ω),
                RunChain.Accept43BN254 P (anch (Ix.Cert.Crypto.Setting.srs S ω))
                  (Prod.fst (Ix.Cert.Crypto.Adversary.output A ω))
                  (Prod.fst (Prod.snd (Ix.Cert.Crypto.Adversary.output A ω)))) →
              (∀ (ω : Ω),
                  ShplonkStageKs.ShplonkView.poly (RunChain.view43BN254 S P anch g τOf hHonest)
                      (Ix.Cert.Crypto.Adversary.output A ω) ≠
                    0) →
                ¬(Ix.Cert.Crypto.KzgAgm.QDlogHard Kz BudQ εQ ∧
                    BudQ tQ
                      (Ix.Cert.Crypto.Adversary.run
                        (ShplonkStageKs.rootReduction Kz (RunChain.view43BN254 S P anch g τOf hHonest) A)))
-/
#guard_msgs in
#check @IxCCAiur.Compression.ChainModels.not_qdlog_and_budget43_bn254

/--
info: @ChainModels.not_qdlog_and_budget32_bn254 : ∀ {Ω : Type} [inst : Fintype Ω] (S : Ix.Cert.Crypto.Setting Ω)
  (P : RunChain.ChainParamsBN254)
  (anch :
    Ix.Cert.Crypto.Setting.SRS S →
      BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P) × BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P))
  (g : BilinearPairing.G1 (RunChain.ChainParamsBN254.bp P)) (τOf : Ω → BN254Fr)
  (hHonest :
    ∀ (ω : Ω),
      ShplonkAgm.HonestAnchors (RunChain.ChainParamsBN254.bp P) g (anch (Ix.Cert.Crypto.Setting.srs S ω)) (τOf ω))
  [Nonempty Ω] {PS : Ix.Cert.Crypto.KzgAgm.PairingSetting BN254Fr} {D : ℕ}
  (Kz : Ix.Cert.Crypto.KzgAgm.KzgSetting S PS D),
  (∀ (ω : Ω), Ix.Cert.Crypto.KzgAgm.KzgSetting.τOf Kz ω = τOf ω) →
    ∀
      {BudQ :
        ℕ →
          (Ix.Cert.Crypto.Setting.SRS S →
              Ix.Cert.Crypto.OracleComp (Ix.Cert.Crypto.Setting.Q S) (Ix.Cert.Crypto.Setting.R S) BN254Fr) →
            Prop}
      {εQ : ℕ → ℝ} (tQ : ℕ),
      εQ tQ < 1 →
        ∀ (A : Ix.Cert.Crypto.KsSpec.Adv (RunChain.ks32BN254 S P anch g τOf)),
          Ix.Cert.Crypto.KsSpec.Algebraic (RunChain.ks32BN254 S P anch g τOf) A →
            (∀ (ω : Ω),
                RunChain.Accept32BN254 P (anch (Ix.Cert.Crypto.Setting.srs S ω))
                  (Prod.fst (Ix.Cert.Crypto.Adversary.output A ω))
                  (Prod.fst (Prod.snd (Ix.Cert.Crypto.Adversary.output A ω)))) →
              (∀ (ω : Ω),
                  ShplonkStageKs.ShplonkView.poly (RunChain.view32BN254 S P anch g τOf hHonest)
                      (Ix.Cert.Crypto.Adversary.output A ω) ≠
                    0) →
                ¬(Ix.Cert.Crypto.KzgAgm.QDlogHard Kz BudQ εQ ∧
                    BudQ tQ
                      (Ix.Cert.Crypto.Adversary.run
                        (ShplonkStageKs.rootReduction Kz (RunChain.view32BN254 S P anch g τOf hHonest) A)))
-/
#guard_msgs in
#check @IxCCAiur.Compression.ChainModels.not_qdlog_and_budget32_bn254

/--
info: @ChainModels.not_qdlog_and_budget43_bls12381 : ∀ {Ω : Type} [inst : Fintype Ω] (S : Ix.Cert.Crypto.Setting Ω)
  (P : RunChain.Bls.ChainParamsBLS12381)
  (anch :
    Ix.Cert.Crypto.Setting.SRS S →
      Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P) ×
        Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P))
  (g : Bls12381BilinearPairing.G1 (RunChain.Bls.ChainParamsBLS12381.bp P)) (τOf : Ω → BLS12381Fr)
  (hHonest :
    ∀ (ω : Ω),
      ShplonkAgm.HonestAnchorsBls (RunChain.Bls.ChainParamsBLS12381.bp P) g (anch (Ix.Cert.Crypto.Setting.srs S ω))
        (τOf ω))
  [Nonempty Ω] {PS : Ix.Cert.Crypto.KzgAgm.PairingSetting BLS12381Fr} {D : ℕ}
  (Kz : Ix.Cert.Crypto.KzgAgm.KzgSetting S PS D),
  (∀ (ω : Ω), Ix.Cert.Crypto.KzgAgm.KzgSetting.τOf Kz ω = τOf ω) →
    ∀
      {BudQ :
        ℕ →
          (Ix.Cert.Crypto.Setting.SRS S →
              Ix.Cert.Crypto.OracleComp (Ix.Cert.Crypto.Setting.Q S) (Ix.Cert.Crypto.Setting.R S) BLS12381Fr) →
            Prop}
      {εQ : ℕ → ℝ} (tQ : ℕ),
      εQ tQ < 1 →
        ∀ (A : Ix.Cert.Crypto.KsSpec.Adv (RunChain.Bls.ks43BLS12381 S P anch g τOf)),
          Ix.Cert.Crypto.KsSpec.Algebraic (RunChain.Bls.ks43BLS12381 S P anch g τOf) A →
            (∀ (ω : Ω),
                RunChain.Bls.Accept43BLS12381 P (anch (Ix.Cert.Crypto.Setting.srs S ω))
                  (Prod.fst (Ix.Cert.Crypto.Adversary.output A ω))
                  (Prod.fst (Prod.snd (Ix.Cert.Crypto.Adversary.output A ω)))) →
              (∀ (ω : Ω),
                  ShplonkStageKs.ShplonkView.poly (RunChain.Bls.view43BLS12381 S P anch g τOf hHonest)
                      (Ix.Cert.Crypto.Adversary.output A ω) ≠
                    0) →
                ¬(Ix.Cert.Crypto.KzgAgm.QDlogHard Kz BudQ εQ ∧
                    BudQ tQ
                      (Ix.Cert.Crypto.Adversary.run
                        (ShplonkStageKs.rootReduction Kz (RunChain.Bls.view43BLS12381 S P anch g τOf hHonest) A)))
-/
#guard_msgs in
#check @IxCCAiur.Compression.ChainModels.not_qdlog_and_budget43_bls12381

/--
info: @ChainModels.not_qdlog_and_budget32_bls12381 : ∀ {Ω : Type} [inst : Fintype Ω] (S : Ix.Cert.Crypto.Setting Ω)
  (P : RunChain.Bls.ChainParamsBLS12381)
  (anch :
    Ix.Cert.Crypto.Setting.SRS S →
      Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P) ×
        Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P))
  (g : Bls12381BilinearPairing.G1 (RunChain.Bls.ChainParamsBLS12381.bp P)) (τOf : Ω → BLS12381Fr)
  (hHonest :
    ∀ (ω : Ω),
      ShplonkAgm.HonestAnchorsBls (RunChain.Bls.ChainParamsBLS12381.bp P) g (anch (Ix.Cert.Crypto.Setting.srs S ω))
        (τOf ω))
  [Nonempty Ω] {PS : Ix.Cert.Crypto.KzgAgm.PairingSetting BLS12381Fr} {D : ℕ}
  (Kz : Ix.Cert.Crypto.KzgAgm.KzgSetting S PS D),
  (∀ (ω : Ω), Ix.Cert.Crypto.KzgAgm.KzgSetting.τOf Kz ω = τOf ω) →
    ∀
      {BudQ :
        ℕ →
          (Ix.Cert.Crypto.Setting.SRS S →
              Ix.Cert.Crypto.OracleComp (Ix.Cert.Crypto.Setting.Q S) (Ix.Cert.Crypto.Setting.R S) BLS12381Fr) →
            Prop}
      {εQ : ℕ → ℝ} (tQ : ℕ),
      εQ tQ < 1 →
        ∀ (A : Ix.Cert.Crypto.KsSpec.Adv (RunChain.Bls.ks32BLS12381 S P anch g τOf)),
          Ix.Cert.Crypto.KsSpec.Algebraic (RunChain.Bls.ks32BLS12381 S P anch g τOf) A →
            (∀ (ω : Ω),
                RunChain.Bls.Accept32BLS12381 P (anch (Ix.Cert.Crypto.Setting.srs S ω))
                  (Prod.fst (Ix.Cert.Crypto.Adversary.output A ω))
                  (Prod.fst (Prod.snd (Ix.Cert.Crypto.Adversary.output A ω)))) →
              (∀ (ω : Ω),
                  ShplonkStageKs.ShplonkView.poly (RunChain.Bls.view32BLS12381 S P anch g τOf hHonest)
                      (Ix.Cert.Crypto.Adversary.output A ω) ≠
                    0) →
                ¬(Ix.Cert.Crypto.KzgAgm.QDlogHard Kz BudQ εQ ∧
                    BudQ tQ
                      (Ix.Cert.Crypto.Adversary.run
                        (ShplonkStageKs.rootReduction Kz (RunChain.Bls.view32BLS12381 S P anch g τOf hHonest) A)))
-/
#guard_msgs in
#check @IxCCAiur.Compression.ChainModels.not_qdlog_and_budget32_bls12381

/--
info: @ChainModels.not_shplonkIop43_of_false_accept : ∀ {Ω : Type} [inst : Fintype Ω] (S : Ix.Cert.Crypto.Setting Ω)
  (P : RunChain.ChainParamsBN254)
  (anch :
    Ix.Cert.Crypto.Setting.SRS S →
      BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P) × BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P))
  (g : BilinearPairing.G1 (RunChain.ChainParamsBN254.bp P)) (τOf : Ω → BN254Fr)
  (hHonest :
    ∀ (ω : Ω),
      ShplonkAgm.HonestAnchors (RunChain.ChainParamsBN254.bp P) g (anch (Ix.Cert.Crypto.Setting.srs S ω)) (τOf ω))
  [Nonempty Ω] (ℰ : Ix.Cert.Crypto.KsSpec.ExtClass (RunChain.ks43BN254 S P anch g τOf))
  (A : Ix.Cert.Crypto.KsSpec.Adv (RunChain.ks43BN254 S P anch g τOf)),
  Ix.Cert.Crypto.KsSpec.Algebraic (RunChain.ks43BN254 S P anch g τOf) A →
    (∀ (ω : Ω),
        RunChain.Accept43BN254 P (anch (Ix.Cert.Crypto.Setting.srs S ω))
          (Prod.fst (Ix.Cert.Crypto.Adversary.output A ω))
          (Prod.fst (Prod.snd (Ix.Cert.Crypto.Adversary.output A ω)))) →
      (∀ (ω : Ω),
          ShplonkStageKs.ShplonkView.poly (RunChain.view43BN254 S P anch g τOf hHonest)
              (Ix.Cert.Crypto.Adversary.output A ω) =
            0) →
        (∀ (ω : Ω) (w : RunChain.Data3), ¬RunChain.Rel43BN254 P (Prod.fst (Ix.Cert.Crypto.Adversary.output A ω)) w) →
          ∀ {ε : ℝ},
            ε < 1 →
              ¬ShplonkStageKs.ShplonkIopKnowledgeSound (RunChain.ks43BN254 S P anch g τOf)
                  (RunChain.view43BN254 S P anch g τOf hHonest)
                  (fun (x : Ix.Cert.Crypto.KsSpec.Adv (RunChain.ks43BN254 S P anch g τOf)) => True) ℰ ε
-/
#guard_msgs in
#check @IxCCAiur.Compression.ChainModels.not_shplonkIop43_of_false_accept

/--
info: @ChainModels.not_shplonkIop32_of_false_accept : ∀ {Ω : Type} [inst : Fintype Ω] (S : Ix.Cert.Crypto.Setting Ω)
  (P : RunChain.ChainParamsBN254)
  (anch :
    Ix.Cert.Crypto.Setting.SRS S →
      BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P) × BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P))
  (g : BilinearPairing.G1 (RunChain.ChainParamsBN254.bp P)) (τOf : Ω → BN254Fr)
  (hHonest :
    ∀ (ω : Ω),
      ShplonkAgm.HonestAnchors (RunChain.ChainParamsBN254.bp P) g (anch (Ix.Cert.Crypto.Setting.srs S ω)) (τOf ω))
  [Nonempty Ω] (ℰ : Ix.Cert.Crypto.KsSpec.ExtClass (RunChain.ks32BN254 S P anch g τOf))
  (A : Ix.Cert.Crypto.KsSpec.Adv (RunChain.ks32BN254 S P anch g τOf)),
  Ix.Cert.Crypto.KsSpec.Algebraic (RunChain.ks32BN254 S P anch g τOf) A →
    (∀ (ω : Ω),
        RunChain.Accept32BN254 P (anch (Ix.Cert.Crypto.Setting.srs S ω))
          (Prod.fst (Ix.Cert.Crypto.Adversary.output A ω))
          (Prod.fst (Prod.snd (Ix.Cert.Crypto.Adversary.output A ω)))) →
      (∀ (ω : Ω),
          ShplonkStageKs.ShplonkView.poly (RunChain.view32BN254 S P anch g τOf hHonest)
              (Ix.Cert.Crypto.Adversary.output A ω) =
            0) →
        (∀ (ω : Ω) (w : RunChain.WrapBytes),
            ¬RunChain.Rel32BN254 P (Prod.fst (Ix.Cert.Crypto.Adversary.output A ω)) w) →
          ∀ {ε : ℝ},
            ε < 1 →
              ¬ShplonkStageKs.ShplonkIopKnowledgeSound (RunChain.ks32BN254 S P anch g τOf)
                  (RunChain.view32BN254 S P anch g τOf hHonest)
                  (fun (x : Ix.Cert.Crypto.KsSpec.Adv (RunChain.ks32BN254 S P anch g τOf)) => True) ℰ ε
-/
#guard_msgs in
#check @IxCCAiur.Compression.ChainModels.not_shplonkIop32_of_false_accept

/--
info: @ChainModels.not_shplonkIop43Bls_of_false_accept : ∀ {Ω : Type} [inst : Fintype Ω] (S : Ix.Cert.Crypto.Setting Ω)
  (P : RunChain.Bls.ChainParamsBLS12381)
  (anch :
    Ix.Cert.Crypto.Setting.SRS S →
      Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P) ×
        Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P))
  (g : Bls12381BilinearPairing.G1 (RunChain.Bls.ChainParamsBLS12381.bp P)) (τOf : Ω → BLS12381Fr)
  (hHonest :
    ∀ (ω : Ω),
      ShplonkAgm.HonestAnchorsBls (RunChain.Bls.ChainParamsBLS12381.bp P) g (anch (Ix.Cert.Crypto.Setting.srs S ω))
        (τOf ω))
  [Nonempty Ω] (ℰ : Ix.Cert.Crypto.KsSpec.ExtClass (RunChain.Bls.ks43BLS12381 S P anch g τOf))
  (A : Ix.Cert.Crypto.KsSpec.Adv (RunChain.Bls.ks43BLS12381 S P anch g τOf)),
  Ix.Cert.Crypto.KsSpec.Algebraic (RunChain.Bls.ks43BLS12381 S P anch g τOf) A →
    (∀ (ω : Ω),
        RunChain.Bls.Accept43BLS12381 P (anch (Ix.Cert.Crypto.Setting.srs S ω))
          (Prod.fst (Ix.Cert.Crypto.Adversary.output A ω))
          (Prod.fst (Prod.snd (Ix.Cert.Crypto.Adversary.output A ω)))) →
      (∀ (ω : Ω),
          ShplonkStageKs.ShplonkView.poly (RunChain.Bls.view43BLS12381 S P anch g τOf hHonest)
              (Ix.Cert.Crypto.Adversary.output A ω) =
            0) →
        (∀ (ω : Ω) (w : RunChain.Bls.Data3),
            ¬RunChain.Bls.Rel43BLS12381 P (Prod.fst (Ix.Cert.Crypto.Adversary.output A ω)) w) →
          ∀ {ε : ℝ},
            ε < 1 →
              ¬ShplonkStageKs.ShplonkIopKnowledgeSound (RunChain.Bls.ks43BLS12381 S P anch g τOf)
                  (RunChain.Bls.view43BLS12381 S P anch g τOf hHonest)
                  (fun (x : Ix.Cert.Crypto.KsSpec.Adv (RunChain.Bls.ks43BLS12381 S P anch g τOf)) => True) ℰ ε
-/
#guard_msgs in
#check @IxCCAiur.Compression.ChainModels.not_shplonkIop43Bls_of_false_accept

/--
info: @ChainModels.not_shplonkIop32Bls_of_false_accept : ∀ {Ω : Type} [inst : Fintype Ω] (S : Ix.Cert.Crypto.Setting Ω)
  (P : RunChain.Bls.ChainParamsBLS12381)
  (anch :
    Ix.Cert.Crypto.Setting.SRS S →
      Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P) ×
        Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P))
  (g : Bls12381BilinearPairing.G1 (RunChain.Bls.ChainParamsBLS12381.bp P)) (τOf : Ω → BLS12381Fr)
  (hHonest :
    ∀ (ω : Ω),
      ShplonkAgm.HonestAnchorsBls (RunChain.Bls.ChainParamsBLS12381.bp P) g (anch (Ix.Cert.Crypto.Setting.srs S ω))
        (τOf ω))
  [Nonempty Ω] (ℰ : Ix.Cert.Crypto.KsSpec.ExtClass (RunChain.Bls.ks32BLS12381 S P anch g τOf))
  (A : Ix.Cert.Crypto.KsSpec.Adv (RunChain.Bls.ks32BLS12381 S P anch g τOf)),
  Ix.Cert.Crypto.KsSpec.Algebraic (RunChain.Bls.ks32BLS12381 S P anch g τOf) A →
    (∀ (ω : Ω),
        RunChain.Bls.Accept32BLS12381 P (anch (Ix.Cert.Crypto.Setting.srs S ω))
          (Prod.fst (Ix.Cert.Crypto.Adversary.output A ω))
          (Prod.fst (Prod.snd (Ix.Cert.Crypto.Adversary.output A ω)))) →
      (∀ (ω : Ω),
          ShplonkStageKs.ShplonkView.poly (RunChain.Bls.view32BLS12381 S P anch g τOf hHonest)
              (Ix.Cert.Crypto.Adversary.output A ω) =
            0) →
        (∀ (ω : Ω) (w : RunChain.Bls.WrapBytes),
            ¬RunChain.Bls.Rel32BLS12381 P (Prod.fst (Ix.Cert.Crypto.Adversary.output A ω)) w) →
          ∀ {ε : ℝ},
            ε < 1 →
              ¬ShplonkStageKs.ShplonkIopKnowledgeSound (RunChain.Bls.ks32BLS12381 S P anch g τOf)
                  (RunChain.Bls.view32BLS12381 S P anch g τOf hHonest)
                  (fun (x : Ix.Cert.Crypto.KsSpec.Adv (RunChain.Bls.ks32BLS12381 S P anch g τOf)) => True) ℰ ε
-/
#guard_msgs in
#check @IxCCAiur.Compression.ChainModels.not_shplonkIop32Bls_of_false_accept

/--
info: ChainModels.honestAnchorsBls_toy : ∀ (τ : BLS12381Fr), ShplonkAgm.HonestAnchorsBls toyBlsPairing 1 (1, τ) τ
-/
#guard_msgs in
#check @IxCCAiur.Compression.ChainModels.honestAnchorsBls_toy

/--
info: @ChainModels.bn254_chain_assumptions_consistent : ∀ {Ω : Type} [inst : Fintype Ω] {sha256 : List UInt8 → List UInt8}
  (key : AiurScsTerminalKey sha256) (arg : TerminalArgument Ω) (P : RunChain.ChainParamsBN254)
  (anch :
    Ix.Cert.Crypto.Setting.SRS (TerminalArgument.setting arg) →
      BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P) × BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P))
  (g : BilinearPairing.G1 (RunChain.ChainParamsBN254.bp P)) (τOf : Ω → BN254Fr)
  (hHonest :
    ∀ (ω : Ω),
      ShplonkAgm.HonestAnchors (RunChain.ChainParamsBN254.bp P) g
        (anch (Ix.Cert.Crypto.Setting.srs (TerminalArgument.setting arg) ω)) (τOf ω))
  {PS : Ix.Cert.Crypto.KzgAgm.PairingSetting BN254Fr} {D : ℕ}
  (Kz : Ix.Cert.Crypto.KzgAgm.KzgSetting (TerminalArgument.setting arg) PS D) (dec4 : (ℕ → BN254Fr) → RunChain.Data4)
  (rep43 :
    Ix.Cert.Crypto.Setting.SRS (TerminalArgument.setting arg) →
      List UInt8 × List UInt8 × TerminalArgument.Rep arg → RunChain.Data4 → KzgWire.G1Point → Polynomial BN254Fr)
  (rep32 :
    Ix.Cert.Crypto.Setting.SRS (TerminalArgument.setting arg) →
      List UInt8 × List UInt8 × TerminalArgument.Rep arg → RunChain.Data3 → KzgWire.G1Point → Polynomial BN254Fr)
  (tA tET tE43 : ℕ) (rc43 rc32 : ShplonkStageKs.ReductionCost),
  (Ix.Cert.Crypto.KzgAgm.QDlogHard Kz
      (fun (x : ℕ)
          (x_1 :
            Ix.Cert.Crypto.Setting.SRS (TerminalArgument.setting arg) →
              Ix.Cert.Crypto.OracleComp (Ix.Cert.Crypto.Setting.Q (TerminalArgument.setting arg))
                (Ix.Cert.Crypto.Setting.R (TerminalArgument.setting arg)) BN254Fr) =>
        True)
      fun (x : ℕ) => 1) ∧
    (∀
        (A' :
          Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg) (List UInt8 × List UInt8 × TerminalArgument.Rep arg))
        (ET : Vector UInt8 32 × List UInt8 × TerminalArgument.Rep arg → ℕ → BN254Fr),
        (fun
                (x :
                  Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                    (List UInt8 × List UInt8 × TerminalArgument.Rep arg)) =>
              True)
            A' →
          (fun
                  (x :
                    Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                      (Vector UInt8 32 × List UInt8 × TerminalArgument.Rep arg))
                  (x_1 : Vector UInt8 32 × List UInt8 × TerminalArgument.Rep arg → ℕ → BN254Fr) =>
                True)
              (RunChain.advTerminal P A') ET →
            (fun (x : ℕ)
                  (x_1 :
                    Ix.Cert.Crypto.Setting.SRS
                        (Ix.Cert.Crypto.KsSpec.setting
                          (RunChain.ks43BN254 (TerminalArgument.setting arg) P anch g τOf)) →
                      Ix.Cert.Crypto.OracleComp
                        (Ix.Cert.Crypto.Setting.Q
                          (Ix.Cert.Crypto.KsSpec.setting
                            (RunChain.ks43BN254 (TerminalArgument.setting arg) P anch g τOf)))
                        (Ix.Cert.Crypto.Setting.R
                          (Ix.Cert.Crypto.KsSpec.setting
                            (RunChain.ks43BN254 (TerminalArgument.setting arg) P anch g τOf)))
                        (ZMod Ix.Cert.Compression.Foreign.bn254FrModulus)) =>
                True)
              (RunChain.budget43 tA tET rc43 D)
              (Ix.Cert.Crypto.Adversary.run
                (ShplonkStageKs.rootReduction Kz
                  (RunChain.view43BN254 (TerminalArgument.setting arg) P anch g τOf hHonest)
                  (RunChain.adv43 P dec4 rep43 A' ET)))) ∧
      (∀
          (A' :
            Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
              (List UInt8 × List UInt8 × TerminalArgument.Rep arg))
          (ET : Vector UInt8 32 × List UInt8 × TerminalArgument.Rep arg → ℕ → BN254Fr)
          (E43 : RunChain.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr) → RunChain.Data3),
          (fun
                  (x :
                    Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                      (List UInt8 × List UInt8 × TerminalArgument.Rep arg)) =>
                True)
              A' →
            (fun
                    (x :
                      Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                        (Vector UInt8 32 × List UInt8 × TerminalArgument.Rep arg))
                    (x_1 : Vector UInt8 32 × List UInt8 × TerminalArgument.Rep arg → ℕ → BN254Fr) =>
                  True)
                (RunChain.advTerminal P A') ET →
              (fun
                      (x :
                        Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                          (RunChain.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr)))
                      (x_1 : RunChain.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr) → RunChain.Data3) =>
                    True)
                  (RunChain.adv43 P dec4 rep43 A' ET) E43 →
                (fun (x : ℕ)
                      (x_1 :
                        Ix.Cert.Crypto.Setting.SRS
                            (Ix.Cert.Crypto.KsSpec.setting
                              (RunChain.ks32BN254 (TerminalArgument.setting arg) P anch g τOf)) →
                          Ix.Cert.Crypto.OracleComp
                            (Ix.Cert.Crypto.Setting.Q
                              (Ix.Cert.Crypto.KsSpec.setting
                                (RunChain.ks32BN254 (TerminalArgument.setting arg) P anch g τOf)))
                            (Ix.Cert.Crypto.Setting.R
                              (Ix.Cert.Crypto.KsSpec.setting
                                (RunChain.ks32BN254 (TerminalArgument.setting arg) P anch g τOf)))
                            (ZMod Ix.Cert.Compression.Foreign.bn254FrModulus)) =>
                    True)
                  (RunChain.budget32 tA tET tE43 rc32 D)
                  (Ix.Cert.Crypto.Adversary.run
                    (ShplonkStageKs.rootReduction Kz
                      (RunChain.view32BN254 (TerminalArgument.setting arg) P anch g τOf hHonest)
                      (RunChain.adv32 P dec4 rep43 rep32 A' ET E43)))) ∧
        TerminalChain.PlonkBsb22KnowledgeSoundWith key arg
            (fun (x : Ix.Cert.Crypto.KsSpec.Adv (terminalKsSpec key arg)) => True)
            (fun (x : Ix.Cert.Crypto.KsSpec.Adv (terminalKsSpec key arg))
                (x_1 : Ix.Cert.Crypto.KsSpec.Ext (terminalKsSpec key arg)) =>
              True)
            1 ∧
          ShplonkStageKs.ShplonkIopKnowledgeSound (RunChain.ks43BN254 (TerminalArgument.setting arg) P anch g τOf)
              (RunChain.view43BN254 (TerminalArgument.setting arg) P anch g τOf hHonest)
              (fun (x : Ix.Cert.Crypto.KsSpec.Adv (RunChain.ks43BN254 (TerminalArgument.setting arg) P anch g τOf)) =>
                True)
              (fun (x : Ix.Cert.Crypto.KsSpec.Adv (RunChain.ks43BN254 (TerminalArgument.setting arg) P anch g τOf))
                  (x_1 : Ix.Cert.Crypto.KsSpec.Ext (RunChain.ks43BN254 (TerminalArgument.setting arg) P anch g τOf)) =>
                True)
              1 ∧
            ShplonkStageKs.ShplonkIopKnowledgeSound (RunChain.ks32BN254 (TerminalArgument.setting arg) P anch g τOf)
                (RunChain.view32BN254 (TerminalArgument.setting arg) P anch g τOf hHonest)
                (fun (x : Ix.Cert.Crypto.KsSpec.Adv (RunChain.ks32BN254 (TerminalArgument.setting arg) P anch g τOf)) =>
                  True)
                (fun (x : Ix.Cert.Crypto.KsSpec.Adv (RunChain.ks32BN254 (TerminalArgument.setting arg) P anch g τOf))
                    (x_1 :
                      Ix.Cert.Crypto.KsSpec.Ext (RunChain.ks32BN254 (TerminalArgument.setting arg) P anch g τOf)) =>
                  True)
                1 ∧
              RunChain.Stage21KnowledgeSound (TerminalArgument.setting arg) P
                  (fun (x : Ix.Cert.Crypto.KsSpec.Adv (RunChain.ks21 (TerminalArgument.setting arg) P)) => True)
                  (fun (x : Ix.Cert.Crypto.KsSpec.Adv (RunChain.ks21 (TerminalArgument.setting arg) P))
                      (x_1 : Ix.Cert.Crypto.KsSpec.Ext (RunChain.ks21 (TerminalArgument.setting arg) P)) =>
                    True)
                  1 ∧
                RunChain.RootKnowledgeSound (TerminalArgument.setting arg) P
                    (fun (x : Ix.Cert.Crypto.KsSpec.Adv (RunChain.ksRoot (TerminalArgument.setting arg) P)) => True)
                    (fun (x : Ix.Cert.Crypto.KsSpec.Adv (RunChain.ksRoot (TerminalArgument.setting arg) P))
                        (x_1 : Ix.Cert.Crypto.KsSpec.Ext (RunChain.ksRoot (TerminalArgument.setting arg) P)) =>
                      True)
                    1 ∧
                  RunChain.KzgBlake3CollisionResistant (TerminalArgument.setting arg)
                      (fun
                          (x :
                            Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                              (KzgWire.ByteList × KzgWire.ByteList)) =>
                        True)
                      1 ∧
                    RunChain.Blake3CollisionResistant (TerminalArgument.setting arg)
                        (fun (x : Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg) (List UInt8 × List UInt8)) =>
                          True)
                        1 ∧
                      RunChain.FoldChallengeBoundBN254 (TerminalArgument.setting arg) (RunChain.ChainParamsBN254.bp P)
                          (RunChain.ChainParamsBN254.M P) anch
                          (fun
                              (x :
                                Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg) (Option RunChain.FoldQuery)) =>
                            True)
                          1 ∧
                        RunChain.ChainClosureBN254 P dec4 rep43 rep32
                          (fun
                              (x :
                                Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                                  (List UInt8 × List UInt8 × TerminalArgument.Rep arg)) =>
                            True)
                          (fun
                              (x :
                                Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                                  (Vector UInt8 32 × List UInt8 × TerminalArgument.Rep arg)) =>
                            True)
                          (fun
                              (x :
                                Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                                  (Vector UInt8 32 × List UInt8 × TerminalArgument.Rep arg))
                              (x_1 : Vector UInt8 32 × List UInt8 × TerminalArgument.Rep arg → ℕ → BN254Fr) =>
                            True)
                          (fun
                              (x :
                                Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                                  (RunChain.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr))) =>
                            True)
                          (fun
                              (x :
                                Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                                  (RunChain.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr)))
                              (x_1 :
                                RunChain.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr) →
                                  RunChain.Data3) =>
                            True)
                          (fun
                              (x :
                                Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                                  (RunChain.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr))) =>
                            True)
                          (fun
                              (x :
                                Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                                  (RunChain.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr)))
                              (x_1 :
                                RunChain.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr) →
                                  RunChain.WrapBytes) =>
                            True)
                          (fun
                              (x :
                                Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                                  ((List UInt8 × List UInt8) × List UInt8 × Unit)) =>
                            True)
                          (fun
                              (x :
                                Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                                  ((List UInt8 × List UInt8) × List UInt8 × Unit))
                              (x_1 : (List UInt8 × List UInt8) × List UInt8 × Unit → RunChain.WrapBytes) =>
                            True)
                          (fun
                              (x :
                                Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                                  ((List UInt8 × List UInt8) × List UInt8 × Unit)) =>
                            True)
                          (fun
                              (x :
                                Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                                  (KzgWire.ByteList × KzgWire.ByteList)) =>
                            True)
                          (fun
                              (x : Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg) (List UInt8 × List UInt8)) =>
                            True)
                          fun
                            (x : Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg) (Option RunChain.FoldQuery)) =>
                          True
-/
#guard_msgs in
#check @IxCCAiur.Compression.ChainModels.bn254_chain_assumptions_consistent

/--
info: @ChainModels.bls12381_chain_assumptions_consistent : ∀ {Ω : Type} [inst : Fintype Ω] {sha256 : List UInt8 → List UInt8}
  (key : RunChain.Bls.AiurScsTerminalKeyBls sha256) (arg : RunChain.Bls.TerminalArgumentBls Ω)
  (P : RunChain.Bls.ChainParamsBLS12381)
  (anch :
    Ix.Cert.Crypto.Setting.SRS (RunChain.Bls.TerminalArgumentBls.setting arg) →
      Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P) ×
        Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P))
  (g : Bls12381BilinearPairing.G1 (RunChain.Bls.ChainParamsBLS12381.bp P)) (τOf : Ω → BLS12381Fr)
  (hHonest :
    ∀ (ω : Ω),
      ShplonkAgm.HonestAnchorsBls (RunChain.Bls.ChainParamsBLS12381.bp P) g
        (anch (Ix.Cert.Crypto.Setting.srs (RunChain.Bls.TerminalArgumentBls.setting arg) ω)) (τOf ω))
  {PS : Ix.Cert.Crypto.KzgAgm.PairingSetting BLS12381Fr} {D : ℕ}
  (Kz : Ix.Cert.Crypto.KzgAgm.KzgSetting (RunChain.Bls.TerminalArgumentBls.setting arg) PS D)
  (dec4 : (ℕ → BLS12381Fr) → RunChain.Bls.Data4)
  (rep43 :
    Ix.Cert.Crypto.Setting.SRS (RunChain.Bls.TerminalArgumentBls.setting arg) →
      List UInt8 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg →
        RunChain.Bls.Data4 → KzgWire.G1Point → Polynomial BLS12381Fr)
  (rep32 :
    Ix.Cert.Crypto.Setting.SRS (RunChain.Bls.TerminalArgumentBls.setting arg) →
      List UInt8 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg →
        RunChain.Bls.Data3 → KzgWire.G1Point → Polynomial BLS12381Fr)
  (tA tET tE43 : ℕ) (rc43 rc32 : ShplonkStageKs.ReductionCost),
  (Ix.Cert.Crypto.KzgAgm.QDlogHard Kz
      (fun (x : ℕ)
          (x_1 :
            Ix.Cert.Crypto.Setting.SRS (RunChain.Bls.TerminalArgumentBls.setting arg) →
              Ix.Cert.Crypto.OracleComp (Ix.Cert.Crypto.Setting.Q (RunChain.Bls.TerminalArgumentBls.setting arg))
                (Ix.Cert.Crypto.Setting.R (RunChain.Bls.TerminalArgumentBls.setting arg)) BLS12381Fr) =>
        True)
      fun (x : ℕ) => 1) ∧
    (∀
        (A' :
          Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
            (List UInt8 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg))
        (ET : Vector UInt8 32 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg → ℕ → BLS12381Fr),
        (fun
                (x :
                  Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                    (List UInt8 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg)) =>
              True)
            A' →
          (fun
                  (x :
                    Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                      (Vector UInt8 32 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg))
                  (x_1 : Vector UInt8 32 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg → ℕ → BLS12381Fr) =>
                True)
              (RunChain.Bls.advTerminal P A') ET →
            (fun (x : ℕ)
                  (x_1 :
                    Ix.Cert.Crypto.Setting.SRS
                        (Ix.Cert.Crypto.KsSpec.setting
                          (RunChain.Bls.ks43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)) →
                      Ix.Cert.Crypto.OracleComp
                        (Ix.Cert.Crypto.Setting.Q
                          (Ix.Cert.Crypto.KsSpec.setting
                            (RunChain.Bls.ks43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)))
                        (Ix.Cert.Crypto.Setting.R
                          (Ix.Cert.Crypto.KsSpec.setting
                            (RunChain.Bls.ks43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)))
                        (ZMod Ix.Cert.Compression.Bls12381.Field.bls12381FrModulus)) =>
                True)
              (RunChain.budget43 tA tET rc43 D)
              (Ix.Cert.Crypto.Adversary.run
                (ShplonkStageKs.rootReduction Kz
                  (RunChain.Bls.view43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf hHonest)
                  (RunChain.Bls.adv43 P dec4 rep43 A' ET)))) ∧
      (∀
          (A' :
            Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
              (List UInt8 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg))
          (ET : Vector UInt8 32 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg → ℕ → BLS12381Fr)
          (E43 : RunChain.Bls.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr) → RunChain.Bls.Data3),
          (fun
                  (x :
                    Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                      (List UInt8 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg)) =>
                True)
              A' →
            (fun
                    (x :
                      Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                        (Vector UInt8 32 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg))
                    (x_1 : Vector UInt8 32 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg → ℕ → BLS12381Fr) =>
                  True)
                (RunChain.Bls.advTerminal P A') ET →
              (fun
                      (x :
                        Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                          (RunChain.Bls.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr)))
                      (x_1 :
                        RunChain.Bls.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr) →
                          RunChain.Bls.Data3) =>
                    True)
                  (RunChain.Bls.adv43 P dec4 rep43 A' ET) E43 →
                (fun (x : ℕ)
                      (x_1 :
                        Ix.Cert.Crypto.Setting.SRS
                            (Ix.Cert.Crypto.KsSpec.setting
                              (RunChain.Bls.ks32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)) →
                          Ix.Cert.Crypto.OracleComp
                            (Ix.Cert.Crypto.Setting.Q
                              (Ix.Cert.Crypto.KsSpec.setting
                                (RunChain.Bls.ks32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g
                                  τOf)))
                            (Ix.Cert.Crypto.Setting.R
                              (Ix.Cert.Crypto.KsSpec.setting
                                (RunChain.Bls.ks32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g
                                  τOf)))
                            (ZMod Ix.Cert.Compression.Bls12381.Field.bls12381FrModulus)) =>
                    True)
                  (RunChain.budget32 tA tET tE43 rc32 D)
                  (Ix.Cert.Crypto.Adversary.run
                    (ShplonkStageKs.rootReduction Kz
                      (RunChain.Bls.view32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf hHonest)
                      (RunChain.Bls.adv32 P dec4 rep43 rep32 A' ET E43)))) ∧
        RunChain.Bls.PlonkBsb22KnowledgeSoundBls key arg
            (fun (x : Ix.Cert.Crypto.KsSpec.Adv (RunChain.Bls.terminalKsSpecBls key arg)) => True)
            (fun (x : Ix.Cert.Crypto.KsSpec.Adv (RunChain.Bls.terminalKsSpecBls key arg))
                (x_1 : Ix.Cert.Crypto.KsSpec.Ext (RunChain.Bls.terminalKsSpecBls key arg)) =>
              True)
            1 ∧
          ShplonkStageKs.ShplonkIopKnowledgeSound
              (RunChain.Bls.ks43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)
              (RunChain.Bls.view43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf hHonest)
              (fun
                  (x :
                    Ix.Cert.Crypto.KsSpec.Adv
                      (RunChain.Bls.ks43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)) =>
                True)
              (fun
                  (x :
                    Ix.Cert.Crypto.KsSpec.Adv
                      (RunChain.Bls.ks43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf))
                  (x_1 :
                    Ix.Cert.Crypto.KsSpec.Ext
                      (RunChain.Bls.ks43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)) =>
                True)
              1 ∧
            ShplonkStageKs.ShplonkIopKnowledgeSound
                (RunChain.Bls.ks32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)
                (RunChain.Bls.view32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf hHonest)
                (fun
                    (x :
                      Ix.Cert.Crypto.KsSpec.Adv
                        (RunChain.Bls.ks32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)) =>
                  True)
                (fun
                    (x :
                      Ix.Cert.Crypto.KsSpec.Adv
                        (RunChain.Bls.ks32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf))
                    (x_1 :
                      Ix.Cert.Crypto.KsSpec.Ext
                        (RunChain.Bls.ks32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)) =>
                  True)
                1 ∧
              RunChain.Bls.Stage21KnowledgeSound (RunChain.Bls.TerminalArgumentBls.setting arg) P
                  (fun
                      (x :
                        Ix.Cert.Crypto.KsSpec.Adv
                          (RunChain.Bls.ks21 (RunChain.Bls.TerminalArgumentBls.setting arg) P)) =>
                    True)
                  (fun
                      (x :
                        Ix.Cert.Crypto.KsSpec.Adv (RunChain.Bls.ks21 (RunChain.Bls.TerminalArgumentBls.setting arg) P))
                      (x_1 :
                        Ix.Cert.Crypto.KsSpec.Ext
                          (RunChain.Bls.ks21 (RunChain.Bls.TerminalArgumentBls.setting arg) P)) =>
                    True)
                  1 ∧
                RunChain.Bls.RootKnowledgeSound (RunChain.Bls.TerminalArgumentBls.setting arg) P
                    (fun
                        (x :
                          Ix.Cert.Crypto.KsSpec.Adv
                            (RunChain.Bls.ksRoot (RunChain.Bls.TerminalArgumentBls.setting arg) P)) =>
                      True)
                    (fun
                        (x :
                          Ix.Cert.Crypto.KsSpec.Adv
                            (RunChain.Bls.ksRoot (RunChain.Bls.TerminalArgumentBls.setting arg) P))
                        (x_1 :
                          Ix.Cert.Crypto.KsSpec.Ext
                            (RunChain.Bls.ksRoot (RunChain.Bls.TerminalArgumentBls.setting arg) P)) =>
                      True)
                    1 ∧
                  RunChain.KzgBlake3CollisionResistant (RunChain.Bls.TerminalArgumentBls.setting arg)
                      (fun
                          (x :
                            Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                              (KzgWire.ByteList × KzgWire.ByteList)) =>
                        True)
                      1 ∧
                    RunChain.Blake3CollisionResistant (RunChain.Bls.TerminalArgumentBls.setting arg)
                        (fun
                            (x :
                              Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                (List UInt8 × List UInt8)) =>
                          True)
                        1 ∧
                      RunChain.Bls.FoldChallengeBoundBLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg)
                          (RunChain.Bls.ChainParamsBLS12381.bp P) (RunChain.Bls.ChainParamsBLS12381.M P) anch
                          (fun
                              (x :
                                Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                  (Option RunChain.FoldQuery)) =>
                            True)
                          1 ∧
                        RunChain.Bls.ChainClosureBLS12381 P dec4 rep43 rep32
                          (fun
                              (x :
                                Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                  (List UInt8 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg)) =>
                            True)
                          (fun
                              (x :
                                Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                  (Vector UInt8 32 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg)) =>
                            True)
                          (fun
                              (x :
                                Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                  (Vector UInt8 32 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg))
                              (x_1 :
                                Vector UInt8 32 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg →
                                  ℕ → BLS12381Fr) =>
                            True)
                          (fun
                              (x :
                                Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                  (RunChain.Bls.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr))) =>
                            True)
                          (fun
                              (x :
                                Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                  (RunChain.Bls.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr)))
                              (x_1 :
                                RunChain.Bls.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr) →
                                  RunChain.Bls.Data3) =>
                            True)
                          (fun
                              (x :
                                Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                  (RunChain.Bls.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr))) =>
                            True)
                          (fun
                              (x :
                                Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                  (RunChain.Bls.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr)))
                              (x_1 :
                                RunChain.Bls.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr) →
                                  RunChain.Bls.WrapBytes) =>
                            True)
                          (fun
                              (x :
                                Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                  ((List UInt8 × List UInt8) × List UInt8 × Unit)) =>
                            True)
                          (fun
                              (x :
                                Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                  ((List UInt8 × List UInt8) × List UInt8 × Unit))
                              (x_1 : (List UInt8 × List UInt8) × List UInt8 × Unit → RunChain.Bls.WrapBytes) =>
                            True)
                          (fun
                              (x :
                                Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                  ((List UInt8 × List UInt8) × List UInt8 × Unit)) =>
                            True)
                          (fun
                              (x :
                                Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                  (KzgWire.ByteList × KzgWire.ByteList)) =>
                            True)
                          (fun
                              (x :
                                Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                  (List UInt8 × List UInt8)) =>
                            True)
                          fun
                            (x :
                              Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                (Option RunChain.FoldQuery)) =>
                          True
-/
#guard_msgs in
#check @IxCCAiur.Compression.ChainModels.bls12381_chain_assumptions_consistent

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
          (Ix.Cert.Crypto.KsSpec.Adv (RunChain.Bls.terminalKsSpecBls key arg) → Prop) →
            Ix.Cert.Crypto.KsSpec.ExtClass (RunChain.Bls.terminalKsSpecBls key arg) → ℝ → Prop :=
fun {Ω : Type} [Fintype Ω] {sha256 : List UInt8 → List UInt8} (key : RunChain.Bls.AiurScsTerminalKeyBls sha256)
    (arg : RunChain.Bls.TerminalArgumentBls Ω)
    (𝒜 : Ix.Cert.Crypto.KsSpec.Adv (RunChain.Bls.terminalKsSpecBls key arg) → Prop)
    (ℰ : Ix.Cert.Crypto.KsSpec.ExtClass (RunChain.Bls.terminalKsSpecBls key arg)) (ε : ℝ) =>
  Ix.Cert.Crypto.KnowledgeSoundWith (RunChain.Bls.terminalKsSpecBls key arg) 𝒜 ℰ ε
-/
#guard_msgs in
#print IxCCAiur.Compression.RunChain.Bls.PlonkBsb22KnowledgeSoundBls

/--
info: def IxCCAiur.Compression.ShplonkStageKs.ShplonkIopKnowledgeSound : {r : ℕ} →
  [hr : Fact (Nat.Prime r)] →
    {Ω : Type} →
      [Fintype Ω] →
        (K : Ix.Cert.Crypto.KsSpec Ω) →
          {C : ShplonkAgm.ShplonkCurve r} →
            ShplonkStageKs.ShplonkView K C →
              (Ix.Cert.Crypto.KsSpec.Adv K → Prop) → Ix.Cert.Crypto.KsSpec.ExtClass K → ℝ → Prop :=
fun {r : ℕ} [Fact (Nat.Prime r)] {Ω : Type} [Fintype Ω] (K : Ix.Cert.Crypto.KsSpec Ω) {C : ShplonkAgm.ShplonkCurve r}
    (V : ShplonkStageKs.ShplonkView K C) (𝒜 : Ix.Cert.Crypto.KsSpec.Adv K → Prop) (ℰ : Ix.Cert.Crypto.KsSpec.ExtClass K)
    (ε : ℝ) =>
  ∀ (A : Ix.Cert.Crypto.KsSpec.Adv K),
    𝒜 A →
      Ix.Cert.Crypto.KsSpec.Algebraic K A →
        ∃ (E : Ix.Cert.Crypto.KsSpec.Ext K),
          ℰ A E ∧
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
            (τOf : Ω → BN254Fr) →
              RunChain.StageClass (RunChain.ks43BN254 S P anch g τOf) →
                Ix.Cert.Crypto.KsSpec.ExtClass (RunChain.ks43BN254 S P anch g τOf) → ℝ → Prop :=
fun {Ω : Type} [Fintype Ω] (S : Ix.Cert.Crypto.Setting Ω) (P : RunChain.ChainParamsBN254)
    (anch :
      Ix.Cert.Crypto.Setting.SRS S →
        BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P) × BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P))
    (g : BilinearPairing.G1 (RunChain.ChainParamsBN254.bp P)) (τOf : Ω → BN254Fr)
    (𝒜 : RunChain.StageClass (RunChain.ks43BN254 S P anch g τOf))
    (ℰ : Ix.Cert.Crypto.KsSpec.ExtClass (RunChain.ks43BN254 S P anch g τOf)) (ε : ℝ) =>
  Ix.Cert.Crypto.KnowledgeSoundWith (RunChain.ks43BN254 S P anch g τOf) 𝒜 ℰ ε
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
            (τOf : Ω → BN254Fr) →
              RunChain.StageClass (RunChain.ks32BN254 S P anch g τOf) →
                Ix.Cert.Crypto.KsSpec.ExtClass (RunChain.ks32BN254 S P anch g τOf) → ℝ → Prop :=
fun {Ω : Type} [Fintype Ω] (S : Ix.Cert.Crypto.Setting Ω) (P : RunChain.ChainParamsBN254)
    (anch :
      Ix.Cert.Crypto.Setting.SRS S →
        BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P) × BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P))
    (g : BilinearPairing.G1 (RunChain.ChainParamsBN254.bp P)) (τOf : Ω → BN254Fr)
    (𝒜 : RunChain.StageClass (RunChain.ks32BN254 S P anch g τOf))
    (ℰ : Ix.Cert.Crypto.KsSpec.ExtClass (RunChain.ks32BN254 S P anch g τOf)) (ε : ℝ) =>
  Ix.Cert.Crypto.KnowledgeSoundWith (RunChain.ks32BN254 S P anch g τOf) 𝒜 ℰ ε
-/
#guard_msgs in
#print IxCCAiur.Compression.RunChain.Stage32KnowledgeSoundBN254

/--
info: def IxCCAiur.Compression.RunChain.Stage21KnowledgeSound : {Ω : Type} →
  [Fintype Ω] →
    (S : Ix.Cert.Crypto.Setting Ω) →
      (P : RunChain.ChainParamsBN254) →
        RunChain.StageClass (RunChain.ks21 S P) → Ix.Cert.Crypto.KsSpec.ExtClass (RunChain.ks21 S P) → ℝ → Prop :=
fun {Ω : Type} [Fintype Ω] (S : Ix.Cert.Crypto.Setting Ω) (P : RunChain.ChainParamsBN254)
    (𝒜 : RunChain.StageClass (RunChain.ks21 S P)) (ℰ : Ix.Cert.Crypto.KsSpec.ExtClass (RunChain.ks21 S P)) (ε : ℝ) =>
  Ix.Cert.Crypto.KnowledgeSoundWith (RunChain.ks21 S P) 𝒜 ℰ ε
-/
#guard_msgs in
#print IxCCAiur.Compression.RunChain.Stage21KnowledgeSound

/--
info: def IxCCAiur.Compression.RunChain.RootKnowledgeSound : {Ω : Type} →
  [Fintype Ω] →
    (S : Ix.Cert.Crypto.Setting Ω) →
      (P : RunChain.ChainParamsBN254) →
        RunChain.StageClass (RunChain.ksRoot S P) → Ix.Cert.Crypto.KsSpec.ExtClass (RunChain.ksRoot S P) → ℝ → Prop :=
fun {Ω : Type} [Fintype Ω] (S : Ix.Cert.Crypto.Setting Ω) (P : RunChain.ChainParamsBN254)
    (𝒜 : RunChain.StageClass (RunChain.ksRoot S P)) (ℰ : Ix.Cert.Crypto.KsSpec.ExtClass (RunChain.ksRoot S P))
    (ε : ℝ) =>
  Ix.Cert.Crypto.KnowledgeSoundWith (RunChain.ksRoot S P) 𝒜 ℰ ε
-/
#guard_msgs in
#print IxCCAiur.Compression.RunChain.RootKnowledgeSound

/--
info: def IxCCAiur.Compression.RunChain.Bls.Stage21KnowledgeSound : {Ω : Type} →
  [Fintype Ω] →
    (S : Ix.Cert.Crypto.Setting Ω) →
      (P : RunChain.Bls.ChainParamsBLS12381) →
        RunChain.Bls.StageClass (RunChain.Bls.ks21 S P) →
          Ix.Cert.Crypto.KsSpec.ExtClass (RunChain.Bls.ks21 S P) → ℝ → Prop :=
fun {Ω : Type} [Fintype Ω] (S : Ix.Cert.Crypto.Setting Ω) (P : RunChain.Bls.ChainParamsBLS12381)
    (𝒜 : RunChain.Bls.StageClass (RunChain.Bls.ks21 S P)) (ℰ : Ix.Cert.Crypto.KsSpec.ExtClass (RunChain.Bls.ks21 S P))
    (ε : ℝ) =>
  Ix.Cert.Crypto.KnowledgeSoundWith (RunChain.Bls.ks21 S P) 𝒜 ℰ ε
-/
#guard_msgs in
#print IxCCAiur.Compression.RunChain.Bls.Stage21KnowledgeSound

/--
info: def IxCCAiur.Compression.RunChain.Bls.RootKnowledgeSound : {Ω : Type} →
  [Fintype Ω] →
    (S : Ix.Cert.Crypto.Setting Ω) →
      (P : RunChain.Bls.ChainParamsBLS12381) →
        RunChain.Bls.StageClass (RunChain.Bls.ksRoot S P) →
          Ix.Cert.Crypto.KsSpec.ExtClass (RunChain.Bls.ksRoot S P) → ℝ → Prop :=
fun {Ω : Type} [Fintype Ω] (S : Ix.Cert.Crypto.Setting Ω) (P : RunChain.Bls.ChainParamsBLS12381)
    (𝒜 : RunChain.Bls.StageClass (RunChain.Bls.ksRoot S P))
    (ℰ : Ix.Cert.Crypto.KsSpec.ExtClass (RunChain.Bls.ksRoot S P)) (ε : ℝ) =>
  Ix.Cert.Crypto.KnowledgeSoundWith (RunChain.Bls.ksRoot S P) 𝒜 ℰ ε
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
  (P : RunChain.ChainParamsBN254) (dec4 : (ℕ → BN254Fr) → RunChain.Data4)
  (rep43 :
    Ix.Cert.Crypto.Setting.SRS S → List UInt8 × List UInt8 × R → RunChain.Data4 → KzgWire.G1Point → Polynomial BN254Fr)
  (rep32 :
    Ix.Cert.Crypto.Setting.SRS S → List UInt8 × List UInt8 × R → RunChain.Data3 → KzgWire.G1Point → Polynomial BN254Fr)
  (𝒜 : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R) → Prop)
  (𝒜T : Ix.Cert.Crypto.Adversary S (Vector UInt8 32 × List UInt8 × R) → Prop)
  (ℰT :
    Ix.Cert.Crypto.Adversary S (Vector UInt8 32 × List UInt8 × R) →
      (Vector UInt8 32 × List UInt8 × R → ℕ → BN254Fr) → Prop)
  (𝒜43 : Ix.Cert.Crypto.Adversary S (RunChain.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr)) → Prop)
  (ℰ43 :
    Ix.Cert.Crypto.Adversary S (RunChain.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr)) →
      (RunChain.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr) → RunChain.Data3) → Prop)
  (𝒜32 : Ix.Cert.Crypto.Adversary S (RunChain.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr)) → Prop)
  (ℰ32 :
    Ix.Cert.Crypto.Adversary S (RunChain.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr)) →
      (RunChain.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr) → RunChain.WrapBytes) → Prop)
  (𝒜21 : Ix.Cert.Crypto.Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit) → Prop)
  (ℰ21 :
    Ix.Cert.Crypto.Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit) →
      ((List UInt8 × List UInt8) × List UInt8 × Unit → RunChain.WrapBytes) → Prop)
  (𝒜R : Ix.Cert.Crypto.Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit) → Prop)
  (𝒜K : Ix.Cert.Crypto.Adversary S (KzgWire.ByteList × KzgWire.ByteList) → Prop)
  (𝒜B : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8) → Prop)
  (𝒜F : Ix.Cert.Crypto.Adversary S (Option RunChain.FoldQuery) → Prop) : Prop
number of parameters: 20
parents:
  IxCCAiur.Compression.RunChain.ChainClosureBN254.toChainClosureToRootBN254 : RunChain.ChainClosureToRootBN254 P dec4
    rep43 rep32 𝒜 𝒜T ℰT 𝒜43 ℰ43 𝒜32 ℰ32 𝒜21 ℰ21 𝒜K 𝒜B 𝒜F
fields:
  IxCCAiur.Compression.RunChain.ChainClosureToRootBN254.terminal : ∀
      (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R)), 𝒜 A → 𝒜T (RunChain.advTerminal P A)
  IxCCAiur.Compression.RunChain.ChainClosureToRootBN254.stage43 : ∀
      (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R))
      (ET : Vector UInt8 32 × List UInt8 × R → ℕ → BN254Fr),
      𝒜 A → ℰT (RunChain.advTerminal P A) ET → 𝒜43 (RunChain.adv43 P dec4 rep43 A ET)
  IxCCAiur.Compression.RunChain.ChainClosureToRootBN254.stage32 : ∀
      (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R))
      (ET : Vector UInt8 32 × List UInt8 × R → ℕ → BN254Fr)
      (E43 : RunChain.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr) → RunChain.Data3),
      𝒜 A →
        ℰT (RunChain.advTerminal P A) ET →
          ℰ43 (RunChain.adv43 P dec4 rep43 A ET) E43 → 𝒜32 (RunChain.adv32 P dec4 rep43 rep32 A ET E43)
  IxCCAiur.Compression.RunChain.ChainClosureToRootBN254.stage21 : ∀
      (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R))
      (ET : Vector UInt8 32 × List UInt8 × R → ℕ → BN254Fr)
      (E43 : RunChain.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr) → RunChain.Data3)
      (E32 : RunChain.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr) → RunChain.WrapBytes),
      𝒜 A →
        ℰT (RunChain.advTerminal P A) ET →
          ℰ43 (RunChain.adv43 P dec4 rep43 A ET) E43 →
            ℰ32 (RunChain.adv32 P dec4 rep43 rep32 A ET E43) E32 → 𝒜21 (RunChain.adv21 P dec4 rep43 rep32 A ET E43 E32)
  IxCCAiur.Compression.RunChain.ChainClosureToRootBN254.kzgCollision : ∀
      (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R))
      (ET : Vector UInt8 32 × List UInt8 × R → ℕ → BN254Fr)
      (E43 : RunChain.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr) → RunChain.Data3),
      𝒜 A →
        ℰT (RunChain.advTerminal P A) ET →
          ℰ43 (RunChain.adv43 P dec4 rep43 A ET) E43 → 𝒜K (RunChain.advKzg P dec4 rep43 A ET E43)
  IxCCAiur.Compression.RunChain.ChainClosureToRootBN254.blake3Collision : ∀
      (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R))
      (ET : Vector UInt8 32 × List UInt8 × R → ℕ → BN254Fr)
      (E43 : RunChain.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr) → RunChain.Data3)
      (E32 : RunChain.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr) → RunChain.WrapBytes)
      (E21 : (List UInt8 × List UInt8) × List UInt8 × Unit → RunChain.WrapBytes),
      𝒜 A →
        ℰT (RunChain.advTerminal P A) ET →
          ℰ43 (RunChain.adv43 P dec4 rep43 A ET) E43 →
            ℰ32 (RunChain.adv32 P dec4 rep43 rep32 A ET E43) E32 →
              ℰ21 (RunChain.adv21 P dec4 rep43 rep32 A ET E43 E32) E21 →
                𝒜B (RunChain.advBlake3 P dec4 rep43 rep32 A ET E43 E32 E21)
  IxCCAiur.Compression.RunChain.ChainClosureToRootBN254.fold : ∀
      (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R))
      (ET : Vector UInt8 32 × List UInt8 × R → ℕ → BN254Fr),
      𝒜 A → ℰT (RunChain.advTerminal P A) ET → 𝒜F (RunChain.advFold P dec4 A ET)
  IxCCAiur.Compression.RunChain.ChainClosureBN254.root : ∀
      (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R))
      (ET : Vector UInt8 32 × List UInt8 × R → ℕ → BN254Fr)
      (E43 : RunChain.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr) → RunChain.Data3)
      (E32 : RunChain.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr) → RunChain.WrapBytes)
      (E21 : (List UInt8 × List UInt8) × List UInt8 × Unit → RunChain.WrapBytes),
      𝒜 A →
        ℰT (RunChain.advTerminal P A) ET →
          ℰ43 (RunChain.adv43 P dec4 rep43 A ET) E43 →
            ℰ32 (RunChain.adv32 P dec4 rep43 rep32 A ET E43) E32 →
              ℰ21 (RunChain.adv21 P dec4 rep43 rep32 A ET E43 E32) E21 →
                𝒜R (RunChain.advRoot P dec4 rep43 rep32 A ET E43 E32 E21)
constructor:
  IxCCAiur.Compression.RunChain.ChainClosureBN254.mk {Ω : Type} {S : Ix.Cert.Crypto.Setting Ω} {R : Type}
    {P : RunChain.ChainParamsBN254} {dec4 : (ℕ → BN254Fr) → RunChain.Data4}
    {rep43 :
      Ix.Cert.Crypto.Setting.SRS S →
        List UInt8 × List UInt8 × R → RunChain.Data4 → KzgWire.G1Point → Polynomial BN254Fr}
    {rep32 :
      Ix.Cert.Crypto.Setting.SRS S →
        List UInt8 × List UInt8 × R → RunChain.Data3 → KzgWire.G1Point → Polynomial BN254Fr}
    {𝒜 : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R) → Prop}
    {𝒜T : Ix.Cert.Crypto.Adversary S (Vector UInt8 32 × List UInt8 × R) → Prop}
    {ℰT :
      Ix.Cert.Crypto.Adversary S (Vector UInt8 32 × List UInt8 × R) →
        (Vector UInt8 32 × List UInt8 × R → ℕ → BN254Fr) → Prop}
    {𝒜43 : Ix.Cert.Crypto.Adversary S (RunChain.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr)) → Prop}
    {ℰ43 :
      Ix.Cert.Crypto.Adversary S (RunChain.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr)) →
        (RunChain.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr) → RunChain.Data3) → Prop}
    {𝒜32 : Ix.Cert.Crypto.Adversary S (RunChain.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr)) → Prop}
    {ℰ32 :
      Ix.Cert.Crypto.Adversary S (RunChain.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr)) →
        (RunChain.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr) → RunChain.WrapBytes) → Prop}
    {𝒜21 : Ix.Cert.Crypto.Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit) → Prop}
    {ℰ21 :
      Ix.Cert.Crypto.Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit) →
        ((List UInt8 × List UInt8) × List UInt8 × Unit → RunChain.WrapBytes) → Prop}
    {𝒜R : Ix.Cert.Crypto.Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit) → Prop}
    {𝒜K : Ix.Cert.Crypto.Adversary S (KzgWire.ByteList × KzgWire.ByteList) → Prop}
    {𝒜B : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8) → Prop}
    {𝒜F : Ix.Cert.Crypto.Adversary S (Option RunChain.FoldQuery) → Prop}
    (toChainClosureToRootBN254 :
      RunChain.ChainClosureToRootBN254 P dec4 rep43 rep32 𝒜 𝒜T ℰT 𝒜43 ℰ43 𝒜32 ℰ32 𝒜21 ℰ21 𝒜K 𝒜B 𝒜F)
    (root :
      ∀ (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R))
        (ET : Vector UInt8 32 × List UInt8 × R → ℕ → BN254Fr)
        (E43 : RunChain.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr) → RunChain.Data3)
        (E32 : RunChain.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr) → RunChain.WrapBytes)
        (E21 : (List UInt8 × List UInt8) × List UInt8 × Unit → RunChain.WrapBytes),
        𝒜 A →
          ℰT (RunChain.advTerminal P A) ET →
            ℰ43 (RunChain.adv43 P dec4 rep43 A ET) E43 →
              ℰ32 (RunChain.adv32 P dec4 rep43 rep32 A ET E43) E32 →
                ℰ21 (RunChain.adv21 P dec4 rep43 rep32 A ET E43 E32) E21 →
                  𝒜R (RunChain.advRoot P dec4 rep43 rep32 A ET E43 E32 E21)) :
    RunChain.ChainClosureBN254 P dec4 rep43 rep32 𝒜 𝒜T ℰT 𝒜43 ℰ43 𝒜32 ℰ32 𝒜21 ℰ21 𝒜R 𝒜K 𝒜B 𝒜F
field notation resolution order:
  IxCCAiur.Compression.RunChain.ChainClosureBN254, IxCCAiur.Compression.RunChain.ChainClosureToRootBN254
-/
#guard_msgs in
#print IxCCAiur.Compression.RunChain.ChainClosureBN254

/--
info: structure IxCCAiur.Compression.RunChain.Bls.ChainClosureBLS12381 {Ω : Type} {S : Ix.Cert.Crypto.Setting Ω} {R : Type}
  (P : RunChain.Bls.ChainParamsBLS12381) (dec4 : (ℕ → BLS12381Fr) → RunChain.Bls.Data4)
  (rep43 :
    Ix.Cert.Crypto.Setting.SRS S →
      List UInt8 × List UInt8 × R → RunChain.Bls.Data4 → KzgWire.G1Point → Polynomial BLS12381Fr)
  (rep32 :
    Ix.Cert.Crypto.Setting.SRS S →
      List UInt8 × List UInt8 × R → RunChain.Bls.Data3 → KzgWire.G1Point → Polynomial BLS12381Fr)
  (𝒜 : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R) → Prop)
  (𝒜T : Ix.Cert.Crypto.Adversary S (Vector UInt8 32 × List UInt8 × R) → Prop)
  (ℰT :
    Ix.Cert.Crypto.Adversary S (Vector UInt8 32 × List UInt8 × R) →
      (Vector UInt8 32 × List UInt8 × R → ℕ → BLS12381Fr) → Prop)
  (𝒜43 :
    Ix.Cert.Crypto.Adversary S (RunChain.Bls.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr)) → Prop)
  (ℰ43 :
    Ix.Cert.Crypto.Adversary S (RunChain.Bls.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr)) →
      (RunChain.Bls.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr) → RunChain.Bls.Data3) → Prop)
  (𝒜32 :
    Ix.Cert.Crypto.Adversary S (RunChain.Bls.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr)) → Prop)
  (ℰ32 :
    Ix.Cert.Crypto.Adversary S (RunChain.Bls.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr)) →
      (RunChain.Bls.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr) → RunChain.Bls.WrapBytes) → Prop)
  (𝒜21 : Ix.Cert.Crypto.Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit) → Prop)
  (ℰ21 :
    Ix.Cert.Crypto.Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit) →
      ((List UInt8 × List UInt8) × List UInt8 × Unit → RunChain.Bls.WrapBytes) → Prop)
  (𝒜R : Ix.Cert.Crypto.Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit) → Prop)
  (𝒜K : Ix.Cert.Crypto.Adversary S (KzgWire.ByteList × KzgWire.ByteList) → Prop)
  (𝒜B : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8) → Prop)
  (𝒜F : Ix.Cert.Crypto.Adversary S (Option RunChain.FoldQuery) → Prop) : Prop
number of parameters: 20
parents:
  IxCCAiur.Compression.RunChain.Bls.ChainClosureBLS12381.toChainClosureToRootBLS12381 : RunChain.Bls.ChainClosureToRootBLS12381
    P dec4 rep43 rep32 𝒜 𝒜T ℰT 𝒜43 ℰ43 𝒜32 ℰ32 𝒜21 ℰ21 𝒜K 𝒜B 𝒜F
fields:
  IxCCAiur.Compression.RunChain.Bls.ChainClosureToRootBLS12381.terminal : ∀
      (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R)), 𝒜 A → 𝒜T (RunChain.Bls.advTerminal P A)
  IxCCAiur.Compression.RunChain.Bls.ChainClosureToRootBLS12381.stage43 : ∀
      (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R))
      (ET : Vector UInt8 32 × List UInt8 × R → ℕ → BLS12381Fr),
      𝒜 A → ℰT (RunChain.Bls.advTerminal P A) ET → 𝒜43 (RunChain.Bls.adv43 P dec4 rep43 A ET)
  IxCCAiur.Compression.RunChain.Bls.ChainClosureToRootBLS12381.stage32 : ∀
      (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R))
      (ET : Vector UInt8 32 × List UInt8 × R → ℕ → BLS12381Fr)
      (E43 : RunChain.Bls.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr) → RunChain.Bls.Data3),
      𝒜 A →
        ℰT (RunChain.Bls.advTerminal P A) ET →
          ℰ43 (RunChain.Bls.adv43 P dec4 rep43 A ET) E43 → 𝒜32 (RunChain.Bls.adv32 P dec4 rep43 rep32 A ET E43)
  IxCCAiur.Compression.RunChain.Bls.ChainClosureToRootBLS12381.stage21 : ∀
      (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R))
      (ET : Vector UInt8 32 × List UInt8 × R → ℕ → BLS12381Fr)
      (E43 : RunChain.Bls.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr) → RunChain.Bls.Data3)
      (E32 : RunChain.Bls.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr) → RunChain.Bls.WrapBytes),
      𝒜 A →
        ℰT (RunChain.Bls.advTerminal P A) ET →
          ℰ43 (RunChain.Bls.adv43 P dec4 rep43 A ET) E43 →
            ℰ32 (RunChain.Bls.adv32 P dec4 rep43 rep32 A ET E43) E32 →
              𝒜21 (RunChain.Bls.adv21 P dec4 rep43 rep32 A ET E43 E32)
  IxCCAiur.Compression.RunChain.Bls.ChainClosureToRootBLS12381.kzgCollision : ∀
      (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R))
      (ET : Vector UInt8 32 × List UInt8 × R → ℕ → BLS12381Fr)
      (E43 : RunChain.Bls.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr) → RunChain.Bls.Data3),
      𝒜 A →
        ℰT (RunChain.Bls.advTerminal P A) ET →
          ℰ43 (RunChain.Bls.adv43 P dec4 rep43 A ET) E43 → 𝒜K (RunChain.Bls.advKzg P dec4 rep43 A ET E43)
  IxCCAiur.Compression.RunChain.Bls.ChainClosureToRootBLS12381.blake3Collision : ∀
      (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R))
      (ET : Vector UInt8 32 × List UInt8 × R → ℕ → BLS12381Fr)
      (E43 : RunChain.Bls.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr) → RunChain.Bls.Data3)
      (E32 : RunChain.Bls.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr) → RunChain.Bls.WrapBytes)
      (E21 : (List UInt8 × List UInt8) × List UInt8 × Unit → RunChain.Bls.WrapBytes),
      𝒜 A →
        ℰT (RunChain.Bls.advTerminal P A) ET →
          ℰ43 (RunChain.Bls.adv43 P dec4 rep43 A ET) E43 →
            ℰ32 (RunChain.Bls.adv32 P dec4 rep43 rep32 A ET E43) E32 →
              ℰ21 (RunChain.Bls.adv21 P dec4 rep43 rep32 A ET E43 E32) E21 →
                𝒜B (RunChain.Bls.advBlake3 P dec4 rep43 rep32 A ET E43 E32 E21)
  IxCCAiur.Compression.RunChain.Bls.ChainClosureToRootBLS12381.fold : ∀
      (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R))
      (ET : Vector UInt8 32 × List UInt8 × R → ℕ → BLS12381Fr),
      𝒜 A → ℰT (RunChain.Bls.advTerminal P A) ET → 𝒜F (RunChain.Bls.advFold P dec4 A ET)
  IxCCAiur.Compression.RunChain.Bls.ChainClosureBLS12381.root : ∀
      (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R))
      (ET : Vector UInt8 32 × List UInt8 × R → ℕ → BLS12381Fr)
      (E43 : RunChain.Bls.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr) → RunChain.Bls.Data3)
      (E32 : RunChain.Bls.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr) → RunChain.Bls.WrapBytes)
      (E21 : (List UInt8 × List UInt8) × List UInt8 × Unit → RunChain.Bls.WrapBytes),
      𝒜 A →
        ℰT (RunChain.Bls.advTerminal P A) ET →
          ℰ43 (RunChain.Bls.adv43 P dec4 rep43 A ET) E43 →
            ℰ32 (RunChain.Bls.adv32 P dec4 rep43 rep32 A ET E43) E32 →
              ℰ21 (RunChain.Bls.adv21 P dec4 rep43 rep32 A ET E43 E32) E21 →
                𝒜R (RunChain.Bls.advRoot P dec4 rep43 rep32 A ET E43 E32 E21)
constructor:
  IxCCAiur.Compression.RunChain.Bls.ChainClosureBLS12381.mk {Ω : Type} {S : Ix.Cert.Crypto.Setting Ω} {R : Type}
    {P : RunChain.Bls.ChainParamsBLS12381} {dec4 : (ℕ → BLS12381Fr) → RunChain.Bls.Data4}
    {rep43 :
      Ix.Cert.Crypto.Setting.SRS S →
        List UInt8 × List UInt8 × R → RunChain.Bls.Data4 → KzgWire.G1Point → Polynomial BLS12381Fr}
    {rep32 :
      Ix.Cert.Crypto.Setting.SRS S →
        List UInt8 × List UInt8 × R → RunChain.Bls.Data3 → KzgWire.G1Point → Polynomial BLS12381Fr}
    {𝒜 : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R) → Prop}
    {𝒜T : Ix.Cert.Crypto.Adversary S (Vector UInt8 32 × List UInt8 × R) → Prop}
    {ℰT :
      Ix.Cert.Crypto.Adversary S (Vector UInt8 32 × List UInt8 × R) →
        (Vector UInt8 32 × List UInt8 × R → ℕ → BLS12381Fr) → Prop}
    {𝒜43 :
      Ix.Cert.Crypto.Adversary S (RunChain.Bls.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr)) → Prop}
    {ℰ43 :
      Ix.Cert.Crypto.Adversary S (RunChain.Bls.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr)) →
        (RunChain.Bls.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr) → RunChain.Bls.Data3) → Prop}
    {𝒜32 :
      Ix.Cert.Crypto.Adversary S (RunChain.Bls.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr)) → Prop}
    {ℰ32 :
      Ix.Cert.Crypto.Adversary S (RunChain.Bls.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr)) →
        (RunChain.Bls.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr) → RunChain.Bls.WrapBytes) → Prop}
    {𝒜21 : Ix.Cert.Crypto.Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit) → Prop}
    {ℰ21 :
      Ix.Cert.Crypto.Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit) →
        ((List UInt8 × List UInt8) × List UInt8 × Unit → RunChain.Bls.WrapBytes) → Prop}
    {𝒜R : Ix.Cert.Crypto.Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit) → Prop}
    {𝒜K : Ix.Cert.Crypto.Adversary S (KzgWire.ByteList × KzgWire.ByteList) → Prop}
    {𝒜B : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8) → Prop}
    {𝒜F : Ix.Cert.Crypto.Adversary S (Option RunChain.FoldQuery) → Prop}
    (toChainClosureToRootBLS12381 :
      RunChain.Bls.ChainClosureToRootBLS12381 P dec4 rep43 rep32 𝒜 𝒜T ℰT 𝒜43 ℰ43 𝒜32 ℰ32 𝒜21 ℰ21 𝒜K 𝒜B 𝒜F)
    (root :
      ∀ (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R))
        (ET : Vector UInt8 32 × List UInt8 × R → ℕ → BLS12381Fr)
        (E43 : RunChain.Bls.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr) → RunChain.Bls.Data3)
        (E32 : RunChain.Bls.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr) → RunChain.Bls.WrapBytes)
        (E21 : (List UInt8 × List UInt8) × List UInt8 × Unit → RunChain.Bls.WrapBytes),
        𝒜 A →
          ℰT (RunChain.Bls.advTerminal P A) ET →
            ℰ43 (RunChain.Bls.adv43 P dec4 rep43 A ET) E43 →
              ℰ32 (RunChain.Bls.adv32 P dec4 rep43 rep32 A ET E43) E32 →
                ℰ21 (RunChain.Bls.adv21 P dec4 rep43 rep32 A ET E43 E32) E21 →
                  𝒜R (RunChain.Bls.advRoot P dec4 rep43 rep32 A ET E43 E32 E21)) :
    RunChain.Bls.ChainClosureBLS12381 P dec4 rep43 rep32 𝒜 𝒜T ℰT 𝒜43 ℰ43 𝒜32 ℰ32 𝒜21 ℰ21 𝒜R 𝒜K 𝒜B 𝒜F
field notation resolution order:
  IxCCAiur.Compression.RunChain.Bls.ChainClosureBLS12381, IxCCAiur.Compression.RunChain.Bls.ChainClosureToRootBLS12381
-/
#guard_msgs in
#print IxCCAiur.Compression.RunChain.Bls.ChainClosureBLS12381

/--
info: structure IxCCAiur.Compression.RunChain.CompilerBridgesBN254 {Ω : Type} {sha256 : List UInt8 → List UInt8}
  (key : AiurScsTerminalKey sha256) (arg : TerminalArgument Ω) (P : RunChain.ChainParamsBN254)
  (anch :
    Ix.Cert.Crypto.Setting.SRS (TerminalArgument.setting arg) →
      BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P) × BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P))
  (dec4 : (ℕ → BN254Fr) → RunChain.Data4) : Prop
number of parameters: 7
fields:
  IxCCAiur.Compression.RunChain.CompilerBridgesBN254.terminalToStage4 : ∀ (ω : Ω),
      TerminalChain.TerminalToStage4DecBN254 key (RunChain.ChainParamsBN254.bp P) (RunChain.ChainParamsBN254.M P)
        (anch (Ix.Cert.Crypto.Setting.srs (TerminalArgument.setting arg) ω)) (RunChain.ChainParamsBN254.cfg P)
        (TerminalArgument.bsb22 arg ω) dec4
constructor:
  IxCCAiur.Compression.RunChain.CompilerBridgesBN254.mk {Ω : Type} {sha256 : List UInt8 → List UInt8}
    {key : AiurScsTerminalKey sha256} {arg : TerminalArgument Ω} {P : RunChain.ChainParamsBN254}
    {anch :
      Ix.Cert.Crypto.Setting.SRS (TerminalArgument.setting arg) →
        BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P) × BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P)}
    {dec4 : (ℕ → BN254Fr) → RunChain.Data4}
    (terminalToStage4 :
      ∀ (ω : Ω),
        TerminalChain.TerminalToStage4DecBN254 key (RunChain.ChainParamsBN254.bp P) (RunChain.ChainParamsBN254.M P)
          (anch (Ix.Cert.Crypto.Setting.srs (TerminalArgument.setting arg) ω)) (RunChain.ChainParamsBN254.cfg P)
          (TerminalArgument.bsb22 arg ω) dec4) :
    RunChain.CompilerBridgesBN254 key arg P anch dec4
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
        Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P))
  (dec4 : (ℕ → BLS12381Fr) → RunChain.Bls.Data4) : Prop
number of parameters: 7
fields:
  IxCCAiur.Compression.RunChain.Bls.CompilerBridgesBLS12381.terminalToStage4 : ∀ (ω : Ω),
      RunChain.Bls.TerminalToStage4DecBLS12381 key (RunChain.Bls.ChainParamsBLS12381.bp P)
        (RunChain.Bls.ChainParamsBLS12381.M P)
        (anch (Ix.Cert.Crypto.Setting.srs (RunChain.Bls.TerminalArgumentBls.setting arg) ω))
        (RunChain.Bls.ChainParamsBLS12381.cfg P) (RunChain.Bls.TerminalArgumentBls.bsb22 arg ω) dec4
constructor:
  IxCCAiur.Compression.RunChain.Bls.CompilerBridgesBLS12381.mk {Ω : Type} {sha256 : List UInt8 → List UInt8}
    {key : RunChain.Bls.AiurScsTerminalKeyBls sha256} {arg : RunChain.Bls.TerminalArgumentBls Ω}
    {P : RunChain.Bls.ChainParamsBLS12381}
    {anch :
      Ix.Cert.Crypto.Setting.SRS (RunChain.Bls.TerminalArgumentBls.setting arg) →
        Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P) ×
          Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P)}
    {dec4 : (ℕ → BLS12381Fr) → RunChain.Bls.Data4}
    (terminalToStage4 :
      ∀ (ω : Ω),
        RunChain.Bls.TerminalToStage4DecBLS12381 key (RunChain.Bls.ChainParamsBLS12381.bp P)
          (RunChain.Bls.ChainParamsBLS12381.M P)
          (anch (Ix.Cert.Crypto.Setting.srs (RunChain.Bls.TerminalArgumentBls.setting arg) ω))
          (RunChain.Bls.ChainParamsBLS12381.cfg P) (RunChain.Bls.TerminalArgumentBls.bsb22 arg ω) dec4) :
    RunChain.Bls.CompilerBridgesBLS12381 key arg P anch dec4
-/
#guard_msgs in
#print IxCCAiur.Compression.RunChain.Bls.CompilerBridgesBLS12381


/-! ## The root crossing with its children

Axiom pins and signature locks for the chain up to the root
(`l3_run_chain_to_root_sound_*`), the root assumption with children (`ksRootC`,
`RootChildrenKnowledgeSound`, `rootChildren_weaken`), its composition with the chain
(`l3_run_chain_children_sound_*`) and its controls. -/

/-- info: 'IxCCAiur.Compression.RunChain.run_chain_core_to_root_bn254' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.RunChain.run_chain_core_to_root_bn254

/-- info: 'IxCCAiur.Compression.RunChain.Bls.run_chain_core_to_root_bls12381' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.RunChain.Bls.run_chain_core_to_root_bls12381

/-- info: 'IxCCAiur.Compression.RunChain.l3_run_chain_to_root_sound_bn254' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.RunChain.l3_run_chain_to_root_sound_bn254

/-- info: 'IxCCAiur.Compression.RunChain.Bls.l3_run_chain_to_root_sound_bls12381' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.RunChain.Bls.l3_run_chain_to_root_sound_bls12381

/-- info: 'IxCCAiur.Compression.RunChain.rootChildren_weaken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.RunChain.rootChildren_weaken

/-- info: 'IxCCAiur.Compression.RunChain.Bls.rootChildren_weaken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.RunChain.Bls.rootChildren_weaken

/-- info: 'IxCCAiur.Compression.RunChain.l3_run_chain_children_sound_bn254' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.RunChain.l3_run_chain_children_sound_bn254

/-- info: 'IxCCAiur.Compression.RunChain.Bls.l3_run_chain_children_sound_bls12381' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.RunChain.Bls.l3_run_chain_children_sound_bls12381

/-- info: 'IxCCAiur.Compression.ChainModels.rootChildrenKnowledgeSound_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.ChainModels.rootChildrenKnowledgeSound_honest

/-- info: 'IxCCAiur.Compression.ChainModels.rootChildrenKnowledgeSoundBls_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.ChainModels.rootChildrenKnowledgeSoundBls_honest

/-- info: 'IxCCAiur.Compression.ChainModels.not_rootChildrenKnowledgeSound_of_false_accept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.ChainModels.not_rootChildrenKnowledgeSound_of_false_accept

/-- info: 'IxCCAiur.Compression.ChainModels.not_rootChildrenKnowledgeSoundBls_of_false_accept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCCAiur.Compression.ChainModels.not_rootChildrenKnowledgeSoundBls_of_false_accept

/--
info: @RunChain.l3_run_chain_to_root_sound_bn254 : ∀ {Ω : Type} [inst : Fintype Ω] {sha256 : List UInt8 → List UInt8}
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
      ∀ (dec4 : (ℕ → BN254Fr) → RunChain.Data4),
        RunChain.CompilerBridgesBN254 key arg P anch dec4 →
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
                  ∀ {𝒜T : Ix.Cert.Crypto.KsSpec.Adv (terminalKsSpec key arg) → Prop}
                    {ℰT : Ix.Cert.Crypto.KsSpec.ExtClass (terminalKsSpec key arg)} {εT : ℝ},
                    TerminalChain.PlonkBsb22KnowledgeSoundWith key arg 𝒜T ℰT εT →
                      ∀ {𝒜43 : RunChain.StageClass (RunChain.ks43BN254 (TerminalArgument.setting arg) P anch g τOf)}
                        {ℰ43 :
                          Ix.Cert.Crypto.KsSpec.ExtClass
                            (RunChain.ks43BN254 (TerminalArgument.setting arg) P anch g τOf)}
                        {εI43 : ℝ},
                        ShplonkStageKs.ShplonkIopKnowledgeSound
                            (RunChain.ks43BN254 (TerminalArgument.setting arg) P anch g τOf)
                            (RunChain.view43BN254 (TerminalArgument.setting arg) P anch g τOf hHonest) 𝒜43 ℰ43 εI43 →
                          ∀ {𝒜32 : RunChain.StageClass (RunChain.ks32BN254 (TerminalArgument.setting arg) P anch g τOf)}
                            {ℰ32 :
                              Ix.Cert.Crypto.KsSpec.ExtClass
                                (RunChain.ks32BN254 (TerminalArgument.setting arg) P anch g τOf)}
                            {εI32 : ℝ},
                            ShplonkStageKs.ShplonkIopKnowledgeSound
                                (RunChain.ks32BN254 (TerminalArgument.setting arg) P anch g τOf)
                                (RunChain.view32BN254 (TerminalArgument.setting arg) P anch g τOf hHonest) 𝒜32 ℰ32
                                εI32 →
                              ∀ {𝒜21 : RunChain.StageClass (RunChain.ks21 (TerminalArgument.setting arg) P)}
                                {ℰ21 : Ix.Cert.Crypto.KsSpec.ExtClass (RunChain.ks21 (TerminalArgument.setting arg) P)}
                                {ε21 : ℝ},
                                RunChain.Stage21KnowledgeSound (TerminalArgument.setting arg) P 𝒜21 ℰ21 ε21 →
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
                                                (RunChain.ChainParamsBN254.bp P) (RunChain.ChainParamsBN254.M P) anch 𝒜F
                                                εF →
                                              ∀
                                                (rep43 :
                                                  Ix.Cert.Crypto.Setting.SRS (TerminalArgument.setting arg) →
                                                    List UInt8 × List UInt8 × TerminalArgument.Rep arg →
                                                      RunChain.Data4 → KzgWire.G1Point → Polynomial BN254Fr)
                                                (rep32 :
                                                  Ix.Cert.Crypto.Setting.SRS (TerminalArgument.setting arg) →
                                                    List UInt8 × List UInt8 × TerminalArgument.Rep arg →
                                                      RunChain.Data3 → KzgWire.G1Point → Polynomial BN254Fr)
                                                {𝒜 :
                                                  Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                                                      (List UInt8 × List UInt8 × TerminalArgument.Rep arg) →
                                                    Prop},
                                                RunChain.ChainClosureToRootBN254 P dec4 rep43 rep32 𝒜 𝒜T ℰT 𝒜43 ℰ43 𝒜32
                                                    ℰ32 𝒜21 ℰ21 𝒜K 𝒜B 𝒜F →
                                                  ∀ (tA tET tE43 : ℕ) (rc43 rc32 : ShplonkStageKs.ReductionCost),
                                                    (∀
                                                        (A' :
                                                          Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                                                            (List UInt8 × List UInt8 × TerminalArgument.Rep arg))
                                                        (ET : Ix.Cert.Crypto.KsSpec.Ext (terminalKsSpec key arg)),
                                                        𝒜 A' →
                                                          ℰT (RunChain.advTerminal P A') ET →
                                                            BudQ (RunChain.budget43 tA tET rc43 D)
                                                              (Ix.Cert.Crypto.Adversary.run
                                                                (ShplonkStageKs.rootReduction Kz
                                                                  (RunChain.view43BN254 (TerminalArgument.setting arg) P
                                                                    anch g τOf hHonest)
                                                                  (RunChain.adv43 P dec4 rep43 A' ET)))) →
                                                      (∀
                                                          (A' :
                                                            Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                                                              (List UInt8 × List UInt8 × TerminalArgument.Rep arg))
                                                          (ET : Ix.Cert.Crypto.KsSpec.Ext (terminalKsSpec key arg))
                                                          (E43 :
                                                            Ix.Cert.Crypto.KsSpec.Ext
                                                              (RunChain.ks43BN254 (TerminalArgument.setting arg) P anch
                                                                g τOf)),
                                                          𝒜 A' →
                                                            ℰT (RunChain.advTerminal P A') ET →
                                                              ℰ43 (RunChain.adv43 P dec4 rep43 A' ET) E43 →
                                                                BudQ (RunChain.budget32 tA tET tE43 rc32 D)
                                                                  (Ix.Cert.Crypto.Adversary.run
                                                                    (ShplonkStageKs.rootReduction Kz
                                                                      (RunChain.view32BN254
                                                                        (TerminalArgument.setting arg) P anch g τOf
                                                                        hHonest)
                                                                      (RunChain.adv32 P dec4 rep43 rep32 A' ET E43)))) →
                                                        ∀
                                                          (A :
                                                            Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                                                              (List UInt8 × List UInt8 × TerminalArgument.Rep arg)),
                                                          𝒜 A →
                                                            (∀ (ω : Ω),
                                                                TerminalArgument.repValid arg ω
                                                                  (Ix.Cert.Crypto.Adversary.output
                                                                    (RunChain.advTerminal P A) ω)) →
                                                              (∀
                                                                  (ET :
                                                                    Ix.Cert.Crypto.KsSpec.Ext (terminalKsSpec key arg)),
                                                                  ℰT (RunChain.advTerminal P A) ET →
                                                                    ∀ (ω : Ω) (Q : KzgWire.G1Point),
                                                                      ShplonkAgm.AgmRep (RunChain.ChainParamsBN254.M P)
                                                                        g (τOf ω) Q
                                                                        (rep43
                                                                          (Ix.Cert.Crypto.Setting.srs
                                                                            (TerminalArgument.setting arg) ω)
                                                                          (Ix.Cert.Crypto.Adversary.output A ω)
                                                                          (RunChain.d4Of P dec4 ET
                                                                            (Ix.Cert.Crypto.Adversary.output A ω))
                                                                          Q)) →
                                                                (∀
                                                                    (ET :
                                                                      Ix.Cert.Crypto.KsSpec.Ext
                                                                        (terminalKsSpec key arg))
                                                                    (E43 :
                                                                      Ix.Cert.Crypto.KsSpec.Ext
                                                                        (RunChain.ks43BN254
                                                                          (TerminalArgument.setting arg) P anch g τOf)),
                                                                    ℰT (RunChain.advTerminal P A) ET →
                                                                      ℰ43 (RunChain.adv43 P dec4 rep43 A ET) E43 →
                                                                        ∀ (ω : Ω) (Q : KzgWire.G1Point),
                                                                          ShplonkAgm.AgmRep
                                                                            (RunChain.ChainParamsBN254.M P) g (τOf ω) Q
                                                                            (rep32
                                                                              (Ix.Cert.Crypto.Setting.srs
                                                                                (TerminalArgument.setting arg) ω)
                                                                              (Ix.Cert.Crypto.Adversary.output A ω)
                                                                              (RunChain.d3Of P dec4 rep43 ET E43
                                                                                (Ix.Cert.Crypto.Setting.srs
                                                                                  (TerminalArgument.setting arg) ω)
                                                                                (Ix.Cert.Crypto.Adversary.output A ω))
                                                                              Q)) →
                                                                  ∃ (ET :
                                                                    Ix.Cert.Crypto.KsSpec.Ext (terminalKsSpec key arg))
                                                                    (E43 :
                                                                    Ix.Cert.Crypto.KsSpec.Ext
                                                                      (RunChain.ks43BN254 (TerminalArgument.setting arg)
                                                                        P anch g τOf))
                                                                    (E32 :
                                                                    Ix.Cert.Crypto.KsSpec.Ext
                                                                      (RunChain.ks32BN254 (TerminalArgument.setting arg)
                                                                        P anch g τOf))
                                                                    (E21 :
                                                                    Ix.Cert.Crypto.KsSpec.Ext
                                                                      (RunChain.ks21 (TerminalArgument.setting arg) P)),
                                                                    ℰT (RunChain.advTerminal P A) ET ∧
                                                                      ℰ43 (RunChain.adv43 P dec4 rep43 A ET) E43 ∧
                                                                        ℰ32 (RunChain.adv32 P dec4 rep43 rep32 A ET E43)
                                                                            E32 ∧
                                                                          ℰ21
                                                                              (RunChain.adv21 P dec4 rep43 rep32 A ET
                                                                                E43 E32)
                                                                              E21 ∧
                                                                            (Ix.Cert.Crypto.prob fun (ω : Ω) =>
                                                                                TerminalArgument.plonkVerify arg ω
                                                                                    (AiurScsTerminalKey.vkBytes key)
                                                                                    (terminalPublics
                                                                                      (StatementPolicy.terminalDigest
                                                                                        (RunChain.ChainParamsBN254.pol
                                                                                          P)
                                                                                        (StageManifest.rootKeyPin
                                                                                          (RunChain.ChainParamsBN254.manifest
                                                                                            P))
                                                                                        (Prod.fst
                                                                                          (Ix.Cert.Crypto.Adversary.output
                                                                                            A ω))))
                                                                                    (Prod.fst
                                                                                      (Prod.snd
                                                                                        (Ix.Cert.Crypto.Adversary.output
                                                                                          A ω))) ∧
                                                                                  ¬(RunChain.L3RunNonRootConclusionBN254
                                                                                        P
                                                                                        (anch
                                                                                          (Ix.Cert.Crypto.Setting.srs
                                                                                            (TerminalArgument.setting
                                                                                              arg)
                                                                                            ω))
                                                                                        (Prod.fst
                                                                                          (Ix.Cert.Crypto.Adversary.output
                                                                                            A ω)) ∧
                                                                                      Ix.Cert.Crypto.KsSpec.verify
                                                                                        (RunChain.ksRoot
                                                                                          (TerminalArgument.setting arg)
                                                                                          P)
                                                                                        ω
                                                                                        (Prod.fst
                                                                                          (Ix.Cert.Crypto.Adversary.output
                                                                                            (RunChain.advRoot P dec4
                                                                                              rep43 rep32 A ET E43 E32
                                                                                              E21)
                                                                                            ω))
                                                                                        (Prod.fst
                                                                                          (Prod.snd
                                                                                            (Ix.Cert.Crypto.Adversary.output
                                                                                              (RunChain.advRoot P dec4
                                                                                                rep43 rep32 A ET E43 E32
                                                                                                E21)
                                                                                              ω))))) ≤
                                                                              εQ (RunChain.budget43 tA tET rc43 D) +
                                                                                              εQ
                                                                                                (RunChain.budget32 tA
                                                                                                  tET tE43 rc32 D) +
                                                                                            εT +
                                                                                          εI43 +
                                                                                        εI32 +
                                                                                      ε21 +
                                                                                    εK +
                                                                                  εB +
                                                                                εF
-/
#guard_msgs in
#check @IxCCAiur.Compression.RunChain.l3_run_chain_to_root_sound_bn254

/--
info: @RunChain.Bls.l3_run_chain_to_root_sound_bls12381 : ∀ {Ω : Type} [inst : Fintype Ω] {sha256 : List UInt8 → List UInt8}
  {key : RunChain.Bls.AiurScsTerminalKeyBls sha256} {arg : RunChain.Bls.TerminalArgumentBls Ω}
  (P : RunChain.Bls.ChainParamsBLS12381)
  (anch :
    Ix.Cert.Crypto.Setting.SRS (RunChain.Bls.TerminalArgumentBls.setting arg) →
      Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P) ×
        Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P))
  (g : Bls12381BilinearPairing.G1 (RunChain.Bls.ChainParamsBLS12381.bp P)) (τOf : Ω → BLS12381Fr),
  ManifestPinnedFor OuterPairingCurve.bls12381 sha256 (RunChain.Bls.ChainParamsBLS12381.manifest P) →
    KzgPackedPure.FinalConfig.policyDigest (RunChain.Bls.ChainParamsBLS12381.cfg P) =
        KzgWire.blake3HashWords
          (KzgPairingSpec.uint8ListToByteList
            (PackedPolicy.encode (StageManifest.policy (RunChain.Bls.ChainParamsBLS12381.manifest P)))) →
      ∀ (dec4 : (ℕ → BLS12381Fr) → RunChain.Bls.Data4),
        RunChain.Bls.CompilerBridgesBLS12381 key arg P anch dec4 →
          ∀
            (hHonest :
              ∀ (ω : Ω),
                ShplonkAgm.HonestAnchorsBls (RunChain.Bls.ChainParamsBLS12381.bp P) g
                  (anch (Ix.Cert.Crypto.Setting.srs (RunChain.Bls.TerminalArgumentBls.setting arg) ω)) (τOf ω))
            {PS : Ix.Cert.Crypto.KzgAgm.PairingSetting BLS12381Fr} {D : ℕ}
            (Kz : Ix.Cert.Crypto.KzgAgm.KzgSetting (RunChain.Bls.TerminalArgumentBls.setting arg) PS D),
            (∀ (ω : Ω), Ix.Cert.Crypto.KzgAgm.KzgSetting.τOf Kz ω = τOf ω) →
              ∀
                {BudQ :
                  ℕ →
                    (Ix.Cert.Crypto.Setting.SRS (RunChain.Bls.TerminalArgumentBls.setting arg) →
                        Ix.Cert.Crypto.OracleComp
                          (Ix.Cert.Crypto.Setting.Q (RunChain.Bls.TerminalArgumentBls.setting arg))
                          (Ix.Cert.Crypto.Setting.R (RunChain.Bls.TerminalArgumentBls.setting arg)) BLS12381Fr) →
                      Prop}
                {εQ : ℕ → ℝ},
                Ix.Cert.Crypto.KzgAgm.QDlogHard Kz BudQ εQ →
                  ∀ {𝒜T : Ix.Cert.Crypto.KsSpec.Adv (RunChain.Bls.terminalKsSpecBls key arg) → Prop}
                    {ℰT : Ix.Cert.Crypto.KsSpec.ExtClass (RunChain.Bls.terminalKsSpecBls key arg)} {εT : ℝ},
                    RunChain.Bls.PlonkBsb22KnowledgeSoundBls key arg 𝒜T ℰT εT →
                      ∀
                        {𝒜43 :
                          RunChain.Bls.StageClass
                            (RunChain.Bls.ks43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)}
                        {ℰ43 :
                          Ix.Cert.Crypto.KsSpec.ExtClass
                            (RunChain.Bls.ks43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)}
                        {εI43 : ℝ},
                        ShplonkStageKs.ShplonkIopKnowledgeSound
                            (RunChain.Bls.ks43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)
                            (RunChain.Bls.view43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf
                              hHonest)
                            𝒜43 ℰ43 εI43 →
                          ∀
                            {𝒜32 :
                              RunChain.Bls.StageClass
                                (RunChain.Bls.ks32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)}
                            {ℰ32 :
                              Ix.Cert.Crypto.KsSpec.ExtClass
                                (RunChain.Bls.ks32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)}
                            {εI32 : ℝ},
                            ShplonkStageKs.ShplonkIopKnowledgeSound
                                (RunChain.Bls.ks32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)
                                (RunChain.Bls.view32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf
                                  hHonest)
                                𝒜32 ℰ32 εI32 →
                              ∀
                                {𝒜21 :
                                  RunChain.Bls.StageClass
                                    (RunChain.Bls.ks21 (RunChain.Bls.TerminalArgumentBls.setting arg) P)}
                                {ℰ21 :
                                  Ix.Cert.Crypto.KsSpec.ExtClass
                                    (RunChain.Bls.ks21 (RunChain.Bls.TerminalArgumentBls.setting arg) P)}
                                {ε21 : ℝ},
                                RunChain.Bls.Stage21KnowledgeSound (RunChain.Bls.TerminalArgumentBls.setting arg) P 𝒜21
                                    ℰ21 ε21 →
                                  ∀
                                    {𝒜K :
                                      Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                          (KzgWire.ByteList × KzgWire.ByteList) →
                                        Prop}
                                    {εK : ℝ},
                                    RunChain.KzgBlake3CollisionResistant (RunChain.Bls.TerminalArgumentBls.setting arg)
                                        𝒜K εK →
                                      ∀
                                        {𝒜B :
                                          Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                              (List UInt8 × List UInt8) →
                                            Prop}
                                        {εB : ℝ},
                                        RunChain.Blake3CollisionResistant (RunChain.Bls.TerminalArgumentBls.setting arg)
                                            𝒜B εB →
                                          ∀
                                            {𝒜F :
                                              Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                  (Option RunChain.FoldQuery) →
                                                Prop}
                                            {εF : ℝ},
                                            RunChain.Bls.FoldChallengeBoundBLS12381
                                                (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                (RunChain.Bls.ChainParamsBLS12381.bp P)
                                                (RunChain.Bls.ChainParamsBLS12381.M P) anch 𝒜F εF →
                                              ∀
                                                (rep43 :
                                                  Ix.Cert.Crypto.Setting.SRS
                                                      (RunChain.Bls.TerminalArgumentBls.setting arg) →
                                                    List UInt8 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg →
                                                      RunChain.Bls.Data4 → KzgWire.G1Point → Polynomial BLS12381Fr)
                                                (rep32 :
                                                  Ix.Cert.Crypto.Setting.SRS
                                                      (RunChain.Bls.TerminalArgumentBls.setting arg) →
                                                    List UInt8 × List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg →
                                                      RunChain.Bls.Data3 → KzgWire.G1Point → Polynomial BLS12381Fr)
                                                {𝒜 :
                                                  Ix.Cert.Crypto.Adversary
                                                      (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                      (List UInt8 ×
                                                        List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg) →
                                                    Prop},
                                                RunChain.Bls.ChainClosureToRootBLS12381 P dec4 rep43 rep32 𝒜 𝒜T ℰT 𝒜43
                                                    ℰ43 𝒜32 ℰ32 𝒜21 ℰ21 𝒜K 𝒜B 𝒜F →
                                                  ∀ (tA tET tE43 : ℕ) (rc43 rc32 : ShplonkStageKs.ReductionCost),
                                                    (∀
                                                        (A' :
                                                          Ix.Cert.Crypto.Adversary
                                                            (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                            (List UInt8 ×
                                                              List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg))
                                                        (ET :
                                                          Ix.Cert.Crypto.KsSpec.Ext
                                                            (RunChain.Bls.terminalKsSpecBls key arg)),
                                                        𝒜 A' →
                                                          ℰT (RunChain.Bls.advTerminal P A') ET →
                                                            BudQ (RunChain.budget43 tA tET rc43 D)
                                                              (Ix.Cert.Crypto.Adversary.run
                                                                (ShplonkStageKs.rootReduction Kz
                                                                  (RunChain.Bls.view43BLS12381
                                                                    (RunChain.Bls.TerminalArgumentBls.setting arg) P
                                                                    anch g τOf hHonest)
                                                                  (RunChain.Bls.adv43 P dec4 rep43 A' ET)))) →
                                                      (∀
                                                          (A' :
                                                            Ix.Cert.Crypto.Adversary
                                                              (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                              (List UInt8 ×
                                                                List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg))
                                                          (ET :
                                                            Ix.Cert.Crypto.KsSpec.Ext
                                                              (RunChain.Bls.terminalKsSpecBls key arg))
                                                          (E43 :
                                                            Ix.Cert.Crypto.KsSpec.Ext
                                                              (RunChain.Bls.ks43BLS12381
                                                                (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g
                                                                τOf)),
                                                          𝒜 A' →
                                                            ℰT (RunChain.Bls.advTerminal P A') ET →
                                                              ℰ43 (RunChain.Bls.adv43 P dec4 rep43 A' ET) E43 →
                                                                BudQ (RunChain.budget32 tA tET tE43 rc32 D)
                                                                  (Ix.Cert.Crypto.Adversary.run
                                                                    (ShplonkStageKs.rootReduction Kz
                                                                      (RunChain.Bls.view32BLS12381
                                                                        (RunChain.Bls.TerminalArgumentBls.setting arg) P
                                                                        anch g τOf hHonest)
                                                                      (RunChain.Bls.adv32 P dec4 rep43 rep32 A' ET
                                                                        E43)))) →
                                                        ∀
                                                          (A :
                                                            Ix.Cert.Crypto.Adversary
                                                              (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                              (List UInt8 ×
                                                                List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg)),
                                                          𝒜 A →
                                                            (∀ (ω : Ω),
                                                                RunChain.Bls.TerminalArgumentBls.repValid arg ω
                                                                  (Ix.Cert.Crypto.Adversary.output
                                                                    (RunChain.Bls.advTerminal P A) ω)) →
                                                              (∀
                                                                  (ET :
                                                                    Ix.Cert.Crypto.KsSpec.Ext
                                                                      (RunChain.Bls.terminalKsSpecBls key arg)),
                                                                  ℰT (RunChain.Bls.advTerminal P A) ET →
                                                                    ∀ (ω : Ω) (Q : KzgWire.G1Point),
                                                                      RunChain.Bls.AgmRepBls
                                                                        (RunChain.Bls.ChainParamsBLS12381.M P) g (τOf ω)
                                                                        Q
                                                                        (rep43
                                                                          (Ix.Cert.Crypto.Setting.srs
                                                                            (RunChain.Bls.TerminalArgumentBls.setting
                                                                              arg)
                                                                            ω)
                                                                          (Ix.Cert.Crypto.Adversary.output A ω)
                                                                          (RunChain.Bls.d4Of P dec4 ET
                                                                            (Ix.Cert.Crypto.Adversary.output A ω))
                                                                          Q)) →
                                                                (∀
                                                                    (ET :
                                                                      Ix.Cert.Crypto.KsSpec.Ext
                                                                        (RunChain.Bls.terminalKsSpecBls key arg))
                                                                    (E43 :
                                                                      Ix.Cert.Crypto.KsSpec.Ext
                                                                        (RunChain.Bls.ks43BLS12381
                                                                          (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                                          P anch g τOf)),
                                                                    ℰT (RunChain.Bls.advTerminal P A) ET →
                                                                      ℰ43 (RunChain.Bls.adv43 P dec4 rep43 A ET) E43 →
                                                                        ∀ (ω : Ω) (Q : KzgWire.G1Point),
                                                                          RunChain.Bls.AgmRepBls
                                                                            (RunChain.Bls.ChainParamsBLS12381.M P) g
                                                                            (τOf ω) Q
                                                                            (rep32
                                                                              (Ix.Cert.Crypto.Setting.srs
                                                                                (RunChain.Bls.TerminalArgumentBls.setting
                                                                                  arg)
                                                                                ω)
                                                                              (Ix.Cert.Crypto.Adversary.output A ω)
                                                                              (RunChain.Bls.d3Of P dec4 rep43 ET E43
                                                                                (Ix.Cert.Crypto.Setting.srs
                                                                                  (RunChain.Bls.TerminalArgumentBls.setting
                                                                                    arg)
                                                                                  ω)
                                                                                (Ix.Cert.Crypto.Adversary.output A ω))
                                                                              Q)) →
                                                                  ∃ (ET :
                                                                    Ix.Cert.Crypto.KsSpec.Ext
                                                                      (RunChain.Bls.terminalKsSpecBls key arg))
                                                                    (E43 :
                                                                    Ix.Cert.Crypto.KsSpec.Ext
                                                                      (RunChain.Bls.ks43BLS12381
                                                                        (RunChain.Bls.TerminalArgumentBls.setting arg) P
                                                                        anch g τOf))
                                                                    (E32 :
                                                                    Ix.Cert.Crypto.KsSpec.Ext
                                                                      (RunChain.Bls.ks32BLS12381
                                                                        (RunChain.Bls.TerminalArgumentBls.setting arg) P
                                                                        anch g τOf))
                                                                    (E21 :
                                                                    Ix.Cert.Crypto.KsSpec.Ext
                                                                      (RunChain.Bls.ks21
                                                                        (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                                        P)),
                                                                    ℰT (RunChain.Bls.advTerminal P A) ET ∧
                                                                      ℰ43 (RunChain.Bls.adv43 P dec4 rep43 A ET) E43 ∧
                                                                        ℰ32
                                                                            (RunChain.Bls.adv32 P dec4 rep43 rep32 A ET
                                                                              E43)
                                                                            E32 ∧
                                                                          ℰ21
                                                                              (RunChain.Bls.adv21 P dec4 rep43 rep32 A
                                                                                ET E43 E32)
                                                                              E21 ∧
                                                                            (Ix.Cert.Crypto.prob fun (ω : Ω) =>
                                                                                RunChain.Bls.TerminalArgumentBls.plonkVerify
                                                                                    arg ω
                                                                                    (RunChain.Bls.AiurScsTerminalKeyBls.vkBytes
                                                                                      key)
                                                                                    (RunChain.Bls.terminalPublicsBls
                                                                                      (StatementPolicy.terminalDigest
                                                                                        (RunChain.Bls.ChainParamsBLS12381.pol
                                                                                          P)
                                                                                        (StageManifest.rootKeyPin
                                                                                          (RunChain.Bls.ChainParamsBLS12381.manifest
                                                                                            P))
                                                                                        (Prod.fst
                                                                                          (Ix.Cert.Crypto.Adversary.output
                                                                                            A ω))))
                                                                                    (Prod.fst
                                                                                      (Prod.snd
                                                                                        (Ix.Cert.Crypto.Adversary.output
                                                                                          A ω))) ∧
                                                                                  ¬(RunChain.Bls.L3RunNonRootConclusionBLS12381
                                                                                        P
                                                                                        (anch
                                                                                          (Ix.Cert.Crypto.Setting.srs
                                                                                            (RunChain.Bls.TerminalArgumentBls.setting
                                                                                              arg)
                                                                                            ω))
                                                                                        (Prod.fst
                                                                                          (Ix.Cert.Crypto.Adversary.output
                                                                                            A ω)) ∧
                                                                                      Ix.Cert.Crypto.KsSpec.verify
                                                                                        (RunChain.Bls.ksRoot
                                                                                          (RunChain.Bls.TerminalArgumentBls.setting
                                                                                            arg)
                                                                                          P)
                                                                                        ω
                                                                                        (Prod.fst
                                                                                          (Ix.Cert.Crypto.Adversary.output
                                                                                            (RunChain.Bls.advRoot P dec4
                                                                                              rep43 rep32 A ET E43 E32
                                                                                              E21)
                                                                                            ω))
                                                                                        (Prod.fst
                                                                                          (Prod.snd
                                                                                            (Ix.Cert.Crypto.Adversary.output
                                                                                              (RunChain.Bls.advRoot P
                                                                                                dec4 rep43 rep32 A ET
                                                                                                E43 E32 E21)
                                                                                              ω))))) ≤
                                                                              εQ (RunChain.budget43 tA tET rc43 D) +
                                                                                              εQ
                                                                                                (RunChain.budget32 tA
                                                                                                  tET tE43 rc32 D) +
                                                                                            εT +
                                                                                          εI43 +
                                                                                        εI32 +
                                                                                      ε21 +
                                                                                    εK +
                                                                                  εB +
                                                                                εF
-/
#guard_msgs in
#check @IxCCAiur.Compression.RunChain.Bls.l3_run_chain_to_root_sound_bls12381

/--
info: @RunChain.rootChildren_weaken : ∀ {Ω : Type} [inst : Fintype Ω] {S : Ix.Cert.Crypto.Setting Ω}
  {P : RunChain.ChainParamsBN254} {dV dA : StarkWire.Digest32Words}
  {𝒜 : Ix.Cert.Crypto.Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit) → Prop}
  {ℰ : Ix.Cert.Crypto.KsSpec.ExtClass (RunChain.ksRootC S P dV dA)} {ε : ℝ},
  RunChain.RootChildrenKnowledgeSound S P dV dA 𝒜 ℰ ε →
    RunChain.RootKnowledgeSound S P 𝒜
      (fun (x : Ix.Cert.Crypto.KsSpec.Adv (RunChain.ksRoot S P))
          (x_1 : Ix.Cert.Crypto.KsSpec.Ext (RunChain.ksRoot S P)) =>
        True)
      ε
-/
#guard_msgs in
#check @IxCCAiur.Compression.RunChain.rootChildren_weaken

/--
info: @RunChain.Bls.rootChildren_weaken : ∀ {Ω : Type} [inst : Fintype Ω] {S : Ix.Cert.Crypto.Setting Ω}
  {P : RunChain.Bls.ChainParamsBLS12381} {dV dA : StarkWire.Digest32Words}
  {𝒜 : Ix.Cert.Crypto.Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit) → Prop}
  {ℰ : Ix.Cert.Crypto.KsSpec.ExtClass (RunChain.Bls.ksRootC S P dV dA)} {ε : ℝ},
  RunChain.Bls.RootChildrenKnowledgeSound S P dV dA 𝒜 ℰ ε →
    RunChain.Bls.RootKnowledgeSound S P 𝒜
      (fun (x : Ix.Cert.Crypto.KsSpec.Adv (RunChain.Bls.ksRoot S P))
          (x_1 : Ix.Cert.Crypto.KsSpec.Ext (RunChain.Bls.ksRoot S P)) =>
        True)
      ε
-/
#guard_msgs in
#check @IxCCAiur.Compression.RunChain.Bls.rootChildren_weaken

/--
info: @RunChain.l3_run_chain_children_sound_bn254 : ∀ {Ω : Type} [inst : Fintype Ω] {sha256 : List UInt8 → List UInt8}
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
      RunChain.ClaimsBindingPinned (RunChain.ChainParamsBN254.claimsBindStmt P) →
        ∀ (dec4 : (ℕ → BN254Fr) → RunChain.Data4),
          RunChain.CompilerBridgesBN254 key arg P anch dec4 →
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
                    ∀ {𝒜T : Ix.Cert.Crypto.KsSpec.Adv (terminalKsSpec key arg) → Prop}
                      {ℰT : Ix.Cert.Crypto.KsSpec.ExtClass (terminalKsSpec key arg)} {εT : ℝ},
                      TerminalChain.PlonkBsb22KnowledgeSoundWith key arg 𝒜T ℰT εT →
                        ∀ {𝒜43 : RunChain.StageClass (RunChain.ks43BN254 (TerminalArgument.setting arg) P anch g τOf)}
                          {ℰ43 :
                            Ix.Cert.Crypto.KsSpec.ExtClass
                              (RunChain.ks43BN254 (TerminalArgument.setting arg) P anch g τOf)}
                          {εI43 : ℝ},
                          ShplonkStageKs.ShplonkIopKnowledgeSound
                              (RunChain.ks43BN254 (TerminalArgument.setting arg) P anch g τOf)
                              (RunChain.view43BN254 (TerminalArgument.setting arg) P anch g τOf hHonest) 𝒜43 ℰ43 εI43 →
                            ∀
                              {𝒜32 :
                                RunChain.StageClass (RunChain.ks32BN254 (TerminalArgument.setting arg) P anch g τOf)}
                              {ℰ32 :
                                Ix.Cert.Crypto.KsSpec.ExtClass
                                  (RunChain.ks32BN254 (TerminalArgument.setting arg) P anch g τOf)}
                              {εI32 : ℝ},
                              ShplonkStageKs.ShplonkIopKnowledgeSound
                                  (RunChain.ks32BN254 (TerminalArgument.setting arg) P anch g τOf)
                                  (RunChain.view32BN254 (TerminalArgument.setting arg) P anch g τOf hHonest) 𝒜32 ℰ32
                                  εI32 →
                                ∀ {𝒜21 : RunChain.StageClass (RunChain.ks21 (TerminalArgument.setting arg) P)}
                                  {ℰ21 :
                                    Ix.Cert.Crypto.KsSpec.ExtClass (RunChain.ks21 (TerminalArgument.setting arg) P)}
                                  {ε21 : ℝ},
                                  RunChain.Stage21KnowledgeSound (TerminalArgument.setting arg) P 𝒜21 ℰ21 ε21 →
                                    ∀ (dV dA : StarkWire.Digest32Words)
                                      {𝒜R :
                                        RunChain.StageClass (RunChain.ksRootC (TerminalArgument.setting arg) P dV dA)}
                                      {ℰR :
                                        Ix.Cert.Crypto.KsSpec.ExtClass
                                          (RunChain.ksRootC (TerminalArgument.setting arg) P dV dA)}
                                      {εR : ℝ},
                                      RunChain.RootChildrenKnowledgeSound (TerminalArgument.setting arg) P dV dA 𝒜R ℰR
                                          εR →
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
                                                      (RunChain.ChainParamsBN254.bp P) (RunChain.ChainParamsBN254.M P)
                                                      anch 𝒜F εF →
                                                    ∀
                                                      (rep43 :
                                                        Ix.Cert.Crypto.Setting.SRS (TerminalArgument.setting arg) →
                                                          List UInt8 × List UInt8 × TerminalArgument.Rep arg →
                                                            RunChain.Data4 → KzgWire.G1Point → Polynomial BN254Fr)
                                                      (rep32 :
                                                        Ix.Cert.Crypto.Setting.SRS (TerminalArgument.setting arg) →
                                                          List UInt8 × List UInt8 × TerminalArgument.Rep arg →
                                                            RunChain.Data3 → KzgWire.G1Point → Polynomial BN254Fr)
                                                      {𝒜 :
                                                        Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                                                            (List UInt8 × List UInt8 × TerminalArgument.Rep arg) →
                                                          Prop},
                                                      RunChain.ChainClosureToRootBN254 P dec4 rep43 rep32 𝒜 𝒜T ℰT 𝒜43
                                                          ℰ43 𝒜32 ℰ32 𝒜21 ℰ21 𝒜K 𝒜B 𝒜F →
                                                        (∀
                                                            (A' :
                                                              Ix.Cert.Crypto.Adversary (TerminalArgument.setting arg)
                                                                (List UInt8 × List UInt8 × TerminalArgument.Rep arg))
                                                            (ET : Ix.Cert.Crypto.KsSpec.Ext (terminalKsSpec key arg))
                                                            (E43 :
                                                              Ix.Cert.Crypto.KsSpec.Ext
                                                                (RunChain.ks43BN254 (TerminalArgument.setting arg) P
                                                                  anch g τOf))
                                                            (E32 :
                                                              Ix.Cert.Crypto.KsSpec.Ext
                                                                (RunChain.ks32BN254 (TerminalArgument.setting arg) P
                                                                  anch g τOf))
                                                            (E21 :
                                                              Ix.Cert.Crypto.KsSpec.Ext
                                                                (RunChain.ks21 (TerminalArgument.setting arg) P)),
                                                            𝒜 A' →
                                                              ℰT (RunChain.advTerminal P A') ET →
                                                                ℰ43 (RunChain.adv43 P dec4 rep43 A' ET) E43 →
                                                                  ℰ32 (RunChain.adv32 P dec4 rep43 rep32 A' ET E43)
                                                                      E32 →
                                                                    ℰ21
                                                                        (RunChain.adv21 P dec4 rep43 rep32 A' ET E43
                                                                          E32)
                                                                        E21 →
                                                                      𝒜R
                                                                        (RunChain.advRoot P dec4 rep43 rep32 A' ET E43
                                                                          E32 E21)) →
                                                          ∀ (tA tET tE43 : ℕ)
                                                            (rc43 rc32 : ShplonkStageKs.ReductionCost),
                                                            (∀
                                                                (A' :
                                                                  Ix.Cert.Crypto.Adversary
                                                                    (TerminalArgument.setting arg)
                                                                    (List UInt8 ×
                                                                      List UInt8 × TerminalArgument.Rep arg))
                                                                (ET :
                                                                  Ix.Cert.Crypto.KsSpec.Ext (terminalKsSpec key arg)),
                                                                𝒜 A' →
                                                                  ℰT (RunChain.advTerminal P A') ET →
                                                                    BudQ (RunChain.budget43 tA tET rc43 D)
                                                                      (Ix.Cert.Crypto.Adversary.run
                                                                        (ShplonkStageKs.rootReduction Kz
                                                                          (RunChain.view43BN254
                                                                            (TerminalArgument.setting arg) P anch g τOf
                                                                            hHonest)
                                                                          (RunChain.adv43 P dec4 rep43 A' ET)))) →
                                                              (∀
                                                                  (A' :
                                                                    Ix.Cert.Crypto.Adversary
                                                                      (TerminalArgument.setting arg)
                                                                      (List UInt8 ×
                                                                        List UInt8 × TerminalArgument.Rep arg))
                                                                  (ET :
                                                                    Ix.Cert.Crypto.KsSpec.Ext (terminalKsSpec key arg))
                                                                  (E43 :
                                                                    Ix.Cert.Crypto.KsSpec.Ext
                                                                      (RunChain.ks43BN254 (TerminalArgument.setting arg)
                                                                        P anch g τOf)),
                                                                  𝒜 A' →
                                                                    ℰT (RunChain.advTerminal P A') ET →
                                                                      ℰ43 (RunChain.adv43 P dec4 rep43 A' ET) E43 →
                                                                        BudQ (RunChain.budget32 tA tET tE43 rc32 D)
                                                                          (Ix.Cert.Crypto.Adversary.run
                                                                            (ShplonkStageKs.rootReduction Kz
                                                                              (RunChain.view32BN254
                                                                                (TerminalArgument.setting arg) P anch g
                                                                                τOf hHonest)
                                                                              (RunChain.adv32 P dec4 rep43 rep32 A' ET
                                                                                E43)))) →
                                                                ∀
                                                                  (A :
                                                                    Ix.Cert.Crypto.Adversary
                                                                      (TerminalArgument.setting arg)
                                                                      (List UInt8 ×
                                                                        List UInt8 × TerminalArgument.Rep arg)),
                                                                  𝒜 A →
                                                                    (∀ (ω : Ω),
                                                                        TerminalArgument.repValid arg ω
                                                                          (Ix.Cert.Crypto.Adversary.output
                                                                            (RunChain.advTerminal P A) ω)) →
                                                                      (∀
                                                                          (ET :
                                                                            Ix.Cert.Crypto.KsSpec.Ext
                                                                              (terminalKsSpec key arg)),
                                                                          ℰT (RunChain.advTerminal P A) ET →
                                                                            ∀ (ω : Ω) (Q : KzgWire.G1Point),
                                                                              ShplonkAgm.AgmRep
                                                                                (RunChain.ChainParamsBN254.M P) g
                                                                                (τOf ω) Q
                                                                                (rep43
                                                                                  (Ix.Cert.Crypto.Setting.srs
                                                                                    (TerminalArgument.setting arg) ω)
                                                                                  (Ix.Cert.Crypto.Adversary.output A ω)
                                                                                  (RunChain.d4Of P dec4 ET
                                                                                    (Ix.Cert.Crypto.Adversary.output A
                                                                                      ω))
                                                                                  Q)) →
                                                                        (∀
                                                                            (ET :
                                                                              Ix.Cert.Crypto.KsSpec.Ext
                                                                                (terminalKsSpec key arg))
                                                                            (E43 :
                                                                              Ix.Cert.Crypto.KsSpec.Ext
                                                                                (RunChain.ks43BN254
                                                                                  (TerminalArgument.setting arg) P anch
                                                                                  g τOf)),
                                                                            ℰT (RunChain.advTerminal P A) ET →
                                                                              ℰ43 (RunChain.adv43 P dec4 rep43 A ET)
                                                                                  E43 →
                                                                                ∀ (ω : Ω) (Q : KzgWire.G1Point),
                                                                                  ShplonkAgm.AgmRep
                                                                                    (RunChain.ChainParamsBN254.M P) g
                                                                                    (τOf ω) Q
                                                                                    (rep32
                                                                                      (Ix.Cert.Crypto.Setting.srs
                                                                                        (TerminalArgument.setting arg)
                                                                                        ω)
                                                                                      (Ix.Cert.Crypto.Adversary.output A
                                                                                        ω)
                                                                                      (RunChain.d3Of P dec4 rep43 ET E43
                                                                                        (Ix.Cert.Crypto.Setting.srs
                                                                                          (TerminalArgument.setting arg)
                                                                                          ω)
                                                                                        (Ix.Cert.Crypto.Adversary.output
                                                                                          A ω))
                                                                                      Q)) →
                                                                          ∃ (ET :
                                                                            Ix.Cert.Crypto.KsSpec.Ext
                                                                              (terminalKsSpec key arg))
                                                                            (E43 :
                                                                            Ix.Cert.Crypto.KsSpec.Ext
                                                                              (RunChain.ks43BN254
                                                                                (TerminalArgument.setting arg) P anch g
                                                                                τOf))
                                                                            (E32 :
                                                                            Ix.Cert.Crypto.KsSpec.Ext
                                                                              (RunChain.ks32BN254
                                                                                (TerminalArgument.setting arg) P anch g
                                                                                τOf))
                                                                            (E21 :
                                                                            Ix.Cert.Crypto.KsSpec.Ext
                                                                              (RunChain.ks21
                                                                                (TerminalArgument.setting arg) P))
                                                                            (ER :
                                                                            Ix.Cert.Crypto.KsSpec.Ext
                                                                              (RunChain.ksRootC
                                                                                (TerminalArgument.setting arg) P dV
                                                                                dA)),
                                                                            ℰT (RunChain.advTerminal P A) ET ∧
                                                                              ℰ43 (RunChain.adv43 P dec4 rep43 A ET)
                                                                                  E43 ∧
                                                                                ℰ32
                                                                                    (RunChain.adv32 P dec4 rep43 rep32 A
                                                                                      ET E43)
                                                                                    E32 ∧
                                                                                  ℰ21
                                                                                      (RunChain.adv21 P dec4 rep43 rep32
                                                                                        A ET E43 E32)
                                                                                      E21 ∧
                                                                                    ℰR
                                                                                        (RunChain.advRoot P dec4 rep43
                                                                                          rep32 A ET E43 E32 E21)
                                                                                        ER ∧
                                                                                      (Ix.Cert.Crypto.prob
                                                                                          fun (ω : Ω) =>
                                                                                          TerminalArgument.plonkVerify
                                                                                              arg ω
                                                                                              (AiurScsTerminalKey.vkBytes
                                                                                                key)
                                                                                              (terminalPublics
                                                                                                (StatementPolicy.terminalDigest
                                                                                                  (RunChain.ChainParamsBN254.pol
                                                                                                    P)
                                                                                                  (StageManifest.rootKeyPin
                                                                                                    (RunChain.ChainParamsBN254.manifest
                                                                                                      P))
                                                                                                  (Prod.fst
                                                                                                    (Ix.Cert.Crypto.Adversary.output
                                                                                                      A ω))))
                                                                                              (Prod.fst
                                                                                                (Prod.snd
                                                                                                  (Ix.Cert.Crypto.Adversary.output
                                                                                                    A ω))) ∧
                                                                                            (¬(RunChain.L3RunNonRootConclusionBN254
                                                                                                    P
                                                                                                    (anch
                                                                                                      (Ix.Cert.Crypto.Setting.srs
                                                                                                        (TerminalArgument.setting
                                                                                                          arg)
                                                                                                        ω))
                                                                                                    (Prod.fst
                                                                                                      (Ix.Cert.Crypto.Adversary.output
                                                                                                        A ω)) ∧
                                                                                                  Ix.Cert.Crypto.KsSpec.verify
                                                                                                    (RunChain.ksRoot
                                                                                                      (TerminalArgument.setting
                                                                                                        arg)
                                                                                                      P)
                                                                                                    ω
                                                                                                    (Prod.fst
                                                                                                      (Ix.Cert.Crypto.Adversary.output
                                                                                                        (RunChain.advRoot
                                                                                                          P dec4 rep43
                                                                                                          rep32 A ET E43
                                                                                                          E32 E21)
                                                                                                        ω))
                                                                                                    (Prod.fst
                                                                                                      (Prod.snd
                                                                                                        (Ix.Cert.Crypto.Adversary.output
                                                                                                          (RunChain.advRoot
                                                                                                            P dec4 rep43
                                                                                                            rep32 A ET
                                                                                                            E43 E32 E21)
                                                                                                          ω)))) ∨
                                                                                              ¬RunChain.RootChildrenOf
                                                                                                  (RunChain.ChainParamsBN254.sem
                                                                                                    P)
                                                                                                  (RunChain.ChainParamsBN254.batchClaim
                                                                                                    P)
                                                                                                  (RunChain.ChainParamsBN254.claimsBindStmt
                                                                                                    P)
                                                                                                  dV dA
                                                                                                  (Prod.fst
                                                                                                    (Ix.Cert.Crypto.Adversary.output
                                                                                                      A ω))
                                                                                                  (ER
                                                                                                    (Ix.Cert.Crypto.Adversary.output
                                                                                                      (RunChain.advRoot
                                                                                                        P dec4 rep43
                                                                                                        rep32 A ET E43
                                                                                                        E32 E21)
                                                                                                      ω)))) ≤
                                                                                        εQ
                                                                                                            (RunChain.budget43
                                                                                                              tA tET
                                                                                                              rc43 D) +
                                                                                                          εQ
                                                                                                            (RunChain.budget32
                                                                                                              tA tET
                                                                                                              tE43 rc32
                                                                                                              D) +
                                                                                                        εT +
                                                                                                      εI43 +
                                                                                                    εI32 +
                                                                                                  ε21 +
                                                                                                εK +
                                                                                              εB +
                                                                                            εF +
                                                                                          εR
-/
#guard_msgs in
#check @IxCCAiur.Compression.RunChain.l3_run_chain_children_sound_bn254

/--
info: @RunChain.Bls.l3_run_chain_children_sound_bls12381 : ∀ {Ω : Type} [inst : Fintype Ω] {sha256 : List UInt8 → List UInt8}
  {key : RunChain.Bls.AiurScsTerminalKeyBls sha256} {arg : RunChain.Bls.TerminalArgumentBls Ω}
  (P : RunChain.Bls.ChainParamsBLS12381)
  (anch :
    Ix.Cert.Crypto.Setting.SRS (RunChain.Bls.TerminalArgumentBls.setting arg) →
      Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P) ×
        Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P))
  (g : Bls12381BilinearPairing.G1 (RunChain.Bls.ChainParamsBLS12381.bp P)) (τOf : Ω → BLS12381Fr),
  ManifestPinnedFor OuterPairingCurve.bls12381 sha256 (RunChain.Bls.ChainParamsBLS12381.manifest P) →
    KzgPackedPure.FinalConfig.policyDigest (RunChain.Bls.ChainParamsBLS12381.cfg P) =
        KzgWire.blake3HashWords
          (KzgPairingSpec.uint8ListToByteList
            (PackedPolicy.encode (StageManifest.policy (RunChain.Bls.ChainParamsBLS12381.manifest P)))) →
      RunChain.ClaimsBindingPinned (RunChain.Bls.ChainParamsBLS12381.claimsBindStmt P) →
        ∀ (dec4 : (ℕ → BLS12381Fr) → RunChain.Bls.Data4),
          RunChain.Bls.CompilerBridgesBLS12381 key arg P anch dec4 →
            ∀
              (hHonest :
                ∀ (ω : Ω),
                  ShplonkAgm.HonestAnchorsBls (RunChain.Bls.ChainParamsBLS12381.bp P) g
                    (anch (Ix.Cert.Crypto.Setting.srs (RunChain.Bls.TerminalArgumentBls.setting arg) ω)) (τOf ω))
              {PS : Ix.Cert.Crypto.KzgAgm.PairingSetting BLS12381Fr} {D : ℕ}
              (Kz : Ix.Cert.Crypto.KzgAgm.KzgSetting (RunChain.Bls.TerminalArgumentBls.setting arg) PS D),
              (∀ (ω : Ω), Ix.Cert.Crypto.KzgAgm.KzgSetting.τOf Kz ω = τOf ω) →
                ∀
                  {BudQ :
                    ℕ →
                      (Ix.Cert.Crypto.Setting.SRS (RunChain.Bls.TerminalArgumentBls.setting arg) →
                          Ix.Cert.Crypto.OracleComp
                            (Ix.Cert.Crypto.Setting.Q (RunChain.Bls.TerminalArgumentBls.setting arg))
                            (Ix.Cert.Crypto.Setting.R (RunChain.Bls.TerminalArgumentBls.setting arg)) BLS12381Fr) →
                        Prop}
                  {εQ : ℕ → ℝ},
                  Ix.Cert.Crypto.KzgAgm.QDlogHard Kz BudQ εQ →
                    ∀ {𝒜T : Ix.Cert.Crypto.KsSpec.Adv (RunChain.Bls.terminalKsSpecBls key arg) → Prop}
                      {ℰT : Ix.Cert.Crypto.KsSpec.ExtClass (RunChain.Bls.terminalKsSpecBls key arg)} {εT : ℝ},
                      RunChain.Bls.PlonkBsb22KnowledgeSoundBls key arg 𝒜T ℰT εT →
                        ∀
                          {𝒜43 :
                            RunChain.Bls.StageClass
                              (RunChain.Bls.ks43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)}
                          {ℰ43 :
                            Ix.Cert.Crypto.KsSpec.ExtClass
                              (RunChain.Bls.ks43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)}
                          {εI43 : ℝ},
                          ShplonkStageKs.ShplonkIopKnowledgeSound
                              (RunChain.Bls.ks43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf)
                              (RunChain.Bls.view43BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g τOf
                                hHonest)
                              𝒜43 ℰ43 εI43 →
                            ∀
                              {𝒜32 :
                                RunChain.Bls.StageClass
                                  (RunChain.Bls.ks32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g
                                    τOf)}
                              {ℰ32 :
                                Ix.Cert.Crypto.KsSpec.ExtClass
                                  (RunChain.Bls.ks32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g
                                    τOf)}
                              {εI32 : ℝ},
                              ShplonkStageKs.ShplonkIopKnowledgeSound
                                  (RunChain.Bls.ks32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g
                                    τOf)
                                  (RunChain.Bls.view32BLS12381 (RunChain.Bls.TerminalArgumentBls.setting arg) P anch g
                                    τOf hHonest)
                                  𝒜32 ℰ32 εI32 →
                                ∀
                                  {𝒜21 :
                                    RunChain.Bls.StageClass
                                      (RunChain.Bls.ks21 (RunChain.Bls.TerminalArgumentBls.setting arg) P)}
                                  {ℰ21 :
                                    Ix.Cert.Crypto.KsSpec.ExtClass
                                      (RunChain.Bls.ks21 (RunChain.Bls.TerminalArgumentBls.setting arg) P)}
                                  {ε21 : ℝ},
                                  RunChain.Bls.Stage21KnowledgeSound (RunChain.Bls.TerminalArgumentBls.setting arg) P
                                      𝒜21 ℰ21 ε21 →
                                    ∀ (dV dA : StarkWire.Digest32Words)
                                      {𝒜R :
                                        RunChain.Bls.StageClass
                                          (RunChain.Bls.ksRootC (RunChain.Bls.TerminalArgumentBls.setting arg) P dV dA)}
                                      {ℰR :
                                        Ix.Cert.Crypto.KsSpec.ExtClass
                                          (RunChain.Bls.ksRootC (RunChain.Bls.TerminalArgumentBls.setting arg) P dV dA)}
                                      {εR : ℝ},
                                      RunChain.Bls.RootChildrenKnowledgeSound
                                          (RunChain.Bls.TerminalArgumentBls.setting arg) P dV dA 𝒜R ℰR εR →
                                        ∀
                                          {𝒜K :
                                            Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                (KzgWire.ByteList × KzgWire.ByteList) →
                                              Prop}
                                          {εK : ℝ},
                                          RunChain.KzgBlake3CollisionResistant
                                              (RunChain.Bls.TerminalArgumentBls.setting arg) 𝒜K εK →
                                            ∀
                                              {𝒜B :
                                                Ix.Cert.Crypto.Adversary (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                    (List UInt8 × List UInt8) →
                                                  Prop}
                                              {εB : ℝ},
                                              RunChain.Blake3CollisionResistant
                                                  (RunChain.Bls.TerminalArgumentBls.setting arg) 𝒜B εB →
                                                ∀
                                                  {𝒜F :
                                                    Ix.Cert.Crypto.Adversary
                                                        (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                        (Option RunChain.FoldQuery) →
                                                      Prop}
                                                  {εF : ℝ},
                                                  RunChain.Bls.FoldChallengeBoundBLS12381
                                                      (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                      (RunChain.Bls.ChainParamsBLS12381.bp P)
                                                      (RunChain.Bls.ChainParamsBLS12381.M P) anch 𝒜F εF →
                                                    ∀
                                                      (rep43 :
                                                        Ix.Cert.Crypto.Setting.SRS
                                                            (RunChain.Bls.TerminalArgumentBls.setting arg) →
                                                          List UInt8 ×
                                                              List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg →
                                                            RunChain.Bls.Data4 →
                                                              KzgWire.G1Point → Polynomial BLS12381Fr)
                                                      (rep32 :
                                                        Ix.Cert.Crypto.Setting.SRS
                                                            (RunChain.Bls.TerminalArgumentBls.setting arg) →
                                                          List UInt8 ×
                                                              List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg →
                                                            RunChain.Bls.Data3 →
                                                              KzgWire.G1Point → Polynomial BLS12381Fr)
                                                      {𝒜 :
                                                        Ix.Cert.Crypto.Adversary
                                                            (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                            (List UInt8 ×
                                                              List UInt8 × RunChain.Bls.TerminalArgumentBls.Rep arg) →
                                                          Prop},
                                                      RunChain.Bls.ChainClosureToRootBLS12381 P dec4 rep43 rep32 𝒜 𝒜T ℰT
                                                          𝒜43 ℰ43 𝒜32 ℰ32 𝒜21 ℰ21 𝒜K 𝒜B 𝒜F →
                                                        (∀
                                                            (A' :
                                                              Ix.Cert.Crypto.Adversary
                                                                (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                                (List UInt8 ×
                                                                  List UInt8 ×
                                                                    RunChain.Bls.TerminalArgumentBls.Rep arg))
                                                            (ET :
                                                              Ix.Cert.Crypto.KsSpec.Ext
                                                                (RunChain.Bls.terminalKsSpecBls key arg))
                                                            (E43 :
                                                              Ix.Cert.Crypto.KsSpec.Ext
                                                                (RunChain.Bls.ks43BLS12381
                                                                  (RunChain.Bls.TerminalArgumentBls.setting arg) P anch
                                                                  g τOf))
                                                            (E32 :
                                                              Ix.Cert.Crypto.KsSpec.Ext
                                                                (RunChain.Bls.ks32BLS12381
                                                                  (RunChain.Bls.TerminalArgumentBls.setting arg) P anch
                                                                  g τOf))
                                                            (E21 :
                                                              Ix.Cert.Crypto.KsSpec.Ext
                                                                (RunChain.Bls.ks21
                                                                  (RunChain.Bls.TerminalArgumentBls.setting arg) P)),
                                                            𝒜 A' →
                                                              ℰT (RunChain.Bls.advTerminal P A') ET →
                                                                ℰ43 (RunChain.Bls.adv43 P dec4 rep43 A' ET) E43 →
                                                                  ℰ32 (RunChain.Bls.adv32 P dec4 rep43 rep32 A' ET E43)
                                                                      E32 →
                                                                    ℰ21
                                                                        (RunChain.Bls.adv21 P dec4 rep43 rep32 A' ET E43
                                                                          E32)
                                                                        E21 →
                                                                      𝒜R
                                                                        (RunChain.Bls.advRoot P dec4 rep43 rep32 A' ET
                                                                          E43 E32 E21)) →
                                                          ∀ (tA tET tE43 : ℕ)
                                                            (rc43 rc32 : ShplonkStageKs.ReductionCost),
                                                            (∀
                                                                (A' :
                                                                  Ix.Cert.Crypto.Adversary
                                                                    (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                                    (List UInt8 ×
                                                                      List UInt8 ×
                                                                        RunChain.Bls.TerminalArgumentBls.Rep arg))
                                                                (ET :
                                                                  Ix.Cert.Crypto.KsSpec.Ext
                                                                    (RunChain.Bls.terminalKsSpecBls key arg)),
                                                                𝒜 A' →
                                                                  ℰT (RunChain.Bls.advTerminal P A') ET →
                                                                    BudQ (RunChain.budget43 tA tET rc43 D)
                                                                      (Ix.Cert.Crypto.Adversary.run
                                                                        (ShplonkStageKs.rootReduction Kz
                                                                          (RunChain.Bls.view43BLS12381
                                                                            (RunChain.Bls.TerminalArgumentBls.setting
                                                                              arg)
                                                                            P anch g τOf hHonest)
                                                                          (RunChain.Bls.adv43 P dec4 rep43 A' ET)))) →
                                                              (∀
                                                                  (A' :
                                                                    Ix.Cert.Crypto.Adversary
                                                                      (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                                      (List UInt8 ×
                                                                        List UInt8 ×
                                                                          RunChain.Bls.TerminalArgumentBls.Rep arg))
                                                                  (ET :
                                                                    Ix.Cert.Crypto.KsSpec.Ext
                                                                      (RunChain.Bls.terminalKsSpecBls key arg))
                                                                  (E43 :
                                                                    Ix.Cert.Crypto.KsSpec.Ext
                                                                      (RunChain.Bls.ks43BLS12381
                                                                        (RunChain.Bls.TerminalArgumentBls.setting arg) P
                                                                        anch g τOf)),
                                                                  𝒜 A' →
                                                                    ℰT (RunChain.Bls.advTerminal P A') ET →
                                                                      ℰ43 (RunChain.Bls.adv43 P dec4 rep43 A' ET) E43 →
                                                                        BudQ (RunChain.budget32 tA tET tE43 rc32 D)
                                                                          (Ix.Cert.Crypto.Adversary.run
                                                                            (ShplonkStageKs.rootReduction Kz
                                                                              (RunChain.Bls.view32BLS12381
                                                                                (RunChain.Bls.TerminalArgumentBls.setting
                                                                                  arg)
                                                                                P anch g τOf hHonest)
                                                                              (RunChain.Bls.adv32 P dec4 rep43 rep32 A'
                                                                                ET E43)))) →
                                                                ∀
                                                                  (A :
                                                                    Ix.Cert.Crypto.Adversary
                                                                      (RunChain.Bls.TerminalArgumentBls.setting arg)
                                                                      (List UInt8 ×
                                                                        List UInt8 ×
                                                                          RunChain.Bls.TerminalArgumentBls.Rep arg)),
                                                                  𝒜 A →
                                                                    (∀ (ω : Ω),
                                                                        RunChain.Bls.TerminalArgumentBls.repValid arg ω
                                                                          (Ix.Cert.Crypto.Adversary.output
                                                                            (RunChain.Bls.advTerminal P A) ω)) →
                                                                      (∀
                                                                          (ET :
                                                                            Ix.Cert.Crypto.KsSpec.Ext
                                                                              (RunChain.Bls.terminalKsSpecBls key arg)),
                                                                          ℰT (RunChain.Bls.advTerminal P A) ET →
                                                                            ∀ (ω : Ω) (Q : KzgWire.G1Point),
                                                                              RunChain.Bls.AgmRepBls
                                                                                (RunChain.Bls.ChainParamsBLS12381.M P) g
                                                                                (τOf ω) Q
                                                                                (rep43
                                                                                  (Ix.Cert.Crypto.Setting.srs
                                                                                    (RunChain.Bls.TerminalArgumentBls.setting
                                                                                      arg)
                                                                                    ω)
                                                                                  (Ix.Cert.Crypto.Adversary.output A ω)
                                                                                  (RunChain.Bls.d4Of P dec4 ET
                                                                                    (Ix.Cert.Crypto.Adversary.output A
                                                                                      ω))
                                                                                  Q)) →
                                                                        (∀
                                                                            (ET :
                                                                              Ix.Cert.Crypto.KsSpec.Ext
                                                                                (RunChain.Bls.terminalKsSpecBls key
                                                                                  arg))
                                                                            (E43 :
                                                                              Ix.Cert.Crypto.KsSpec.Ext
                                                                                (RunChain.Bls.ks43BLS12381
                                                                                  (RunChain.Bls.TerminalArgumentBls.setting
                                                                                    arg)
                                                                                  P anch g τOf)),
                                                                            ℰT (RunChain.Bls.advTerminal P A) ET →
                                                                              ℰ43 (RunChain.Bls.adv43 P dec4 rep43 A ET)
                                                                                  E43 →
                                                                                ∀ (ω : Ω) (Q : KzgWire.G1Point),
                                                                                  RunChain.Bls.AgmRepBls
                                                                                    (RunChain.Bls.ChainParamsBLS12381.M
                                                                                      P)
                                                                                    g (τOf ω) Q
                                                                                    (rep32
                                                                                      (Ix.Cert.Crypto.Setting.srs
                                                                                        (RunChain.Bls.TerminalArgumentBls.setting
                                                                                          arg)
                                                                                        ω)
                                                                                      (Ix.Cert.Crypto.Adversary.output A
                                                                                        ω)
                                                                                      (RunChain.Bls.d3Of P dec4 rep43 ET
                                                                                        E43
                                                                                        (Ix.Cert.Crypto.Setting.srs
                                                                                          (RunChain.Bls.TerminalArgumentBls.setting
                                                                                            arg)
                                                                                          ω)
                                                                                        (Ix.Cert.Crypto.Adversary.output
                                                                                          A ω))
                                                                                      Q)) →
                                                                          ∃ (ET :
                                                                            Ix.Cert.Crypto.KsSpec.Ext
                                                                              (RunChain.Bls.terminalKsSpecBls key arg))
                                                                            (E43 :
                                                                            Ix.Cert.Crypto.KsSpec.Ext
                                                                              (RunChain.Bls.ks43BLS12381
                                                                                (RunChain.Bls.TerminalArgumentBls.setting
                                                                                  arg)
                                                                                P anch g τOf))
                                                                            (E32 :
                                                                            Ix.Cert.Crypto.KsSpec.Ext
                                                                              (RunChain.Bls.ks32BLS12381
                                                                                (RunChain.Bls.TerminalArgumentBls.setting
                                                                                  arg)
                                                                                P anch g τOf))
                                                                            (E21 :
                                                                            Ix.Cert.Crypto.KsSpec.Ext
                                                                              (RunChain.Bls.ks21
                                                                                (RunChain.Bls.TerminalArgumentBls.setting
                                                                                  arg)
                                                                                P))
                                                                            (ER :
                                                                            Ix.Cert.Crypto.KsSpec.Ext
                                                                              (RunChain.Bls.ksRootC
                                                                                (RunChain.Bls.TerminalArgumentBls.setting
                                                                                  arg)
                                                                                P dV dA)),
                                                                            ℰT (RunChain.Bls.advTerminal P A) ET ∧
                                                                              ℰ43 (RunChain.Bls.adv43 P dec4 rep43 A ET)
                                                                                  E43 ∧
                                                                                ℰ32
                                                                                    (RunChain.Bls.adv32 P dec4 rep43
                                                                                      rep32 A ET E43)
                                                                                    E32 ∧
                                                                                  ℰ21
                                                                                      (RunChain.Bls.adv21 P dec4 rep43
                                                                                        rep32 A ET E43 E32)
                                                                                      E21 ∧
                                                                                    ℰR
                                                                                        (RunChain.Bls.advRoot P dec4
                                                                                          rep43 rep32 A ET E43 E32 E21)
                                                                                        ER ∧
                                                                                      (Ix.Cert.Crypto.prob
                                                                                          fun (ω : Ω) =>
                                                                                          RunChain.Bls.TerminalArgumentBls.plonkVerify
                                                                                              arg ω
                                                                                              (RunChain.Bls.AiurScsTerminalKeyBls.vkBytes
                                                                                                key)
                                                                                              (RunChain.Bls.terminalPublicsBls
                                                                                                (StatementPolicy.terminalDigest
                                                                                                  (RunChain.Bls.ChainParamsBLS12381.pol
                                                                                                    P)
                                                                                                  (StageManifest.rootKeyPin
                                                                                                    (RunChain.Bls.ChainParamsBLS12381.manifest
                                                                                                      P))
                                                                                                  (Prod.fst
                                                                                                    (Ix.Cert.Crypto.Adversary.output
                                                                                                      A ω))))
                                                                                              (Prod.fst
                                                                                                (Prod.snd
                                                                                                  (Ix.Cert.Crypto.Adversary.output
                                                                                                    A ω))) ∧
                                                                                            (¬(RunChain.Bls.L3RunNonRootConclusionBLS12381
                                                                                                    P
                                                                                                    (anch
                                                                                                      (Ix.Cert.Crypto.Setting.srs
                                                                                                        (RunChain.Bls.TerminalArgumentBls.setting
                                                                                                          arg)
                                                                                                        ω))
                                                                                                    (Prod.fst
                                                                                                      (Ix.Cert.Crypto.Adversary.output
                                                                                                        A ω)) ∧
                                                                                                  Ix.Cert.Crypto.KsSpec.verify
                                                                                                    (RunChain.Bls.ksRoot
                                                                                                      (RunChain.Bls.TerminalArgumentBls.setting
                                                                                                        arg)
                                                                                                      P)
                                                                                                    ω
                                                                                                    (Prod.fst
                                                                                                      (Ix.Cert.Crypto.Adversary.output
                                                                                                        (RunChain.Bls.advRoot
                                                                                                          P dec4 rep43
                                                                                                          rep32 A ET E43
                                                                                                          E32 E21)
                                                                                                        ω))
                                                                                                    (Prod.fst
                                                                                                      (Prod.snd
                                                                                                        (Ix.Cert.Crypto.Adversary.output
                                                                                                          (RunChain.Bls.advRoot
                                                                                                            P dec4 rep43
                                                                                                            rep32 A ET
                                                                                                            E43 E32 E21)
                                                                                                          ω)))) ∨
                                                                                              ¬RunChain.RootChildrenOf
                                                                                                  (RunChain.Bls.ChainParamsBLS12381.sem
                                                                                                    P)
                                                                                                  (RunChain.Bls.ChainParamsBLS12381.batchClaim
                                                                                                    P)
                                                                                                  (RunChain.Bls.ChainParamsBLS12381.claimsBindStmt
                                                                                                    P)
                                                                                                  dV dA
                                                                                                  (Prod.fst
                                                                                                    (Ix.Cert.Crypto.Adversary.output
                                                                                                      A ω))
                                                                                                  (ER
                                                                                                    (Ix.Cert.Crypto.Adversary.output
                                                                                                      (RunChain.Bls.advRoot
                                                                                                        P dec4 rep43
                                                                                                        rep32 A ET E43
                                                                                                        E32 E21)
                                                                                                      ω)))) ≤
                                                                                        εQ
                                                                                                            (RunChain.budget43
                                                                                                              tA tET
                                                                                                              rc43 D) +
                                                                                                          εQ
                                                                                                            (RunChain.budget32
                                                                                                              tA tET
                                                                                                              tE43 rc32
                                                                                                              D) +
                                                                                                        εT +
                                                                                                      εI43 +
                                                                                                    εI32 +
                                                                                                  ε21 +
                                                                                                εK +
                                                                                              εB +
                                                                                            εF +
                                                                                          εR
-/
#guard_msgs in
#check @IxCCAiur.Compression.RunChain.Bls.l3_run_chain_children_sound_bls12381

/--
info: def IxCCAiur.Compression.RunChain.ksRootC : {Ω : Type} →
  Ix.Cert.Crypto.Setting Ω →
    RunChain.ChainParamsBN254 → StarkWire.Digest32Words → StarkWire.Digest32Words → Ix.Cert.Crypto.KsSpec Ω :=
fun {Ω : Type} (S : Ix.Cert.Crypto.Setting Ω) (P : RunChain.ChainParamsBN254) (dV dA : StarkWire.Digest32Words) =>
  { setting := S, Stmt := List UInt8 × List UInt8, Proof := List UInt8, Rep := Unit,
    Wit := List Ix.Cert.Aggr.Recursion.ByteNode,
    verify := fun (x : Ω) (x_1 : List UInt8 × List UInt8) (p : List UInt8) => RunChain.AcceptRoot P x_1 p,
    repValid := fun (x : Ω) (x_1 : (List UInt8 × List UInt8) × List UInt8 × Unit) => True,
    rel := fun (x : Ω) (x_1 : List UInt8 × List UInt8) (cs : List Ix.Cert.Aggr.Recursion.ByteNode) =>
      ∃ (rootStmt :
        Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address Ix.Cert.MultiStark.K
          Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry)
        (t :
        Ix.Cert.Aggr.AcceptedAggrTree (RunChain.ChainParamsBN254.sem P) (RunChain.ChainParamsBN254.batchClaim P)
          rootStmt),
        RunChain.ChainParamsBN254.claimsBindStmt P (Prod.fst x_1) rootStmt ∧
          List.map (fun (n : Ix.Cert.Aggr.Recursion.ByteNode) => (Prod.fst n, Prod.fst (Prod.snd n))) cs =
              RunChain.childKeyClaims t ∧
            ∀ c ∈ cs, RunChain.ChildAcceptedInCircuit dV dA c }
-/
#guard_msgs in
#print IxCCAiur.Compression.RunChain.ksRootC

/--
info: def IxCCAiur.Compression.RunChain.Bls.ksRootC : {Ω : Type} →
  Ix.Cert.Crypto.Setting Ω →
    RunChain.Bls.ChainParamsBLS12381 → StarkWire.Digest32Words → StarkWire.Digest32Words → Ix.Cert.Crypto.KsSpec Ω :=
fun {Ω : Type} (S : Ix.Cert.Crypto.Setting Ω) (P : RunChain.Bls.ChainParamsBLS12381)
    (dV dA : StarkWire.Digest32Words) =>
  { setting := S, Stmt := List UInt8 × List UInt8, Proof := List UInt8, Rep := Unit,
    Wit := List Ix.Cert.Aggr.Recursion.ByteNode,
    verify := fun (x : Ω) (x_1 : List UInt8 × List UInt8) (p : List UInt8) => RunChain.Bls.AcceptRoot P x_1 p,
    repValid := fun (x : Ω) (x_1 : (List UInt8 × List UInt8) × List UInt8 × Unit) => True,
    rel := fun (x : Ω) (x_1 : List UInt8 × List UInt8) (cs : List Ix.Cert.Aggr.Recursion.ByteNode) =>
      ∃ (rootStmt :
        Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address Ix.Cert.MultiStark.K
          Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry)
        (t :
        Ix.Cert.Aggr.AcceptedAggrTree (RunChain.Bls.ChainParamsBLS12381.sem P)
          (RunChain.Bls.ChainParamsBLS12381.batchClaim P) rootStmt),
        RunChain.Bls.ChainParamsBLS12381.claimsBindStmt P (Prod.fst x_1) rootStmt ∧
          List.map (fun (n : Ix.Cert.Aggr.Recursion.ByteNode) => (Prod.fst n, Prod.fst (Prod.snd n))) cs =
              RunChain.childKeyClaims t ∧
            ∀ c ∈ cs, RunChain.ChildAcceptedInCircuit dV dA c }
-/
#guard_msgs in
#print IxCCAiur.Compression.RunChain.Bls.ksRootC

/--
info: def IxCCAiur.Compression.RunChain.RootChildrenKnowledgeSound : {Ω : Type} →
  [Fintype Ω] →
    (S : Ix.Cert.Crypto.Setting Ω) →
      (P : RunChain.ChainParamsBN254) →
        (dV dA : StarkWire.Digest32Words) →
          RunChain.StageClass (RunChain.ksRootC S P dV dA) →
            Ix.Cert.Crypto.KsSpec.ExtClass (RunChain.ksRootC S P dV dA) → ℝ → Prop :=
fun {Ω : Type} [Fintype Ω] (S : Ix.Cert.Crypto.Setting Ω) (P : RunChain.ChainParamsBN254)
    (dV dA : StarkWire.Digest32Words) (𝒜 : RunChain.StageClass (RunChain.ksRootC S P dV dA))
    (ℰ : Ix.Cert.Crypto.KsSpec.ExtClass (RunChain.ksRootC S P dV dA)) (ε : ℝ) =>
  Ix.Cert.Crypto.KnowledgeSoundWith (RunChain.ksRootC S P dV dA) 𝒜 ℰ ε
-/
#guard_msgs in
#print IxCCAiur.Compression.RunChain.RootChildrenKnowledgeSound

/--
info: def IxCCAiur.Compression.RunChain.Bls.RootChildrenKnowledgeSound : {Ω : Type} →
  [Fintype Ω] →
    (S : Ix.Cert.Crypto.Setting Ω) →
      (P : RunChain.Bls.ChainParamsBLS12381) →
        (dV dA : StarkWire.Digest32Words) →
          RunChain.Bls.StageClass (RunChain.Bls.ksRootC S P dV dA) →
            Ix.Cert.Crypto.KsSpec.ExtClass (RunChain.Bls.ksRootC S P dV dA) → ℝ → Prop :=
fun {Ω : Type} [Fintype Ω] (S : Ix.Cert.Crypto.Setting Ω) (P : RunChain.Bls.ChainParamsBLS12381)
    (dV dA : StarkWire.Digest32Words) (𝒜 : RunChain.Bls.StageClass (RunChain.Bls.ksRootC S P dV dA))
    (ℰ : Ix.Cert.Crypto.KsSpec.ExtClass (RunChain.Bls.ksRootC S P dV dA)) (ε : ℝ) =>
  Ix.Cert.Crypto.KnowledgeSoundWith (RunChain.Bls.ksRootC S P dV dA) 𝒜 ℰ ε
-/
#guard_msgs in
#print IxCCAiur.Compression.RunChain.Bls.RootChildrenKnowledgeSound

/--
info: def IxCCAiur.Compression.RunChain.L3RunNonRootConclusionBN254 : (P : RunChain.ChainParamsBN254) →
  BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P) × BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P) →
    List UInt8 → Prop :=
fun (P : RunChain.ChainParamsBN254)
    (anchors :
      BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P) × BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P))
    (c : List UInt8) =>
  (∃ (s₄ : RunChain.Stage4Wit P anchors c) (polB₄ : List UInt8) (claimsB₄ : List UInt8) (proofB₄ : List UInt8),
      Aiur.WidthROM.Valid
          (Aiur.MultiStarkBridge.extractWidthROM (IxccKzgFinalStageBN254.romWidths s₄)
            (IxccKzgFinalStageBN254.romLayout s₄)
            (Aiur.MultiStarkBridge.romTracesOf (IxccKzgFinalStageBN254.callableId s₄)
              (IxCC.AiurBackend.CompressionIntrinsicsProof.CompressionCert.plan (IxccKzgFinalStageBN254.cert s₄))
              (IxccKzgFinalStageBN254.fixedMaps s₄) (IxccKzgFinalStageBN254.logBlowup s₄)
              (IxccKzgFinalStageBN254.traces s₄))) ∧
        KzgPairingSpec.chainPolicyToCert
              (KzgWire.ParsePolicy.policy
                (KzgWire.readChainPolicy KzgWire.bn254CurveParams (KzgPairingSpec.uint8ListToByteList polB₄))) =
            StageManifest.policy (RunChain.ChainParamsBN254.manifest P) ∧
          KzgWire.seedBindsPackedKey KzgWire.bn254CurveParams (KzgWire.PackedKey.seed (IxccKzgFinalStageBN254.key s₄))
                (KzgWire.PackedKey.circuits (IxccKzgFinalStageBN254.key s₄))
                (KzgWire.PackedKey.fixed (IxccKzgFinalStageBN254.key s₄)) =
              1 ∧
            KzgWire.fListLen
                (KzgPackedPure.FinalVerifyResult.affineWords
                  (RunChain.final4 P (IxccKzgFinalStageBN254.key s₄) c (polB₄, claimsB₄, proofB₄))) =
              aiurTerminalOutputsBN254) ∧
    (∃ (s₃ : RunChain.Stage3Wit P c) (polB₃ : List UInt8),
        Aiur.WidthROM.Valid
            (Aiur.MultiStarkBridge.extractWidthROM (IxccKzgStepV1StageBN254.romWidths s₃)
              (IxccKzgStepV1StageBN254.romLayout s₃)
              (Aiur.MultiStarkBridge.romTracesOf (IxccKzgStepV1StageBN254.callableId s₃)
                (IxCC.AiurBackend.CompressionIntrinsicsProof.CompressionCert.plan (IxccKzgStepV1StageBN254.cert s₃))
                (IxccKzgStepV1StageBN254.fixedMaps s₃) (IxccKzgStepV1StageBN254.logBlowup s₃)
                (IxccKzgStepV1StageBN254.traces s₃))) ∧
          KzgPairingSpec.chainPolicyToCert
                (KzgWire.ParsePolicy.policy
                  (KzgWire.readChainPolicy KzgWire.bn254CurveParams (KzgPairingSpec.uint8ListToByteList polB₃))) =
              StageManifest.policy (RunChain.ChainParamsBN254.manifest P) ∧
            KzgWire.seedBindsPackedKey KzgWire.bn254CurveParams
                (KzgWire.PackedKey.seed (IxccKzgStepV1StageBN254.key s₃))
                (KzgWire.PackedKey.circuits (IxccKzgStepV1StageBN254.key s₃))
                (KzgWire.PackedKey.fixed (IxccKzgStepV1StageBN254.key s₃)) =
              1) ∧
      (∃ (keyB₂ : List UInt8) (claimsB₂ : List UInt8) (proofB₂ : List UInt8),
          CompressWrapSpec.CompressWrapAccepted 0 0 0 0 0 0 0 0 (List.getD (RunChain.ChainParamsBN254.glWords P c) 0 0)
            (List.getD (RunChain.ChainParamsBN254.glWords P c) 1 0)
            (List.getD (RunChain.ChainParamsBN254.glWords P c) 2 0)
            (List.getD (RunChain.ChainParamsBN254.glWords P c) 3 0)
            (List.getD (RunChain.ChainParamsBN254.glWords P c) 4 0)
            (List.getD (RunChain.ChainParamsBN254.glWords P c) 5 0)
            (List.getD (RunChain.ChainParamsBN254.glWords P c) 6 0)
            (List.getD (RunChain.ChainParamsBN254.glWords P c) 7 0) (CompressWrapSpec.ofUInt8List keyB₂)
            (CompressWrapSpec.ofUInt8List claimsB₂) (CompressWrapSpec.ofUInt8List proofB₂)) ∧
        StatementPolicy.whenTwoLayer (RunChain.ChainParamsBN254.pol P) fun (x : WrapPolicySpec) =>
          ∃ (keyB₁ : List UInt8) (proofB₁ : List UInt8),
            Blake3.Pure.digest keyB₁ = StageManifest.rootKeyPin (RunChain.ChainParamsBN254.manifest P) ∧
              CompressWrapSpec.CompressWrapAccepted 0 0 0 0 0 0 0 0
                (List.getD (RunChain.ChainParamsBN254.rootWords P c) 0 0)
                (List.getD (RunChain.ChainParamsBN254.rootWords P c) 1 0)
                (List.getD (RunChain.ChainParamsBN254.rootWords P c) 2 0)
                (List.getD (RunChain.ChainParamsBN254.rootWords P c) 3 0)
                (List.getD (RunChain.ChainParamsBN254.rootWords P c) 4 0)
                (List.getD (RunChain.ChainParamsBN254.rootWords P c) 5 0)
                (List.getD (RunChain.ChainParamsBN254.rootWords P c) 6 0)
                (List.getD (RunChain.ChainParamsBN254.rootWords P c) 7 0) (CompressWrapSpec.ofUInt8List keyB₁)
                (CompressWrapSpec.ofUInt8List c) (CompressWrapSpec.ofUInt8List proofB₁)
-/
#guard_msgs in
#print IxCCAiur.Compression.RunChain.L3RunNonRootConclusionBN254

/--
info: def IxCCAiur.Compression.RunChain.Bls.L3RunNonRootConclusionBLS12381 : (P : RunChain.Bls.ChainParamsBLS12381) →
  Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P) ×
      Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P) →
    List UInt8 → Prop :=
fun (P : RunChain.Bls.ChainParamsBLS12381)
    (anchors :
      Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P) ×
        Bls12381BilinearPairing.G2 (RunChain.Bls.ChainParamsBLS12381.bp P))
    (c : List UInt8) =>
  (∃ (s₄ : RunChain.Bls.Stage4Wit P anchors c) (polB₄ : List UInt8) (claimsB₄ : List UInt8) (proofB₄ : List UInt8),
      Aiur.WidthROM.Valid
          (Aiur.MultiStarkBridge.extractWidthROM (IxccKzgFinalStageBLS12381.romWidths s₄)
            (IxccKzgFinalStageBLS12381.romLayout s₄)
            (Aiur.MultiStarkBridge.romTracesOf (IxccKzgFinalStageBLS12381.callableId s₄)
              (IxCC.AiurBackend.CompressionIntrinsicsProof.CompressionCert.plan (IxccKzgFinalStageBLS12381.cert s₄))
              (IxccKzgFinalStageBLS12381.fixedMaps s₄) (IxccKzgFinalStageBLS12381.logBlowup s₄)
              (IxccKzgFinalStageBLS12381.traces s₄))) ∧
        KzgPairingSpec.chainPolicyToCert
              (KzgWire.ParsePolicy.policy
                (KzgWire.readChainPolicy KzgWire.bls12381CurveParams (KzgPairingSpec.uint8ListToByteList polB₄))) =
            StageManifest.policy (RunChain.Bls.ChainParamsBLS12381.manifest P) ∧
          KzgWire.seedBindsPackedKey KzgWire.bls12381CurveParams
                (KzgWire.PackedKey.seed (IxccKzgFinalStageBLS12381.key s₄))
                (KzgWire.PackedKey.circuits (IxccKzgFinalStageBLS12381.key s₄))
                (KzgWire.PackedKey.fixed (IxccKzgFinalStageBLS12381.key s₄)) =
              1 ∧
            KzgWire.fListLen
                (KzgPackedPure.FinalVerifyResult.affineWords
                  (RunChain.Bls.final4 P (IxccKzgFinalStageBLS12381.key s₄) c (polB₄, claimsB₄, proofB₄))) =
              22) ∧
    (∃ (s₃ : RunChain.Bls.Stage3Wit P c) (polB₃ : List UInt8),
        Aiur.WidthROM.Valid
            (Aiur.MultiStarkBridge.extractWidthROM (IxccKzgStepV1StageBLS12381.romWidths s₃)
              (IxccKzgStepV1StageBLS12381.romLayout s₃)
              (Aiur.MultiStarkBridge.romTracesOf (IxccKzgStepV1StageBLS12381.callableId s₃)
                (IxCC.AiurBackend.CompressionIntrinsicsProof.CompressionCert.plan (IxccKzgStepV1StageBLS12381.cert s₃))
                (IxccKzgStepV1StageBLS12381.fixedMaps s₃) (IxccKzgStepV1StageBLS12381.logBlowup s₃)
                (IxccKzgStepV1StageBLS12381.traces s₃))) ∧
          KzgPairingSpec.chainPolicyToCert
                (KzgWire.ParsePolicy.policy
                  (KzgWire.readChainPolicy KzgWire.bls12381CurveParams (KzgPairingSpec.uint8ListToByteList polB₃))) =
              StageManifest.policy (RunChain.Bls.ChainParamsBLS12381.manifest P) ∧
            KzgWire.seedBindsPackedKey KzgWire.bls12381CurveParams
                (KzgWire.PackedKey.seed (IxccKzgStepV1StageBLS12381.key s₃))
                (KzgWire.PackedKey.circuits (IxccKzgStepV1StageBLS12381.key s₃))
                (KzgWire.PackedKey.fixed (IxccKzgStepV1StageBLS12381.key s₃)) =
              1) ∧
      (∃ (keyB₂ : List UInt8) (claimsB₂ : List UInt8) (proofB₂ : List UInt8),
          CompressWrapSpec.CompressWrapAccepted 0 0 0 0 0 0 0 0
            (List.getD (RunChain.Bls.ChainParamsBLS12381.glWords P c) 0 0)
            (List.getD (RunChain.Bls.ChainParamsBLS12381.glWords P c) 1 0)
            (List.getD (RunChain.Bls.ChainParamsBLS12381.glWords P c) 2 0)
            (List.getD (RunChain.Bls.ChainParamsBLS12381.glWords P c) 3 0)
            (List.getD (RunChain.Bls.ChainParamsBLS12381.glWords P c) 4 0)
            (List.getD (RunChain.Bls.ChainParamsBLS12381.glWords P c) 5 0)
            (List.getD (RunChain.Bls.ChainParamsBLS12381.glWords P c) 6 0)
            (List.getD (RunChain.Bls.ChainParamsBLS12381.glWords P c) 7 0) (CompressWrapSpec.ofUInt8List keyB₂)
            (CompressWrapSpec.ofUInt8List claimsB₂) (CompressWrapSpec.ofUInt8List proofB₂)) ∧
        StatementPolicy.whenTwoLayer (RunChain.Bls.ChainParamsBLS12381.pol P) fun (x : WrapPolicySpec) =>
          ∃ (keyB₁ : List UInt8) (proofB₁ : List UInt8),
            Blake3.Pure.digest keyB₁ = StageManifest.rootKeyPin (RunChain.Bls.ChainParamsBLS12381.manifest P) ∧
              CompressWrapSpec.CompressWrapAccepted 0 0 0 0 0 0 0 0
                (List.getD (RunChain.Bls.ChainParamsBLS12381.rootWords P c) 0 0)
                (List.getD (RunChain.Bls.ChainParamsBLS12381.rootWords P c) 1 0)
                (List.getD (RunChain.Bls.ChainParamsBLS12381.rootWords P c) 2 0)
                (List.getD (RunChain.Bls.ChainParamsBLS12381.rootWords P c) 3 0)
                (List.getD (RunChain.Bls.ChainParamsBLS12381.rootWords P c) 4 0)
                (List.getD (RunChain.Bls.ChainParamsBLS12381.rootWords P c) 5 0)
                (List.getD (RunChain.Bls.ChainParamsBLS12381.rootWords P c) 6 0)
                (List.getD (RunChain.Bls.ChainParamsBLS12381.rootWords P c) 7 0) (CompressWrapSpec.ofUInt8List keyB₁)
                (CompressWrapSpec.ofUInt8List c) (CompressWrapSpec.ofUInt8List proofB₁)
-/
#guard_msgs in
#print IxCCAiur.Compression.RunChain.Bls.L3RunNonRootConclusionBLS12381

/--
info: structure IxCCAiur.Compression.RunChain.ChainClosureToRootBN254 {Ω : Type} {S : Ix.Cert.Crypto.Setting Ω} {R : Type}
  (P : RunChain.ChainParamsBN254) (dec4 : (ℕ → BN254Fr) → RunChain.Data4)
  (rep43 :
    Ix.Cert.Crypto.Setting.SRS S → List UInt8 × List UInt8 × R → RunChain.Data4 → KzgWire.G1Point → Polynomial BN254Fr)
  (rep32 :
    Ix.Cert.Crypto.Setting.SRS S → List UInt8 × List UInt8 × R → RunChain.Data3 → KzgWire.G1Point → Polynomial BN254Fr)
  (𝒜 : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R) → Prop)
  (𝒜T : Ix.Cert.Crypto.Adversary S (Vector UInt8 32 × List UInt8 × R) → Prop)
  (ℰT :
    Ix.Cert.Crypto.Adversary S (Vector UInt8 32 × List UInt8 × R) →
      (Vector UInt8 32 × List UInt8 × R → ℕ → BN254Fr) → Prop)
  (𝒜43 : Ix.Cert.Crypto.Adversary S (RunChain.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr)) → Prop)
  (ℰ43 :
    Ix.Cert.Crypto.Adversary S (RunChain.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr)) →
      (RunChain.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr) → RunChain.Data3) → Prop)
  (𝒜32 : Ix.Cert.Crypto.Adversary S (RunChain.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr)) → Prop)
  (ℰ32 :
    Ix.Cert.Crypto.Adversary S (RunChain.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr)) →
      (RunChain.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr) → RunChain.WrapBytes) → Prop)
  (𝒜21 : Ix.Cert.Crypto.Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit) → Prop)
  (ℰ21 :
    Ix.Cert.Crypto.Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit) →
      ((List UInt8 × List UInt8) × List UInt8 × Unit → RunChain.WrapBytes) → Prop)
  (𝒜K : Ix.Cert.Crypto.Adversary S (KzgWire.ByteList × KzgWire.ByteList) → Prop)
  (𝒜B : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8) → Prop)
  (𝒜F : Ix.Cert.Crypto.Adversary S (Option RunChain.FoldQuery) → Prop) : Prop
number of parameters: 19
fields:
  IxCCAiur.Compression.RunChain.ChainClosureToRootBN254.terminal : ∀
      (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R)), 𝒜 A → 𝒜T (RunChain.advTerminal P A)
  IxCCAiur.Compression.RunChain.ChainClosureToRootBN254.stage43 : ∀
      (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R))
      (ET : Vector UInt8 32 × List UInt8 × R → ℕ → BN254Fr),
      𝒜 A → ℰT (RunChain.advTerminal P A) ET → 𝒜43 (RunChain.adv43 P dec4 rep43 A ET)
  IxCCAiur.Compression.RunChain.ChainClosureToRootBN254.stage32 : ∀
      (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R))
      (ET : Vector UInt8 32 × List UInt8 × R → ℕ → BN254Fr)
      (E43 : RunChain.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr) → RunChain.Data3),
      𝒜 A →
        ℰT (RunChain.advTerminal P A) ET →
          ℰ43 (RunChain.adv43 P dec4 rep43 A ET) E43 → 𝒜32 (RunChain.adv32 P dec4 rep43 rep32 A ET E43)
  IxCCAiur.Compression.RunChain.ChainClosureToRootBN254.stage21 : ∀
      (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R))
      (ET : Vector UInt8 32 × List UInt8 × R → ℕ → BN254Fr)
      (E43 : RunChain.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr) → RunChain.Data3)
      (E32 : RunChain.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr) → RunChain.WrapBytes),
      𝒜 A →
        ℰT (RunChain.advTerminal P A) ET →
          ℰ43 (RunChain.adv43 P dec4 rep43 A ET) E43 →
            ℰ32 (RunChain.adv32 P dec4 rep43 rep32 A ET E43) E32 → 𝒜21 (RunChain.adv21 P dec4 rep43 rep32 A ET E43 E32)
  IxCCAiur.Compression.RunChain.ChainClosureToRootBN254.kzgCollision : ∀
      (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R))
      (ET : Vector UInt8 32 × List UInt8 × R → ℕ → BN254Fr)
      (E43 : RunChain.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr) → RunChain.Data3),
      𝒜 A →
        ℰT (RunChain.advTerminal P A) ET →
          ℰ43 (RunChain.adv43 P dec4 rep43 A ET) E43 → 𝒜K (RunChain.advKzg P dec4 rep43 A ET E43)
  IxCCAiur.Compression.RunChain.ChainClosureToRootBN254.blake3Collision : ∀
      (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R))
      (ET : Vector UInt8 32 × List UInt8 × R → ℕ → BN254Fr)
      (E43 : RunChain.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr) → RunChain.Data3)
      (E32 : RunChain.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr) → RunChain.WrapBytes)
      (E21 : (List UInt8 × List UInt8) × List UInt8 × Unit → RunChain.WrapBytes),
      𝒜 A →
        ℰT (RunChain.advTerminal P A) ET →
          ℰ43 (RunChain.adv43 P dec4 rep43 A ET) E43 →
            ℰ32 (RunChain.adv32 P dec4 rep43 rep32 A ET E43) E32 →
              ℰ21 (RunChain.adv21 P dec4 rep43 rep32 A ET E43 E32) E21 →
                𝒜B (RunChain.advBlake3 P dec4 rep43 rep32 A ET E43 E32 E21)
  IxCCAiur.Compression.RunChain.ChainClosureToRootBN254.fold : ∀
      (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R))
      (ET : Vector UInt8 32 × List UInt8 × R → ℕ → BN254Fr),
      𝒜 A → ℰT (RunChain.advTerminal P A) ET → 𝒜F (RunChain.advFold P dec4 A ET)
constructor:
  IxCCAiur.Compression.RunChain.ChainClosureToRootBN254.mk {Ω : Type} {S : Ix.Cert.Crypto.Setting Ω} {R : Type}
    {P : RunChain.ChainParamsBN254} {dec4 : (ℕ → BN254Fr) → RunChain.Data4}
    {rep43 :
      Ix.Cert.Crypto.Setting.SRS S →
        List UInt8 × List UInt8 × R → RunChain.Data4 → KzgWire.G1Point → Polynomial BN254Fr}
    {rep32 :
      Ix.Cert.Crypto.Setting.SRS S →
        List UInt8 × List UInt8 × R → RunChain.Data3 → KzgWire.G1Point → Polynomial BN254Fr}
    {𝒜 : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R) → Prop}
    {𝒜T : Ix.Cert.Crypto.Adversary S (Vector UInt8 32 × List UInt8 × R) → Prop}
    {ℰT :
      Ix.Cert.Crypto.Adversary S (Vector UInt8 32 × List UInt8 × R) →
        (Vector UInt8 32 × List UInt8 × R → ℕ → BN254Fr) → Prop}
    {𝒜43 : Ix.Cert.Crypto.Adversary S (RunChain.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr)) → Prop}
    {ℰ43 :
      Ix.Cert.Crypto.Adversary S (RunChain.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr)) →
        (RunChain.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr) → RunChain.Data3) → Prop}
    {𝒜32 : Ix.Cert.Crypto.Adversary S (RunChain.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr)) → Prop}
    {ℰ32 :
      Ix.Cert.Crypto.Adversary S (RunChain.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr)) →
        (RunChain.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr) → RunChain.WrapBytes) → Prop}
    {𝒜21 : Ix.Cert.Crypto.Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit) → Prop}
    {ℰ21 :
      Ix.Cert.Crypto.Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit) →
        ((List UInt8 × List UInt8) × List UInt8 × Unit → RunChain.WrapBytes) → Prop}
    {𝒜K : Ix.Cert.Crypto.Adversary S (KzgWire.ByteList × KzgWire.ByteList) → Prop}
    {𝒜B : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8) → Prop}
    {𝒜F : Ix.Cert.Crypto.Adversary S (Option RunChain.FoldQuery) → Prop}
    (terminal : ∀ (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R)), 𝒜 A → 𝒜T (RunChain.advTerminal P A))
    (stage43 :
      ∀ (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R))
        (ET : Vector UInt8 32 × List UInt8 × R → ℕ → BN254Fr),
        𝒜 A → ℰT (RunChain.advTerminal P A) ET → 𝒜43 (RunChain.adv43 P dec4 rep43 A ET))
    (stage32 :
      ∀ (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R))
        (ET : Vector UInt8 32 × List UInt8 × R → ℕ → BN254Fr)
        (E43 : RunChain.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr) → RunChain.Data3),
        𝒜 A →
          ℰT (RunChain.advTerminal P A) ET →
            ℰ43 (RunChain.adv43 P dec4 rep43 A ET) E43 → 𝒜32 (RunChain.adv32 P dec4 rep43 rep32 A ET E43))
    (stage21 :
      ∀ (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R))
        (ET : Vector UInt8 32 × List UInt8 × R → ℕ → BN254Fr)
        (E43 : RunChain.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr) → RunChain.Data3)
        (E32 : RunChain.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr) → RunChain.WrapBytes),
        𝒜 A →
          ℰT (RunChain.advTerminal P A) ET →
            ℰ43 (RunChain.adv43 P dec4 rep43 A ET) E43 →
              ℰ32 (RunChain.adv32 P dec4 rep43 rep32 A ET E43) E32 →
                𝒜21 (RunChain.adv21 P dec4 rep43 rep32 A ET E43 E32))
    (kzgCollision :
      ∀ (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R))
        (ET : Vector UInt8 32 × List UInt8 × R → ℕ → BN254Fr)
        (E43 : RunChain.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr) → RunChain.Data3),
        𝒜 A →
          ℰT (RunChain.advTerminal P A) ET →
            ℰ43 (RunChain.adv43 P dec4 rep43 A ET) E43 → 𝒜K (RunChain.advKzg P dec4 rep43 A ET E43))
    (blake3Collision :
      ∀ (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R))
        (ET : Vector UInt8 32 × List UInt8 × R → ℕ → BN254Fr)
        (E43 : RunChain.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr) → RunChain.Data3)
        (E32 : RunChain.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr) → RunChain.WrapBytes)
        (E21 : (List UInt8 × List UInt8) × List UInt8 × Unit → RunChain.WrapBytes),
        𝒜 A →
          ℰT (RunChain.advTerminal P A) ET →
            ℰ43 (RunChain.adv43 P dec4 rep43 A ET) E43 →
              ℰ32 (RunChain.adv32 P dec4 rep43 rep32 A ET E43) E32 →
                ℰ21 (RunChain.adv21 P dec4 rep43 rep32 A ET E43 E32) E21 →
                  𝒜B (RunChain.advBlake3 P dec4 rep43 rep32 A ET E43 E32 E21))
    (fold :
      ∀ (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R))
        (ET : Vector UInt8 32 × List UInt8 × R → ℕ → BN254Fr),
        𝒜 A → ℰT (RunChain.advTerminal P A) ET → 𝒜F (RunChain.advFold P dec4 A ET)) :
    RunChain.ChainClosureToRootBN254 P dec4 rep43 rep32 𝒜 𝒜T ℰT 𝒜43 ℰ43 𝒜32 ℰ32 𝒜21 ℰ21 𝒜K 𝒜B 𝒜F
-/
#guard_msgs in
#print IxCCAiur.Compression.RunChain.ChainClosureToRootBN254

/--
info: structure IxCCAiur.Compression.RunChain.Bls.ChainClosureToRootBLS12381 {Ω : Type} {S : Ix.Cert.Crypto.Setting Ω}
  {R : Type} (P : RunChain.Bls.ChainParamsBLS12381) (dec4 : (ℕ → BLS12381Fr) → RunChain.Bls.Data4)
  (rep43 :
    Ix.Cert.Crypto.Setting.SRS S →
      List UInt8 × List UInt8 × R → RunChain.Bls.Data4 → KzgWire.G1Point → Polynomial BLS12381Fr)
  (rep32 :
    Ix.Cert.Crypto.Setting.SRS S →
      List UInt8 × List UInt8 × R → RunChain.Bls.Data3 → KzgWire.G1Point → Polynomial BLS12381Fr)
  (𝒜 : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R) → Prop)
  (𝒜T : Ix.Cert.Crypto.Adversary S (Vector UInt8 32 × List UInt8 × R) → Prop)
  (ℰT :
    Ix.Cert.Crypto.Adversary S (Vector UInt8 32 × List UInt8 × R) →
      (Vector UInt8 32 × List UInt8 × R → ℕ → BLS12381Fr) → Prop)
  (𝒜43 :
    Ix.Cert.Crypto.Adversary S (RunChain.Bls.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr)) → Prop)
  (ℰ43 :
    Ix.Cert.Crypto.Adversary S (RunChain.Bls.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr)) →
      (RunChain.Bls.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr) → RunChain.Bls.Data3) → Prop)
  (𝒜32 :
    Ix.Cert.Crypto.Adversary S (RunChain.Bls.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr)) → Prop)
  (ℰ32 :
    Ix.Cert.Crypto.Adversary S (RunChain.Bls.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr)) →
      (RunChain.Bls.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr) → RunChain.Bls.WrapBytes) → Prop)
  (𝒜21 : Ix.Cert.Crypto.Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit) → Prop)
  (ℰ21 :
    Ix.Cert.Crypto.Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit) →
      ((List UInt8 × List UInt8) × List UInt8 × Unit → RunChain.Bls.WrapBytes) → Prop)
  (𝒜K : Ix.Cert.Crypto.Adversary S (KzgWire.ByteList × KzgWire.ByteList) → Prop)
  (𝒜B : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8) → Prop)
  (𝒜F : Ix.Cert.Crypto.Adversary S (Option RunChain.FoldQuery) → Prop) : Prop
number of parameters: 19
fields:
  IxCCAiur.Compression.RunChain.Bls.ChainClosureToRootBLS12381.terminal : ∀
      (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R)), 𝒜 A → 𝒜T (RunChain.Bls.advTerminal P A)
  IxCCAiur.Compression.RunChain.Bls.ChainClosureToRootBLS12381.stage43 : ∀
      (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R))
      (ET : Vector UInt8 32 × List UInt8 × R → ℕ → BLS12381Fr),
      𝒜 A → ℰT (RunChain.Bls.advTerminal P A) ET → 𝒜43 (RunChain.Bls.adv43 P dec4 rep43 A ET)
  IxCCAiur.Compression.RunChain.Bls.ChainClosureToRootBLS12381.stage32 : ∀
      (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R))
      (ET : Vector UInt8 32 × List UInt8 × R → ℕ → BLS12381Fr)
      (E43 : RunChain.Bls.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr) → RunChain.Bls.Data3),
      𝒜 A →
        ℰT (RunChain.Bls.advTerminal P A) ET →
          ℰ43 (RunChain.Bls.adv43 P dec4 rep43 A ET) E43 → 𝒜32 (RunChain.Bls.adv32 P dec4 rep43 rep32 A ET E43)
  IxCCAiur.Compression.RunChain.Bls.ChainClosureToRootBLS12381.stage21 : ∀
      (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R))
      (ET : Vector UInt8 32 × List UInt8 × R → ℕ → BLS12381Fr)
      (E43 : RunChain.Bls.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr) → RunChain.Bls.Data3)
      (E32 : RunChain.Bls.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr) → RunChain.Bls.WrapBytes),
      𝒜 A →
        ℰT (RunChain.Bls.advTerminal P A) ET →
          ℰ43 (RunChain.Bls.adv43 P dec4 rep43 A ET) E43 →
            ℰ32 (RunChain.Bls.adv32 P dec4 rep43 rep32 A ET E43) E32 →
              𝒜21 (RunChain.Bls.adv21 P dec4 rep43 rep32 A ET E43 E32)
  IxCCAiur.Compression.RunChain.Bls.ChainClosureToRootBLS12381.kzgCollision : ∀
      (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R))
      (ET : Vector UInt8 32 × List UInt8 × R → ℕ → BLS12381Fr)
      (E43 : RunChain.Bls.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr) → RunChain.Bls.Data3),
      𝒜 A →
        ℰT (RunChain.Bls.advTerminal P A) ET →
          ℰ43 (RunChain.Bls.adv43 P dec4 rep43 A ET) E43 → 𝒜K (RunChain.Bls.advKzg P dec4 rep43 A ET E43)
  IxCCAiur.Compression.RunChain.Bls.ChainClosureToRootBLS12381.blake3Collision : ∀
      (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R))
      (ET : Vector UInt8 32 × List UInt8 × R → ℕ → BLS12381Fr)
      (E43 : RunChain.Bls.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr) → RunChain.Bls.Data3)
      (E32 : RunChain.Bls.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr) → RunChain.Bls.WrapBytes)
      (E21 : (List UInt8 × List UInt8) × List UInt8 × Unit → RunChain.Bls.WrapBytes),
      𝒜 A →
        ℰT (RunChain.Bls.advTerminal P A) ET →
          ℰ43 (RunChain.Bls.adv43 P dec4 rep43 A ET) E43 →
            ℰ32 (RunChain.Bls.adv32 P dec4 rep43 rep32 A ET E43) E32 →
              ℰ21 (RunChain.Bls.adv21 P dec4 rep43 rep32 A ET E43 E32) E21 →
                𝒜B (RunChain.Bls.advBlake3 P dec4 rep43 rep32 A ET E43 E32 E21)
  IxCCAiur.Compression.RunChain.Bls.ChainClosureToRootBLS12381.fold : ∀
      (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R))
      (ET : Vector UInt8 32 × List UInt8 × R → ℕ → BLS12381Fr),
      𝒜 A → ℰT (RunChain.Bls.advTerminal P A) ET → 𝒜F (RunChain.Bls.advFold P dec4 A ET)
constructor:
  IxCCAiur.Compression.RunChain.Bls.ChainClosureToRootBLS12381.mk {Ω : Type} {S : Ix.Cert.Crypto.Setting Ω} {R : Type}
    {P : RunChain.Bls.ChainParamsBLS12381} {dec4 : (ℕ → BLS12381Fr) → RunChain.Bls.Data4}
    {rep43 :
      Ix.Cert.Crypto.Setting.SRS S →
        List UInt8 × List UInt8 × R → RunChain.Bls.Data4 → KzgWire.G1Point → Polynomial BLS12381Fr}
    {rep32 :
      Ix.Cert.Crypto.Setting.SRS S →
        List UInt8 × List UInt8 × R → RunChain.Bls.Data3 → KzgWire.G1Point → Polynomial BLS12381Fr}
    {𝒜 : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R) → Prop}
    {𝒜T : Ix.Cert.Crypto.Adversary S (Vector UInt8 32 × List UInt8 × R) → Prop}
    {ℰT :
      Ix.Cert.Crypto.Adversary S (Vector UInt8 32 × List UInt8 × R) →
        (Vector UInt8 32 × List UInt8 × R → ℕ → BLS12381Fr) → Prop}
    {𝒜43 :
      Ix.Cert.Crypto.Adversary S (RunChain.Bls.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr)) → Prop}
    {ℰ43 :
      Ix.Cert.Crypto.Adversary S (RunChain.Bls.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr)) →
        (RunChain.Bls.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr) → RunChain.Bls.Data3) → Prop}
    {𝒜32 :
      Ix.Cert.Crypto.Adversary S (RunChain.Bls.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr)) → Prop}
    {ℰ32 :
      Ix.Cert.Crypto.Adversary S (RunChain.Bls.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr)) →
        (RunChain.Bls.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr) → RunChain.Bls.WrapBytes) → Prop}
    {𝒜21 : Ix.Cert.Crypto.Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit) → Prop}
    {ℰ21 :
      Ix.Cert.Crypto.Adversary S ((List UInt8 × List UInt8) × List UInt8 × Unit) →
        ((List UInt8 × List UInt8) × List UInt8 × Unit → RunChain.Bls.WrapBytes) → Prop}
    {𝒜K : Ix.Cert.Crypto.Adversary S (KzgWire.ByteList × KzgWire.ByteList) → Prop}
    {𝒜B : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8) → Prop}
    {𝒜F : Ix.Cert.Crypto.Adversary S (Option RunChain.FoldQuery) → Prop}
    (terminal :
      ∀ (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R)), 𝒜 A → 𝒜T (RunChain.Bls.advTerminal P A))
    (stage43 :
      ∀ (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R))
        (ET : Vector UInt8 32 × List UInt8 × R → ℕ → BLS12381Fr),
        𝒜 A → ℰT (RunChain.Bls.advTerminal P A) ET → 𝒜43 (RunChain.Bls.adv43 P dec4 rep43 A ET))
    (stage32 :
      ∀ (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R))
        (ET : Vector UInt8 32 × List UInt8 × R → ℕ → BLS12381Fr)
        (E43 : RunChain.Bls.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr) → RunChain.Bls.Data3),
        𝒜 A →
          ℰT (RunChain.Bls.advTerminal P A) ET →
            ℰ43 (RunChain.Bls.adv43 P dec4 rep43 A ET) E43 → 𝒜32 (RunChain.Bls.adv32 P dec4 rep43 rep32 A ET E43))
    (stage21 :
      ∀ (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R))
        (ET : Vector UInt8 32 × List UInt8 × R → ℕ → BLS12381Fr)
        (E43 : RunChain.Bls.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr) → RunChain.Bls.Data3)
        (E32 : RunChain.Bls.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr) → RunChain.Bls.WrapBytes),
        𝒜 A →
          ℰT (RunChain.Bls.advTerminal P A) ET →
            ℰ43 (RunChain.Bls.adv43 P dec4 rep43 A ET) E43 →
              ℰ32 (RunChain.Bls.adv32 P dec4 rep43 rep32 A ET E43) E32 →
                𝒜21 (RunChain.Bls.adv21 P dec4 rep43 rep32 A ET E43 E32))
    (kzgCollision :
      ∀ (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R))
        (ET : Vector UInt8 32 × List UInt8 × R → ℕ → BLS12381Fr)
        (E43 : RunChain.Bls.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr) → RunChain.Bls.Data3),
        𝒜 A →
          ℰT (RunChain.Bls.advTerminal P A) ET →
            ℰ43 (RunChain.Bls.adv43 P dec4 rep43 A ET) E43 → 𝒜K (RunChain.Bls.advKzg P dec4 rep43 A ET E43))
    (blake3Collision :
      ∀ (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R))
        (ET : Vector UInt8 32 × List UInt8 × R → ℕ → BLS12381Fr)
        (E43 : RunChain.Bls.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr) → RunChain.Bls.Data3)
        (E32 : RunChain.Bls.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BLS12381Fr) → RunChain.Bls.WrapBytes)
        (E21 : (List UInt8 × List UInt8) × List UInt8 × Unit → RunChain.Bls.WrapBytes),
        𝒜 A →
          ℰT (RunChain.Bls.advTerminal P A) ET →
            ℰ43 (RunChain.Bls.adv43 P dec4 rep43 A ET) E43 →
              ℰ32 (RunChain.Bls.adv32 P dec4 rep43 rep32 A ET E43) E32 →
                ℰ21 (RunChain.Bls.adv21 P dec4 rep43 rep32 A ET E43 E32) E21 →
                  𝒜B (RunChain.Bls.advBlake3 P dec4 rep43 rep32 A ET E43 E32 E21))
    (fold :
      ∀ (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R))
        (ET : Vector UInt8 32 × List UInt8 × R → ℕ → BLS12381Fr),
        𝒜 A → ℰT (RunChain.Bls.advTerminal P A) ET → 𝒜F (RunChain.Bls.advFold P dec4 A ET)) :
    RunChain.Bls.ChainClosureToRootBLS12381 P dec4 rep43 rep32 𝒜 𝒜T ℰT 𝒜43 ℰ43 𝒜32 ℰ32 𝒜21 ℰ21 𝒜K 𝒜B 𝒜F
-/
#guard_msgs in
#print IxCCAiur.Compression.RunChain.Bls.ChainClosureToRootBLS12381

/-! ## Knowledge soundness with extractor classes

Signature locks for the extractor-class form of the crossings, the stage arguments with their
witnesses, the decoder bridge, the children relation and the closure counterexample. -/

/--
info: def Ix.Cert.Crypto.KnowledgeSoundWith : {Ω : Type} →
  [Fintype Ω] →
    (K : Ix.Cert.Crypto.KsSpec Ω) →
      (Ix.Cert.Crypto.KsSpec.Adv K → Prop) → Ix.Cert.Crypto.KsSpec.ExtClass K → ℝ → Prop :=
fun {Ω : Type} [Fintype Ω] (K : Ix.Cert.Crypto.KsSpec Ω) (𝒜 : Ix.Cert.Crypto.KsSpec.Adv K → Prop)
    (ℰ : Ix.Cert.Crypto.KsSpec.ExtClass K) (ε : ℝ) =>
  ∀ (A : Ix.Cert.Crypto.KsSpec.Adv K),
    𝒜 A →
      Ix.Cert.Crypto.KsSpec.Algebraic K A →
        ∃ (E : Ix.Cert.Crypto.KsSpec.Ext K), ℰ A E ∧ Ix.Cert.Crypto.prob (Ix.Cert.Crypto.KsSpec.FailEvent K A E) ≤ ε
-/
#guard_msgs in
#print Ix.Cert.Crypto.KnowledgeSoundWith

/--
info: def IxCCAiur.Compression.TerminalChain.PlonkBsb22KnowledgeSoundWith : {Ω : Type} →
  [Fintype Ω] →
    {sha256 : List UInt8 → List UInt8} →
      (key : AiurScsTerminalKey sha256) →
        (arg : TerminalArgument Ω) →
          (Ix.Cert.Crypto.KsSpec.Adv (terminalKsSpec key arg) → Prop) →
            Ix.Cert.Crypto.KsSpec.ExtClass (terminalKsSpec key arg) → ℝ → Prop :=
fun {Ω : Type} [Fintype Ω] {sha256 : List UInt8 → List UInt8} (key : AiurScsTerminalKey sha256)
    (arg : TerminalArgument Ω) (𝒜 : Ix.Cert.Crypto.KsSpec.Adv (terminalKsSpec key arg) → Prop)
    (ℰ : Ix.Cert.Crypto.KsSpec.ExtClass (terminalKsSpec key arg)) (ε : ℝ) =>
  Ix.Cert.Crypto.KnowledgeSoundWith (terminalKsSpec key arg) 𝒜 ℰ ε
-/
#guard_msgs in
#print IxCCAiur.Compression.TerminalChain.PlonkBsb22KnowledgeSoundWith

/--
info: def IxCCAiur.Compression.TerminalChain.TerminalToStage4DecBN254 : {sha256 : List UInt8 → List UInt8} →
  AiurScsTerminalKey sha256 →
    (bp : BilinearPairing) →
      KzgPairingSpec.BN254G1Model bp →
        BilinearPairing.G2 bp × BilinearPairing.G2 bp →
          KzgPackedPure.FinalConfig →
            (List BN254Fr → BN254Fr) →
              ((ℕ → BN254Fr) → KzgWire.PackedKey × List UInt8 × List UInt8 × List UInt8) → Prop :=
fun {sha256 : List UInt8 → List UInt8} (key : AiurScsTerminalKey sha256) (bp : BilinearPairing)
    (M : KzgPairingSpec.BN254G1Model bp) (anchors : BilinearPairing.G2 bp × BilinearPairing.G2 bp)
    (finalCfg : KzgPackedPure.FinalConfig) (H : List BN254Fr → BN254Fr)
    (dec4 : (ℕ → BN254Fr) → KzgWire.PackedKey × List UInt8 × List UInt8 × List UInt8) =>
  ∀ (S : Vector UInt8 32) (w : ℕ → BN254Fr),
    Aiur.Plonk.Scs.Satisfied (AiurScsTerminalSpec.scs (AiurScsTerminalKey.spec key)) w (terminalPublics S) H →
      ∃ (s₄ :
        IxccKzgFinalStageBN254 bp M anchors finalCfg (Prod.fst (terminalPublicLimbs S))
          (Prod.snd (terminalPublicLimbs S))),
        IxccKzgFinalStageBN254.key s₄ = Prod.fst (dec4 w) ∧
          KzgPackedPure.FinalVerifyResult.ok
                (KzgPackedPure.verifyAccumulatorV1 KzgWire.bn254CurveParams finalCfg (IxccKzgFinalStageBN254.key s₄)
                  (Prod.fst (terminalPublicLimbs S)) (Prod.snd (terminalPublicLimbs S))
                  (KzgPairingSpec.uint8ListToByteList (Prod.fst (Prod.snd (dec4 w))))
                  (KzgPairingSpec.uint8ListToByteList (Prod.fst (Prod.snd (Prod.snd (dec4 w)))))
                  (KzgPairingSpec.uint8ListToByteList (Prod.snd (Prod.snd (Prod.snd (dec4 w)))))) =
              1 ∧
            bn254DeferredVal bp anchors
                (KzgPairingSpec.G1GroupModel.toG (KzgPairingSpec.BN254G1Model.toG1GroupModel M)
                    (KzgPackedPure.FinalVerifyResult.a
                      (KzgPackedPure.verifyAccumulatorV1 KzgWire.bn254CurveParams finalCfg
                        (IxccKzgFinalStageBN254.key s₄) (Prod.fst (terminalPublicLimbs S))
                        (Prod.snd (terminalPublicLimbs S))
                        (KzgPairingSpec.uint8ListToByteList (Prod.fst (Prod.snd (dec4 w))))
                        (KzgPairingSpec.uint8ListToByteList (Prod.fst (Prod.snd (Prod.snd (dec4 w)))))
                        (KzgPairingSpec.uint8ListToByteList (Prod.snd (Prod.snd (Prod.snd (dec4 w))))))),
                  KzgPairingSpec.G1GroupModel.toG (KzgPairingSpec.BN254G1Model.toG1GroupModel M)
                    (KzgPackedPure.FinalVerifyResult.b
                      (KzgPackedPure.verifyAccumulatorV1 KzgWire.bn254CurveParams finalCfg
                        (IxccKzgFinalStageBN254.key s₄) (Prod.fst (terminalPublicLimbs S))
                        (Prod.snd (terminalPublicLimbs S))
                        (KzgPairingSpec.uint8ListToByteList (Prod.fst (Prod.snd (dec4 w))))
                        (KzgPairingSpec.uint8ListToByteList (Prod.fst (Prod.snd (Prod.snd (dec4 w)))))
                        (KzgPairingSpec.uint8ListToByteList (Prod.snd (Prod.snd (Prod.snd (dec4 w)))))))) =
              1
-/
#guard_msgs in
#print IxCCAiur.Compression.TerminalChain.TerminalToStage4DecBN254

/--
info: def IxCCAiur.Compression.RunChain.Bls.TerminalToStage4DecBLS12381 : {sha256 : List UInt8 → List UInt8} →
  RunChain.Bls.AiurScsTerminalKeyBls sha256 →
    (bp : Bls12381BilinearPairing) →
      KzgPairingSpec.BLS12381G1Model bp →
        Bls12381BilinearPairing.G2 bp × Bls12381BilinearPairing.G2 bp →
          KzgPackedPure.FinalConfig →
            (List BLS12381Fr → BLS12381Fr) →
              ((ℕ → BLS12381Fr) → KzgWire.PackedKey × List UInt8 × List UInt8 × List UInt8) → Prop :=
fun {sha256 : List UInt8 → List UInt8} (key : RunChain.Bls.AiurScsTerminalKeyBls sha256) (bp : Bls12381BilinearPairing)
    (M : KzgPairingSpec.BLS12381G1Model bp) (anchors : Bls12381BilinearPairing.G2 bp × Bls12381BilinearPairing.G2 bp)
    (finalCfg : KzgPackedPure.FinalConfig) (H : List BLS12381Fr → BLS12381Fr)
    (dec4 : (ℕ → BLS12381Fr) → KzgWire.PackedKey × List UInt8 × List UInt8 × List UInt8) =>
  ∀ (S : Vector UInt8 32) (w : ℕ → BLS12381Fr),
    Aiur.Plonk.Scs.Satisfied (RunChain.Bls.AiurScsTerminalKeyBls.scs key) w (RunChain.Bls.terminalPublicsBls S) H →
      ∃ (s₄ :
        IxccKzgFinalStageBLS12381 bp M anchors finalCfg (Prod.fst (terminalPublicLimbs S))
          (Prod.snd (terminalPublicLimbs S))),
        IxccKzgFinalStageBLS12381.key s₄ = Prod.fst (dec4 w) ∧
          KzgPackedPure.FinalVerifyResult.ok
                (KzgPackedPure.verifyAccumulatorV1 KzgWire.bls12381CurveParams finalCfg
                  (IxccKzgFinalStageBLS12381.key s₄) (Prod.fst (terminalPublicLimbs S))
                  (Prod.snd (terminalPublicLimbs S)) (KzgPairingSpec.uint8ListToByteList (Prod.fst (Prod.snd (dec4 w))))
                  (KzgPairingSpec.uint8ListToByteList (Prod.fst (Prod.snd (Prod.snd (dec4 w)))))
                  (KzgPairingSpec.uint8ListToByteList (Prod.snd (Prod.snd (Prod.snd (dec4 w)))))) =
              1 ∧
            bls12381DeferredVal bp anchors
                (KzgPairingSpec.G1GroupModel.toG (KzgPairingSpec.BLS12381G1Model.toG1GroupModel M)
                    (KzgPackedPure.FinalVerifyResult.a
                      (KzgPackedPure.verifyAccumulatorV1 KzgWire.bls12381CurveParams finalCfg
                        (IxccKzgFinalStageBLS12381.key s₄) (Prod.fst (terminalPublicLimbs S))
                        (Prod.snd (terminalPublicLimbs S))
                        (KzgPairingSpec.uint8ListToByteList (Prod.fst (Prod.snd (dec4 w))))
                        (KzgPairingSpec.uint8ListToByteList (Prod.fst (Prod.snd (Prod.snd (dec4 w)))))
                        (KzgPairingSpec.uint8ListToByteList (Prod.snd (Prod.snd (Prod.snd (dec4 w))))))),
                  KzgPairingSpec.G1GroupModel.toG (KzgPairingSpec.BLS12381G1Model.toG1GroupModel M)
                    (KzgPackedPure.FinalVerifyResult.b
                      (KzgPackedPure.verifyAccumulatorV1 KzgWire.bls12381CurveParams finalCfg
                        (IxccKzgFinalStageBLS12381.key s₄) (Prod.fst (terminalPublicLimbs S))
                        (Prod.snd (terminalPublicLimbs S))
                        (KzgPairingSpec.uint8ListToByteList (Prod.fst (Prod.snd (dec4 w))))
                        (KzgPairingSpec.uint8ListToByteList (Prod.fst (Prod.snd (Prod.snd (dec4 w)))))
                        (KzgPairingSpec.uint8ListToByteList (Prod.snd (Prod.snd (Prod.snd (dec4 w)))))))) =
              1
-/
#guard_msgs in
#print IxCCAiur.Compression.RunChain.Bls.TerminalToStage4DecBLS12381

/--
info: def IxCCAiur.Compression.RunChain.ks43BN254 : {Ω : Type} →
  (S : Ix.Cert.Crypto.Setting Ω) →
    (P : RunChain.ChainParamsBN254) →
      (Ix.Cert.Crypto.Setting.SRS S →
          BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P) × BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P)) →
        BilinearPairing.G1 (RunChain.ChainParamsBN254.bp P) → (Ω → BN254Fr) → Ix.Cert.Crypto.KsSpec Ω :=
fun {Ω : Type} (S : Ix.Cert.Crypto.Setting Ω) (P : RunChain.ChainParamsBN254)
    (anch :
      Ix.Cert.Crypto.Setting.SRS S →
        BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P) × BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P))
    (g : BilinearPairing.G1 (RunChain.ChainParamsBN254.bp P)) (τOf : Ω → BN254Fr) =>
  { setting := S, Stmt := RunChain.Stmt43, Proof := List UInt8, Rep := KzgWire.G1Point → Polynomial BN254Fr,
    Wit := RunChain.Data3,
    verify := fun (ω : Ω) (x : RunChain.Stmt43) (p : List UInt8) =>
      RunChain.Accept43BN254 P (anch (Ix.Cert.Crypto.Setting.srs S ω)) x p,
    repValid := fun (ω : Ω) (o : RunChain.Stmt43 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr)) =>
      ∀ (Q : KzgWire.G1Point), ShplonkAgm.AgmRep (RunChain.ChainParamsBN254.M P) g (τOf ω) Q (Prod.snd (Prod.snd o) Q),
    rel := fun (x : Ω) (x_1 : RunChain.Stmt43) (w : RunChain.Data3) => RunChain.Rel43BN254 P x_1 w }
-/
#guard_msgs in
#print IxCCAiur.Compression.RunChain.ks43BN254

/--
info: def IxCCAiur.Compression.RunChain.Rel43BN254 : RunChain.ChainParamsBN254 → RunChain.Stmt43 → RunChain.Data3 → Prop :=
fun (P : RunChain.ChainParamsBN254) (x : RunChain.Stmt43) (w : RunChain.Data3) =>
  (∃ (s₃ : RunChain.Stage3Wit P (Prod.fst x)),
      IxccKzgStepV1StageBN254.key s₃ = Prod.fst w ∧
        IxccKzgStepV1StageBN254.keyDig s₃ = Prod.fst (Prod.snd w) ∧
          IxccKzgStepV1StageBN254.stage s₃ = Prod.fst (Prod.snd (Prod.snd w))) ∧
    RunChain.Carry43BN254 P (Prod.fst x) (Prod.snd (Prod.snd (Prod.snd x))) w
-/
#guard_msgs in
#print IxCCAiur.Compression.RunChain.Rel43BN254

/--
info: def IxCCAiur.Compression.RunChain.ks32BN254 : {Ω : Type} →
  (S : Ix.Cert.Crypto.Setting Ω) →
    (P : RunChain.ChainParamsBN254) →
      (Ix.Cert.Crypto.Setting.SRS S →
          BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P) × BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P)) →
        BilinearPairing.G1 (RunChain.ChainParamsBN254.bp P) → (Ω → BN254Fr) → Ix.Cert.Crypto.KsSpec Ω :=
fun {Ω : Type} (S : Ix.Cert.Crypto.Setting Ω) (P : RunChain.ChainParamsBN254)
    (anch :
      Ix.Cert.Crypto.Setting.SRS S →
        BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P) × BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P))
    (g : BilinearPairing.G1 (RunChain.ChainParamsBN254.bp P)) (τOf : Ω → BN254Fr) =>
  { setting := S, Stmt := RunChain.Stmt32, Proof := List UInt8, Rep := KzgWire.G1Point → Polynomial BN254Fr,
    Wit := RunChain.WrapBytes,
    verify := fun (ω : Ω) (x : RunChain.Stmt32) (p : List UInt8) =>
      RunChain.Accept32BN254 P (anch (Ix.Cert.Crypto.Setting.srs S ω)) x p,
    repValid := fun (ω : Ω) (o : RunChain.Stmt32 × List UInt8 × (KzgWire.G1Point → Polynomial BN254Fr)) =>
      ∀ (Q : KzgWire.G1Point), ShplonkAgm.AgmRep (RunChain.ChainParamsBN254.M P) g (τOf ω) Q (Prod.snd (Prod.snd o) Q),
    rel := fun (x : Ω) (x_1 : RunChain.Stmt32) (w : RunChain.WrapBytes) => RunChain.Rel32BN254 P x_1 w }
-/
#guard_msgs in
#print IxCCAiur.Compression.RunChain.ks32BN254

/--
info: def IxCCAiur.Compression.RunChain.Rel32BN254 : RunChain.ChainParamsBN254 →
  RunChain.Stmt32 → RunChain.WrapBytes → Prop :=
fun (P : RunChain.ChainParamsBN254) (x : RunChain.Stmt32) (w : RunChain.WrapBytes) =>
  Nonempty
      (IxccCompressWrapStageOfWords Aiur.Library.Field.BN254.F (RunChain.ChainParamsBN254.glWords P (Prod.fst x))) ∧
    CompressWrapSpec.CompressWrapAccepted 0 0 0 0 0 0 0 0
        (List.getD (RunChain.ChainParamsBN254.glWords P (Prod.fst x)) 0 0)
        (List.getD (RunChain.ChainParamsBN254.glWords P (Prod.fst x)) 1 0)
        (List.getD (RunChain.ChainParamsBN254.glWords P (Prod.fst x)) 2 0)
        (List.getD (RunChain.ChainParamsBN254.glWords P (Prod.fst x)) 3 0)
        (List.getD (RunChain.ChainParamsBN254.glWords P (Prod.fst x)) 4 0)
        (List.getD (RunChain.ChainParamsBN254.glWords P (Prod.fst x)) 5 0)
        (List.getD (RunChain.ChainParamsBN254.glWords P (Prod.fst x)) 6 0)
        (List.getD (RunChain.ChainParamsBN254.glWords P (Prod.fst x)) 7 0) (CompressWrapSpec.ofUInt8List (Prod.fst w))
        (CompressWrapSpec.ofUInt8List (Prod.fst (Prod.snd w))) (CompressWrapSpec.ofUInt8List (Prod.snd (Prod.snd w))) ∧
      RunChain.ChainParamsBN254.glWords P (Prod.fst x) =
        rootStatementWords (Blake3.Pure.digest (Prod.fst w)) (Prod.fst (Prod.snd w))
-/
#guard_msgs in
#print IxCCAiur.Compression.RunChain.Rel32BN254

/--
info: def IxCCAiur.Compression.RunChain.ks21 : {Ω : Type} →
  Ix.Cert.Crypto.Setting Ω → RunChain.ChainParamsBN254 → Ix.Cert.Crypto.KsSpec Ω :=
fun {Ω : Type} (S : Ix.Cert.Crypto.Setting Ω) (P : RunChain.ChainParamsBN254) =>
  { setting := S, Stmt := List UInt8 × List UInt8, Proof := List UInt8, Rep := Unit, Wit := RunChain.WrapBytes,
    verify := fun (x : Ω) (x_1 : List UInt8 × List UInt8) (p : List UInt8) => RunChain.Accept21 P x_1 p,
    repValid := fun (x : Ω) (x_1 : (List UInt8 × List UInt8) × List UInt8 × Unit) => True,
    rel := fun (x : Ω) (x_1 : List UInt8 × List UInt8) (w : RunChain.WrapBytes) => RunChain.Rel21 P x_1 w }
-/
#guard_msgs in
#print IxCCAiur.Compression.RunChain.ks21

/--
info: def IxCCAiur.Compression.RunChain.Rel21 : RunChain.ChainParamsBN254 →
  List UInt8 × List UInt8 → RunChain.WrapBytes → Prop :=
fun (P : RunChain.ChainParamsBN254) (x : List UInt8 × List UInt8) (w : RunChain.WrapBytes) =>
  Nonempty
      (IxccCompressWrapStageOfWords IxCC.AiurBackend.CompressionIntrinsicsProof.GLF
        (RunChain.ChainParamsBN254.rootWords P (Prod.fst x))) ∧
    CompressWrapSpec.CompressWrapAccepted 0 0 0 0 0 0 0 0
        (List.getD (RunChain.ChainParamsBN254.rootWords P (Prod.fst x)) 0 0)
        (List.getD (RunChain.ChainParamsBN254.rootWords P (Prod.fst x)) 1 0)
        (List.getD (RunChain.ChainParamsBN254.rootWords P (Prod.fst x)) 2 0)
        (List.getD (RunChain.ChainParamsBN254.rootWords P (Prod.fst x)) 3 0)
        (List.getD (RunChain.ChainParamsBN254.rootWords P (Prod.fst x)) 4 0)
        (List.getD (RunChain.ChainParamsBN254.rootWords P (Prod.fst x)) 5 0)
        (List.getD (RunChain.ChainParamsBN254.rootWords P (Prod.fst x)) 6 0)
        (List.getD (RunChain.ChainParamsBN254.rootWords P (Prod.fst x)) 7 0) (CompressWrapSpec.ofUInt8List (Prod.fst w))
        (CompressWrapSpec.ofUInt8List (Prod.fst (Prod.snd w))) (CompressWrapSpec.ofUInt8List (Prod.snd (Prod.snd w))) ∧
      RunChain.ChainParamsBN254.rootWords P (Prod.fst x) =
        rootStatementWords (Blake3.Pure.digest (Prod.fst w)) (Prod.fst (Prod.snd w))
-/
#guard_msgs in
#print IxCCAiur.Compression.RunChain.Rel21

/--
info: def IxCCAiur.Compression.RunChain.ChildAcceptedInCircuit : StarkWire.Digest32Words →
  StarkWire.Digest32Words → Ix.Cert.Aggr.Recursion.ByteNode → Prop :=
fun (dV dA : StarkWire.Digest32Words) (n : Ix.Cert.Aggr.Recursion.ByteNode) =>
  ∃ (kind : ℕ),
    RecursionEntryPure.aggrVerifyChildBytes kind dV dA
        (CompressWrapSpec.ofUInt8List (Array.toList (ByteArray.data (Prod.fst n))))
        (CompressWrapSpec.ofUInt8List (Array.toList (ByteArray.data (Prod.fst (Prod.snd n)))))
        (CompressWrapSpec.ofUInt8List (Array.toList (ByteArray.data (Prod.snd (Prod.snd n))))) =
      1
-/
#guard_msgs in
#print IxCCAiur.Compression.RunChain.ChildAcceptedInCircuit

/--
info: def IxCCAiur.Compression.RunChain.childKeyClaims : {sem :
    Aggr.AggrSemantics Address Address Ix.DynamicLink.EvalAssumption Address Ix.Cert.MultiStark.K
      Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry} →
  {batchClaim :
      ℕ →
        Aggr.ValidatorMode Address →
          (Address → Prop) → (Address → Prop) → (Address → Prop) → (Ix.DynamicLink.EvalAssumption → Prop) → Prop} →
    {rootStmt :
        Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address Ix.Cert.MultiStark.K
          Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry} →
      Ix.Cert.Aggr.AcceptedAggrTree sem batchClaim rootStmt → List (ByteArray × ByteArray) :=
fun
    {sem :
      Aggr.AggrSemantics Address Address Ix.DynamicLink.EvalAssumption Address Ix.Cert.MultiStark.K
        Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim :
      ℕ →
        Aggr.ValidatorMode Address →
          (Address → Prop) → (Address → Prop) → (Address → Prop) → (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {rootStmt :
      Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address Ix.Cert.MultiStark.K
        Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry}
    (t : Ix.Cert.Aggr.AcceptedAggrTree sem batchClaim rootStmt) =>
  List.map
    (fun (vp : Ix.Cert.Aggr.VerifiedChildProof) =>
      (Ix.Cert.Aggr.VerifiedChildProof.vkBytes vp, Ix.Cert.Aggr.VerifiedChildProof.claimsBytes vp))
    (Ix.Cert.Aggr.AcceptedAggrTree.childProofs t)
-/
#guard_msgs in
#print IxCCAiur.Compression.RunChain.childKeyClaims

/--
info: def IxCCAiur.Compression.RunChain.ClaimsBindingPinned : (List UInt8 →
    Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address Ix.Cert.MultiStark.K
        Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry →
      Prop) →
  Prop :=
fun
    (bind :
      List UInt8 →
        Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address Ix.Cert.MultiStark.K
            Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry →
          Prop) =>
  (∀ (c : List UInt8)
      (s s' :
        Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address Ix.Cert.MultiStark.K
          Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry),
      bind c s → bind c s' → s = s') ∧
    ∀ (c c' : List UInt8)
      (s :
        Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address Ix.Cert.MultiStark.K
          Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry),
      bind c s → bind c' s → c = c'
-/
#guard_msgs in
#print IxCCAiur.Compression.RunChain.ClaimsBindingPinned

/--
info: def IxCCAiur.Compression.RunChain.RootChildrenOf : Aggr.AggrSemantics Address Address Ix.DynamicLink.EvalAssumption
    Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry →
  (ℕ →
      Aggr.ValidatorMode Address →
        (Address → Prop) → (Address → Prop) → (Address → Prop) → (Ix.DynamicLink.EvalAssumption → Prop) → Prop) →
    (List UInt8 →
        Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address Ix.Cert.MultiStark.K
            Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry →
          Prop) →
      StarkWire.Digest32Words → StarkWire.Digest32Words → List UInt8 → List Ix.Cert.Aggr.Recursion.ByteNode → Prop :=
fun
    (sem :
      Aggr.AggrSemantics Address Address Ix.DynamicLink.EvalAssumption Address Ix.Cert.MultiStark.K
        Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry)
    (batchClaim :
      ℕ →
        Aggr.ValidatorMode Address →
          (Address → Prop) → (Address → Prop) → (Address → Prop) → (Ix.DynamicLink.EvalAssumption → Prop) → Prop)
    (bind :
      List UInt8 →
        Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address Ix.Cert.MultiStark.K
            Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry →
          Prop)
    (dV dA : StarkWire.Digest32Words) (c : List UInt8) (cs : List Ix.Cert.Aggr.Recursion.ByteNode) =>
  (∃ (rootStmt :
      Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address Ix.Cert.MultiStark.K
        Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry),
      bind c rootStmt) ∧
    ∀
      (rootStmt :
        Aggr.AggrNodeStmt Address Address Ix.DynamicLink.EvalAssumption Address Ix.Cert.MultiStark.K
          Ix.DynamicLink.DynamicLinkStatement Ix.DynamicLink.LinkedCircuitEntry),
      bind c rootStmt →
        ∃ (t : Ix.Cert.Aggr.AcceptedAggrTree sem batchClaim rootStmt),
          List.map (fun (n : Ix.Cert.Aggr.Recursion.ByteNode) => (Prod.fst n, Prod.fst (Prod.snd n))) cs =
              RunChain.childKeyClaims t ∧
            ∀ n ∈ cs, RunChain.ChildAcceptedInCircuit dV dA n
-/
#guard_msgs in
#print IxCCAiur.Compression.RunChain.RootChildrenOf

/--
info: @ChainModels.not_closure_all_extractors_43_bn254 : ∀ {Ω : Type} [inst : Fintype Ω] [Nonempty Ω]
  {S : Ix.Cert.Crypto.Setting Ω} {R : Type} (P : RunChain.ChainParamsBN254)
  (anch :
    Ix.Cert.Crypto.Setting.SRS S →
      BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P) × BilinearPairing.G2 (RunChain.ChainParamsBN254.bp P))
  (g : BilinearPairing.G1 (RunChain.ChainParamsBN254.bp P)) (τOf : Ω → BN254Fr) (dec4 : (ℕ → BN254Fr) → RunChain.Data4)
  (rep43 :
    Ix.Cert.Crypto.Setting.SRS S → List UInt8 × List UInt8 × R → RunChain.Data4 → KzgWire.G1Point → Polynomial BN254Fr)
  (𝒜 : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R) → Prop)
  (𝒜43 : RunChain.StageClass (RunChain.ks43BN254 S P anch g τOf))
  (ℰ43 : Ix.Cert.Crypto.KsSpec.ExtClass (RunChain.ks43BN254 S P anch g τOf)) {ε : ℝ},
  ε < 1 →
    (∀ (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R))
        (ET : Vector UInt8 32 × List UInt8 × R → ℕ → BN254Fr), 𝒜 A → 𝒜43 (RunChain.adv43 P dec4 rep43 A ET)) →
      RunChain.Stage43KnowledgeSoundBN254 S P anch g τOf 𝒜43 ℰ43 ε →
        ∀ (A : Ix.Cert.Crypto.Adversary S (List UInt8 × List UInt8 × R)),
          𝒜 A →
            ∀ (w₀ : ℕ → BN254Fr),
              (∀ (ω : Ω),
                  RunChain.Accept43BN254 P (anch (Ix.Cert.Crypto.Setting.srs S ω))
                    (RunChain.stmt43Of (Prod.fst (Ix.Cert.Crypto.Adversary.output A ω)) (dec4 w₀))
                    (Prod.snd (Prod.snd (Prod.snd (dec4 w₀))))) →
                (∀ (ω : Ω) (w : RunChain.Data3),
                    ¬RunChain.Rel43BN254 P
                        (RunChain.stmt43Of (Prod.fst (Ix.Cert.Crypto.Adversary.output A ω)) (dec4 w₀)) w) →
                  (∀ (ω : Ω) (Q : KzgWire.G1Point),
                      ShplonkAgm.AgmRep (RunChain.ChainParamsBN254.M P) g (τOf ω) Q
                        (rep43 (Ix.Cert.Crypto.Setting.srs S ω) (Ix.Cert.Crypto.Adversary.output A ω) (dec4 w₀) Q)) →
                    False
-/
#guard_msgs in
#check @IxCCAiur.Compression.ChainModels.not_closure_all_extractors_43_bn254

end IxCCAiur.Compression.ChainAudit
