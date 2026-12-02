import IxCCAiur.Compression.RunChainBls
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

end IxCCAiur.Compression.ChainAudit
