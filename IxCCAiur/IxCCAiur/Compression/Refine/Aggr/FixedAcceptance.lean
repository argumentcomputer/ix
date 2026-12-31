import IxCCAiur.Compression.Refine.Aggr.FixedExecution

/-! # Byte and public-output agreement for the observed fixed batch -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Refine.Aggr.FixedVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open StarkWire CompressWrapPure AggregatePure WireBridge WireBridge.FixedChild Refine.Lenient
open Refine.EndToEnd.CompiledIxVMFixedGate (checkClaim)
open Refine.EndToEnd.CompiledIxVMFixedLeaf (public_claim preamble)
open Ix.Cert.IxVMBridge (Digest8 ClaimsFor8 claimFp8 batchClaimsFp)
open IxCC.AiurBackend.CompiledSourceLink (digest32OfDigest8)
open Cryptix.CertiFRI.P3.ByteLinkPinned (pinnedBatchOf)

theorem acceptance {s : Source F} {kb cb : ByteArray} {tbl : FlatIxvmTables}
    {B : BatchProof} {cs : List (Call F)} {h t : Heap F}
    (checks : FixedExecution.programChecks s kb tbl = true) (valid : checkKey kb = true)
    (table : tableFor kb = some tbl) (klen : kb.size < 2 ^ 40)
    (read : FixedBatch.ReadFacts cb B) (facts : FixedBatch.TableFacts tbl B)
    (bound : FieldArgsBounded cs callBound) (steps : FixedBatch.Steps s B h t cs)
    (row : rowBudgetOk (sys kb) B.headers = 1) (samples : SampleBound 64 cs)
    (leaf : FixedShardLoop.Leaf s kb B cs) :
    (FixedBatch.encoded B).size = ProofDes.szBatch 1 B ∧
    (ProofDes.szBatch 1 B < 2 ^ 40 → accepts kb cb (FixedBatch.encoded B) = true) := by
  have calls := FixedExecution.calls checks valid table read facts bound samples leaf
  have evaluated := FixedBatch.calculations steps { calls with budget := fun _ _ _ => row }
  simp only [FixedExecution.programChecks, Bool.and_eq_true, beq_iff_eq] at checks
  have hk := checks.1.1.1
  obtain ⟨canonical, parsed⟩ := FixedBatch.canonical valid hk read evaluated
  have size := FixedBatch.canonical_size canonical
  refine ⟨size, fun small => ?_⟩
  simp only [accepts, table]
  refine checkEntry_iff.mpr ⟨FixedBatch.run valid hk read evaluated klen (by rwa [size]), ?_⟩
  have eq : proof (FixedBatch.encoded B) = B := by
    unfold proof
    rw [parsed]
  rw [eq]
  exact ⟨facts.rows, facts.widths, facts.count⟩

/-- The digest returned to the parent belongs to the public claim
in the native decoder and to the same proof's pinned preamble. -/
theorem output {kb cb : ByteArray} {B : BatchProof} {idx : Nat} {c : U64List}
    {out : SourceValue F}
    (read : FixedBatch.ReadFacts cb B) (claim : checkClaim idx cb = true)
    (same : CompressWrapPure.batchClaims B.headers = .cons c .nil)
    (eq : out = wordsV (aggrClaimDigest c 2))
    (accepted : accepts kb cb (FixedBatch.encoded B) = true) :
    ∃ d : Digest8, ClaimsFor8 idx d cb ∧ out = wordsV (digest32OfDigest8 d) ∧
      batchClaimsFp (pinnedBatchOf (FixedBatch.encoded B)).batch.preamble = [claimFp8 idx d] := by
  have run := run_of_accepts accepted
  simp only [checkClaim, Bool.and_eq_true, beq_iff_eq] at claim
  obtain ⟨d, hc, hd⟩ := public_claim run claim.1 claim.2
  refine ⟨d, hc, ?_, preamble run hc⟩
  have rows := (CompressWrapSpec.assertSameClaims_eq_one_iff _ _).mp read.same
  rw [hd, ← rows, same]
  exact eq

/-- info: 'Refine.Aggr.FixedVerifier.output' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms output

end Refine.Aggr.FixedVerifier
