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
open Ix.Cert.MultiStark (Fp baseToFp)
open Ix.Cert.IxVMBridge (Digest8 ClaimsFor8 claimFp8 batchClaimsFp batchClaimsFp_eq)
open IxCC.AiurBackend.CompiledSourceLink (digest32OfDigest8)
open Cryptix.CertiFRI.P3 (Goldilocks)
open Cryptix.CertiFRI.P3.Wire (decodeClaims)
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

private theorem only_claim_eq {cs : U64ListList} (h : (aggrOnlyClaim cs).ok = 1) :
    cs = .cons (aggrOnlyClaim cs).claim .nil := by
  rcases cs with _ | ⟨c, _ | ⟨d, rest⟩⟩
  · contradiction
  · rfl
  · contradiction

private def fieldWords (c : U64List) (n : Nat) : List Fp :=
  List.ofFn fun i : Fin n => (aggrClaimField c i.val : Fp)

private theorem fieldWords_rel {c : U64List} {xs : List Goldilocks} (h : U64ListRel c xs) :
    xs.map baseToFp = fieldWords c (u64ListLen c) := by
  induction c generalizing xs with
  | nil => cases xs with
    | nil => simp [fieldWords, u64ListLen]
    | cons => contradiction
  | cons x c ih =>
    cases xs with
    | nil => contradiction
    | cons a xs =>
      rw [List.map_cons, ih h.2]
      unfold fieldWords
      rw [u64ListLen, Nat.add_comm, List.ofFn_succ]
      refine congrArg₂ List.cons ?_ ?_
      · change (a.toNat : Fp) = (glValBytes x : Fp)
        rw [glValBytes_of_rel h.1]
      · rfl

private def claimDigest (c : U64List) (i : Nat) : Digest8 :=
  fun j => (aggrClaimField c (i + j.val) : Fp)

private theorem claimDigest_spec (c : U64List) (i : Nat) :
    digest32OfDigest8 (claimDigest c i) = aggrClaimDigest c i := by
  have e (j : Nat) : ((aggrClaimField c j : Nat) : Fp).val = aggrClaimField c j := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
    unfold aggrClaimField
    rw [CompressWrapSpec.glValBytes_eq_mod]
    exact Nat.mod_lt _ (by decide : 0 < glPrime)
  simp only [digest32OfDigest8, claimDigest, e]
  rfl

/-- Recover the 8-word legacy `v6` digest at offset two in the same 10-word row returned
by the native claims decoder from a fixed child run. -/
theorem public_claim8 {kb cb pb : ByteArray} {idx : Nat} (r : Run kb cb pb)
    (h0 : aggrClaimField (aggrOnlyClaim (claims cb)).claim 0 = 1)
    (h1 : aggrClaimField (aggrOnlyClaim (claims cb)).claim 1 = idx) :
    ∃ d : Digest8, ClaimsFor8 idx d cb ∧
      digest32OfDigest8 d = aggrClaimDigest (aggrOnlyClaim (claims cb)).claim 2 := by
  obtain ⟨cs, hdec, hrel⟩ := WireBridge.readClaims_decodeClaims cb r.claimRead
  change WireBridge.ClaimsRel (claims cb) cs.toList at hrel
  rw [only_claim_eq r.only] at hrel
  rcases cs with ⟨_ | ⟨row, _ | ⟨row', rs⟩⟩⟩
  · contradiction
  · let c := (aggrOnlyClaim (claims cb)).claim
    refine ⟨claimDigest c 2, ⟨row, hdec, ?_⟩, claimDigest_spec c 2⟩
    have hr : row.toList.map baseToFp = fieldWords c 10 := by
      rw [← r.width]
      exact fieldWords_rel hrel.1
    rw [hr]
    change (aggrClaimField c 0 : Fp) :: (aggrClaimField c 1 : Fp) :: List.ofFn (claimDigest c 2) = _
    unfold c
    rw [h0, h1, Nat.cast_one]
    rfl
  · exact False.elim hrel.2

/-- The fixed verifier's equality check and canonical decoding bind the proof preamble to
the 10-word public claim (`claimFp8`). -/
theorem preamble8 {kb cb pb : ByteArray} {idx : Nat} (r : Run kb cb pb) {d : Digest8}
    (hc : ClaimsFor8 idx d cb) :
    batchClaimsFp (pinnedBatchOf pb).batch.preamble = [claimFp8 idx d] := by
  obtain ⟨a, ha, _, hcl⟩ := r.decoded
  obtain ⟨row, hd, he⟩ := hc
  have hpb : pinnedBatchOf pb = a := by simp [pinnedBatchOf, ha]
  have eq := Option.some.inj (hcl.symm.trans hd)
  rw [hpb, batchClaimsFp_eq, eq]
  simp [he]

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
  obtain ⟨d, hc, hd⟩ := public_claim8 run claim.1 claim.2
  refine ⟨d, hc, ?_, preamble8 run hc⟩
  have rows := (CompressWrapSpec.assertSameClaims_eq_one_iff _ _).mp read.same
  rw [hd, ← rows, same]
  exact eq

/-- info: 'Refine.Aggr.FixedVerifier.output' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms output

end Refine.Aggr.FixedVerifier
