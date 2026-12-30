import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMAggrExtract
import IxCCAiur.Compression.Refine.Rep.Wire

/-! # What the compiled aggregation witness retains

Reconstruct the exact verifier call on the original decoded step. The missing
condition in the old witness relation is that the two public digests match
the claims bytes of this node. Replacing only those bytes preserves the old
relation, even when the replacement cannot encode any claim. -/

set_option autoImplicit false
namespace Refine.EndToEnd.CompiledIxVMAggrExtract

open Aiur Aiur.Generic
open StarkWire CompressWrapPure CompressWrapSpec AggregatePure AggregateSpec
open Cryptix.CertiFRI.P3.Wire (Key)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.IxVMBridge (Digest8)
open Ix.Cert.ProgramBridge
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionIx
open IxCC.AiurBackend.CompiledSourceLink (digest32OfDigest8)
open Refine.EndToEnd.CompiledPcd

private theorem allowed_complete {ad : Digest32Words} {bs : ByteList} {ap : AllowedParams}
    (h : AllowedBlobAccepted ad bs ap) : (parseAllowedBlob ad bs).ok = 1 := by
  obtain ⟨vm, i, aggr, j, he, hv, ha, hi, hj, _⟩ := h.fields
  have valid := h.valid_bytes
  rw [he] at valid
  simp only [digestBytesOnto, validBytes_u64BytesOnto] at valid
  have vi := valid.2.2.2.2.1
  have vj := valid.2.2.2.2.2.2.2.2.2.1
  have di := (glLtPBytes_eq_one_iff vi).mpr hi
  have dj := (glLtPBytes_eq_one_iff vj).mpr hj
  have de := (digest32WordsEq_eq_one_iff _ _).mpr h.digest_eq
  unfold parseAllowedBlob
  simp only [h.len_eq_80, de, bne_self_eq_false, show (1 == 0) = false from rfl,
    Bool.false_eq_true, ↓reduceIte]
  simp only [he, Refine.Wire.readDigest_onto hv, Refine.Wire.readDigest_onto ha,
    Refine.Wire.readU64LE_onto vi, Refine.Wire.readU64LE_onto vj, di, dj]
  rfl

private theorem batch_complete {w : ChildProofWitness} (h : PureVerifiedChild w) :
    verifyChildBatchWithFloor 1 w = ⟨1, (readClaims w.claimsBytes).val, .nil⟩ := by
  unfold verifyChildBatchWithFloor
  extract_lets stmt ok pClaims
  have h₁ : ok = 1 := h.root_ok
  have h₂ : pClaims.ok = 1 := h.accepted.claims_ok
  have h₃ : pClaims.val = (readClaims w.claimsBytes).val := rfl
  clear_value stmt ok pClaims
  simp only [h₁, h₂, h₃, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]

open private verifyChildDigestCore verifyChildDigest_eq_core from IxCCAiur.Compression.AggregateSpec

private theorem digest_core_complete {kind : Nat} {ad od vk expected : Digest32Words}
    {vc : ParseU64ListList} {ap : AllowedParams}
    (pin : vk = expected) (hb : vc.ok = 1)
    (h : ∃ c, vc.val = .cons c .nil ∧ aggrClaimField c 0 = 1 ∧
      (kind = 0 → u64ListLen c = 10 ∧ aggrClaimField c 1 = ap.verifyIdx ∧ od = aggrClaimDigest c 2) ∧
      (kind ≠ 0 → u64ListLen c = 18 ∧ aggrClaimField c 1 = ap.aggrIdx ∧
        aggrClaimDigest c 2 = ad ∧ od = aggrClaimDigest c 10)) :
    verifyChildDigestCore kind ap ad vk expected vc = ⟨1, od⟩ := by
  have hpin := (digest32WordsEq_eq_one_iff _ _).mpr pin
  obtain ⟨c, hc, hch, hv, ha⟩ := h
  by_cases hk : kind = 0
  · obtain ⟨hl, hi, ho⟩ := hv hk
    simp [verifyChildDigestCore, hk, hpin, hb, hc, aggrOnlyClaim, hch, hl, hi, ho]
  · obtain ⟨hl, hi, had, ho⟩ := ha hk
    have eq := (digest32WordsEq_eq_one_iff _ _).mpr had
    simp [verifyChildDigestCore, hk, hpin, hb, hc, aggrOnlyClaim, hch, hl, hi, eq, ho]

private theorem digest_complete {kind : Nat} {ad od : Digest32Words} {w : ChildProofWitness}
    {ap : AllowedParams} (h : ChildDigestAccepted kind ap ad w od) :
    verifyChildDigestWithFloor 1 kind ap ad w = ⟨1, od⟩ := by
  rw [verifyChildDigest_eq_core, batch_complete h.child]
  refine digest_core_complete ?_ rfl ?_
  · simp only [beq_iff_eq]
    exact h.vk_pin
  exact h.single_claim

private theorem wrap_complete {kind : Nat} {ad od : Digest32Words} {s : AggrStepWitness}
    {ap : AllowedParams} (h : ChildDigestAccepted kind ap ad s.child0 od) :
    verifyShapeWrap 1 kind ap ad od s = 1 := by
  simp [verifyShapeWrap, digest_complete h, digest32WordsEq_eq_one_iff]

/-- The semantic step predicate retains every acceptance test, for all 19 shapes. -/
theorem aggregateStepAccepted_iff {ad od : Digest32Words} {s : AggrStepWitness} :
    AggregateStepAccepted ad od s ↔ verifyAggregateStep ad od s = 1 := by
  refine ⟨fun h => ?_, verifyAggregateStep_sound⟩
  have hp := h.shape_post
  have ht := h.shape_lt_19
  unfold verifyAggregateStep verifyAggregateStepWithFloor
  simp only [allowed_complete h.allowed_ok, beq_iff_eq, one_ne_zero, ↓reduceIte]
  interval_cases s.shape <;> simp <;> first
    | exact hp.1
    | exact wrap_complete hp

variable {source : Generic.Source Fp} {entry : String} {idx : Nat} {n : ByteNode}
  {ad od : Digest32Words} {s : AggrStepWitness}

/-- Exact correspondence on the same step. No second choice of private
input or of child slots is needed. -/
theorem localExecution_iff :
    LocalExecution source entry idx n ad od s ↔
      ∃ a b : Digest8, ClaimsForOf idx (tupleWords (digestPair a b)) n.2.1 ∧
        digest32OfDigest8 a = ad ∧ digest32OfDigest8 b = od ∧
        CompiledAggrStepWitness source entry a b s := by
  constructor
  · rintro ⟨a, b, heap, input, hc, rfl, rfl, ev, ok, hd⟩
    obtain ⟨w, hw, fit, hs⟩ := (AggrEnvelope.verify_accepts _ _ _).mp ok
    cases hw.symm.trans hd
    exact ⟨a, b, hc, rfl, rfl, heap, input, ev, hd, fit, verifyAggregateStep_sound hs⟩
  · rintro ⟨a, b, hc, rfl, rfl, heap, input, ev, hd, fit, hs⟩
    exact ⟨a, b, heap, input, hc, rfl, rfl, ev,
      (AggrEnvelope.verify_accepts _ _ _).mpr ⟨s, hd, fit, aggregateStepAccepted_iff.mp hs⟩, hd⟩

variable {execChildren : Digest8 → Digest8 → AggrStepWitness → List ByteNode → Prop}
    {kA kV : Key} {cs : List ByteNode}

/-- The old relation is invariant under arbitrary replacement of claims
bytes. This holds even if execChildren checks the exact slot list. -/
theorem witnessedRel_replace_claims (bs : ByteArray)
    (h : CompiledAggrWitnessedRel source entry execChildren kA kV n cs) :
    CompiledAggrWitnessedRel source entry execChildren kA kV (n.1, bs, n.2.2) cs := h

theorem witnessedRel_obstruction
    (ha : IsAggrNode kA kV n)
    (h : CompiledAggrWitnessedRel source entry execChildren kA kV n cs) :
    ∃ m : ByteNode, m.1 = n.1 ∧ m.2.2 = n.2.2 ∧ IsAggrNode kA kV m ∧
      CompiledAggrWitnessedRel source entry execChildren kA kV m cs ∧
      ¬ ∃ ad od s, LocalExecution source entry idx m ad od s := by
  refine ⟨(n.1, ByteArray.empty, n.2.2), rfl, rfl, ha,
    witnessedRel_replace_claims _ h, ?_⟩
  rintro ⟨_, _, _, _, _, _, _, ⟨_, hd, _⟩, _⟩
  have hnone : Cryptix.CertiFRI.P3.Wire.decodeClaims ByteArray.empty = none := rfl
  cases hnone.symm.trans hd

open Ix.Cert.Aggr.RecursionPinned
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.ByteOracle
open Cryptix.CertiFRI.Stark (Profile System)

/-- Even the extracted plain-field validity of the recursive system
depends only on key and proof. The verifier's separate family gate, which
also checks claims, is deliberately not asserted to survive replacement. -/
theorem witnessedRel_good_obstruction
    {pA pV : Profile} {sA sV : System Goldilocks Digest} {tA tV : FixedTrace Goldilocks}
    {l : Log ByteAns} (ha : IsAggrNode kA kV n)
    (h : CompiledAggrWitnessedRel source entry execChildren kA kV n cs)
    (good : twoKeyGood pA pV kA kV sA sV tA tV l n) :
    ∃ m : ByteNode, m.1 = n.1 ∧ m.2.2 = n.2.2 ∧ IsAggrNode kA kV m ∧
      CompiledAggrWitnessedRel source entry execChildren kA kV m cs ∧
      twoKeyGood pA pV kA kV sA sV tA tV l m ∧
      ¬ ∃ ad od s, LocalExecution source entry idx m ad od s := by
  obtain ⟨⟨key, claims, proof⟩, hk, hp, hm, hw, hx⟩ :=
    witnessedRel_obstruction (idx := idx) ha h
  change key = n.1 at hk
  change proof = n.2.2 at hp
  subst key proof
  refine ⟨(n.1, claims, n.2.2), rfl, rfl, hm, hw, ?_, hx⟩
  intro i hi
  cases i
  · exact good false hi
  · exact good true hi


/-- info: 'Refine.EndToEnd.CompiledIxVMAggrExtract.aggregateStepAccepted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggregateStepAccepted_iff

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrExtract.localExecution_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms localExecution_iff

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrExtract.witnessedRel_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms witnessedRel_obstruction

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrExtract.witnessedRel_good_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms witnessedRel_good_obstruction

end Refine.EndToEnd.CompiledIxVMAggrExtract
