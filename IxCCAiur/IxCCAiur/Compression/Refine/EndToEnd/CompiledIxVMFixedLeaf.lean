import IxCCAiur.Compression.WireBridge.FixedChildCore
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterAggrExtract

/-! # Public claim and weak family gate of a fixed IxVM child

Recover the digest from the fixed child's own ten-word claim. The same
claim occurs in the pinned preamble. Weak pinned verification gives the
family gate for the exact node, with the messages from its proof. The
gate alone does not establish recursive knowledge or field validity.
-/

set_option autoImplicit false

namespace Refine.EndToEnd.CompiledIxVMFixedLeaf

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed
open Cryptix.CertiFRI.P3.Wire (Key decodeKey encodeKey)
open Ix.Cert.MultiStark (Fp baseToFp)
open Ix.Cert.MultiStark.Pinned
open Ix.Cert.IxVMBridge (Digest8 ClaimsFor8 claimFp8 batchClaimsFp batchClaimsFp_eq)
open Ix.Cert.Aggr.MultiStarkAggrPcd
open IxCC.AiurBackend.CompiledSourceLink (digest32OfDigest8)
open StarkWire CompressWrapPure AggregatePure
open WireBridge.FixedChild (Run claims)
open Refine.EndToEnd.CompiledIxVMOuterAggrExtract
open private fieldWords fieldWords_rel claimDigest claimDigest_spec
  from IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterAggrExtract

variable {kb cb pb : ByteArray} {idx : Nat} {k : Key} {root : Digest}

private theorem only_claim {cs : U64ListList} (h : (aggrOnlyClaim cs).ok = 1) :
    cs = .cons (aggrOnlyClaim cs).claim .nil := by
  rcases cs with _ | ⟨c, _ | ⟨d, rest⟩⟩
  · contradiction
  · rfl
  · contradiction

private theorem claim_row (r : Run kb cb pb) :
    ∃ row, Wire.decodeClaims cb = some #[row] ∧
      row.toList.map baseToFp = fieldWords (aggrOnlyClaim (claims cb)).claim 10 := by
  obtain ⟨cs, hdec, hrel⟩ := WireBridge.readClaims_decodeClaims cb r.claimRead
  change WireBridge.ClaimsRel (claims cb) cs.toList at hrel
  rw [only_claim r.only] at hrel
  rcases cs with ⟨_ | ⟨row, _ | ⟨row', rs⟩⟩⟩
  · contradiction
  · exact ⟨row, hdec, by rw [← r.width]; exact fieldWords_rel hrel.1⟩
  · exact False.elim hrel.2

/-- Recover the digest at offset two in the same row returned by the
native claims decoder. The fixed run supplies uniqueness and width. -/
theorem public_claim (r : Run kb cb pb)
    (h0 : aggrClaimField (aggrOnlyClaim (claims cb)).claim 0 = 1)
    (h1 : aggrClaimField (aggrOnlyClaim (claims cb)).claim 1 = idx) :
    ∃ d : Digest8, ClaimsFor8 idx d cb ∧
      digest32OfDigest8 d = aggrClaimDigest (aggrOnlyClaim (claims cb)).claim 2 := by
  obtain ⟨row, hd, hr⟩ := claim_row r
  let c := (aggrOnlyClaim (claims cb)).claim
  refine ⟨claimDigest c 2, ⟨row, hd, ?_⟩, claimDigest_spec c 2⟩
  rw [hr]
  change (aggrClaimField c 0 : Fp) :: (aggrClaimField c 1 : Fp) :: List.ofFn (claimDigest c 2) = _
  unfold c
  rw [h0, h1, Nat.cast_one]
  rfl

/-- The fixed verifier's equality check and canonical decoding bind
the proof preamble to the public digest. -/
theorem preamble (r : Run kb cb pb) {d : Digest8} (hc : ClaimsFor8 idx d cb) :
    batchClaimsFp (pinnedBatchOf pb).batch.preamble = [claimFp8 idx d] := by
  obtain ⟨a, ha, _, hcl⟩ := r.decoded
  obtain ⟨row, hd, he⟩ := hc
  have hpb : pinnedBatchOf pb = a := by simp [pinnedBatchOf, ha]
  have eq := Option.some.inj (hcl.symm.trans hd)
  rw [hpb, batchClaimsFp_eq, eq]
  simp [he]

/-- Instantiate the weak family gate using the exact key bytes and
commitment of the fixed leaf. -/
theorem family (r : Run kb cb pb) (weak : verifyBatchBytesPinnedWeak kb cb pb = true)
    (h0 : aggrClaimField (aggrOnlyClaim (claims cb)).claim 0 = 1)
    (h1 : aggrClaimField (aggrOnlyClaim (claims cb)).claim 1 = idx)
    (hk : kb = encodeKey k) (hd : decodeKey kb = some k)
    (hr : k.preprocessedCommit = some #[root]) :
    ∃ d : Digest8, ClaimsFor8 idx d cb ∧
      digest32OfDigest8 d = aggrClaimDigest (aggrOnlyClaim (claims cb)).claim 2 ∧
      familyGateWeak (aiurProfile k) k proofMessagesBytes (kb, cb, pb) = true ∧
      batchPolicyOk k (proofMessagesBytes pb) pb = true := by
  obtain ⟨d, hc, he⟩ := public_claim r h0 h1
  have dec : decodeKey (encodeKey k) = some k := hk ▸ hd
  have hv := verifyBytesPinnedWeakOf_of_verifyBatchBytesPinnedWeak hd dec weak
  rw [← hk] at hv
  unfold verifyBatchBytesPinnedWeak verifyBatchBytesPinnedQ at weak
  simp only [hd, Bool.and_eq_true] at weak
  refine ⟨d, hc, he, ?_, weak.1.2⟩
  simp only [familyGateWeak, decide_eq_true_eq]
  exact ⟨⟨root, by rw [VerifyBytesPinnedImported.keyWith_eq_self hr, hk]⟩, ⟨_, hv⟩, weak.1.2⟩

/-- info: 'Refine.EndToEnd.CompiledIxVMFixedLeaf.public_claim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms public_claim

/-- info: 'Refine.EndToEnd.CompiledIxVMFixedLeaf.preamble' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms preamble

/-- info: 'Refine.EndToEnd.CompiledIxVMFixedLeaf.family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms family

end Refine.EndToEnd.CompiledIxVMFixedLeaf
