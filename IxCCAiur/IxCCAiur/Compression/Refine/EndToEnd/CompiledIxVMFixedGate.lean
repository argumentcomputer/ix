import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMFixedLeaf
import IxCCAiur.Compression.WireBridge.FixedChild
import Ix.Cert.Aggr.KeyCanonical

/-! # Fixed child verification to the recursive family gates

The public claim, digest, and preamble all come from the same checked
child. The strong gate uses the exact quotient-domain test or the
sufficient log-degree bound. Neither gate provides field knowledge by
itself. Extraction of the fixed child's bytes from its parent is separate.
-/

set_option autoImplicit false

namespace Refine.EndToEnd.CompiledIxVMFixedGate

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed
open Cryptix.CertiFRI.P3.Wire (Key decodeKey encodeKey encodeKey_of_decodeKey)
open Ix.Cert.MultiStark.Pinned Ix.Cert.MultiStark.BatchLogDeg23
open Ix.Cert.IxVMBridge (Digest8 ClaimsFor8 claimFp8 batchClaimsFp)
open Ix.Cert.Aggr.Recursion (familyGate)
open Ix.Cert.Aggr.MultiStarkAggrPcd (familyGateWeak)
open IxCC.AiurBackend.CompiledSourceLink (digest32OfDigest8)
open StarkWire AggregatePure
open WireBridge.FixedChild
open Refine.EndToEnd.CompiledIxVMFixedLeaf

variable {kb cb pb : ByteArray} {k : Key} {root : Digest} {idx : Nat}

/-- The decoded claim and proof preamble name the same child digest at
the entry index checked by the caller. -/
def LeafClaim (idx : Nat) (cb pb : ByteArray) : Prop :=
  ∃ d : Digest8, ClaimsFor8 idx d cb ∧
    digest32OfDigest8 d = aggrClaimDigest (aggrOnlyClaim (claims cb)).claim 2 ∧
    batchClaimsFp (pinnedBatchOf pb).batch.preamble = [claimFp8 idx d]

theorem weak_of_accepts
    (key : checkKey kb = true) (acc : accepts kb cb pb = true)
    (h0 : aggrClaimField (aggrOnlyClaim (claims cb)).claim 0 = 1)
    (h1 : aggrClaimField (aggrOnlyClaim (claims cb)).claim 1 = idx)
    (hd : decodeKey kb = some k) (hr : k.preprocessedCommit = some #[root]) :
    LeafClaim idx cb pb ∧
      familyGateWeak (aiurProfile k) k proofMessagesBytes (kb, cb, pb) = true ∧
      batchPolicyOk k (proofMessagesBytes pb) pb = true := by
  have r := run_of_accepts acc
  obtain ⟨d, hc, dig, gate, pol⟩ := family r (pinnedWeak_of_accepts key acc) h0 h1
    (encodeKey_of_decodeKey hd).symm hd hr
  exact ⟨⟨d, hc, dig, preamble r hc⟩, gate, pol⟩

private theorem gate_of_pinned (hd : decodeKey kb = some k)
    (hr : k.preprocessedCommit = some #[root])
    (strong : verifyBatchBytesPinned kb cb pb = true) :
    familyGate (aiurProfile k) k proofMessagesBytes (kb, cb, pb) = true := by
  simp only [verifyBatchBytesPinned, verifyBatchBytesPinnedWith, hd, Bool.and_eq_true] at strong
  simp only [familyGate, decide_eq_true_eq]
  refine ⟨⟨root, ?_⟩, ⟨Cryptix.CertiFRI.P3.Encoding.keyedDigest, ?_⟩, strong.1.2⟩
  · rw [VerifyBytesPinnedImported.keyWith_eq_self hr, encodeKey_of_decodeKey hd]
  · rw [Profile.verifyBytesPinnedOf_keyedDigest]
    exact strong.2

theorem strong_of_domain
    (key : checkKey kb = true) (acc : accepts kb cb pb = true)
    (h0 : aggrClaimField (aggrOnlyClaim (claims cb)).claim 0 = 1)
    (h1 : aggrClaimField (aggrOnlyClaim (claims cb)).claim 1 = idx)
    (hd : decodeKey kb = some k) (hr : k.preprocessedCommit = some #[root])
    (dom : WireBridge.batchQuotientDomainOk k pb = true) :
    LeafClaim idx cb pb ∧
      familyGate (aiurProfile k) k proofMessagesBytes (kb, cb, pb) = true ∧
      batchPolicyOk k (proofMessagesBytes pb) pb = true := by
  obtain ⟨leaf, _, pol⟩ := weak_of_accepts key acc h0 h1 hd hr
  exact ⟨leaf, gate_of_pinned hd hr (pinned_of_domain key acc hd dom), pol⟩

theorem strong_of_log23
    (key : checkKey kb = true) (acc : accepts kb cb pb = true)
    (h0 : aggrClaimField (aggrOnlyClaim (claims cb)).claim 0 = 1)
    (h1 : aggrClaimField (aggrOnlyClaim (claims cb)).claim 1 = idx)
    (hd : decodeKey kb = some k) (hr : k.preprocessedCommit = some #[root])
    (deg : batchLogDegLeB 23 pb = true) :
    LeafClaim idx cb pb ∧
      familyGate (aiurProfile k) k proofMessagesBytes (kb, cb, pb) = true ∧
      batchPolicyOk k (proofMessagesBytes pb) pb = true := by
  obtain ⟨leaf, _, pol⟩ := weak_of_accepts key acc h0 h1 hd hr
  exact ⟨leaf, gate_of_pinned hd hr (pinned_of_log23 key acc deg), pol⟩

/-- Check the two public words not fixed by the child verifier's
single-claim and ten-word tests. -/
def checkClaim (idx : Nat) (cb : ByteArray) : Bool :=
  let row := (aggrOnlyClaim (claims cb)).claim
  aggrClaimField row 0 == 1 && aggrClaimField row 1 == idx

/-- The imported key checker supplies the root and commitment of the
decoded key. Both gates refer to the actual input bytes. -/
theorem gates_of_imported {P : Profile} {T : FixedTrace Goldilocks}
    {balance plain : Bool}
    (key : checkKey kb = true) (acc : accepts kb cb pb = true)
    (claim : checkClaim idx cb = true)
    (checked : P.keyChecksPinnedImported .binary kb T balance plain = true) :
    ∃ k, decodeKey kb = some k ∧ kb = encodeKey k ∧ LeafClaim idx cb pb ∧
      batchPolicyOk k (proofMessagesBytes pb) pb = true ∧
      familyGateWeak (aiurProfile k) k proofMessagesBytes (kb, cb, pb) = true ∧
      (WireBridge.batchQuotientDomainOk k pb = true ∨ batchLogDegLeB 23 pb = true →
        familyGate (aiurProfile k) k proofMessagesBytes (kb, cb, pb) = true) := by
  obtain ⟨k, _, hd, _, _, _, _, hr, _⟩ :=
    Cryptix.CertiFRI.P3.KeyChecked.keyChecksPinnedImported_spec checked
  simp only [checkClaim, Bool.and_eq_true, beq_iff_eq] at claim
  obtain ⟨leaf, weak, pol⟩ := weak_of_accepts key acc claim.1 claim.2 hd hr
  refine ⟨k, hd, (encodeKey_of_decodeKey hd).symm, leaf, pol, weak, ?_⟩
  rintro (dom | deg)
  · exact (strong_of_domain key acc claim.1 claim.2 hd hr dom).2.1
  · exact (strong_of_log23 key acc claim.1 claim.2 hd hr deg).2.1

/-- info: 'Refine.EndToEnd.CompiledIxVMFixedGate.weak_of_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms weak_of_accepts

/-- info: 'Refine.EndToEnd.CompiledIxVMFixedGate.strong_of_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms strong_of_domain

/-- info: 'Refine.EndToEnd.CompiledIxVMFixedGate.strong_of_log23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms strong_of_log23

/-- info: 'Refine.EndToEnd.CompiledIxVMFixedGate.gates_of_imported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gates_of_imported

end Refine.EndToEnd.CompiledIxVMFixedGate
