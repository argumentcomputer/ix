import Ix.Cert.IxVMBridge.ClaimsBytes
import Ix.Cert.MultiStark.Ep1ClaimWire
import Ix.Cli.PureStarkVerifierKernel

/-! Public inputs of the deployed pure v7 verifier.

The body decoder determines the rows independently of the header and of the
expected claim bytes. The CLI supplies the latter. These theorems connect
the three representations. They are statements about verification and wire
binding. A verified parent alone does not give an execution of the child. -/

set_option autoImplicit false

open private MultiStark.V7.PureVerifierV7.verifyEnvelopeUsing
  from MultiStark.Modules.V7.PureVerifierV7

namespace Ix.Cert.IxVMBridge.V7Envelope

open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Ix.Cert.MultiStark (baseToFp)
open Ix.Cert.MultiStark.V7PureVerifier
open Ix.Cli.PureStarkVerifierKernel (v7Backend)
open IxVM.Refinement (packDigest)

private theorem bind_throw {α β : Type} (e : String) (k : α → Except String β) :
    (throw e >>= k) = (Except.error e : Except String β) := rfl

private theorem except_ok_else (p : Prop) [Decidable p] (e : String) (k : Except String Unit) :
    (if p then .error e else k) = .ok () ↔ ¬p ∧ k = .ok () := by split <;> simp_all

private theorem except_ok_then (p : Prop) [Decidable p] (e : String) (k : Except String Unit) :
    (if p then k else .error e) = .ok () ↔ p ∧ k = .ok () := by split <;> simp_all

private theorem except_reject (s : String) (h : (throw s : Except String Unit) = .ok ()) : False := by
  change (Except.error s : Except String Unit) = .ok () at h
  cases h

private theorem except_assert (p : Prop) [Decidable p] (s : String) :
    (if p then pure () else throw s : Except String Unit) = .ok () ↔ p := by
  split
  · exact iff_of_true rfl (by assumption)
  · exact iff_of_false (except_reject s) (by assumption)

/-- The installed backend checks the body and binds the header's fields to
the decoded key and the very same public rows. -/
theorem accepted_parts {zk : Bool} {vk wire env : ByteArray}
    (ok : v7Backend.verifyV7Envelope zk vk wire env = .ok ()) :
    (if zk then verifyProtocolV7ZkBytes vk wire (env.extract 141 env.size)
     else verifyProtocolV7Bytes vk wire (env.extract 141 env.size)) = true ∧
    (∃ rows, decodeClaims wire = some rows ∧ env.extract 77 141 = v7ClaimDigest64 rows) ∧
    (if zk then ∃ k, decodeV7ZkKey vk = some k ∧ env.extract 13 77 = k.vkDigest64.toBytes
     else ∃ k, decodeV7Key vk = some k ∧ env.extract 13 77 = k.vkDigest64.toBytes) := by
  change verifyV7EnvelopeBytes zk vk wire env = .ok () at ok
  cases zk <;> simp only [verifyV7EnvelopeBytes,
    _root_.MultiStark.V7.PureVerifierV7.verifyV7EnvelopeBytesWith,
    MultiStark.V7.PureVerifierV7.verifyEnvelopeUsing, Bool.false_eq_true,
    ↓reduceIte, bind_throw, except_ok_else, except_ok_then] at ok ⊢
  all_goals
    obtain ⟨_, _, _, _, cap, _, _, _, _, _, _, _, ok⟩ := ok
    have small : ¬ (env.extract 141 env.size).size > _root_.MultiStark.V7.PureVerifierV7.MAX_PROOF_BYTES := by
      simp only [ByteArray.size_extract]
      omega
    cases hc : decodeClaims wire <;> simp only [hc, except_ok_else] at ok
    · exact (except_reject _ ok).elim
  · unfold decodeV7Key
    cases hk : _root_.MultiStark.V7.PureVerifierV7.decodeV7KeyWith ixV7RomPolicy vk <;>
      simp only [hk, except_ok_else, except_assert] at ok
    · exact (except_reject _ ok.2).elim
    refine ⟨?_, ⟨_, rfl, by simpa using ok.1⟩, ⟨_, rfl, by simpa using ok.2.1⟩⟩
    unfold verifyProtocolV7Bytes _root_.MultiStark.V7.PureVerifierV7.verifyProtocolV7BytesWith
    simp only [small, ↓reduceIte, hk, hc]
    exact ok.2.2.2
  · unfold decodeV7ZkKey
    cases hk : _root_.MultiStark.V7.PureVerifierV7.decodeV7ZkKeyWith ixV7RomPolicy vk <;>
      simp only [hk, except_ok_else, except_assert] at ok
    · exact (except_reject _ ok.2).elim
    refine ⟨?_, ⟨_, rfl, by simpa using ok.1⟩, ⟨_, rfl, by simpa using ok.2.1⟩⟩
    unfold verifyProtocolV7ZkBytes _root_.MultiStark.V7.PureVerifierV7.verifyProtocolV7ZkBytesWith
    simp only [small, ↓reduceIte, hk, hc]
    exact ok.2.2.2

/-- The serialized public input, the pinned batch's own preamble and the
header agree on one ordered array of claim rows, in either proof mode. -/
theorem accepted_rows {zk : Bool} {vk wire env : ByteArray}
    (ok : v7Backend.verifyV7Envelope zk vk wire env = .ok ()) :
    ∃ rows, decodeClaims wire = some rows ∧
      bodyClaims zk (env.extract 141 env.size) = some rows ∧
      env.extract 77 141 = v7ClaimDigest64 rows := by
  obtain ⟨hbody, ⟨xs, hxs, hd⟩, _⟩ := accepted_parts ok
  have h : ∃ ys, decodeClaims wire = some ys ∧
      bodyClaims zk (env.extract 141 env.size) = some ys := by
    cases zk
    · simp only [Bool.false_eq_true, ↓reduceIte] at hbody
      exact verifyProtocolV7Bytes_claims (vk := vk) (wire := wire)
        (body := env.extract 141 env.size) hbody
    · simp only [↓reduceIte] at hbody
      exact verifyProtocolV7ZkBytes_claims (vk := vk) (wire := wire)
        (body := env.extract 141 env.size) hbody
  obtain ⟨ys, hys, hread⟩ := h
  have eq : ys = xs := Option.some.inj (hys.symm.trans hxs)
  subst ys
  exact ⟨xs, hxs, hread, hd⟩

/-- An accepted proof has a unique decoded public input, even if the caller
supplies a different key. No hash injectivity assumption is needed here. -/
theorem accepted_rows_unique {zk : Bool} {vk vk' x y env : ByteArray}
    (a : v7Backend.verifyV7Envelope zk vk x env = .ok ())
    (b : v7Backend.verifyV7Envelope zk vk' y env = .ok ()) :
    decodeClaims x = decodeClaims y := by
  obtain ⟨_, hx, bx, _⟩ := accepted_rows a
  obtain ⟨_, hy, by', _⟩ := accepted_rows b
  exact hx.trans (bx.symm.trans (by'.trans hy.symm))

/-- Read the unique actual leaf row authenticated by the installed backend. -/
theorem leaf {zk : Bool} {vk env : ByteArray} {idx : Nat} {claim : Ix.Claim}
    (ok : v7Backend.verifyV7Envelope zk vk (Ix.Cli.FormalAiur.ixvmClaimsBytes idx claim)
      env = .ok ()) :
    ∃ row, bodyClaims zk (env.extract 141 env.size) = some #[row] ∧
      row.toList.map baseToFp = claimFp idx (packDigest (Address.b2m16 (Ix.Claim.ser claim))) ∧
      env.extract 77 141 = v7ClaimDigest64 #[row] := by
  obtain ⟨row, hdec, hwords⟩ := claimsFor_ixvmClaimsBytes idx claim
  obtain ⟨rows, hrows, hb, hh⟩ := accepted_rows ok
  have e := Option.some.inj (hrows.symm.trans hdec)
  subst rows
  exact ⟨row, hb, hwords, hh⟩

/-- Read both sixteen-word commitments from the accepted recursive body. -/
theorem root {zk : Bool} {vk allowed statement env : ByteArray} {idx : Nat}
    (ok : v7Backend.verifyV7Envelope zk vk
      (Ix.Cli.PureStarkVerifier.aggrClaimsBytes allowed idx statement) env = .ok ()) :
    ∃ row, bodyClaims zk (env.extract 141 env.size) = some #[row] ∧
      row.toList.map baseToFp =
        aggrClaimFp idx (packDigest (Address.b2m16 allowed)) (packDigest (Address.b2m16 statement)) ∧
      env.extract 77 141 = v7ClaimDigest64 #[row] := by
  obtain ⟨row, hdec, hwords⟩ := aggrClaimsFor_pubInput idx allowed statement
  obtain ⟨rows, hrows, hb, hh⟩ := accepted_rows ok
  have e := Option.some.inj (hrows.symm.trans hdec)
  subst rows
  exact ⟨row, hb, hwords, hh⟩

/-- Canonical decoding upgrades uniqueness of rows to uniqueness of the
entire serialized input, including its lengths. -/
theorem accepted_wire_unique {zk : Bool} {vk vk' x y env : ByteArray}
    (a : v7Backend.verifyV7Envelope zk vk x env = .ok ())
    (b : v7Backend.verifyV7Envelope zk vk' y env = .ok ()) : x = y := by
  obtain ⟨_, h, _⟩ := accepted_rows a
  have h' := (accepted_rows_unique a b).symm.trans h
  exact (Ix.Cert.MultiStark.Ep1Claim.encodeClaims_of_decodeClaims h).trans
    (Ix.Cert.MultiStark.Ep1Claim.encodeClaims_of_decodeClaims h').symm

/-- Reusing a verified leaf for another claim requires equal full addresses. -/
theorem leaf_binding {zk : Bool} {vk env : ByteArray} {idx : Nat} {a b : Ix.Claim}
    (ha : v7Backend.verifyV7Envelope zk vk (Ix.Cli.FormalAiur.ixvmClaimsBytes idx a)
      env = .ok ())
    (hb : v7Backend.verifyV7Envelope zk vk (Ix.Cli.FormalAiur.ixvmClaimsBytes idx b)
      env = .ok ()) :
    Address.b2m16 (Ix.Claim.ser a) = Address.b2m16 (Ix.Claim.ser b) :=
  ixvmClaimsBytes_digest_eq (accepted_wire_unique ha hb)

/-- The actual backend cannot verify the same root with two different
allowed-program or statement digests. -/
theorem root_binding {zk : Bool} {vk env a b x y : ByteArray} {idx : Nat}
    (ha : v7Backend.verifyV7Envelope zk vk
      (Ix.Cli.PureStarkVerifier.aggrClaimsBytes a idx x) env = .ok ())
    (hb : v7Backend.verifyV7Envelope zk vk
      (Ix.Cli.PureStarkVerifier.aggrClaimsBytes b idx y) env = .ok ()) :
    Address.b2m16 a = Address.b2m16 b ∧ Address.b2m16 x = Address.b2m16 y :=
  aggrClaims_digest_eq (accepted_wire_unique ha hb)

/-- Key choice cannot turn an accepted full-width leaf into an aggregate
under the same envelope. The public rows have different lengths. -/
theorem leaf_not_root {zk : Bool} {vk vk' env a x : ByteArray} {i j : Nat} {c : Ix.Claim}
    (ha : v7Backend.verifyV7Envelope zk vk
      (Ix.Cli.FormalAiur.ixvmClaimsBytes i c) env = .ok ())
    (hb : v7Backend.verifyV7Envelope zk vk'
      (Ix.Cli.PureStarkVerifier.aggrClaimsBytes a j x) env = .ok ()) : False := by
  obtain ⟨l, hl, el, _⟩ := leaf ha
  obtain ⟨r, hr, er, _⟩ := root hb
  have eq : l = r := by simpa using hl.symm.trans hr
  subst r
  have hlen := congrArg List.length (el.symm.trans er)
  simp [claimFp, aggrClaimFp] at hlen

/-- For a separately verified VM proof and its shape-0 wrapper, the two
pinned batch preambles carry precisely the same sixteen output words.
The allowed-program part commits to the VM and transparent self keys and their entry indices.
Only the outer verification can select the separate hiding key.
Both acceptances are explicit. This does not extract a child from a parent. -/
theorem leaf_root_agree {zk : Bool} {vmKey selfKey zkKey leafEnv rootEnv : ByteArray}
    {vmIdx aggrIdx : Nat} {claim : Ix.Claim}
    (hLeaf : v7Backend.verifyV7Envelope false vmKey
      (Ix.Cli.FormalAiur.ixvmClaimsBytes vmIdx claim) leafEnv = .ok ())
    (hRoot : v7Backend.verifyV7Envelope zk (if zk then zkKey else selfKey)
      (Ix.Cli.PureStarkVerifier.aggrClaimsBytes
        (Aggr.allowedBlob vmKey vmIdx selfKey aggrIdx) aggrIdx (Ix.Claim.ser claim)) rootEnv = .ok ()) :
    ∃ l r, bodyClaims false (leafEnv.extract 141 leafEnv.size) = some #[l] ∧
      bodyClaims zk (rootEnv.extract 141 rootEnv.size) = some #[r] ∧
      l.size = 18 ∧ r.size = 34 ∧
      ((r.toList.map baseToFp).drop 2).take 16 =
        List.ofFn (packDigest (Address.b2m16 (Aggr.allowedBlob vmKey vmIdx selfKey aggrIdx))) ∧
      (l.toList.map baseToFp).drop 2 = (r.toList.map baseToFp).drop 18 ∧
      (r.toList.map baseToFp).drop 18 =
        List.ofFn (packDigest (Address.b2m16 (Ix.Claim.ser claim))) := by
  obtain ⟨l, hl, el, _⟩ := leaf hLeaf
  obtain ⟨r, hr, er, _⟩ := root hRoot
  refine ⟨l, r, hl, hr, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [claimFp] using congrArg List.length el
  · simpa [aggrClaimFp] using congrArg List.length er
  · rw [er]
    exact (aggrClaimFp_layout _ _ _).2.1
  · rw [el, er, (aggrClaimFp_layout _ _ _).2.2]
    rfl
  · rw [er]
    exact (aggrClaimFp_layout _ _ _).2.2

end Ix.Cert.IxVMBridge.V7Envelope
