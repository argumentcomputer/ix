import Ix.Cert.Whir.SingleDigestFixed
import Ix.Cert.Whir.SingleDigestB2M16
import Ix.Cert.Whir.EnvelopeV2Pins
import Ix.IxVM.ClaimsBytes

/-! # Host public inputs on the WHIR oracle

Each address commits to the bytes supplied by the host. The two hashes
of the identity keys, the identity hash, the statement hash, the optional
bus-1 layer and the bound verifier use the same oracle. The caller still
has to establish the provenance of the keys and the program selection.
-/

set_option autoImplicit false

namespace Ix.Cert.Whir.SingleDigest

open Cryptix.CertiFRI.P3 (Goldilocks)
open Cryptix.CertiFRI.P3.Wire (decodeClaims encodeClaims)
open Cryptix.CertiBlake2b.P3Bridge (toP3Digest)
open Ix.Cert.MultiStark (baseToFp)
open Ix.Cert.MultiStark.Ep1Claim (encodeClaims_of_decodeClaims)
open Ix.Cert.IxVMBridge (ClaimsFor claimsFor_address aggrClaimFp aggrClaimsFor_addresses)
open Ix.Cert.IxVMBridge.WhirDispatch (narrowWords)
open Ix.Cli.PureStarkVerifierKernel (v7Backend)
open Ix.Cli.PureStarkVerifier (aggrClaimsBytes)
open IxVM.Refinement (packDigest)

def vmWire (H : Oracle) (idx : Nat) (c : Ix.Claim) : ByteArray :=
  _root_.MultiStark.serializeClaims #[Aiur.buildClaim idx
    (Ix.IxVM.PackedDigest.packedDigestKey (address H (Ix.Claim.ser c))) #[]]

theorem vmWire_concrete : vmWire concrete = Ix.Cli.FormalAiur.ixvmClaimsBytes := by
  funext idx c
  rw [vmWire, address_concrete]
  rfl

theorem vmWire_claim (H : Oracle) (idx : Nat) (c : Ix.Claim) :
    ClaimsFor idx (packDigest (address H (Ix.Claim.ser c))) (vmWire H idx c) :=
  claimsFor_address _ _

def allowed (H : Oracle) (vmKey : ByteArray) (vmIdx : Nat) (selfKey : ByteArray) (idx : Nat) :=
  Aggr.allowedOfDigests (address H vmKey).hash vmIdx (address H selfKey).hash idx

theorem allowed_concrete : allowed concrete = Aggr.allowedBlob := by
  funext a i b j
  rw [allowed, address_concrete]
  rfl

def aggregateWire (H : Oracle) (ids : ByteArray) (idx : Nat) (statement : ByteArray) :=
  _root_.MultiStark.serializeClaims #[Aiur.buildClaim idx
    (Aiur.packDigestWords (address H ids) ++ Aiur.packDigestWords (address H statement)) #[]]

theorem aggregateWire_concrete : aggregateWire concrete = aggrClaimsBytes := by
  funext ids idx statement
  rw [aggregateWire, address_concrete]
  rfl

theorem aggregateWire_claim (H : Oracle) (ids : ByteArray) (idx : Nat) (statement : ByteArray) :
    ∃ row : Array Goldilocks, decodeClaims (aggregateWire H ids idx statement) = some #[row] ∧
      row.toList.map baseToFp = aggrClaimFp idx (packDigest (address H ids))
        (packDigest (address H statement)) :=
  aggrClaimsFor_addresses _ _ _

/-- The route selector denotes the two pure callback sequences after the host's
key checks. It is independent of the transparent or hiding bit in the envelope. -/
def verifyAggregate (H : Oracle) (fixed : Bool) (pin vmKey : ByteArray) (vmIdx : Nat)
    (selfKey : ByteArray) (idx : Nat) (statement env : ByteArray) :=
  let wire := aggregateWire H (allowed H vmKey vmIdx selfKey idx) idx statement
  if fixed then verifyFixed H pin wire env else verify H pin wire env

theorem aggregate_concrete (fixed : Bool) (pin vmKey : ByteArray) (vmIdx : Nat)
    (selfKey : ByteArray) (idx : Nat) (statement env : ByteArray) :
    verifyAggregate concrete fixed pin vmKey vmIdx selfKey idx statement env =
      (let wire := aggrClaimsBytes (Aggr.allowedBlob vmKey vmIdx selfKey idx) idx statement
       if fixed then do
         let outer ← v7Backend.hop25NarrowClaimsBytes 1 wire
         v7Backend.verifyWhirV2Envelope pin outer env
       else v7Backend.verifyWhirV2Envelope pin wire env) := by
  simp only [verifyAggregate, aggregateWire_concrete, allowed_concrete, fixed_concrete, verify_concrete]
  rfl

/-- Both routes recover the complete aggregate row. The final digest commits
to its encoding or to the encoded 20-field row with the complete inner digest.
The returned verification equation retains the exact envelope for `accepted`. -/
theorem accepted_aggregate {H : Oracle} {fixed : Bool} {pin vmKey selfKey statement env : ByteArray}
    {vmIdx idx : Nat} {hdr : WhirEnvelopeHeaderV2}
    (ok : verifyAggregate H fixed pin vmKey vmIdx selfKey idx statement env = .ok hdr) :
    let ids := allowed H vmKey vmIdx selfKey idx
    ∃ row : Array Goldilocks, row.size = 34 ∧
      aggregateWire H ids idx statement = encodeClaims #[row] ∧
      row.toList.map baseToFp = aggrClaimFp idx (packDigest (address H ids))
        (packDigest (address H statement)) ∧
      (let inner := encodeClaims #[row]
       let d := H (query .v7Claim inner)
       let bus := ((narrowWords d.toBytes).map Goldilocks.ofNat).toArray
       let bound := if fixed then encodeClaims #[bus] else inner
       verify H pin bound env = .ok hdr ∧
       isPinnedAggrV7Vk64 hdr.innerVkDigest64 = true ∧
       H (query .v7Claim bound) = toP3Digest hdr.claimDigest64) := by
  intro ids
  obtain ⟨row, read, words⟩ := aggregateWire_claim H ids idx statement
  have framed := encodeClaims_of_decodeClaims read
  have width := congrArg List.length words
  simp only [List.length_map, Array.length_toList, aggrClaimFp, List.length_cons,
    List.length_append, List.length_ofFn] at width
  refine ⟨row, width, framed, words, ?_⟩
  change (if fixed then verifyFixed H pin (aggregateWire H ids idx statement) env
          else verify H pin (aggregateWire H ids idx statement) env) = .ok hdr at ok
  rw [framed] at ok
  cases fixed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at ok ⊢
    exact ⟨ok, (accepted ok).2.2.1, (accepted ok).2.2.2.2.1⟩
  | true =>
    simp only [↓reduceIte] at ok ⊢
    obtain ⟨_, _, called, digest⟩ := accepted_fixed ok
    exact ⟨called, (accepted called).2.2.1, digest⟩

/-- info: 'Ix.Cert.Whir.SingleDigest.vmWire_concrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vmWire_concrete

/-- info: 'Ix.Cert.Whir.SingleDigest.vmWire_claim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vmWire_claim

/-- info: 'Ix.Cert.Whir.SingleDigest.allowed_concrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms allowed_concrete

/-- info: 'Ix.Cert.Whir.SingleDigest.aggregateWire_concrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggregateWire_concrete

/-- info: 'Ix.Cert.Whir.SingleDigest.aggregateWire_claim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggregateWire_claim

/-- info: 'Ix.Cert.Whir.SingleDigest.aggregate_concrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggregate_concrete

/-- info: 'Ix.Cert.Whir.SingleDigest.accepted_aggregate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted_aggregate


end Ix.Cert.Whir.SingleDigest
