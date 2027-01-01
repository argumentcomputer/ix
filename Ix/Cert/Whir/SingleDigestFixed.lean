import Ix.Cert.Whir.SingleDigest
import Ix.Cert.IxVMBridge.WhirDispatch

/-! # One table across the two fixed Hop 2.5 callbacks

The caller selects the program and checks the key file. The pure callbacks
first narrow a decoded claim to a bus-1 row and then run the pinned envelope
verifier. The same oracle handles both framed claim digests. -/

set_option autoImplicit false

namespace Ix.Cert.Whir.SingleDigest

open Cryptix.CertiFRI.P3 (Goldilocks)
open Cryptix.CertiFRI.P3.Wire (encodeClaims decodeClaims)
open Cryptix.CertiBlake2b.P3Bridge (toP3Digest)
open Ix.Cert.IxVMBridge.WhirDispatch (narrowWords narrow_payload)
open private Ix.Cert.IxVMBridge.WhirDispatch.narrow_eq
  Ix.Cert.IxVMBridge.WhirDispatch.read_lt from Ix.Cert.IxVMBridge.WhirDispatch
open Ix.Cert.MultiStark.Ep1Claim (encodeClaims_of_decodeClaims decodeClaims_serializeSingleClaimWords)
open Ix.Cert.MultiStark.OuterCompact (serializeSingleClaimWords)
open Ix.Cert.MultiStark (baseToFp)
open Ix.Cli.PureStarkVerifierKernel (v7Backend)
open IxVM.Refinement (packDigest)

/-- The same checked encoding as the installed fixed-route callback on bus 1. -/
def narrow (H : Oracle) (wire : ByteArray) : Except String ByteArray := do
  let digest ← claim H wire
  pure (serializeSingleClaimWords (narrowWords digest))

theorem narrow_concrete : narrow concrete = v7Backend.hop25NarrowClaimsBytes 1 := by
  funext wire
  cases h : decodeClaims wire with
  | some rows =>
    rw [Ix.Cert.IxVMBridge.WhirDispatch.narrow_eq h]
    simp only [narrow, claim_concrete, Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes,
      _root_.MultiStark.V7.PureVerifierV7.v7ClaimDigest64OfBytes, h, bind, Except.bind, pure, Except.pure]
  | none =>
    change narrow concrete wire = BoundVerifier.hop25NarrowClaimsBytes 1 wire
    simp [narrow, claim_concrete, BoundVerifier.hop25NarrowClaimsBytes,
      Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes,
      _root_.MultiStark.V7.PureVerifierV7.v7ClaimDigest64OfBytes, h, bind, Except.bind]

/-- No key lookup or execution witness is supplied by this composition. -/
def verifyFixed (H : Oracle) (key wire envelope : ByteArray) : Except String WhirEnvelopeHeaderV2 := do
  let outer ← narrow H wire
  verify H key outer envelope

theorem fixed_concrete (key wire envelope : ByteArray) :
    verifyFixed concrete key wire envelope =
      (do let outer ← v7Backend.hop25NarrowClaimsBytes 1 wire
          v7Backend.verifyWhirV2Envelope key outer envelope) := by
  rw [verifyFixed, narrow_concrete, verify_concrete]
  rfl

private theorem decode_narrow (d : ByteArray) :
    decodeClaims (serializeSingleClaimWords (narrowWords d)) =
      some #[((narrowWords d).map Goldilocks.ofNat).toArray] := by
  apply decodeClaims_serializeSingleClaimWords
  · simp [narrowWords]
  · intro w hw
    have hi : 2^32 < Goldilocks.order := by decide
    simp [narrowWords] at hw
    rcases hw with rfl | ⟨i, _, rfl⟩ | rfl
    · omega
    · exact lt_trans (Ix.Cert.IxVMBridge.WhirDispatch.read_lt _ _) hi
    · omega

/-- The public input commits to the complete 20-word claim computed with
the same oracle that verified the envelope. The sixteen words in positions
1 through 16 recover the entire inner digest. -/
theorem accepted_fixed {H : Oracle} {key wire env : ByteArray} {hdr : WhirEnvelopeHeaderV2}
    (ok : verifyFixed H key wire env = .ok hdr) :
    let d := H (query .v7Claim wire)
    let row := ((narrowWords d.toBytes).map Goldilocks.ofNat).toArray
    (∃ rows, decodeClaims wire = some rows ∧ wire = encodeClaims rows) ∧
    (row.toList.drop 1 |>.take 16).map baseToFp = List.ofFn (packDigest ⟨d.toBytes⟩) ∧
    verify H key (encodeClaims #[row]) env = .ok hdr ∧
    H (query .v7Claim (encodeClaims #[row])) = toP3Digest hdr.claimDigest64 := by
  simp only [verifyFixed, narrow, claim, bind, Except.bind, pure, Except.pure] at ok
  cases h : decodeClaims wire with
  | none => simp [h] at ok
  | some rows =>
    have canonical := encodeClaims_of_decodeClaims h
    simp only [h, ← canonical] at ok
    rw [encodeClaims_of_decodeClaims (decode_narrow _)] at ok
    exact ⟨⟨rows, rfl, canonical⟩, by simpa using narrow_payload (H (query .v7Claim wire)).toBytes,
      ok, (accepted ok).2.2.2.2.1⟩

/-- info: 'Ix.Cert.Whir.SingleDigest.narrow_concrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms narrow_concrete

/-- info: 'Ix.Cert.Whir.SingleDigest.fixed_concrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_concrete

/-- info: 'Ix.Cert.Whir.SingleDigest.accepted_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted_fixed


end Ix.Cert.Whir.SingleDigest
