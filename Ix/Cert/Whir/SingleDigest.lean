import Ix.Cert.Whir.BoundDispatch
import Ix.Cert.Whir.EnvelopeV2Pins
import Cryptix.CertiBlake2b.P3Bridge
import CryptixProofs.CertiFRI.P3.V7TranscriptSound
import Ix.Cert.MultiStark.Ep1ClaimWire

/-! # One digest per hash call in the bound WHIR envelope verifier

The input is the initialized BLAKE2b state and the complete message. A
Merkle pair and the corresponding 128-byte message use the same entry.
The claim, derived keys, AIR and WHIR checks share one table for either
mode, including the optional bridge. The real instance agrees on errors
as well as successful headers.

This is an execution equality. It supplies neither a query bound nor
a distribution on tables. The existing vector-valued WHIR experiment
does not establish a probability bound for this interface. -/

set_option autoImplicit false

namespace Ix.Cert.Whir.SingleDigest

open Cryptix.CertiFRI.P3 (Digest64)
open Cryptix.CertiFRI.P3.V7 (Blake2bDomain blake2bDomain_initState_injective)
open Cryptix.CertiFRI.P3.Wire (encodeClaims decodeClaims)
open Cryptix.CertiBlake2b.P3Bridge
open Cryptix.CertiWHIR (WhirHashOracle blake2bWhirOracle)
open Cryptix.CertiWHIR.Hop4Air (hop3VkDigest64With hop4aVkDigest64With hop4M24TransParams)
open Ix.Cert.Whir.BoundVerifier
open private core_dispatch from Ix.Cert.Whir.BoundDispatch
open private verifyEnvelopeCore backendWithOracle from Ix.Cert.Whir.BoundVerifier

abbrev Input := Digest64 × ByteArray
abbrev Oracle := Input → Digest64

def query (d : Blake2bDomain) (msg : ByteArray) : Input := (d.initState, msg)

theorem query_eq_iff {a b : Blake2bDomain} {x y : ByteArray} :
    query a x = query b y ↔ a = b ∧ x = y := by
  constructor
  · intro h
    exact ⟨blake2bDomain_initState_injective (congrArg Prod.fst h), congrArg Prod.snd h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

def concrete (q : Input) : Digest64 :=
  Cryptix.CertiFRI.P3.Blake2b.hashWithInit q.1 q.2

def whir (H : Oracle) : WhirHashOracle where
  hashBytes d msg := H (query d msg)
  compressPair d l r := H (query d (l.toBytes ++ r.toBytes))

/-- The optimized pair operation and the general byte operation have
the same 128-byte input and the same output on every pair. -/
theorem pair_concrete (d : Blake2bDomain) (l r : Digest64) :
    concrete (query d (l.toBytes ++ r.toBytes)) = d.compressPair l r := by
  have h := congrArg toP3Digest (Cryptix.CertiBlake2b.hashPair64WithInit_eq_hashWithInit
    (ofP3Digest d.initState) (ofP3Digest l) (ofP3Digest r))
  rw [hashPair64WithInit_eq, hashWithInit_eq, toP3Digest_ofP3Digest, toP3Digest_ofP3Digest,
    toP3Digest_ofP3Digest, toBytes_ofP3Digest, toBytes_ofP3Digest] at h
  exact h.symm

theorem whir_concrete : whir concrete = blake2bWhirOracle := by
  have hp : (fun (d : Blake2bDomain) l r =>
      concrete (query d (Digest64.toBytes l ++ Digest64.toBytes r))) =
      Blake2bDomain.compressPair := by
    funext d l r
    exact pair_concrete d l r
  unfold whir blake2bWhirOracle
  rw [hp]
  rfl

def claim (H : Oracle) (wire : ByteArray) : Except String ByteArray :=
  match decodeClaims wire with
  | none => .error "invalid bincode claims bytes"
  | some rows => .ok (H (query .v7Claim (encodeClaims rows))).toBytes

theorem claim_concrete : claim concrete =
    Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes := by
  funext wire
  unfold claim Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes
    _root_.MultiStark.V7.PureVerifierV7.v7ClaimDigest64OfBytes
  cases decodeClaims wire <;> rfl

private abbrev Key := Cryptix.CertiBlake2b.Digest64

private def derive3 (H : WhirHashOracle) (tier : Hop3Tier) (key : Key) : Key :=
  ofP3Digest (hop3VkDigest64With H (hop3TierWhirParams tier) (toP3Digest key))

private def derive4a (H : WhirHashOracle) (preset : Hop4Preset) (key prev : Key) : Key :=
  ofP3Digest (hop4aVkDigest64With H (toCryptixHop4Preset preset) (toP3Digest key)
    (toP3Digest prev))

private theorem init_concrete (msg : ByteArray) :
    ofP3Digest (blake2bWhirOracle.hashBytes .whirTranscriptInit msg) =
      Cryptix.CertiBlake2b.hashWithPersonal whirTxInitPersonal msg := by
  apply toP3Digest_injective
  rw [toP3Digest_ofP3Digest, hashWithPersonal_eq]
  rfl

private theorem derive3_concrete : derive3 blake2bWhirOracle = deriveHop3VkDigest64 := by
  funext tier key
  unfold derive3 hop3VkDigest64With deriveHop3VkDigest64
  rw [init_concrete, hop3TierSeedHeader_eq_cryptix]
  rfl

private theorem derive4a_concrete : derive4a blake2bWhirOracle = deriveHop4aVkDigest64 := by
  funext preset key prev
  have params : hop4M24TransParams (toCryptixHop4Preset preset) = hop4M24WhirParams preset := by
    cases preset <;> rfl
  unfold derive4a hop4aVkDigest64With deriveHop4aVkDigest64
  rw [init_concrete, params, (hop4M24SeedHeader_eq_cryptix preset).1]
  rfl

/-- The deployed schedules, decoder and mandatory pin check for F9 04 and F9 05. -/
def verify (H : Oracle) (key wire envelope : ByteArray) : Except String WhirEnvelopeHeaderV2 := do
  let v := whir H
  let res ← verifyEnvelopeCore (backendWithOracle v) (claim H) (derive3 v) (derive4a v)
    key wire envelope true
  pure res.header

/-- Exact equality at the shipped byte boundary, without hypotheses on the bytes. -/
theorem verify_concrete : verify concrete = verifyBoundWhirEnvelopeV2Bytes := by
  funext key wire envelope
  simp only [verify, whir_concrete, claim_concrete, derive3_concrete, derive4a_concrete]
  rfl

/-- For an arbitrary table, acceptance determines the actual claim query,
both derived keys and the AIR/WHIR call, including the optional bridge.
The challenge point, targets and hiding mask are selected inside that call. -/
theorem accepted {H : Oracle} {key wire envelope : ByteArray} {hdr : WhirEnvelopeHeaderV2}
    (ok : verify H key wire envelope = .ok hdr) :
    WhirEnvelopeHeaderV2.decode envelope true true = .ok hdr ∧
    Cryptix.CertiBlake2b.Digest64.ofBytes? key = some hdr.innerVkDigest64 ∧
    isPinnedAggrV7Vk64 hdr.innerVkDigest64 = true ∧
    (∃ rows, decodeClaims wire = some rows ∧ wire = encodeClaims rows) ∧
    H (query .v7Claim wire) = toP3Digest hdr.claimDigest64 ∧
    (let vk := toP3Digest hdr.innerVkDigest64
     let cl := toP3Digest hdr.claimDigest64
     let h3 := hop3VkDigest64With (whir H) (hop3TierWhirParams hdr.hop3Tier) vk
     let h4a := if hdr.viaM24Bridge then
       some (hop4aVkDigest64With (whir H) (toCryptixHop4Preset hdr.preset) vk h3)
       else none
     let cfg := Cryptix.CertiWHIR.WhirVerTables.prodWhirVerConfigFor hdr.viaM24Bridge
       (toCryptixHop3Tier hdr.hop3Tier) (toCryptixHop4Preset hdr.preset)
     let body := envelope.extract whirHeaderV2Len envelope.size
     let params := hop4WhirParamsForHeader hdr
     (if hdr.zk then
       Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4ZkForWhirVerWith
         (whir H) cfg params vk cl h3 body h4a
      else
       Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4TransparentForWhirVerWith
         (whir H) cfg params vk cl h3 body h4a) = true) := by
  simp only [verify, bind, Except.bind, pure, Except.pure] at ok
  cases res : verifyEnvelopeCore (backendWithOracle (whir H)) (claim H)
      (derive3 (whir H)) (derive4a (whir H)) key wire envelope true with
  | error _ => simp [res] at ok
  | ok result =>
    simp only [res, Except.ok.injEq] at ok
    subst hdr
    obtain ⟨dec, vk, pin, ⟨bytes, read, digest⟩, hv⟩ := core_dispatch res
    unfold claim at read
    cases h : decodeClaims wire with
    | none => simp [h] at read
    | some rows =>
      have canonical := Ix.Cert.MultiStark.Ep1Claim.encodeClaims_of_decodeClaims h
      simp only [h, Except.ok.injEq] at read
      subst bytes
      rw [← canonical] at digest
      have equality := Cryptix.CertiBlake2b.Digest64.ofBytes?_toBytes
        (ofP3Digest (H (query .v7Claim wire)))
      rw [toBytes_ofP3Digest, digest, Option.some.injEq] at equality
      refine ⟨dec, vk, pin, ⟨rows, rfl, canonical⟩, ?_, ?_⟩
      · rw [equality, toP3Digest_ofP3Digest]
      · cases hb : result.header.viaM24Bridge <;> cases hz : result.header.zk <;>
          simp only [hb, hz, Bool.false_eq_true, ↓reduceIte] at hv ⊢ <;> exact hv

/-- info: 'Ix.Cert.Whir.SingleDigest.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted

/-- info: 'Ix.Cert.Whir.SingleDigest.query_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms query_eq_iff

/-- info: 'Ix.Cert.Whir.SingleDigest.pair_concrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pair_concrete

/-- info: 'Ix.Cert.Whir.SingleDigest.whir_concrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms whir_concrete

/-- info: 'Ix.Cert.Whir.SingleDigest.claim_concrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms claim_concrete

/-- info: 'Ix.Cert.Whir.SingleDigest.verify_concrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_concrete


end Ix.Cert.Whir.SingleDigest
