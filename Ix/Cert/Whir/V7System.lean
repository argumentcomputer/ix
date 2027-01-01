import Ix.Cert.Whir.V7Circuit
import Cryptix.CertiWHIR.Hop3Pins
import CryptixProofs.CertiWHIR.Exec.Hop3Rom.Phase1System

/-! # The executed Hop 3 verifier through the first batch draw

Discharge the entire decoder premise on the checked guest program,
including nonzero node cursors, the degree audit, and the commitment
flag. Keep the actual WHIR and AIR failure alternatives and the explicit
bounded-sampling outcome. Later guest checks still need refinement.
-/

set_option autoImplicit false

namespace Ix.Cert.Whir.V7System

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7 Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.Wire (decodeClaims)
open Cryptix.CertiWHIR Cryptix.CertiWHIR.Hop4Air Cryptix.CertiWHIR.Hop3Air Cryptix.CertiWHIR.Qrom
open Cryptix.CertiWHIR.Exec.Hop4AirSound Cryptix.CertiWHIR.Exec.Hop3Rom
open Ix.Cert.Whir.BoundVerifier (toCryptixDigest64 toCryptixHop3Tier)
open Ix.Cli.PureStarkVerifierKernel (v7Backend)
open Ix.Cert.Whir.V7ClaimLink (hop3Ctx)

variable {prog : Array VmInstr} {key claim : Digest64}

def check (prog : Array VmInstr) : Bool :=
  V7Rom.check prog && ProductionRom.checkDecoder prog

theorem checks_entry (ok : check prog = true) : V7FirstDraw.check prog = true := by
  apply V7Circuit.checks_entry
  simp only [check,V7Circuit.check,ProductionRom.checkDecoder,ProductionRom.checkChunks,
    Bool.and_eq_true] at ok ⊢
  exact ⟨ok.1,ok.2.1.1⟩

theorem decoder (ok : check prog = true) : V7Rom.Decoder prog key claim := by
  intro t fri
  exact ProductionRom.decode_system (start := V7Rom.startHandle) (key := key)
    (claim := claim) (fri := fri) (Bool.and_eq_true_iff.mp ok).2

/-- The continuation includes the exact system used by key hashing and
the authenticated batch preamble, on the accepting tape. -/
theorem observed {wire : ByteArray} {row : Array Goldilocks}
    (ok : check prog = true) (input : V7Rom.Started prog key claim)
    (hrow : decodeClaims wire = some #[row])
    (claimEq : claim.toBytes = Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64 #[row]) :
    V7Rom.Observed prog key claim wire row :=
  V7Rom.observe (Bool.and_eq_true_iff.mp ok).1 (decoder ok) input hrow claimEq

/-- Retain both the concrete installed-envelope premise and database
acceptance for the Hop 3 envelope. Neither a decoded system nor an
executed program soundness theorem is required as an input. -/
theorem accepted_draw {vk wire env hop3Env : ByteArray} {hdr : WhirEnvelopeHeaderV2}
    {row : Array Goldilocks} {D : WhirQromX → Option WhirQromY}
    (ok : check prog = true) (installed : v7Backend.verifyWhirV2Envelope vk wire env = .ok hdr)
    (hrow : decodeClaims wire = some #[row])
    (accept : verifyBoundHop3TransparentForProgWith
      (whirOracleOfDbFor (hop3Ctx hdr.hop3Tier).numRounds D) hop3Cdhz25ProdConfig
      (hop3TierParams (toCryptixHop3Tier hdr.hop3Tier))
      (toCryptixDigest64 hdr.innerVkDigest64) (toCryptixDigest64 hdr.claimDigest64)
      hop3Env = true) :
    let k := toCryptixDigest64 hdr.innerVkDigest64
    let c := toCryptixDigest64 hdr.claimDigest64
    isPinnedAggregationVk k = true ∧
      (V7Rom.Failure prog (hop3Ctx hdr.hop3Tier) D k c ∨ V7FirstDraw.Reached prog k c wire row) := by
  obtain ⟨pin,extracted⟩ :=
    V7Rom.accepted_first (Bool.and_eq_true_iff.mp ok).1 installed hrow accept (decoder ok)
  exact ⟨pin,extracted.imp_right (V7FirstDraw.reached (checks_entry ok))⟩

/-- info: 'Ix.Cert.Whir.V7System.checks_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checks_entry

/-- info: 'Ix.Cert.Whir.V7System.decoder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms decoder

/-- info: 'Ix.Cert.Whir.V7System.observed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms observed

/-- info: 'Ix.Cert.Whir.V7System.accepted_draw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted_draw

end Ix.Cert.Whir.V7System
