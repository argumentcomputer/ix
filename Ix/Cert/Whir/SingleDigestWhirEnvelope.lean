import Ix.Cert.Whir.SingleDigestWhirBound
import Ix.Cert.Whir.SingleDigest

/-! # A finite single-digest record for the complete F9 04 / F9 05 verifier

The input may fail any header, pin, framing or proof check. Replaying the
record preserves the entire return value, including the error on failure.
The key derivations, external claim, AIR and WHIR callbacks all use the
same table. Host B2M16 addresses are constructed before this entry point.
-/

set_option autoImplicit false

namespace Ix.Cert.Whir.SingleDigest.Footprint.WHIR

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Oracle (OracleComp)
open Cryptix.CertiWHIR Cryptix.CertiWHIR.Exec.Refines

open Cryptix.CertiWHIR.Hop4Air (hop3VkDigest64With hop4aVkDigest64With)
open Cryptix.CertiBlake2b.P3Bridge (ofP3Digest toP3Digest)
open Cryptix.CertiFRI.P3.Wire (encodeClaims decodeClaims)
open Ix.Cert.Whir.BoundVerifier
open private verifyEnvelopeCore backendWithOracle from Ix.Cert.Whir.BoundVerifier
open private derive3 derive4a from Ix.Cert.Whir.SingleDigest

namespace Recorded

variable {α β : Type} {H : Oracle} {m n : Nat}

theorem respect {f : Oracle → α} {g : Oracle → β} (a : Recorded H n f)
    (stable : ∀ G, f G = f H → g G = g H) : Recorded H n g := by
  obtain ⟨log, ⟨v, replay⟩, size⟩ := a
  exact ⟨log, ⟨v, fun G eq => stable G (replay G eq)⟩, size⟩

theorem readExcept {f : Except String α} {g : Oracle → α → Except String β}
    (b : ∀ v, Recorded H m (fun G => g G v)) :
    Recorded H m (fun G => f >>= g G) := by
  cases f with
  | error e => exact const _ _ _
  | ok v => exact b v

theorem bindExcept {f : Oracle → Except String α} {g : Oracle → α → Except String β}
    (a : Recorded H n f) (b : ∀ v, Recorded H m (fun G => g G v)) :
    Recorded H (n + m) (fun G => f G >>= g G) := by
  apply step (g := fun G v => v >>= g G) a
  exact readExcept b

theorem unlessGuard {p : Prop} [Decidable p] {x : α} {f : Oracle → α}
    (a : Recorded H n f) : Recorded H n (fun G => if p then f G else x) :=
  branch a (const _ _ _)

end Recorded

def claimProgram (wire : ByteArray) :
    Program 1 (fun G => claim G wire) := by
  unfold claim
  cases decodeClaims wire with
  | none => exact Program.const _ _
  | some rows =>
    exact (hashProgram .v7Claim (encodeClaims rows)).map fun d =>
      (Except.ok d.toBytes : Except String ByteArray)

theorem claim_recorded (H : Oracle) (wire : ByteArray) :
    Recorded H 1 (fun G => claim G wire) :=
  (claimProgram wire).recorded H

private abbrev Key := Cryptix.CertiBlake2b.Digest64

private def bridge (H : Oracle) (hdr : Header) (vk h3 : Key) : Option Key :=
  if hdr.viaM24Bridge then some (derive4a (whir H) hdr.preset vk h3) else none

private def thirdProgram (hdr : Header) (vk : Key) :
    Program 1 (fun G => derive3 (whir G) hdr.hop3Tier vk) := by
  unfold derive3 hop3VkDigest64With
  apply Program.map (g := ofP3Digest)
  apply hashProgram

private def fourthProgram (hdr : Header) (vk h3 : Key) :
    Program 1 (fun G => bridge G hdr vk h3) := by
  unfold bridge derive4a hop4aVkDigest64With
  apply Program.unlessGuard
  apply Program.map (g := some)
  apply Program.map (g := ofP3Digest)
  apply hashProgram

private def finish (H : Oracle) (hdr : Header) (vk cl : Key) (body : ByteArray)
    (h3 : Key) (h4a : Option Key) :=
  (h3, h4a, dispatch H hdr (toCryptixDigest64 vk) (toCryptixDigest64 cl)
    (toCryptixDigest64 h3) body (h4a.map toCryptixDigest64))

private def selected (H : Oracle) (hdr : Header) (vk cl : Key) (body : ByteArray) :=
  let h3 := derive3 (whir H) hdr.hop3Tier vk
  finish H hdr vk cl body h3 (bridge H hdr vk h3)

private def selectedProgram (hdr : Header) (vk cl : Key) (body : ByteArray) :
    Program (1 + (1 + 50927)) (fun G => selected G hdr vk cl body) := by
  refine Program.step (g := fun G h3 => finish G hdr vk cl body h3 (bridge G hdr vk h3))
    (thirdProgram hdr vk) ?_
  intro h3
  refine Program.step (g := fun G h4a => finish G hdr vk cl body h3 h4a)
    (fourthProgram hdr vk h3) ?_
  intro h4a
  unfold finish
  apply Program.snd
  apply Program.snd
  exact (dispatchProgram hdr _ _ _ _ _).mono (call_limit hdr)

/-- The largest schedule plus one claim query, one Hop 3 key query and
at most one Hop 4a key query. -/
def verifierCost : Nat := 50930

/-- Preserve the result and failure string produced after the cryptographic
callback. The correspondence below checks all returned fields. -/
private def finishResult (hdr : Header) (vk : Key) (size : Nat)
    (r : Key × Option Key × Bool) : Except String VerifiedWhirV2Envelope := do
  unless r.2.2 do
    throw s!"pure-Lean Option D2 WhirVerAir Hop-4 {if hdr.zk then "ZK (F9 05)" else "transparent (F9 04)"} verification failed"
  pure {
    header := hdr
    pinnedProgram? := Ix.Cert.Whir.PinnedAggrV7Program.ofVkDigest64? vk
    hop3VkDigest64 := r.1
    hop4aVkDigest64? := r.2.1
    boundPrevVkDigest64 := r.2.1.getD r.1
    hop3Params := hop3TierWhirParams hdr.hop3Tier
    hop4Params := hop4WhirParamsForHeader hdr
    envelopeBytes := size
  }

private def fullProgram (key wire envelope : ByteArray) :
    Program verifierCost (fun G => verifyEnvelopeCore (backendWithOracle (whir G))
      (claim G) (derive3 (whir G)) (derive4a (whir G)) key wire envelope true) := by
  unfold verifyEnvelopeCore verifierCost
  apply Program.guard
  apply Program.guard
  apply Program.readExcept
  rintro ⟨hdr, body⟩
  cases Cryptix.CertiBlake2b.Digest64.ofBytes? key with
  | none => exact Program.const _ _
  | some vk =>
    apply Program.guard
    apply Program.guard
    apply Program.bindExcept (m := 1 + (1 + 50927)) (claimProgram wire)
    intro bs
    cases Cryptix.CertiBlake2b.Digest64.ofBytes? bs with
    | none => exact Program.const _ _
    | some cl =>
      apply Program.guard
      apply Program.readExcept
      intro _
      apply Program.unlessGuard
      refine (selectedProgram hdr vk cl body).via (finishResult hdr vk envelope.size) ?_
      intro G
      rfl

def verifierProgram (key wire envelope : ByteArray) :
    Program verifierCost (fun G => verify G key wire envelope) := by
  unfold verify
  apply Program.bindExcept (m := 0) (fullProgram key wire envelope)
  intro _
  exact Program.const _ _

/-- A single tree, built from the three byte strings before the first
answer is received. Each branch requests one 64-byte digest. -/
def verifyJob (key wire envelope : ByteArray) : Job (Except String Header) :=
  (verifierProgram key wire envelope).job

theorem bound_verify (key wire envelope : ByteArray) :
    (verifyJob key wire envelope).QueryBound verifierCost :=
  (verifierProgram key wire envelope).bound

theorem run_verify (key wire envelope : ByteArray) (H : Oracle) :
    (verifyJob key wire envelope).run H = verify H key wire envelope :=
  (verifierProgram key wire envelope).run H

theorem run_installed (key wire envelope : ByteArray) :
    (verifyJob key wire envelope).run concrete =
      verifyBoundWhirEnvelopeV2Bytes key wire envelope := by
  rw [run_verify, verify_concrete]

/-- The same ordered record forces the same decisions, return value and
subsequent queries, including repeats. -/
theorem verify_calls (H : Oracle) (key wire envelope : ByteArray) :
    let job := verifyJob key wire envelope
    let log := calls H job
    Covers H (fun G => verify G key wire envelope) log ∧
      log.length ≤ verifierCost ∧ ∀ G, Agrees G log → calls G job = log :=
  ⟨covers H _ (run_verify key wire envelope), length_le (bound_verify key wire envelope),
    fun _ h => (replay _ h).2⟩

theorem recorded_verify (H : Oracle) (key wire envelope : ByteArray) :
    Recorded H verifierCost (fun G => verify G key wire envelope) :=
  (verifierProgram key wire envelope).recorded H

theorem verify_footprint (H : Oracle) (key wire envelope : ByteArray) :
    ∃ log, Covers H (fun G => verify G key wire envelope) log ∧ log.length ≤ verifierCost :=
  recorded_verify H key wire envelope

/-- Replay of the deployed byte verifier, including rejection results.
The table agreement requirement uses the same initialized-state and
full-message addresses for all protocol calls. -/
theorem installed_footprint (key wire envelope : ByteArray) :
    ∃ log, Agrees concrete log ∧
      (∀ G, Agrees G log → verify G key wire envelope =
        verifyBoundWhirEnvelopeV2Bytes key wire envelope) ∧
      log.length ≤ verifierCost := by
  obtain ⟨log, ⟨valid, replay⟩, size⟩ := verify_footprint concrete key wire envelope
  refine ⟨log, valid, ?_, size⟩
  rw [← verify_concrete]
  exact replay

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.WHIR.claim_recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms claim_recorded

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.WHIR.recorded_verify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms recorded_verify

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.WHIR.verify_footprint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_footprint

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.WHIR.installed_footprint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms installed_footprint

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.WHIR.bound_verify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bound_verify

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.WHIR.run_verify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms run_verify

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.WHIR.run_installed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms run_installed

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.WHIR.verify_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_calls

end Ix.Cert.Whir.SingleDigest.Footprint.WHIR
