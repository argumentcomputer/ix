import Ix.Cert.Whir.SingleDigestAuditLimits
import Ix.Cert.Whir.SingleDigestHostFootprint

/-! # Replay of direct VM and aggregate claims on the same digest table

The record includes the B2M16 tree of the original statement and, for a
recursive claim, the two key trees and the identity blob. The exact host
output is the input to the direct verifier. A verified record reproduces
both the wire and the successful decision. The bound depends only on bytes.
-/

set_option autoImplicit false

namespace Ix.Cert.Whir.SingleDigest.Footprint

open Ix.Cli.PureStarkVerifierKernel (v7Backend)
open Ix.Cli.PureStarkVerifier (aggrClaimsBytes)
open private compose from Ix.Cert.Whir.SingleDigestExecution

variable {H : Oracle} {zk : Bool} {vk env vmKey selfKey statement : ByteArray}
  {idx vmIdx : Nat} {c : Ix.Claim}

private theorem withHost {build : Oracle → ByteArray} {prefixLog : List Entry} {cost : Nat}
    (made : Covers H build prefixLog) (size : prefixLog.length = cost)
    (ok : Direct.verify H zk vk (build H) env = .ok ()) :
    ∃ suffix : List Entry,
      (prefixLog ++ suffix).length ≤ cost + envelopeCost zk vk env ∧
      Covers H (fun G => (build G, Direct.verify G zk vk (build G) env)) (prefixLog ++ suffix) := by
  obtain ⟨_, _, bound, replay⟩ := bounded_execution ok
  refine ⟨_, ?_, compose made replay ?_⟩
  · rw [List.length_append, size]
    exact Nat.add_le_add_left bound _
  · intro G wire result
    rw [wire, result]

theorem vm_execution (ok : Direct.verify H zk vk (vmWire H idx c) env = .ok ()) :
    ∃ suffix : List Entry,
      let log := calls H (Host.vmJob idx c) ++ suffix
      log.length ≤ Host.cost (Ix.Claim.ser c) + envelopeCost zk vk env ∧
      Covers H (fun G => (vmWire G idx c, Direct.verify G zk vk (vmWire G idx c) env)) log :=
  withHost (Host.vm_footprint H idx c).1 (Host.vm_footprint H idx c).2 ok

/-- The identity uses the recursive key. In a hiding run the verifier can
load a separate layout-9 key after the host builds the claim bytes. -/
theorem aggregate_execution
    (ok : Direct.verify H zk vk
      (aggregateWire H (allowed H vmKey vmIdx selfKey idx) idx statement) env = .ok ()) :
    ∃ suffix : List Entry,
      let log := calls H (Host.aggregateJob vmKey vmIdx selfKey idx statement) ++ suffix
      log.length ≤ Host.cost vmKey + Host.cost selfKey + 1 + Host.cost statement + envelopeCost zk vk env ∧
      Covers H (fun G =>
        let wire := aggregateWire G (allowed G vmKey vmIdx selfKey idx) idx statement
        (wire, Direct.verify G zk vk wire env)) log := by
  obtain ⟨made, len⟩ := Host.aggregate_footprint H vmKey vmIdx selfKey idx statement
  exact withHost made len ok

theorem installed_vm
    (ok : v7Backend.verifyV7Envelope zk vk (Ix.Cli.FormalAiur.ixvmClaimsBytes idx c) env = .ok ()) :
    ∃ log : List Entry, log.length ≤ Host.cost (Ix.Claim.ser c) + envelopeCost zk vk env ∧
      log.length < Host.cost (Ix.Claim.ser c) + 2 ^ 40 ∧
      Agrees concrete log ∧ ∀ G, Agrees G log →
        vmWire G idx c = Ix.Cli.FormalAiur.ixvmClaimsBytes idx c ∧
        Direct.verify G zk vk (vmWire G idx c) env = .ok () := by
  rw [← Direct.installed, ← vmWire_concrete] at ok
  obtain ⟨_, size, valid, replay⟩ := vm_execution ok
  have cap := lt_of_le_of_lt ((Limits.accepted_cost ok).trans (Limits.upper _)) Limits.uniform
  refine ⟨_, size, lt_of_le_of_lt size (Nat.add_lt_add_left cap _), valid, fun G agree => ?_⟩
  obtain ⟨wire, result⟩ := Prod.mk.inj (replay G agree)
  rw [← vmWire_concrete]
  exact ⟨wire, result.trans ok⟩

theorem installed_aggregate
    (ok : v7Backend.verifyV7Envelope zk vk
      (aggrClaimsBytes (Aggr.allowedBlob vmKey vmIdx selfKey idx) idx statement) env = .ok ()) :
    ∃ log : List Entry,
      log.length ≤ Host.cost vmKey + Host.cost selfKey + 1 + Host.cost statement + envelopeCost zk vk env ∧
      log.length < Host.cost vmKey + Host.cost selfKey + 1 + Host.cost statement + 2 ^ 40 ∧
      Agrees concrete log ∧ ∀ G, Agrees G log →
        let wire := aggregateWire G (allowed G vmKey vmIdx selfKey idx) idx statement
        wire = aggrClaimsBytes (Aggr.allowedBlob vmKey vmIdx selfKey idx) idx statement ∧
        Direct.verify G zk vk wire env = .ok () := by
  rw [← Direct.installed, ← aggregateWire_concrete, ← allowed_concrete] at ok
  obtain ⟨_, size, valid, replay⟩ := aggregate_execution ok
  have cap := lt_of_le_of_lt ((Limits.accepted_cost ok).trans (Limits.upper _)) Limits.uniform
  refine ⟨_, size, lt_of_le_of_lt size (Nat.add_lt_add_left cap _), valid, fun G agree => ?_⟩
  obtain ⟨wire, result⟩ := Prod.mk.inj (replay G agree)
  rw [← aggregateWire_concrete, ← allowed_concrete]
  exact ⟨wire, result.trans ok⟩

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.vm_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vm_execution
/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.aggregate_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggregate_execution
/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.installed_vm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms installed_vm
/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.installed_aggregate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms installed_aggregate

end Ix.Cert.Whir.SingleDigest.Footprint
