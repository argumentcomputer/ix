import Ix.Cert.Whir.SingleDigestAuditOnline
import Ix.Cert.Whir.SingleDigestHostFootprint

/-! # Online host and direct-envelope verification on one table

The host constructs its wire from the supplied statement and keys before
the body verifier reads that wire. Both modes preserve the deployed
Boolean decision. The bounds hold without assuming successful parsing.
-/

set_option autoImplicit false

namespace Ix.Cert.Whir.SingleDigest.Footprint.Online

open Cryptix.CertiFRI.Oracle (OracleComp)
open Ix.Cli.PureStarkVerifierKernel (v7Backend)
open Ix.Cli.PureStarkVerifier (aggrClaimsBytes)

variable (H : Oracle) (zk : Bool) (vk env : ByteArray) (idx : Nat) (c : Ix.Claim)

def vmJob : Job Bool :=
  (Host.vmJob idx c).bind fun wire => job zk vk wire env

theorem bound_vm :
    (vmJob zk vk env idx c).QueryBound (Host.cost (Ix.Claim.ser c) + budget env) :=
  (Host.bound_vm idx c).bind fun wire => bound_job zk vk wire env

theorem run_vm :
    (vmJob zk vk env idx c).run H = true ↔
      Direct.verify H zk vk (vmWire H idx c) env = .ok () := by
  rw [vmJob, OracleComp.run_bind, Host.run_vm, job_iff]

theorem installed_vm :
    (vmJob zk vk env idx c).run concrete = true ↔
      v7Backend.verifyV7Envelope zk vk (Ix.Cli.FormalAiur.ixvmClaimsBytes idx c) env = .ok () := by
  rw [run_vm, vmWire_concrete, Direct.installed]

variable (vmKey selfKey : ByteArray) (vmIdx : Nat) (statement : ByteArray)

/-- The identity key is distinct as a parameter from the envelope key.
The CLI may derive the hiding key from the loaded aggregation system. -/
def aggregateJob : Job Bool :=
  (Host.aggregateJob vmKey vmIdx selfKey idx statement).bind fun wire => job zk vk wire env

theorem bound_aggregate :
    (aggregateJob zk vk env idx vmKey selfKey vmIdx statement).QueryBound
      (Host.cost vmKey + Host.cost selfKey + 1 + Host.cost statement + budget env) :=
  (Host.bound_aggregate vmKey vmIdx selfKey idx statement).bind fun wire => bound_job zk vk wire env

theorem run_aggregate :
    (aggregateJob zk vk env idx vmKey selfKey vmIdx statement).run H = true ↔
      Direct.verify H zk vk
        (aggregateWire H (allowed H vmKey vmIdx selfKey idx) idx statement) env = .ok () := by
  rw [aggregateJob, OracleComp.run_bind, Host.run_aggregate, job_iff]

theorem installed_aggregate :
    (aggregateJob zk vk env idx vmKey selfKey vmIdx statement).run concrete = true ↔
      v7Backend.verifyV7Envelope zk vk
        (aggrClaimsBytes (Aggr.allowedBlob vmKey vmIdx selfKey idx) idx statement) env = .ok () := by
  rw [run_aggregate, aggregateWire_concrete, allowed_concrete, Direct.installed]

/-- Every reply record for the aggregate preserves the four host
addresses, the ordered public bytes and the Boolean verification
decision together. Repeated requests count against the same bound. -/
theorem aggregate_trace :
    let task := aggregateJob zk vk env idx vmKey selfKey vmIdx statement
    let log := calls H task
    log.length ≤ Host.cost vmKey + Host.cost selfKey + 1 + Host.cost statement + budget env ∧
      Agrees H log ∧ ∀ G, Agrees G log →
        allowed G vmKey vmIdx selfKey idx = allowed H vmKey vmIdx selfKey idx ∧
        aggregateWire G (allowed G vmKey vmIdx selfKey idx) idx statement =
          aggregateWire H (allowed H vmKey vmIdx selfKey idx) idx statement ∧
        task.run G = task.run H ∧ calls G task = log := by
  intro task log
  refine ⟨length_le (bound_aggregate ..), valid H task, fun G agrees => ?_⟩
  have host : Agrees G (calls H (Host.aggregateJob vmKey vmIdx selfKey idx statement)) := by
    intro e mem
    apply agrees e
    rw [show log = _ from calls_bind H (Host.aggregateJob vmKey vmIdx selfKey idx statement)
      (fun wire => job zk vk wire env)]
    exact List.mem_append.mpr (.inl mem)
  have addresses := (Host.aggregate_addresses vmKey vmIdx selfKey idx statement H).2 G host
  have wire := (Host.aggregate_footprint H vmKey vmIdx selfKey idx statement).1.2 G host
  exact ⟨(Prod.mk.inj (Prod.mk.inj (Prod.mk.inj addresses).2).2).1, wire, replay task agrees⟩

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Online.bound_vm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bound_vm
/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Online.run_vm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms run_vm
/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Online.installed_vm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms installed_vm
/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Online.bound_aggregate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bound_aggregate
/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Online.run_aggregate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms run_aggregate
/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Online.installed_aggregate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms installed_aggregate
/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Online.aggregate_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggregate_trace

end Ix.Cert.Whir.SingleDigest.Footprint.Online
