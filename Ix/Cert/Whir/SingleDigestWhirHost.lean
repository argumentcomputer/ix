import Ix.Cert.Whir.SingleDigestWhirEnvelope
import Ix.Cert.Whir.SingleDigestHostFootprint

/-! # Replay of a complete bound WHIR call after host key checks

The two verification routes use the full public claim and the same
digest table for the identity, statement, optional Hop 2.5 narrowing
and verifier. The budget covers rejection as well as success.
-/

set_option autoImplicit false

namespace Ix.Cert.Whir.SingleDigest.Footprint.WHIR

open Ix.Cli.PureStarkVerifierKernel (v7Backend)
open Ix.Cli.PureStarkVerifier (aggrClaimsBytes)
open Ix.Cert.MultiStark.OuterCompact (serializeSingleClaimWords)
open Ix.Cert.IxVMBridge.WhirDispatch (narrowWords)

variable (H : Oracle) (pin wire env : ByteArray)

theorem narrow_recorded :
    Recorded H 1 (fun G => narrow G wire) := by
  unfold narrow
  apply Recorded.respect (claim_recorded H wire)
  intro G same
  rw [same]

theorem fixed_recorded :
    Recorded H (1 + verifierCost) (fun G => verifyFixed G pin wire env) := by
  unfold verifyFixed
  apply Recorded.bindExcept (narrow_recorded H wire)
  exact fun outer => recorded_verify H pin outer env

/-- Narrowing adds a single framed digest. It does not change the
separate host cost or the bound of the WHIR callback. -/
def routeCost (fixed : Bool) := if fixed then 1 + verifierCost else verifierCost

theorem route_limits : routeCost false = 50930 ∧ routeCost true = 50931 := ⟨rfl, rfl⟩

theorem route_recorded (fixed : Bool) :
    Recorded H (routeCost fixed) (fun G =>
      if fixed then verifyFixed G pin wire env else verify G pin wire env) := by
  cases fixed
  · exact recorded_verify H pin wire env
  · exact fixed_recorded H pin wire env

variable (fixed : Bool) (vmKey : ByteArray) (vmIdx : Nat) (selfKey : ByteArray)
  (idx : Nat) (statement : ByteArray)

def aggregateCost (fixed : Bool) (vmKey selfKey statement : ByteArray) : Nat :=
  Host.cost vmKey + Host.cost selfKey + 1 + Host.cost statement + routeCost fixed

/-- The second computation uses the wire that the first actually returned.
Every table agreeing with this record yields both the same host bytes and
the same verifier result. -/
theorem aggregate_recorded :
    Recorded H (aggregateCost fixed vmKey selfKey statement) (fun G =>
      (aggregateWire G (allowed G vmKey vmIdx selfKey idx) idx statement,
       verifyAggregate G fixed pin vmKey vmIdx selfKey idx statement env)) := by
  have initial : Recorded H (Host.cost vmKey + Host.cost selfKey + 1 + Host.cost statement)
      (fun G => aggregateWire G (allowed G vmKey vmIdx selfKey idx) idx statement) := by
    obtain ⟨covered, cost⟩ := Host.aggregate_footprint H vmKey vmIdx selfKey idx statement
    exact ⟨_, covered, cost.le⟩
  exact Recorded.step (g := fun G bytes => (bytes,
    if fixed then verifyFixed G pin bytes env else verify G pin bytes env)) initial
    ((route_recorded H pin _ env fixed).map fun result => (_, result))

theorem installed_aggregate :
    ∃ log, Agrees concrete log ∧ log.length ≤ aggregateCost fixed vmKey selfKey statement ∧
      ∀ G, Agrees G log →
        let raw := aggrClaimsBytes (Aggr.allowedBlob vmKey vmIdx selfKey idx) idx statement
        aggregateWire G (allowed G vmKey vmIdx selfKey idx) idx statement = raw ∧
        verifyAggregate G fixed pin vmKey vmIdx selfKey idx statement env =
          (if fixed then do
            let outer ← v7Backend.hop25NarrowClaimsBytes 1 raw
            v7Backend.verifyWhirV2Envelope pin outer env
           else v7Backend.verifyWhirV2Envelope pin raw env) := by
  obtain ⟨log, ⟨valid, replay⟩, cap⟩ :=
    aggregate_recorded concrete pin env fixed vmKey vmIdx selfKey idx statement
  refine ⟨log, valid, cap, fun G agree => ?_⟩
  obtain ⟨raw, result⟩ := Prod.mk.inj (replay G agree)
  rw [aggregateWire_concrete, allowed_concrete] at raw
  exact ⟨raw, result.trans (aggregate_concrete ..)⟩

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.WHIR.narrow_recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms narrow_recorded
/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.WHIR.fixed_recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_recorded
/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.WHIR.route_limits' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms route_limits
/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.WHIR.aggregate_recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggregate_recorded
/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.WHIR.installed_aggregate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms installed_aggregate

/-- Run the same narrowing and verifier callbacks as one decision tree. -/
def routeProgram (fixed : Bool) (pin wire env : ByteArray) :
    Program (routeCost fixed) (fun G =>
      if fixed then verifyFixed G pin wire env else verify G pin wire env) := by
  cases fixed
  · exact verifierProgram pin wire env
  · let narrowJob : Program 1 (fun G => narrow G wire) := by
      unfold narrow
      apply Program.bindExcept (m := 0) (claimProgram wire)
      intro d
      exact Program.const _ _
    exact Program.bindExcept (g := fun G outer => verify G pin outer env)
      narrowJob fun outer => verifierProgram pin outer env

/-- Build the complete job before receiving any digest. The last query
in the host prefix binds the statement supplied to this verification. -/
def aggregateProgram (fixed : Bool) (pin vmKey : ByteArray) (vmIdx : Nat)
    (selfKey : ByteArray) (idx : Nat) (statement env : ByteArray) :
    Program (aggregateCost fixed vmKey selfKey statement) (fun G =>
      (aggregateWire G (allowed G vmKey vmIdx selfKey idx) idx statement,
       verifyAggregate G fixed pin vmKey vmIdx selfKey idx statement env)) := by
  let host := Program.fromJob _ (Host.run_aggregate vmKey vmIdx selfKey idx statement)
    (Host.bound_aggregate vmKey vmIdx selfKey idx statement)
  exact Program.step (g := fun G bytes => (bytes,
    if fixed then verifyFixed G pin bytes env else verify G pin bytes env)) host fun bytes =>
      (routeProgram fixed pin bytes env).map fun result => (bytes, result)

theorem bound_aggregate :
    (aggregateProgram fixed pin vmKey vmIdx selfKey idx statement env).job.QueryBound
      (aggregateCost fixed vmKey selfKey statement) :=
  (aggregateProgram fixed pin vmKey vmIdx selfKey idx statement env).bound

theorem run_aggregate :
    (aggregateProgram fixed pin vmKey vmIdx selfKey idx statement env).job.run H =
      (aggregateWire H (allowed H vmKey vmIdx selfKey idx) idx statement,
       verifyAggregate H fixed pin vmKey vmIdx selfKey idx statement env) :=
  (aggregateProgram fixed pin vmKey vmIdx selfKey idx statement env).run H

theorem run_aggregate_installed :
    (aggregateProgram fixed pin vmKey vmIdx selfKey idx statement env).job.run concrete =
      (let raw := aggrClaimsBytes (Aggr.allowedBlob vmKey vmIdx selfKey idx) idx statement
       (raw, if fixed then do
          let outer ← v7Backend.hop25NarrowClaimsBytes 1 raw
          v7Backend.verifyWhirV2Envelope pin outer env
        else v7Backend.verifyWhirV2Envelope pin raw env)) := by
  rw [run_aggregate, aggregate_concrete, aggregateWire_concrete, allowed_concrete]

/-- Agreement fixes the next address as well as the answer at every
position, even on a failing branch. -/
theorem aggregate_calls :
    let job := (aggregateProgram fixed pin vmKey vmIdx selfKey idx statement env).job
    let log := calls H job
    log.length ≤ aggregateCost fixed vmKey selfKey statement ∧
      Covers H (fun G => verifyAggregate G fixed pin vmKey vmIdx selfKey idx statement env) log ∧
      ∀ G, Agrees G log → calls G job = log := by
  intro job log
  refine ⟨length_le (bound_aggregate ..), ⟨valid H job, ?_⟩, fun _ h => (replay job h).2⟩
  intro G h
  have eq := (replay job h).1
  unfold job at eq
  rw [run_aggregate, run_aggregate] at eq
  exact (Prod.mk.inj eq).2

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.WHIR.bound_aggregate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bound_aggregate
/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.WHIR.run_aggregate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms run_aggregate
/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.WHIR.run_aggregate_installed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms run_aggregate_installed
/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.WHIR.aggregate_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggregate_calls

end Ix.Cert.Whir.SingleDigest.Footprint.WHIR
