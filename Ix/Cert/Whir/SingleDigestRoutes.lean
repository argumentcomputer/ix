import Ix.Cert.Whir.SingleDigestDomain
import Ix.Cert.Whir.SingleDigestAuditHost
import Ix.Cert.Whir.SingleDigestWhirHost

/-! # A common finite address type for the four online host routes

Each output index selects an entire request, including the statement,
keys and proof envelope. A separate family supplies caller addresses.
All jobs share the initialized-state and byte-message addresses. The
direct routes return the deployed Boolean decision. The WHIR routes
retain the raw host wire and the complete header or error.
-/

set_option autoImplicit false

namespace Ix.Cert.Whir.SingleDigest.Footprint.Routes

open Cryptix.CertiFRI.P3 (Digest64)
open Cryptix.CertiFRI.Oracle (OracleComp)
open Ix.Cli.PureStarkVerifierKernel (v7Backend)
open Ix.Cli.PureStarkVerifier (aggrClaimsBytes)

/-- Both key digests and indices are bound into the aggregation identity.
The identity's self key remains separate from the envelope verification key. -/
structure Aggregate where
  vmKey : ByteArray
  vmIdx : Nat
  selfKey : ByteArray
  idx : Nat
  statement : ByteArray

inductive Request
  | vm (zk : Bool) (vk env : ByteArray) (idx : Nat) (claim : Ix.Claim)
  | direct (zk : Bool) (vk env : ByteArray) (a : Aggregate)
  | whir (pin env : ByteArray) (a : Aggregate)
  | fixed (pin env : ByteArray) (a : Aggregate)

abbrev BoundResult := ByteArray × Except String WHIR.Header

def Result : Request → Type
  | .vm .. | .direct .. => Bool
  | .whir .. | .fixed .. => BoundResult

private def boundJob (fixed : Bool) (pin env : ByteArray) (a : Aggregate) : Job BoundResult :=
  (WHIR.aggregateProgram fixed pin a.vmKey a.vmIdx a.selfKey a.idx a.statement env).job

def job : (r : Request) → Job (Result r)
  | .vm zk vk env idx c => Online.vmJob zk vk env idx c
  | .direct zk vk env a =>
    Online.aggregateJob zk vk env a.idx a.vmKey a.selfKey a.vmIdx a.statement
  | .whir pin env a => boundJob false pin env a
  | .fixed pin env a => boundJob true pin env a

def Aggregate.wire (a : Aggregate) (H : Oracle) : ByteArray :=
  aggregateWire H (allowed H a.vmKey a.vmIdx a.selfKey a.idx) a.idx a.statement

private def boundResult (H : Oracle) (fixed : Bool) (pin env : ByteArray) (a : Aggregate) :
    BoundResult :=
  (a.wire H, verifyAggregate H fixed pin a.vmKey a.vmIdx a.selfKey a.idx a.statement env)

def run (H : Oracle) : (r : Request) → Result r
  | .vm zk vk env idx c => Online.accepted (Direct.verify H zk vk (vmWire H idx c) env)
  | .direct zk vk env a => Online.accepted (Direct.verify H zk vk (a.wire H) env)
  | .whir pin env a => boundResult H false pin env a
  | .fixed pin env a => boundResult H true pin env a

def Aggregate.raw (a : Aggregate) : ByteArray :=
  aggrClaimsBytes (Aggr.allowedBlob a.vmKey a.vmIdx a.selfKey a.idx) a.idx a.statement

def installed : (r : Request) → Result r
  | .vm zk vk env idx c =>
    Online.accepted (v7Backend.verifyV7Envelope zk vk (Ix.Cli.FormalAiur.ixvmClaimsBytes idx c) env)
  | .direct zk vk env a => Online.accepted (v7Backend.verifyV7Envelope zk vk a.raw env)
  | .whir pin env a => (a.raw, v7Backend.verifyWhirV2Envelope pin a.raw env)
  | .fixed pin env a =>
    (a.raw, do
      let outer ← v7Backend.hop25NarrowClaimsBytes 1 a.raw
      v7Backend.verifyWhirV2Envelope pin outer env)

theorem job_run (H : Oracle) (r : Request) : (job r).run H = run H r := by
  cases r with
  | vm zk vk env idx c =>
    change (Online.vmJob zk vk env idx c).run H =
      Online.accepted (Direct.verify H zk vk (vmWire H idx c) env)
    rw [Online.vmJob, OracleComp.run_bind, Host.run_vm, Online.run_job]
  | direct zk vk env a =>
    change (Online.aggregateJob zk vk env a.idx a.vmKey a.selfKey a.vmIdx a.statement).run H =
      Online.accepted (Direct.verify H zk vk (a.wire H) env)
    rw [Online.aggregateJob, OracleComp.run_bind, Host.run_aggregate, Online.run_job, Aggregate.wire]
  | whir pin env a =>
    exact (WHIR.aggregateProgram false pin a.vmKey a.vmIdx a.selfKey a.idx a.statement env).run H
  | fixed pin env a =>
    exact (WHIR.aggregateProgram true pin a.vmKey a.vmIdx a.selfKey a.idx a.statement env).run H

theorem job_installed (r : Request) : (job r).run concrete = installed r := by
  rw [job_run]
  cases r <;> simp only [run, installed, boundResult, Aggregate.wire, Aggregate.raw,
    vmWire_concrete, aggregateWire_concrete, allowed_concrete, Direct.installed,
    aggregate_concrete, Bool.false_eq_true, ↓reduceIte] <;> rfl

def Aggregate.hostCost (a : Aggregate) :=
  Host.cost a.vmKey + Host.cost a.selfKey + 1 + Host.cost a.statement

def hostCost : Request → Nat
  | .vm _ _ _ _ c => Host.cost (Ix.Claim.ser c)
  | .direct _ _ _ a | .whir _ _ a | .fixed _ _ a => a.hostCost

def bodyCost : Request → Nat
  | .vm _ _ env _ _ | .direct _ _ env _ => Online.budget env
  | .whir .. => WHIR.routeCost false
  | .fixed .. => WHIR.routeCost true

def cost (r : Request) := hostCost r + bodyCost r

theorem job_bound (r : Request) : (job r).QueryBound (cost r) := by
  cases r with
  | vm zk vk env idx c => exact Online.bound_vm zk vk env idx c
  | direct zk vk env a =>
    exact Online.bound_aggregate zk vk env a.idx a.vmKey a.selfKey a.vmIdx a.statement
  | whir pin env a =>
    exact (WHIR.aggregateProgram false pin a.vmKey a.vmIdx a.selfKey a.idx a.statement env).bound
  | fixed pin env a =>
    exact (WHIR.aggregateProgram true pin a.vmKey a.vmIdx a.selfKey a.idx a.statement env).bound

theorem body_limit (r : Request) : bodyCost r < 2 ^ 40 := by
  cases r with
  | vm _ _ env _ _ | direct _ _ env _ =>
    exact lt_of_le_of_lt (Online.budget_upper env) Limits.uniform
  | whir _ _ _ =>
    change WHIR.routeCost false < 2 ^ 40
    decide
  | fixed _ _ _ =>
    change WHIR.routeCost true < 2 ^ 40
    decide

section Family

variable {ι κ : Type} (outputs : ι → Request) (extra : κ → Input)

def Answer : ι ⊕ κ → Type
  | .inl i => Result (outputs i)
  | .inr _ => Digest64

/-- The extra singleton jobs include addresses in the domain without
charging them to any verifier job. A caller may request them explicitly. -/
def tasks : (i : ι ⊕ κ) → Job (Answer outputs i)
  | .inl i => job (outputs i)
  | .inr k => .queryBind (extra k) .pure

abbrev Site := Domain.Site (tasks outputs extra)
abbrev Computation (α : Type) := OracleComp (fun _ : Site outputs extra => Digest64) α

def original : Site outputs extra ↪ Input := Domain.original (tasks outputs extra)

def table (H : Oracle) : Site outputs extra → Digest64 :=
  fun x => H (original outputs extra x)

theorem range_iff (x : Input) :
    x ∈ _root_.Set.range (original outputs extra) ↔
      (∃ i, x ∈ Domain.inputs (job (outputs i))) ∨ (∃ k, x = extra k) := by
  rw [original, Domain.original_range]
  constructor
  · rintro ⟨i | k, hit⟩
    · exact .inl ⟨i, hit⟩
    · refine .inr ⟨k, ?_⟩
      change x ∈ Domain.inputs (α := Digest64) (.queryBind (extra k) .pure) at hit
      simpa only [Domain.inputs, _root_.Set.mem_insert_iff, _root_.Set.mem_iUnion,
        _root_.Set.notMem_empty, exists_false, or_false] using hit
  · rintro (⟨i, hit⟩ | ⟨k, rfl⟩)
    · exact ⟨.inl i, hit⟩
    · exact ⟨.inr k, _root_.Set.mem_insert _ _⟩

def addressOf (k : κ) : Site outputs extra :=
  ⟨extra k, _root_.Set.mem_iUnion.mpr ⟨.inr k, _root_.Set.mem_insert _ _⟩⟩

theorem original_address (k : κ) :
    original outputs extra (addressOf outputs extra k) = extra k := rfl

theorem address_eq (k l : κ) :
    addressOf outputs extra k = addressOf outputs extra l ↔ extra k = extra l :=
  (original outputs extra).injective.eq_iff.symm

def check (i : ι) : Computation outputs extra (Result (outputs i)) :=
  Domain.onSite (tasks outputs extra) (.inl i)

theorem lift_check (i : ι) :
    (check outputs extra i).mapQueries (Y' := fun _ : Input => Digest64)
      (original outputs extra) (fun _ d => d) = job (outputs i) :=
  Domain.onSite_lift (tasks outputs extra) (.inl i)

theorem check_run (i : ι) (H : Oracle) :
    (check outputs extra i).run (table outputs extra H) = run H (outputs i) :=
  (Domain.onSite_run (tasks outputs extra) (.inl i) H).trans (job_run H (outputs i))

theorem check_installed (i : ι) :
    (check outputs extra i).run (table outputs extra concrete) = installed (outputs i) :=
  (Domain.onSite_run (tasks outputs extra) (.inl i) concrete).trans (job_installed (outputs i))

theorem check_calls (i : ι) (H : Oracle) :
    (Domain.trace (table outputs extra H) (check outputs extra i)).map
      (Prod.map (original outputs extra) id) = calls H (job (outputs i)) :=
  Domain.onSite_calls (tasks outputs extra) (.inl i) H

theorem check_bound (i : ι) :
    (check outputs extra i).QueryBound (cost (outputs i)) :=
  (Domain.onSite_bound (tasks outputs extra) (.inl i) _).mpr (job_bound (outputs i))

/-- A single full table realizes every caller address and every route
on the finite site, simultaneously. -/
theorem extend (F : Site outputs extra → Digest64) :
    ∃ H : Oracle, (∀ s, H (original outputs extra s) = F s) ∧
      (∀ k, H (extra k) = F (addressOf outputs extra k)) ∧
      ∀ i, (check outputs extra i).run F = run H (outputs i) := by
  obtain ⟨H, same, all⟩ := Domain.extend_table (tasks outputs extra) F
  exact ⟨H, same, fun k => same (addressOf outputs extra k),
    fun i => (all (.inl i)).trans (job_run H (outputs i))⟩

/-- The cap depends on the whole finite family, before an output is selected.
Only the host contribution needs a size bound from that family. -/
def cap [Fintype ι] : Nat := max 1 (Finset.univ.sup fun i => cost (outputs i))

theorem cost_le [Fintype ι] (i : ι) : cost (outputs i) ≤ cap outputs :=
  (Finset.le_sup (f := fun j => cost (outputs j)) (Finset.mem_univ i)).trans (le_max_right _ _)

theorem uniform [Fintype ι] (i : ι) :
    (check outputs extra i).QueryBound (cap outputs) :=
  (check_bound outputs extra i).mono (cost_le outputs i)

theorem uniform_tasks [Fintype ι] (i : ι ⊕ κ) :
    (tasks outputs extra i).QueryBound (cap outputs) := by
  cases i with
  | inl i => exact (job_bound _).mono (cost_le outputs i)
  | inr k =>
    have one : (tasks outputs extra (.inr k)).QueryBound 1 :=
      fun _ => OracleComp.queryBound_pure _ _
    exact one.mono (le_max_left _ _)

theorem cap_upper [Fintype ι] :
    cap outputs < (Finset.univ.sup fun i => hostCost (outputs i)) + 2 ^ 40 := by
  unfold cap
  apply max_lt
  · omega
  · refine (Finset.sup_lt_iff (by change 0 < _; omega)).mpr ?_
    intro i mem
    exact Nat.add_lt_add_of_le_of_lt (Finset.le_sup (f := fun j => hostCost (outputs j)) mem)
      (body_limit (outputs i))

theorem site_card [Fintype ι] [Fintype κ] :
    Fintype.card (Site outputs extra) ≤ (Fintype.card ι + Fintype.card κ) *
      Domain.treeLimit (cap outputs) := by
  have bound := Domain.site_card (tasks outputs extra) (fun _ => cap outputs)
    (uniform_tasks outputs extra)
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_sum] at bound
  exact bound

/-- The output index can be selected by an adaptive computation on
the same site. Return both the chosen index and its complete result. -/
def select (pick : Computation outputs extra ι) :
    Computation outputs extra (Σ i, Result (outputs i)) :=
  pick.bind fun i => (check outputs extra i).bind fun r => .pure ⟨i, r⟩

theorem select_run (pick : Computation outputs extra ι) (H : Oracle) :
    let G := table outputs extra H
    let i := pick.run G
    (select outputs extra pick).run G = ⟨i, run H (outputs i)⟩ := by
  simp only [select, OracleComp.run_bind, OracleComp.run_pure, check_run]

theorem select_installed (pick : Computation outputs extra ι) :
    let G := table outputs extra concrete
    let i := pick.run G
    (select outputs extra pick).run G = ⟨i, installed (outputs i)⟩ := by
  simp only [select, OracleComp.run_bind, OracleComp.run_pure, check_installed]

theorem select_bound [Fintype ι] {n : Nat} {pick : Computation outputs extra ι}
    (h : pick.QueryBound n) :
    (select outputs extra pick).QueryBound (n + cap outputs) :=
  h.bind fun i => (uniform outputs extra i).bind (m := 0) fun _ => OracleComp.queryBound_pure _ _

/-- The caller may read an extra address to choose between arbitrary
requests, including routes with different result types. -/
def choose (k : κ) (which : Digest64 → ι) : Computation outputs extra ι :=
  .queryBind (addressOf outputs extra k) fun d => .pure (which d)

theorem choose_run (k : κ) (which : Digest64 → ι) (H : Oracle) :
    let i := which (H (extra k))
    (select outputs extra (choose outputs extra k which)).run (table outputs extra H) =
      ⟨i, run H (outputs i)⟩ :=
  select_run outputs extra _ H

theorem choose_bound [Fintype ι] (k : κ) (which : Digest64 → ι) :
    (select outputs extra (choose outputs extra k which)).QueryBound (1 + cap outputs) :=
  select_bound outputs extra (n := 1) (fun _ => OracleComp.queryBound_pure _ _)

end Family

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Routes.job_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms job_run

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Routes.job_installed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms job_installed

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Routes.job_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms job_bound

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Routes.range_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms range_iff

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Routes.check_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms check_run

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Routes.check_installed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms check_installed

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Routes.check_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms check_calls

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Routes.extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extend

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Routes.uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uniform

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Routes.cap_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cap_upper

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Routes.site_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms site_card

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Routes.select_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms select_run

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Routes.select_installed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms select_installed

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Routes.select_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms select_bound

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Routes.choose_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms choose_run

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Routes.choose_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms choose_bound

end Ix.Cert.Whir.SingleDigest.Footprint.Routes
