import Ix.Cert.Whir.SingleDigestRoutes
import CryptixProofs.CertiFRI.Qrom.StdEquiv

/-! # Recording the selected online verifier at a single-digest interface

The saved adversary register selects the complete request. The verifier
charges the family cap, regardless of the selected route. An outcome
retains its index, the direct Boolean or the full WHIR wire and result.
This is a recording reduction. It does not bound the probability of the
recorded event.
-/

set_option autoImplicit false

namespace Ix.Cert.Whir.SingleDigest.Footprint.Recording

open scoped Classical
open Cryptix.CertiFRI.P3 (Digest64 card_digest64)
open Cryptix.CertiFRI.P3.V7 (V7Challenger)
open Cryptix.CertiFRI.Oracle (OracleComp Log)
open Cryptix.CertiFRI.Qrom
open Routes (Site Request Result)

private def xor (a b : Digest64) : Digest64 :=
  ⟨a.w0 ^^^ b.w0, a.w1 ^^^ b.w1, a.w2 ^^^ b.w2, a.w3 ^^^ b.w3,
    a.w4 ^^^ b.w4, a.w5 ^^^ b.w5, a.w6 ^^^ b.w6, a.w7 ^^^ b.w7⟩

private theorem twice (a b : Digest64) : xor (xor a b) b = a := by
  cases a
  cases b
  simp [xor]

def permutation (u : Digest64) : Equiv.Perm Digest64 where
  toFun d := xor d u
  invFun d := xor d u
  left_inv d := twice d u
  right_inv d := twice d u

theorem perm_zero (u : Digest64) : permutation u V7Challenger.zeroDigest = u := by
  cases u
  simp [permutation, xor, V7Challenger.zeroDigest]

def accepted : (r : Request) → Result r → Prop
  | .vm .. | .direct .. => fun b => b = true
  | .whir .. | .fixed .. => fun p => ∃ hdr, p.2 = .ok hdr

variable {ι κ W : Type} (outputs : ι → Request) (extra : κ → Input)

abbrev Register (W : Type) := Site outputs extra × (Digest64 × W)
abbrev Values := Σ i, Result (outputs i)
abbrev Replies := Site outputs extra → Digest64

variable (pick : Register outputs extra W → ι)

def program (a : Register outputs extra W) : Routes.Computation outputs extra (Values outputs) :=
  Routes.select outputs extra (.pure (pick a))

theorem program_run (a : Register outputs extra W) (L : Replies outputs extra) :
    (program outputs extra pick a).run L =
      ⟨pick a, (Routes.check outputs extra (pick a)).run L⟩ := by
  simp only [program, Routes.select, OracleComp.run_bind, OracleComp.run_pure]

theorem program_installed (a : Register outputs extra W) :
    (program outputs extra pick a).run (Routes.table outputs extra concrete) =
      ⟨pick a, Routes.installed (outputs (pick a))⟩ := by
  rw [program_run, Routes.check_installed]

variable (valid : ∀ i, Result (outputs i) → Prop)

/-- Acceptance and failure of an arbitrary validity predicate on the
same selected index and complete result. -/
def invalidAcceptance (a : Register outputs extra W) (L : Replies outputs extra) : Prop :=
  let i := pick a
  let r := (Routes.check outputs extra i).run L
  accepted (outputs i) r ∧ ¬valid i r

theorem invalid_on_table (a : Register outputs extra W) (H : Oracle) :
    invalidAcceptance outputs extra pick valid a (Routes.table outputs extra H) ↔
      let i := pick a
      accepted (outputs i) (Routes.run H (outputs i)) ∧ ¬valid i (Routes.run H (outputs i)) := by
  simp only [invalidAcceptance, Routes.check_run]

theorem invalid_installed (a : Register outputs extra W) :
    invalidAcceptance outputs extra pick valid a (Routes.table outputs extra concrete) ↔
      let i := pick a
      accepted (outputs i) (Routes.installed (outputs i)) ∧ ¬valid i (Routes.installed (outputs i)) := by
  simp only [invalidAcceptance, Routes.check_installed]

/-- Extension constrains only entries actually present. It never picks
a query address or supplies an answer to a missing recorded request. -/
def Extends (D : Site outputs extra → Option Digest64) (H : Oracle) : Prop :=
  ∀ x y, D x = some y → H (Routes.original outputs extra x) = y

theorem has_extension (D : Site outputs extra → Option Digest64) :
    ∃ H, Extends outputs extra D H := by
  let L := fun x => (D x).getD V7Challenger.zeroDigest
  obtain ⟨H, same, _⟩ := Routes.extend outputs extra L
  refine ⟨H, fun x y present => ?_⟩
  rw [same]
  exact congrArg (fun u : Option Digest64 => u.getD V7Challenger.zeroDigest) present

private theorem check_outcome (a : Register outputs extra W) {r : Result (outputs (pick a))}
    {l : Log (fun _ : Site outputs extra => Digest64)}
    (out : OracleComp.Outcome (program outputs extra pick a) [] ⟨pick a, r⟩ l) :
    OracleComp.Outcome (Routes.check outputs extra (pick a)) [] r l := by
  unfold program Routes.select at out
  rw [OracleComp.pure_bind, OracleComp.outcome_bind] at out
  obtain ⟨v, mid, ran, ret⟩ := out
  obtain ⟨same, logEq⟩ := OracleComp.outcome_pure.mp ret
  have values : r = v := eq_of_heq (Sigma.mk.inj same).2
  rw [values, logEq]
  exact ran

private theorem trace_logged {S : _root_.Set Input} [DecidableEq S] {α : Type}
    {job : Domain.Restricted S α} {r : α} {before after : Log (fun _ : S => Digest64)}
    (ran : OracleComp.Outcome job before r after) (L : S → Digest64)
    (answers : ∀ x y, after.dlookup x = some y → L x = y) :
    ∀ e ∈ Domain.trace L job, after.dlookup e.1 = some e.2 := by
  induction job generalizing before with
  | pure _ => simp [Domain.trace]
  | queryBind x next ih =>
    obtain ⟨v, mid, queried, tail⟩ := OracleComp.outcome_queryBind.mp ran
    have seen := OracleComp.dlookup_of_prefix queried.dlookup_query tail.prefix
    have value := answers x v seen
    rw [Domain.trace, value]
    intro e mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact seen
    · exact ih v tail e later

variable [Fintype ι]

theorem program_bound (a : Register outputs extra W) :
    (program outputs extra pick a).QueryBound (Routes.cap outputs) := by
  have bound :=
    (Routes.select_bound outputs extra (pick := .pure (pick a)) (n := 0)
      (OracleComp.queryBound_pure _ _))
  rw [Nat.zero_add] at bound
  exact bound

abbrev State (W : Type) := VerState (Site outputs extra) Digest64 W (Routes.cap outputs)
abbrev Compressed (W : Type) := COState (State outputs extra W) (Site outputs extra) Digest64

/-- The log records the selected job's actual result. Every entry in
that log must be present in this very compressed database. -/
def recorded (s : Compressed outputs extra W) : Prop :=
  let a := verSavedAdv s.1
  let i := pick a
  ∃ (r : Result (outputs i)) (l : Log (fun _ : Site outputs extra => Digest64)),
    accepted (outputs i) r ∧ ¬valid i r ∧
    OracleComp.Outcome (program outputs extra pick a) [] ⟨i, r⟩ l ∧
    ∀ x y, l.dlookup x = some y → s.2 x = some y

/-- Every completion of the recorded entries recovers the same typed
result. Each occurrence in the chronological byte-addressed trace,
including repeats, has its full digest present in this database. -/
theorem recorded_replay (s : Compressed outputs extra W)
    (h : recorded outputs extra pick valid s) :
    let i := pick (verSavedAdv s.1)
    ∃ r : Result (outputs i), accepted (outputs i) r ∧ ¬valid i r ∧
      (∃ H, Extends outputs extra s.2 H) ∧
      ∀ H, Extends outputs extra s.2 H →
        Routes.run H (outputs i) = r ∧
        ∀ e ∈ calls H (Routes.job (outputs i)),
          ∃ x, Routes.original outputs extra x = e.1 ∧ s.2 x = some e.2 := by
  intro i
  obtain ⟨r, log, ok, bad, out, db⟩ := h
  have ran := check_outcome outputs extra pick _ out
  refine ⟨r, ok, bad, has_extension outputs extra s.2, fun H ext => ?_⟩
  have answers : ∀ x y, log.dlookup x = some y → Routes.table outputs extra H x = y :=
    fun x y seen => ext x y (db x y seen)
  refine ⟨(Routes.check_run outputs extra i H).symm.trans (ran.run_eq answers), ?_⟩
  intro e mem
  rw [← Routes.check_calls outputs extra i H] at mem
  obtain ⟨p, seen, rfl⟩ := List.mem_map.mp mem
  exact ⟨p.1, rfl, db p.1 p.2 (trace_logged ran _ answers p seen)⟩

private def traceEvent (s : State outputs extra W) : Prop :=
  let a := verSavedAdv s
  let ans := trYFun V7Challenger.zeroDigest (verTrY s)
  ∃ L : Replies outputs extra, invalidAcceptance outputs extra pick valid a L ∧
    (∀ k, verTrX s k = nextQueryAt ans k.val (program outputs extra pick a)) ∧
    ∀ k x, verTrX s k = some x → verTrY s k = L x

private theorem trace_recorded (s : Compressed outputs extra W)
    (h : traceEvent outputs extra pick valid s.1 ∧
      ∀ k x, verTrX s.1 k = some x → s.2 x = some (verTrY s.1 k)) :
    recorded outputs extra pick valid s := by
  obtain ⟨⟨L, success, next, answers⟩, present⟩ := h
  let a := verSavedAdv s.1
  let ans := trYFun V7Challenger.zeroDigest (verTrY s.1)
  have ans_at (k : Nat) (hk : k < Routes.cap outputs) :
      ans k = verTrY s.1 ⟨k, hk⟩ := by
    simp only [ans, trYFun, hk, ↓reduceDIte]
  have read : ∀ k < Routes.cap outputs, ∀ x,
      nextQueryAt ans k (program outputs extra pick a) = some x → ans k = L x := by
    intro k hk x q
    exact (ans_at k hk).trans (answers _ x ((next _).trans q))
  obtain ⟨log, outcome, _, seen⟩ :=
    exists_outcome_of_verTrace (program_bound outputs extra pick a) L ans read
  rw [program_run] at outcome
  refine ⟨(Routes.check outputs extra (pick a)).run L, log,
    success.1, success.2, outcome, ?_⟩
  intro x y entry
  obtain ⟨k, hk, q, yEq⟩ := seen x y entry
  rw [← yEq, ans_at k hk]
  exact present _ x ((next _).trans q)

variable [Fintype κ] [Fintype W]

/-- Existing standard-to-compressed recording theorem instantiated at
the deployed request family, with a single 512-bit response. The right
side still includes the probability of the recorded event. -/
theorem recording_bound (x₀ : Site outputs extra) (Q : Nat)
    {adv : Nat → QState (Register outputs extra W) → QState (Register outputs extra W)}
    (unitary : ∀ k, IsUnitary (adv k))
    {initial : QState (Register outputs extra W)} (unit : IsUnitState initial) :
    (1 / (Fintype.card (Replies outputs extra) : ℝ)) *
      ∑ L : Replies outputs extra,
        measProb (fun a => invalidAcceptance outputs extra pick valid a L)
          (runWithOracle L adv (permOracleV permutation) initial Q) ≤
    measProb (recorded outputs extra pick valid)
      (liftAdv (verFinalOfComp x₀ (Routes.cap outputs))
        (runAlg (verCOAlg (program outputs extra pick) permutation x₀ V7Challenger.zeroDigest
          unitary unit Q (Routes.cap outputs)) (Q + Routes.cap outputs))) +
      2 * (Routes.cap outputs : ℝ) / 2 ^ 512 := by
  have reduction := stdQro_classicalVerifier_recording_bound
    (program outputs extra pick) permutation x₀ V7Challenger.zeroDigest perm_zero
    unitary unit Q (Routes.cap outputs) (invalidAcceptance outputs extra pick valid)
    (traceEvent outputs extra pick valid) (by
      intro a L win
      obtain ⟨saved, next, answers⟩ := verFullPerm_spec (program outputs extra pick)
        permutation x₀ V7Challenger.zeroDigest perm_zero (Routes.cap outputs) L a
      unfold traceEvent
      rw [saved]
      refine ⟨L, win, next, fun k x hx => ?_⟩
      have got := answers k
      rw [hx, Option.getD_some] at got
      exact got)
  refine reduction.trans (add_le_add ?_ ?_)
  · exact measProb_mono (trace_recorded outputs extra pick valid) _
  · rw [card_digest64, Nat.cast_pow, Nat.cast_ofNat]

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Recording.perm_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms perm_zero

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Recording.program_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms program_run

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Recording.program_installed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms program_installed

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Recording.invalid_on_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms invalid_on_table

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Recording.invalid_installed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms invalid_installed

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Recording.has_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms has_extension

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Recording.program_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms program_bound

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Recording.recorded_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms recorded_replay

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Recording.recording_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms recording_bound

end Ix.Cert.Whir.SingleDigest.Footprint.Recording
