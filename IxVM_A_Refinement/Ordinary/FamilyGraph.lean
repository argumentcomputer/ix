import IxVM_A_Refinement.Ordinary.OrdinaryWalk
import IxVM_A_Refinement.Claim.TopStanding

/-! # Assembly graph for ordinary families and their external dependencies -/

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxVM.Refinement IxVM.Consistency IxVM.Refinement.Core
open IxVM.Refinement.Claim

set_option autoImplicit false
set_option maxHeartbeats 2300000

variable {calls : List (Call F)} {b : _root_.Address} {t : Ix.Kernel.RoleTable}
    {seeds : List _root_.Address} {env : Ixon.Env} {lim : Option Nat}
    {Top : _root_.Address → Prop} {rank : _root_.Address → Nat}

/-- A projection may be the only reference to an entire block. The
non-inert premise is only needed on non-block records. -/
def SafeTop (Top : _root_.Address → Prop) (env : Ixon.Env) (t : Ix.Kernel.RoleTable)
    (a : _root_.Address) : Prop :=
  Top a ∧ SourceSafe env a ∧
    ∀ c, recordOf env a = some c → ¬ Typing.IsBlock c → ¬ InertAt t a

theorem restrict (w : TopWalkCore calls b t seeds env lim Top rank) :
    TopWalkCore calls b t seeds env lim (SafeTop Top env t) rank := by
  refine {
    topLim := w.topLim
    table := w.table
    runStore := w.runStore
    hashedStored := w.hashedStored
    seedsTop := fun x hx => ⟨w.seedsTop _ hx, w.seedLogic x hx, fun _ _ _ => w.seedNotInert x hx⟩
    record := fun a ha => w.record a ha.1
    closed := ?_
    owner := ?_
    seedLogic := w.seedLogic
    seedNotInert := w.seedNotInert
    checked := fun a ha => w.checked a ha.1
    refsNotInert := fun a x ha => w.refsNotInert a x ha.1
    refsNotBlock := fun a x ha => w.refsNotBlock a x ha.1
    safeRefs := fun a x ha => w.safeRefs a x ha.1
    quotBound := fun x ro c hx => w.quotBound x ro c hx.1 }
  · intro a x ha used
    by_cases covered : Typing.Covered t x
    · exact .inr covered
    obtain ⟨seen, smaller⟩ := (w.closed a x ha.1 used).resolve_right covered
    exact .inl ⟨⟨seen, w.safeRefs a x ha.1 ha.2.1 used covered,
      fun _ _ _ => w.refsNotInert a x ha.1 used⟩, smaller⟩
  · intro a c ha found proj
    obtain ⟨seen, smaller⟩ := w.owner a c ha.1 found proj
    obtain ⟨parent, stored⟩ := w.record _ seen
    have kind := w.owner_isBlock ha.1 found proj stored
    have safe := (ha.2.1 c found).2 parent stored
    exact ⟨⟨seen, SourceSafe.of_unit stored (.inr (.inr kind)) safe,
      fun _ row notBlock => (notBlock (w.owner_isBlock ha.1 found proj row)).elim⟩, smaller⟩

theorem standing (w : TopWalkCore calls b t seeds env lim Top rank) :
    StandingAt t env (SafeTop Top env t) := by
  intro a c seen found kind
  have notBlock : ¬ Typing.IsBlock c := by
    rintro ⟨ms, block⟩
    rcases kind with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h.symm.trans block
  obtain ⟨other, row, check⟩ := w.checked a seen.1
  cases Option.some.inj (row.symm.trans found)
  rcases check with ⟨ms, block, _⟩ | checked
  · exact (notBlock ⟨ms, block⟩).elim
  exact checkedLimAt_standing w.runStore row (seen.2.1 _ row).1 (seen.2.2 _ row notBlock) kind checked

theorem ordinaryGraph (walk : OrdinaryTop calls b t seeds env lim Top rank) :
    OrdinaryTop calls b t seeds env lim (SafeTop Top env t) rank ∧
    Typing.TopGraph t env seeds (SafeTop Top env t) rank := by
  have core := restrict walk.1
  refine ⟨⟨core, ?_⟩, core.graph (standing walk.1)⟩
  intro rc block h context selected
  obtain ⟨loc, mid, after, rb, owner, c, hint, address, base, checked, record, children⟩ :=
    walk.2 rc block h context selected
  refine ⟨loc, mid, after, rb, owner, c, hint, address, base, checked, record, ?_⟩
  intro x used
  obtain ⟨allow, live, good, child, row, action⟩ := children x used
  refine ⟨allow, live, good, child, row, ?_⟩
  rcases good with covered | ⟨dep, stored, _, logic, parent⟩
  · exact .inr (.inl covered)
  rcases action with localRow | covered | reached
  · exact .inl localRow
  · exact .inr (.inl covered)
  refine .inr (.inr ⟨reached, ?_, fun _ _ _ => live⟩)
  intro c' atChild
  cases Option.some.inj (atChild.symm.trans stored)
  exact ⟨logic, parent⟩

/-- The typing skeleton receives a single walk covering the claim's
seeds, ordinary family records and the references their rules use. -/
def OrdinaryExport (calls : List (Call F)) (d : Digest) : Prop :=
  Typing.ClaimExport (fun t seeds env lim top rank =>
    ∃ b, OrdinaryTop calls b t seeds env lim top rank ∧ Typing.TopGraph t env seeds top rank) calls d

theorem ordinaryExport_source : SourceSoundBounded OrdinaryExport := by
  intro d value heap calls run bound bytes c parsed digest scope V seeds seed ctx hctx tb t admitted
  rcases ordinaryWalk_source d value heap calls run bound bytes c parsed digest scope V seeds
      seed ctx hctx tb t admitted with collision | ⟨lim, top, rank, walk⟩
  · exact .inl collision
  · exact .inr ⟨_, lim, _, rank, walk.1.runStore, ctx.binding, ordinaryGraph walk⟩

theorem ordinaryExport_circuit : CircuitSound OrdinaryExport :=
  circuitSound_of_bounded circuitToSource ordinaryExport_source

end IxVM_A.Ordinary

#guard_kernel_axioms IxVM_A.Ordinary.ordinaryExport_circuit [propext, Classical.choice, Quot.sound]
