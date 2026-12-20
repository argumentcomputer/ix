import IxVM_A_Refinement.Ordinary.ConstructorGate

namespace IxVM_A.Ordinary

open IxVM.Refinement.Core (KExpr)
open Ix.Kernel
open Ix.Kernel.Inductives.Gate

set_option autoImplicit false
set_option maxHeartbeats 1800000

def StableFields (nP : Nat) (records : List (CtorRecord .anon)) : Prop :=
  ∀ (nL : Nat) (us : List Level) (ds : List KExpr),
    ∃ bodies, instContainerCtors nL us nP ds (records.map (·.type)) = some bodies ∧
      bodies.map piCount = records.map (·.fields)

/-- Container specialization removes precisely the parameter binders of
every checked constructor, with no extra binders exposed by substitution. -/
theorem stableFields {facts : BlockFacts} :
    ∀ (rows : List (CtorRecord .anon)) (j : Nat), ctorPins facts j rows = .ok →
    (∀ rec ∈ rows, CtorShape rec) → StableFields facts.nP rows
  | [], _, _, _ => by intro nL us ds; exact ⟨[], rfl, rfl⟩
  | row :: rows, j, passed, shapes => by
    intro nL us ds
    rw [ctorPins] at passed
    split at passed <;> try cases passed
    split at passed <;> try cases passed
    split at passed <;> try cases passed
    split at passed <;> try cases passed
    rename_i params
    split at passed <;> try cases passed
    have eq : row.params = facts.nP := by simpa using params
    have head : CtorSpine (row.params + row.fields) row.type := shapes row (List.mem_cons_self)
    rw [eq] at head
    obtain ⟨body, built, count⟩ := head.container nL us ds
    obtain ⟨tail, later, fields⟩ := stableFields rows (j + 1) passed
      (fun r hit => shapes r (List.mem_cons_of_mem row hit)) nL us ds
    exact ⟨body :: tail, by simp [instContainerCtors, built, later], by simp [count, fields]⟩

theorem stableRows {facts : BlockFacts} :
    ∀ rows : List (List (CtorRecord .anon)), ctorsPins facts rows = .ok →
      (∀ row ∈ rows, ∀ rec ∈ row, CtorShape rec) → ∀ row ∈ rows, StableFields facts.nP row
  | [], _, _ => by simp
  | row :: rest, pins, typed => by
    intro xs mem
    rw [ctorsPins] at pins
    cases ok : ctorPins facts 0 row <;> rw [ok, Verdict.andThen] at pins <;> try cases pins
    rcases List.mem_cons.mp mem with rfl | hit
    · exact stableFields xs 0 ok (typed xs (List.mem_cons_self))
    · exact stableRows rest pins (fun r h => typed r (List.mem_cons_of_mem _ h)) xs hit

theorem stableOfGate {facts : BlockFacts} {rows : List (List (CtorRecord .anon))}
    {inds : List IndRecord} {rs : List RecRecord}
    (gate : recordPins facts inds rows rs = .ok) (typed : ∀ row ∈ rows, ∀ rec ∈ row, CtorShape rec) :
    ∀ row ∈ rows, StableFields facts.nP row := by
  unfold recordPins at gate
  split at gate <;> try cases gate
  cases hi : indPins facts inds facts.memberIdx <;> rw [hi, Verdict.andThen] at gate <;> try cases gate
  cases hc : ctorsPins facts rows <;> rw [hc, Verdict.andThen] at gate <;> try cases gate
  exact stableRows rows hc typed

end IxVM_A.Ordinary
