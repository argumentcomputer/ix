import IxVM_A_Refinement.Ordinary.MinorTotals

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxVM.Refinement IxVM.Consistency
open Ix.Kernel.Inductives.Gate

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 100000

def ruleCount : Ixon.MutConst → Nat
  | .recr r => r.rules.size
  | _ => 0

theorem targets {calls : List (Call F)} {endHeap : Heap F} :
    ∀ (entries : List SV) (xs : List Ixon.MutConst), entries.length = xs.length →
      (∀ m ∈ xs, ∃ r, m = .recr r) →
      (∀ (i : Nat) (r : Ixon.Recursor), xs[i]? = some (.recr r) →
        ∃ item, entries[i]? = some item ∧ TargetSize calls endHeap item r.rules.size) →
      List.Forall₂ (TargetSize calls endHeap) entries (xs.map ruleCount)
  | [], [], _, _, _ => .nil
  | _ :: _, [], h, _, _ | [], _ :: _, h, _, _ => by simp at h
  | e :: es, m :: ms, h, only, each => by
    obtain ⟨r, rfl⟩ := only m (List.mem_cons_self)
    obtain ⟨_, eq, target⟩ := each 0 r rfl
    simp only [List.getElem?_cons_zero, Option.some.injEq] at eq
    subst e
    refine .cons target (targets es ms (by simpa using h)
      (fun u hit => only u (List.mem_cons_of_mem _ hit)) ?_)
    intro i recursor atI
    exact each (i + 1) recursor (by simpa using atI)

def recordRows (xs : List Ixon.MutConst) : List RecRecord :=
  xs.filterMap fun m => match m with
    | .recr r => some (Ix.Kernel.Reader.recRecordOf r)
    | _ => none

def classShapesAt (xs : List Ixon.MutConst) : List (Nat × List Nat) :=
  xs.filterMap fun m => match m with
    | .recr r => some (r.indices.toNat, r.rules.toList.map (·.fields.toNat))
    | _ => none

theorem totals : ∀ xs : List Ixon.MutConst, (∀ m ∈ xs, ∃ r, m = .recr r) →
    (classShapesAt xs).length = xs.length ∧
    totalCtors (classShapesAt xs) = (xs.map ruleCount).sum
  | [], _ => ⟨rfl, rfl⟩
  | m :: ms, only => by
    obtain ⟨r, rfl⟩ := only m (List.mem_cons_self)
    obtain ⟨len, count⟩ := totals ms (fun u hit => only u (List.mem_cons_of_mem _ hit))
    change ((r.indices.toNat, r.rules.toList.map (·.fields.toNat)) :: classShapesAt ms).length =
        (Ixon.MutConst.recr r :: ms).length ∧
      totalCtors ((r.indices.toNat, r.rules.toList.map (·.fields.toNat)) :: classShapesAt ms) =
        ((Ixon.MutConst.recr r :: ms).map ruleCount).sum
    simp [len, totalCtors, count, ruleCount]

theorem recGate {facts : BlockFacts} {nm nn : Nat} :
    ∀ xs : List Ixon.MutConst, (∀ m ∈ xs, ∃ r, m = .recr r) →
      (∀ (r : Ixon.Recursor), .recr r ∈ xs →
        r.isUnsafe = false ∧ r.lvls.toNat = facts.nLvls + (if facts.large then 1 else 0) ∧
        r.params.toNat = facts.nP ∧ r.motives.toNat = nm ∧ r.minors.toNat = nn ∧ r.k = facts.k) →
      recPins facts nm nn (recordRows xs) (classShapesAt xs) = .ok
  | [], _, _ => rfl
  | m :: ms, only, each => by
    obtain ⟨r, rfl⟩ := only m (List.mem_cons_self)
    obtain ⟨safe, levels, params, motives, minors, k⟩ := each r (List.mem_cons_self)
    have later := recGate (facts := facts) (nm := nm) (nn := nn) ms
      (fun u hit => only u (List.mem_cons_of_mem _ hit)) (fun u hit => each u (List.mem_cons_of_mem _ hit))
    change recPins facts nm nn (Ix.Kernel.Reader.recRecordOf r :: recordRows ms)
      ((r.indices.toNat, r.rules.toList.map (·.fields.toNat)) :: classShapesAt ms) = .ok
    rw [recPins]
    simp only [Ix.Kernel.Reader.recRecordOf, safe, levels, params, motives, minors, k,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, later]

end IxVM_A.Ordinary
