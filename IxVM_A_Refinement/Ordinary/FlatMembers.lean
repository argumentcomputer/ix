import IxVM_A_Refinement.Ordinary.PhysicalRows

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Refinement IxVM.Consistency
open IxVM.Refinement.Obs (W)

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 100000

def ExactValue (_ : Heap F) (v w : SV) : Prop := v = w

theorem exactValueMono : HeapMono₂ ExactValue := fun _ _ _ _ _ h => h

private theorem cellOfLoad {h : Heap F} {ptr : SV} {en tag : String} {fields : List SV}
    (loaded : loadValue h ptr = .ok (.construct en tag fields)) :
    ∃ i : Nat, ptr = .ptr (.enum en) i ∧ h[i]? = some (.construct en tag fields) := by
  cases ptr with
  | field _ | tuple _ | construct _ _ _ => simp [loadValue] at loaded
  | ptr ty i =>
    cases e : h[i]? with
    | none => simp [loadValue, e] at loaded
    | some v =>
      have eq := Ingress.load_of_cell e loaded
      subst v
      by_cases ht : (Aiur.Ty.enum en) = ty
      · subst ty
        exact ⟨i, rfl, e⟩
      · simp [loadValue, e, ht, bind, Except.bind] at loaded

theorem values_of_length {t : Generic.Ty} {l r : SV} {h h' : Heap F} {cs : List (Call F)}
    (seen : ObsFn W (Instance.mk "Lists::length" [t]).symbol [l] h r h' cs) :
    ∃ xs : List SV, r = .field (xs.length : F) ∧
      RepList (Instance.mk "Lists::Node" [t]).symbol ExactValue h xs l := by
  rcases Obs.«Lists::length».obs seen with ⟨ld, rfl, rfl, _⟩ |
    ⟨a, rest, n, _, sub, ld, tail, rfl, op, calls⟩
  · obtain ⟨_, rfl, cell⟩ := cellOfLoad ld
    exact ⟨[], by simp, .nil cell⟩
  · obtain ⟨_, rfl, cell⟩ := cellOfLoad ld
    obtain ⟨xs, rfl, represented⟩ := values_of_length tail
    simp only [evalBinOp, Except.ok.injEq] at op
    exact ⟨a :: xs, by rw [← op]; simp, .cons cell rfl represented⟩
termination_by cs.length
decreasing_by rw [calls]; simp

abbrev flatTy : Generic.Ty :=
  .tuple [(.ptr (.array .field 32)), .field,
    (.ptr (.named "Lists::Node" [(.ptr (.named "KernelTypes::KExprNode" []))])),
    (.ptr (.named "Lists::Node" [(.ptr (.named "KernelTypes::KLevelNode" []))]))]

abbrev FlatValues := RepList Obs.Names.«Lists::Node<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>» ExactValue

theorem flat_values {l r : SV} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W Obs.Names.«Lists::length<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>»
      [l] h r h' cs) : ∃ xs, r = .field ((List.length xs : Nat) : F) ∧ FlatValues h xs l := by
  rw [← Obs.Names.«Lists::length<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>».symbol] at ev
  obtain ⟨xs, hr, rep⟩ := values_of_length (t := flatTy) ev
  rw [Obs.Names.«Lists::Node<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>».symbol] at rep
  exact ⟨xs, hr, rep⟩

theorem FlatValues.atIndex {xs : List SV} {l r : SV} {h h' : Heap F} {cs : List (Call F)} {i : Nat}
    (rep : FlatValues h xs l) (small : i < 72057594037927936)
    (ev : ObsFn W Obs.Names.«Lists::lookup<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>»
      [l, .field (i : F)] h r h' cs) : xs[i]? = some r := by
  rw [← Obs.Names.«Lists::lookup<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>».symbol] at ev
  unfold FlatValues at rep
  rw [← Obs.Names.«Lists::Node<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>».symbol] at rep
  obtain ⟨⟨_, mem, same⟩, _⟩ := Lib.Lists.lookup_spec (t := flatTy) ev rep
  rw [Ingress.val_cast_u56_ing small, show _ = r from same] at mem
  exact mem

theorem FlatValues.mono {xs : List SV} {l : SV} {h h' : Heap F}
    (ext : Heap.Extends h h') (rep : FlatValues h xs l) :
    FlatValues h' xs l := RepLinkedList.mono exactValueMono ext rep

end IxVM_A.Ordinary
