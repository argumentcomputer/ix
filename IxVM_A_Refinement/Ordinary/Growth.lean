import IxVM_A_Refinement.Ordinary.FlatMembers
import IxVM_A_Refinement.Core.CallHeaps

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Refinement IxVM.Consistency
open IxVM.Refinement.Obs (W)

set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 100000

def Auxiliary (v : SV) : Prop :=
  ∃ address params levels, v = .tuple [address, .field 1, params, levels]

/-- Constructor scans can append auxiliary classes. Existing classes are
retained in their original order, including parameters and levels. -/
def Growth (h : Heap F) (input : SV) (h' : Heap F) (output : SV) : Prop :=
  ∀ xs, FlatValues h xs input →
    ∃ ys, (∀ y ∈ ys, Auxiliary y) ∧ FlatValues h' (xs ++ ys) output

theorem Growth.keep {h h' : Heap F} {v : SV} (ext : Heap.Extends h h') :
    Growth h v h' v :=
  fun _ rep => ⟨[], by simp, by simpa using FlatValues.mono ext rep⟩

theorem Growth.trans {h m h' : Heap F} {x y z : SV}
    (first : Growth h x m y) (second : Growth m y h' z) : Growth h x h' z := by
  intro xs rep
  obtain ⟨ys, left, rep1⟩ := first _ rep
  obtain ⟨zs, right, rep2⟩ := second _ rep1
  refine ⟨ys ++ zs, ?_, by rwa [← List.append_assoc]⟩
  intro w member
  exact (List.mem_append.mp member).elim (left w) (right w)

private theorem starts {h m k h' : Heap F} {name callee : String} {args inner : List SV}
    {output result x : SV} {calls cs : List (Call F)}
    (run : ObsFn W name args h output h' calls) (_child : ObsFn W callee inner m result k cs)
    (inside : (⟨callee, inner, m⟩ : Call F) ∈ calls)
    (grows : Growth m x k result) : Growth h x k result :=
  (Growth.keep (run.call_heap_bounds inside).1).trans grows

private theorem appendAux {h h' : Heap F} {input addr sp us output : SV} {cs : List (Call F)}
    (push : ObsFn W Obs.Names.«Lists::snoc<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>»
      [input, .tuple [addr, .field 1, sp, us]] h output h' cs) :
    Growth h input h' output := by
  intro xs rep
  have appended := Lib.Lists.snoc_spec (t := flatTy) exactValueMono
    (by rw [Obs.Names.«Lists::snoc<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>».symbol]; exact push)
    (by rw [Obs.Names.«Lists::Node<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>».symbol]; exact rep)
    (show ExactValue h (.tuple [addr, .field 1, sp, us]) (.tuple [addr, .field 1, sp, us]) from rfl)
  rw [Obs.Names.«Lists::Node<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>».symbol] at appended
  refine ⟨_, ?_, appended⟩
  intro y mem
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨_, _, _, rfl⟩

theorem addGrowth {h h' : Heap F} {members sp us acc out : SV} {cs : List (Call F)}
    (run : ObsFn W "KernelModeled::add_block_members" [members, sp, us, acc] h out h' cs) :
    Growth h acc h' out := by
  match Obs.«KernelModeled::add_block_members».obs run with
  | .Nil (he21 := output) .. =>
    rw [output]
    exact Growth.keep run.heap_extends
  | .Cons (v194 := next) (m195 := m) (sg202 := step) (ev208 := recurse)
      (hc241 := children) .. =>
    have first : Growth h acc m next := by
      cases step with
      | n1 _ _ read eq hm _ => rw [eq, hm]; exact Growth.keep read.heap_extends
      | other _ _ _ _ read _ push _ =>
        exact (Growth.keep read.heap_extends).trans (appendAux push)
    exact first.trans (addGrowth recurse)
termination_by cs.length
decreasing_by rw [children]; simp; omega

mutual

theorem scanGrowth {h h' : Heap F} {block expr d acc out : SV} {cs : List (Call F)}
    (run : ObsFn W "KernelModeled::occ_scan" [block, expr, d, acc] h out h' cs) :
    Growth h acc h' out := by
  match Obs.«KernelModeled::occ_scan».obs run with
  | .n0 (he74 := output) .. | .other_other (he1110 := output) .. =>
    rw [output]
    exact Growth.keep run.heap_extends
  | .other_App_Const_Induct_n1 (ev423 := add) (hc518 := children) .. =>
    exact starts run add (by rw [children]; simp) (addGrowth add)
  | .other_App_Const_Induct_other (ev528 := visit) (hc561 := children) ..
  | .other_App_Const_other (ev571 := visit) (hc604 := children) .. =>
    exact starts run visit (by rw [children]; simp) (scanListGrowth visit)
  | .other_App_other (ev651 := head) (ev614 := visit) (hc684 := children) .. =>
    exact (starts run head (by rw [children]; simp) (scanGrowth head)).trans (scanListGrowth visit)
  | .other_Lam (ev758 := dom) (ev713 := body) (hc791 := children) ..
  | .other_Forall (ev865 := dom) (ev820 := body) (hc898 := children) .. =>
    exact (starts run dom (by rw [children]; simp) (scanGrowth dom)).trans (scanGrowth body)
  | .other_Let (ev926 := visit) (hc1041 := children) ..
  | .other_Proj (ev1071 := visit) (hc1104 := children) .. =>
    exact starts run visit (by rw [children]; simp) (scanGrowth visit)
termination_by cs.length
decreasing_by all_goals rw [children]; simp only [List.length_append, List.length_cons]; omega

theorem scanListGrowth {h h' : Heap F} {block args d acc out : SV} {cs : List (Call F)}
    (run : ObsFn W "KernelModeled::occ_scan_list" [block, args, d, acc] h out h' cs) :
    Growth h acc h' out := by
  match Obs.«KernelModeled::occ_scan_list».obs run with
  | .Nil (he21 := output) .. => rw [output]; exact Growth.keep run.heap_extends
  | .Cons (ev83 := first) (ev46 := rest) (hc116 := children) .. =>
    exact (scanGrowth first).trans (scanListGrowth rest)
termination_by cs.length
decreasing_by all_goals rw [children]; simp only [List.length_append, List.length_cons]; omega

end

theorem constructorGrowth {h h' : Heap F} {block owner idx count j np aux sp us acc out : SV}
    {cs : List (Call F)} (run : ObsFn W "KernelModeled::ctors_scan"
      [block, owner, idx, count, j, np, aux, sp, us, acc] h out h' cs) : Growth h acc h' out := by
  match Obs.«KernelModeled::ctors_scan».obs run with
  | .n0 (he25 := output) .. => rw [output]; exact Growth.keep run.heap_extends
  | .other (ev328 := scan) (ev235 := visit) (hc360 := children) .. =>
    exact (starts run scan (by rw [children]; simp) (scanGrowth scan)).trans (constructorGrowth visit)
termination_by cs.length
decreasing_by rw [children]; simp only [List.length_append, List.length_cons]; omega

theorem nestedGrowth {h h' : Heap F} {block acc i out : SV} {cs : List (Call F)}
    (run : ObsFn W "KernelModeled::nested_walk" [block, acc, i] h out h' cs) : Growth h acc h' out := by
  match Obs.«KernelModeled::nested_walk».obs run with
  | .n0 (he38 := output) .. => rw [output]; exact Growth.keep run.heap_extends
  | .other (ev201 := scan) (ev179 := visit) (hc296 := children) .. =>
    exact (starts run scan (by rw [children]; simp) (constructorGrowth scan)).trans (nestedGrowth visit)
termination_by cs.length
decreasing_by rw [children]; simp only [List.length_append, List.length_cons]; omega

end IxVM_A.Ordinary
