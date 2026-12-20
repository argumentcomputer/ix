import IxVM_A_Refinement.Ordinary.MinorTotals
import IxVM_A_Refinement.Ordinary.SlotRules

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Refinement IxVM.Consistency
open IxVM.Refinement.Core (W kexprListEnum)

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 120000

theorem minorSum {calls cs : List (Call F)} {endHeap h h' : Heap F} {entries : List SV}
    {ns : List Nat} {rc flat slot nc block idx np nm lvls family own rules ty pty pnl pni elim off form out : SV}
    {n : Nat}
    (unique : ¬ HashConflict calls) (bounded : Bounded calls) (small : n < 72057594037927936)
    (matched : List.Forall₂ (TargetSize calls endHeap) entries ns)
    (inside : ∀ cl ∈ cs, cl ∈ calls) (rep : FlatValues h entries flat)
    (ext : Heap.Extends h' endHeap)
    (seen : ObsFn W "KernelCheck::canonical_rules_at_pos"
      [rc, flat, slot, nc, block, idx, np, nm, .field (n : F), lvls,
       family, own, rules, ty, pty, pnl, pni, elim, off, form] h out h' cs) : n = ns.sum := by
  match Obs.«KernelCheck::canonical_rules_at_pos».obs seen with
  | .run (v259 := values) (m261 := post) (m60 := typed) (m_uszksxrg := formed) (ev15 := select) (ev72 := build)
      (sg_xtajopni := branch) (ev236 := length) (ev271 := minors) (ev258 := count)
      (heq383 := claimed)
      (ev397 := offset) (ev434 := populate) (ev_fswvniux := compare) (he_uupfqxod := stop)
      (hc671 := children) .. =>
    have extra : Heap.Extends typed formed := by
      cases branch with
      | n1_n1 _ _ evk _ _ hh _ => rw [hh]; exact evk.heap_extends
      | n1_other_n1 _ _ _ _ evk _ evw _ hh _ => rw [hh]; exact evk.heap_extends.trans evw.heap_extends
      | n1_other_other _ _ _ _ _ evk _ evw _ _ _ hh _ =>
        rw [hh]; exact evk.heap_extends.trans evw.heap_extends
      | other _ _ _ _ _ _ _ _ _ _ _ _ _ evk _ evrg _ evw _ _ eviz _ _ hh _ =>
        rw [hh]; exact evk.heap_extends.trans (evrg.heap_extends.trans (evw.heap_extends.trans eviz.heap_extends))
    have early := select.heap_extends.trans <| build.heap_extends.trans <| extra.trans length.heap_extends
    subst stop
    have late := count.heap_extends.trans <| offset.heap_extends.trans <|
      populate.heap_extends.trans <| compare.heap_extends.trans ext
    match Obs.«KernelCheck::build_all_minors».obs minors with
    | .run (ev6 := walk) (hc85 := parts) .. =>
      have generated := minorTotal unique bounded matched
        (fun cl hit => inside cl (by rw [children, parts]; simp [hit]))
        late (FlatValues.mono early rep) walk
      have short : (List.replicate ns.sum ()).length < 2 ^ 39 :=
        RomBound.bounded_length_lt bounded
          (c := ⟨Obs.Names.«Lists::length<&KernelTypes::KExprNode>», [values], post⟩)
          (inside _ (by rw [children]; simp)) (List.Mem.head _) generated
      rw [← Obs.Names.«Lists::length<&KernelTypes::KExprNode>».symbol] at count
      change RepList Obs.Names.«Lists::Node<&KernelTypes::KExprNode>» _ post _ values at generated
      rw [← Obs.Names.«Lists::Node<&KernelTypes::KExprNode>».symbol] at generated
      have actual := (Lib.Lists.length_spec (t := .ptr (.named "KernelTypes::KExprNode" []))
        count generated).1
      rw [List.length_replicate] at actual short
      exact Ingress.natCast_inj_56 small (by omega) (Value.field.inj (claimed.trans actual))

theorem CheckedSibling.minors {calls : List (Call F)} {entries : List SV} {endHeap : Heap F}
    {block locator rc originals flat family np bnl off : SV}
    {b : ByteAddr} {c : Ixon.Constant} {ms : Array Ixon.MutConst} {i : Nat} {r : Ixon.Recursor}
    {ns : List Nat}
    (bounded : Bounded calls) (unique : ¬ HashConflict calls)
    (matched : List.Forall₂ (TargetSize calls endHeap) entries ns)
    (checked : CheckedSibling calls entries endHeap block locator rc originals flat family np bnl off b c ms i r) :
    r.minors.toNat = ns.sum := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, raw, _, position⟩ := checked
  obtain ⟨_, _, _, _, small, _, _, _, _, _, _, _, represented, _⟩ := raw
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, shape, _, rep, postExt, ⟨_, lookup⟩, ⟨_, _, _, major⟩, _, parent, _,
    later, inside, canonical⟩ := position
  have fields := (Value.construct.inj (represented.symm.trans shape)).2.2
  simp only [List.cons.injEq] at fields
  obtain ⟨_, _, _, _, _, count, _⟩ := fields
  rw [← count] at canonical
  have ext := lookup.heap_extends.trans <| major.heap_extends.trans <| parent.heap_extends.trans later
  exact minorSum unique bounded small matched inside (FlatValues.mono ext rep) postExt canonical

end IxVM_A.Ordinary
