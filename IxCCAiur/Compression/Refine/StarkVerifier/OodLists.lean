import IxCCAiur.Compression.Refine.StarkVerifier.OodArith

/-! # The list library on represented lists (`Refine.StarkVerifier`)

`Lists::drop`, `Lists::lookup` and `Lists::length` at any element type `t`, on a deployed list
holding `xs` (`RepList (nodeEnumName t) R`):

* `drop_obs`: `drop(list, n)` holds `xs.drop n`, for `n ≤ |xs|` (it fails past the end);
* `lookup_obs`: `lookup(list, i)` is the value of `xs[i]`, for `i < |xs|`;
* `length_obs`: `length(list)` is `|xs|` as a field element.

`lookup_ext_refines` and `lookup_node_refines` are the instances the out-of-domain check uses,
against the mirror's `extGlListLookup` and `sysNodeLookup`; `length_ext_refines` and
`length_lookups_refines` the lengths it compares. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open Aiur.Library.List (RepList nodeEnumName)
open IxVM.Refinement.Ingress (binop_add)

section Generic

variable {α : Type} {R : Heap F → α → SourceValue F → Prop} (t : Generic.Ty)

theorem drop_obs : ∀ (n : Nat) {xs : List α} {v r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}, Canon n → RepList (nodeEnumName t) R h xs v →
    ObsFn W (Instance.mk "Lists::drop" [t]).symbol [v, natV n] h r h' cs →
    h' = h ∧ n ≤ xs.length ∧ RepList (nodeEnumName t) R h (xs.drop n) r
  | 0, xs, v, r, h, h', cs, _, hs, ob => by
    rcases MultiStarkSource.Aggregate.Obs.«Lists::drop».obs ob with
      ⟨-, rfl, rfl, -⟩ | ⟨_, _, _, _, _, _, hne, -⟩
    · exact ⟨rfl, Nat.zero_le _, hs⟩
    · exact (hne (by simp)).elim
  | n + 1, xs, v, r, h, h', cs, hn, hs, ob => by
    rcases MultiStarkSource.Aggregate.Obs.«Lists::drop».obs ob with
      ⟨hz, -⟩ | ⟨m, p, _, v1, w, x_rest, -, hsub, e1, ld, rfl, rfl, -⟩
    · exact absurd hz (natV_succ_ne_zero hn)
    · obtain rfl := sub_one_natV hsub
      obtain ⟨rfl, hle, hd⟩ := drop_obs n (by unfold Canon at hn ⊢; omega) hs e1
      rcases repList_load_inv hd ld with ⟨-, he⟩ | ⟨y, ys, hv, tp, hxs, he, -, hr⟩
      · exact absurd he cons_ne_nil
      obtain ⟨rfl, rfl⟩ := cons_inj he
      have hlen : n < xs.length := by
        have := congrArg List.length hxs
        simp at this
        omega
      refine ⟨rfl, hlen, ?_⟩
      rw [← List.drop_drop, hxs]
      simpa using hr

theorem lookup_obs {i : Nat} {xs : List α} {v r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hi : Canon i) (hs : RepList (nodeEnumName t) R h xs v)
    (ob : ObsFn W (Instance.mk "Lists::lookup" [t]).symbol [v, natV i] h r h' cs) :
    h' = h ∧ ∃ hlt : i < xs.length, R h xs[i] r := by
  obtain ⟨m, p, _, x_v, w, e1, ld, rfl, rfl, -⟩ :=
    MultiStarkSource.Aggregate.Obs.«Lists::lookup».obs ob
  obtain ⟨rfl, -, hd⟩ := drop_obs t i hi hs e1
  rcases repList_load_inv hd ld with ⟨-, he⟩ | ⟨y, ys, hv, tp, hxs, he, hy, -⟩
  · exact absurd he cons_ne_nil
  obtain ⟨rfl, rfl⟩ := cons_inj he
  have hlt : i < xs.length := by
    have := congrArg List.length hxs
    simp at this
    omega
  refine ⟨rfl, hlt, ?_⟩
  have : xs[i] = y := by
    have h2 := congrArg List.head? hxs
    simp only [List.head?_drop, List.head?_cons] at h2
    rw [List.getElem?_eq_getElem hlt] at h2
    exact Option.some.inj h2
  rw [this]
  exact hy

theorem length_obs : ∀ {xs : List α} {v r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepList (nodeEnumName t) R h xs v →
    ObsFn W (Instance.mk "Lists::length" [t]).symbol [v] h r h' cs →
    h' = h ∧ r = .field (xs.length : F)
  | xs, v, r, h, h', cs, hs, ob => by
    rcases MultiStarkSource.Aggregate.Obs.«Lists::length».obs ob with
      ⟨ld, rfl, rfl, -⟩ | ⟨w, x_rest, x_n, m, _, ld, e1, rfl, hadd, -⟩
    · rcases repList_load_inv hs ld with ⟨rfl, -⟩ | ⟨_, _, _, _, _, he, _, _⟩
      · exact ⟨rfl, by simp⟩
      · exact absurd he nil_ne_cons
    · rcases repList_load_inv hs ld with ⟨-, he⟩ | ⟨y, ys, hv, tp, rfl, he, -, hr⟩
      · exact absurd he cons_ne_nil
      obtain ⟨rfl, rfl⟩ := cons_inj he
      obtain ⟨rfl, rfl⟩ := length_obs hr e1
      rw [binop_add hadd]
      exact ⟨rfl, by simp⟩

end Generic

/-! ## The instances of the out-of-domain check -/

theorem lookup_ext_name : MultiStarkSource.Aggregate.Obs.Names.«Lists::lookup<[Field; 3]>» =
    (Instance.mk "Lists::lookup" [.array .field 3]).symbol := by
  decide +kernel

theorem lookup_node_name :
    MultiStarkSource.Aggregate.Obs.Names.«Lists::lookup<SystemDeserialize::SysNode>» =
      (Instance.mk "Lists::lookup" [.named "SystemDeserialize::SysNode" []]).symbol := by
  decide +kernel

theorem length_ext_name : MultiStarkSource.Aggregate.Obs.Names.«Lists::length<[Field; 3]>» =
    (Instance.mk "Lists::length" [.array .field 3]).symbol := by
  decide +kernel

theorem length_lookup_name :
    MultiStarkSource.Aggregate.Obs.Names.«Lists::length<SystemDeserialize::SysLookup>» =
      (Instance.mk "Lists::length" [.named "SystemDeserialize::SysLookup" []]).symbol := by
  decide +kernel

theorem extGlListLookup_eq : ∀ (xs : ExtGlList) (i : Nat) (hi : i < xs.toL.length),
    extGlListLookup xs i = xs.toL[i]
  | .nil, _, hi => by simp [ExtGlList.toL] at hi
  | .cons x rest, 0, _ => by simp [extGlListLookup, ExtGlList.toL]
  | .cons x rest, i + 1, hi => by
    simp only [extGlListLookup, ExtGlList.toL, List.getElem_cons_succ]
    exact extGlListLookup_eq rest i (by simpa [ExtGlList.toL] using hi)

theorem sysNodeLookup_eq : ∀ (ns : SysNodeList) (i : Nat) (hi : i < ns.toL.length),
    sysNodeLookup ns i = ns.toL[i]
  | .nil, _, hi => by simp [SysNodeList.toL] at hi
  | .cons x rest, 0, _ => by simp [sysNodeLookup, SysNodeList.toL]
  | .cons x rest, i + 1, hi => by
    simp only [sysNodeLookup, SysNodeList.toL, List.getElem_cons_succ]
    exact sysNodeLookup_eq rest i (by simpa [SysNodeList.toL] using hi)

theorem sysNodeListLen_eq : ∀ ns : SysNodeList, sysNodeListLen ns = ns.toL.length
  | .nil => rfl
  | .cons _ rest => by simp [sysNodeListLen, SysNodeList.toL, sysNodeListLen_eq rest]; omega

theorem extGlListLen_eq : ∀ xs : ExtGlList, extGlListLen xs = xs.toL.length
  | .nil => rfl
  | .cons _ rest => by simp [extGlListLen, ExtGlList.toL, extGlListLen_eq rest]; omega

theorem sysLookupListLen_eq : ∀ ls : SysLookupList, sysLookupListLen ls = ls.toL.length
  | .nil => rfl
  | .cons _ rest => by simp [sysLookupListLen, SysLookupList.toL, sysLookupListLen_eq rest]; omega

/-- **`Lists::lookup` on extension elements** is `extGlListLookup`, within the list. -/
theorem lookup_ext_refines {xs : ExtGlList} {i : Nat} {v r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : RepExtList h xs v) (hi : Canon i)
    (ob : ObsFn W MultiStarkSource.Aggregate.Obs.Names.«Lists::lookup<[Field; 3]>» [v, natV i] h
      r h' cs) :
    h' = h ∧ i < extGlListLen xs ∧ RepExt h (extGlListLookup xs i) r := by
  rw [lookup_ext_name] at ob
  obtain ⟨rfl, hlt, hr⟩ := lookup_obs (.array .field 3) hi hs ob
  rw [extGlListLookup_eq xs i hlt, extGlListLen_eq]
  exact ⟨rfl, hlt, hr⟩

/-- **`Lists::lookup` on circuit nodes** is `sysNodeLookup`, within the list. -/
theorem lookup_node_refines {ns : SysNodeList} {i : Nat} {v r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : RepSysNodeList h ns v) (hi : Canon i)
    (ob : ObsFn W MultiStarkSource.Aggregate.Obs.Names.«Lists::lookup<SystemDeserialize::SysNode>»
      [v, natV i] h r h' cs) :
    h' = h ∧ i < sysNodeListLen ns ∧ RepSysNode h (sysNodeLookup ns i) r := by
  rw [lookup_node_name] at ob
  obtain ⟨rfl, hlt, hr⟩ := lookup_obs (.named "SystemDeserialize::SysNode" []) hi hs ob
  rw [sysNodeLookup_eq ns i hlt, sysNodeListLen_eq]
  exact ⟨rfl, hlt, hr⟩

/-- **`Lists::length` on extension elements** is `extGlListLen`. -/
theorem length_ext_refines {xs : ExtGlList} {v r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : RepExtList h xs v)
    (ob : ObsFn W MultiStarkSource.Aggregate.Obs.Names.«Lists::length<[Field; 3]>» [v] h r h'
      cs) :
    h' = h ∧ r = natV (extGlListLen xs) := by
  rw [length_ext_name] at ob
  obtain ⟨rfl, rfl⟩ := length_obs (.array .field 3) hs ob
  rw [extGlListLen_eq]
  exact ⟨rfl, rfl⟩

/-- **`Lists::length` on lookups** is `sysLookupListLen`. -/
theorem length_lookups_refines {ls : SysLookupList} {v r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : RepSysLookupList h ls v)
    (ob : ObsFn W MultiStarkSource.Aggregate.Obs.Names.«Lists::length<SystemDeserialize::SysLookup>»
      [v] h r h' cs) :
    h' = h ∧ r = natV (sysLookupListLen ls) := by
  rw [length_lookup_name] at ob
  obtain ⟨rfl, rfl⟩ := length_obs (.named "SystemDeserialize::SysLookup" []) hs ob
  rw [sysLookupListLen_eq]
  exact ⟨rfl, rfl⟩

end Refine.StarkVerifier
