import IxCCAiur.Compression.Refine.Aggr.ShapesRead

/-! # Set operations on sorted 64-byte `B2M16` address lists (`Refine.Aggregation`)

The shapes compare sets of 64-byte `B2M16` content addresses held as strictly sorted lists
(`Lists::List<B2M16::Address64Ref>`). This file relates the deployed list equality check to
exact list equality over lists represented by `RepList addr64NodeEnum RepAddr64`:

* `assert_same_list_refines`: `aggr_assert_same_list` decides exact equality `L = M` with no
  heap allocation. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.Aggregation

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStarkSource.Aggregate.Obs
open Refine.Aggr.B2M16 (Addr64 RepAddr64 repAddr64_mono address64_eq_refines)

/-- The enum of deployed `Lists::List<B2M16::Address64Ref>` nodes. -/
def addr64NodeEnum : String := Aiur.Library.List.nodeEnumName (.ptr (.array .field 64))

/-- A deployed list of 64-byte `B2M16` addresses holding `L`. -/
abbrev RepAL64 (h : Heap F) (L : List Addr64) (v : SourceValue F) : Prop :=
  Aiur.Library.List.RepList addr64NodeEnum RepAddr64 h L v

theorem repAL64_mono : HeapMono₂ RepAL64 :=
  fun _ _ _ _ ext r => Aiur.Library.List.repList_heapMono₂ addr64NodeEnum repAddr64_mono ext r

theorem addr64Node_eq : Names.«Lists::Node<&[Field; 64]>» = addr64NodeEnum := by decide +kernel

theorem repAL64_nil {h : Heap F} {L : List Addr64} {v : SourceValue F} (hv : RepAL64 h L v)
    (ld : loadValue h v = .ok (.construct Names.«Lists::Node<&[Field; 64]>» "Nil" [])) :
    L = [] := by
  rw [addr64Node_eq] at ld
  exact IxVM.Refinement.Lib.rep_nil_of_load hv ld

theorem repAL64_cons {h : Heap F} {L : List Addr64} {v x y : SourceValue F}
    (hv : RepAL64 h L v)
    (ld : loadValue h v = .ok (.construct Names.«Lists::Node<&[Field; 64]>» "Cons" [x, y])) :
    ∃ d D, L = d :: D ∧ RepAddr64 h d x ∧ RepAL64 h D y := by
  rw [addr64Node_eq] at ld
  exact IxVM.Refinement.Lib.rep_cons_of_load hv ld

/-- **`Aggregation::aggr_assert_same_list`** on represented 64-byte `B2M16` address lists: they
are equal (`L = M`); no allocation. -/
theorem assert_same_list_refines : ∀ (L : List Addr64) {M : List Addr64}
    {x y r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepAL64 h L x → RepAL64 h M y →
    ObsFn W "Aggregation::aggr_assert_same_list" [x, y] h r h' cs →
    L = M ∧ h' = h := by
  intro L
  induction L with
  | nil =>
    intro M x y r h h' cs hx hy ob
    rcases «Aggregation::aggr_assert_same_list».obs ob with
      ⟨lx, ly, -, rfl, -⟩ | ⟨a, ar, b, br, v, m, cs1, cs2, lx, ly, ev, e, rec, -⟩
    · obtain rfl := repAL64_nil hy ly
      exact ⟨rfl, rfl⟩
    · obtain ⟨d, D, he, -, -⟩ := repAL64_cons hx lx
      cases he
  | cons d D ih =>
    intro M x y r h h' cs hx hy ob
    rcases «Aggregation::aggr_assert_same_list».obs ob with
      ⟨lx, ly, -, rfl, -⟩ | ⟨a, ar, b, br, v, m, cs1, cs2, lx, ly, ev, e, rec, -⟩
    · cases repAL64_nil hx lx
    · obtain ⟨d', D', he, hd, hD⟩ := repAL64_cons hx lx
      cases he
      obtain ⟨e', E', rfl, he', hE'⟩ := repAL64_cons hy ly
      obtain ⟨hr, rfl⟩ := address64_eq_refines hd he' ev
      have hde : d = e' := by
        by_contra hne
        rw [hr] at e
        simp [hne] at e
      obtain ⟨hrec, rfl⟩ := ih hD hE' rec
      exact ⟨congrArg₂ List.cons hde hrec, rfl⟩

/-- info: 'Refine.Aggregation.assert_same_list_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms assert_same_list_refines

end Refine.Aggregation
