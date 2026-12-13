import IxCCAiur.Compression.Refine.Aggr.ShapesTree

/-! # Optional trees and the user-axiom merge (`Refine.Aggregation`)

* `load_optional_tree_refines`: `Aggregation::aggr_load_optional_tree(o)` is the empty list for
  `None` and a canonical tree for `Some root`; in both cases the mirror's
  `aggrCheckOptionalTree o` accepts the bytes read (none for `None`).
* `assert_axioms_merge_refines`: `Aggregation::aggr_assert_axioms_merge(l, r, o)` accepts only
  when the mirror's `aggrAssertAxiomsMerge l r o` accepts on the tree bytes the run reads: the
  output equals the one side present or the common value, and otherwise the output tree is the
  union of the two input trees. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.Aggregation

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire AggregatePure
open MultiStark (F)
open MultiStarkSource.Aggregate.Obs
open WireBridge (ofBytes)

theorem optAddrEq_01 (a b : OptAddr) : optAddrEq a b = 0 ∨ optAddrEq a b = 1 := by
  cases a <;> cases b <;> simp [optAddrEq, digestBytesEq_01]

theorem repOptAddr_none_eq {h : Heap F} {o : OptAddr}
    (hx : RepOptAddr h o (.construct Names.«Options::Option<&[Field; 32]>» "None" [])) :
    o = .none := by
  cases o with
  | none => rfl
  | some d =>
    obtain ⟨_, he, _⟩ := hx
    rw [← optNames_eq] at he
    simp at he

theorem repOptAddr_some_eq {h : Heap F} {o : OptAddr} {x : SourceValue F}
    (hx : RepOptAddr h o (.construct Names.«Options::Option<&[Field; 32]>» "Some" [x])) :
    ∃ d, o = .some d ∧ RepAddr h d x := by
  cases o with
  | none =>
    simp only [RepOptAddr] at hx
    rw [← optNames_eq] at hx
    simp at hx
  | some d =>
    obtain ⟨p, he, hp⟩ := hx
    rw [← optNames_eq] at he
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
    subst he
    exact ⟨d, rfl, hp⟩

/-- **`Aggregation::aggr_load_optional_tree(o)`** on a represented option: the mirror's
`aggrCheckOptionalTree o` accepts the bytes the run reads, and the result represents its
leaves. -/
theorem load_optional_tree_refines (rbs : ReadByteStreamLeaf) {o : OptAddr}
    {x r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} (hx : RepOptAddr h o x)
    (ob : ObsFn W "Aggregation::aggr_load_optional_tree" [x] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ (tb : List UInt8) (L : List DigestBytes),
      aggrCheckOptionalTree o (ofBytes tb) = ⟨1, ofL L, .nil⟩ ∧ RepAL h' L r := by
  rcases «Aggregation::aggr_load_optional_tree».obs ob with
    ⟨ex, rfl, rfl, -⟩ | ⟨a, cs1, -, ex, lt, rfl⟩
  · subst ex
    obtain rfl := repOptAddr_none_eq hx
    exact ⟨Heap.Extends.snoc _ _, [], [], rfl, repAL_store_nil h⟩
  · subst ex
    obtain ⟨d, rfl, hd⟩ := repOptAddr_some_eq hx
    obtain ⟨e, tb, L, hc, hL⟩ :=
      load_canonical_tree_refines rbs hd lt (hb.mono fun y hy => by simp [hy])
    exact ⟨e, tb, L, hc, hL⟩

/-- **`Aggregation::aggr_assert_axioms_merge(l, r, o)`** on represented options: the mirror's
`aggrAssertAxiomsMerge l r o` accepts on the tree bytes the run reads. -/
theorem assert_axioms_merge_refines (rbs : ReadByteStreamLeaf) {l m o : OptAddr}
    {x y z r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} (hx : RepOptAddr h l x)
    (hy : RepOptAddr h m y) (hz : RepOptAddr h o z)
    (ob : ObsFn W "Aggregation::aggr_assert_axioms_merge" [x, y, z] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ tl tm to_ : List UInt8,
      aggrAssertAxiomsMerge l m o (ofBytes tl) (ofBytes tm) (ofBytes to_) = 1 := by
  rcases «Aggregation::aggr_assert_axioms_merge».obs ob with
    ⟨v, m1, cs1, ex, ev, hv, rfl, rfl, -⟩ |
    ⟨la, v, m1, cs1, -, ex, ey, ev, hv, rfl, rfl, -⟩ |
    ⟨la, ra, m1, cs1, v, m2, cs2, -, ex, -, ey, eq1, ev, hv, rfl, rfl, -⟩ |
    ⟨la, ra, v, m1, cs1, oa, v1, m2, cs2, v2, m3, cs3, v3, m4, cs4, cs5, -, ex, -, ey, eq1, hne, ez,
      t1, t2, t3, un, rfl⟩
  · subst ex hv
    obtain rfl := repOptAddr_none_eq hx
    obtain ⟨hr, rfl⟩ := opt_address_eq_refines hy hz ev
    have h1 := eq_one_of_natV (optAddrEq_01 _ _) hr.symm
    exact ⟨Heap.Extends.refl _, [], [], [], by simp [aggrAssertAxiomsMerge, h1]⟩
  · subst ex ey hv
    obtain ⟨d, rfl, hd⟩ := repOptAddr_some_eq hx
    obtain rfl := repOptAddr_none_eq hy
    obtain ⟨hr, rfl⟩ := opt_address_eq_refines (o := .some d) ⟨la, by rw [optNames_eq], hd⟩ hz ev
    have h1 := eq_one_of_natV (optAddrEq_01 _ _) hr.symm
    exact ⟨Heap.Extends.refl _, [], [], [], by simp [aggrAssertAxiomsMerge, h1]⟩
  · subst ex ey hv
    obtain ⟨d, rfl, hd⟩ := repOptAddr_some_eq hx
    obtain ⟨e, rfl, he⟩ := repOptAddr_some_eq hy
    obtain ⟨hr, rfl⟩ := address_eq_refines hd he eq1
    have hde := eq_one_of_natV (digestBytesEq_01 _ _) hr.symm
    obtain ⟨hr2, rfl⟩ := opt_address_eq_refines (o := .some d) ⟨la, by rw [optNames_eq], hd⟩ hz ev
    have h1 := eq_one_of_natV (optAddrEq_01 _ _) hr2.symm
    exact ⟨Heap.Extends.refl _, [], [], [], by simp [aggrAssertAxiomsMerge, hde, h1]⟩
  · subst ex ey ez
    obtain ⟨d, rfl, hd⟩ := repOptAddr_some_eq hx
    obtain ⟨e, rfl, he⟩ := repOptAddr_some_eq hy
    obtain ⟨f, rfl, hf⟩ := repOptAddr_some_eq hz
    obtain ⟨hr, rfl⟩ := address_eq_refines hd he eq1
    have hde : digestBytesEq d e ≠ 1 := fun h1 => hne (by rw [hr, h1]; rfl)
    obtain ⟨e1, tl, L, hcl, hL⟩ :=
      load_canonical_tree_refines rbs hd t1 (hb.mono fun y hy => by simp [hy])
    obtain ⟨e2, tm, M, hcm, hM⟩ :=
      load_canonical_tree_refines rbs (he.mono e1) t2 (hb.mono fun y hy => by simp [hy])
    obtain ⟨e3, to_, O, hco, hO⟩ :=
      load_canonical_tree_refines rbs (hf.mono (e1.trans e2)) t3 (hb.mono fun y hy => by simp [hy])
    obtain ⟨hu, rfl⟩ := assert_union_refines' (repAL_mono (e2.trans e3) hL) (repAL_mono e3 hM) hO un
    refine ⟨e1.trans (e2.trans e3), tl, tm, to_, ?_⟩
    simp [aggrAssertAxiomsMerge, hde, hcl, hcm, hco, hu]

end Refine.Aggregation
