import IxCCAiur.Compression.Refine.Aggr.ShapesTree

/-! # Optional 64-byte `B2M16` trees and the user-axiom merge (`Refine.Aggregation`)

* `load_optional_tree_refines`: `Aggregation::aggr_load_optional_tree(o)` is the empty list for
  `None` and a canonical 64-byte tree for `Some root`; in both cases `aggrCheckOptionalTree64 o`
  accepts the bytes read (none for `None`).
* `assert_axioms_merge_refines`: `Aggregation::aggr_assert_axioms_merge(l, r, o)` accepts only
  when `aggrAssertAxiomsMerge64 l r o` accepts on the tree bytes the run reads: the output equals
  the one side present or the common value, and otherwise the output tree is the union of the two
  input trees. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.Aggregation

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire AggregatePure
open MultiStark (F)
open MultiStarkSource.Aggregate.Obs
open WireBridge (ofBytes)
open Refine.Aggr.B2M16 (Addr64 RepAddr64 RepOptAddr64 address64_eq_refines)

/-- Exact equality on `Option Addr64`. -/
def optAddr64Eq (a b : Option Addr64) : Nat :=
  if a = b then 1 else 0

theorem optAddr64Eq_01 (a b : Option Addr64) : optAddr64Eq a b = 0 ∨ optAddr64Eq a b = 1 := by
  unfold optAddr64Eq; split_ifs <;> simp

theorem repOptAddr64_none_eq {h : Heap F} {o : Option Addr64}
    (hx : RepOptAddr64 h o (.construct Names.«Options::Option<&[Field; 64]>» "None" [])) :
    o = none := by
  cases o with
  | none => rfl
  | some d =>
    obtain ⟨_, he, _⟩ := hx
    rw [← optNames_eq] at he
    simp at he

theorem repOptAddr64_some_eq {h : Heap F} {o : Option Addr64} {x : SourceValue F}
    (hx : RepOptAddr64 h o (.construct Names.«Options::Option<&[Field; 64]>» "Some" [x])) :
    ∃ d, o = some d ∧ RepAddr64 h d x := by
  cases o with
  | none =>
    simp only [RepOptAddr64] at hx
    rw [← optNames_eq] at hx
    simp at hx
  | some d =>
    obtain ⟨p, he, hp⟩ := hx
    rw [← optNames_eq] at he
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
    subst he
    exact ⟨d, rfl, hp⟩

/-- Verify an optional 64-byte canonical tree (`Aggregation::aggr_load_optional_tree`). -/
def aggrCheckOptionalTree64 (optRoot : Option Addr64) (treeBytes : ByteList) : ParseAddr64List :=
  match optRoot with
  | none => ⟨1, [], .nil⟩
  | some root => aggrCheckCanonicalTree64 root treeBytes

/-- Soundness of `aggrCheckOptionalTree64`. -/
theorem aggrCheckOptionalTree64_sound {o : Option Addr64} {bs : ByteList}
    (hok : (aggrCheckOptionalTree64 o bs).ok = 1) :
    let L := (aggrCheckOptionalTree64 o bs).val
    StrictSorted64 L ∧ (o = none → L = []) ∧
    (∀ r, o = some r → L ≠ [] ∧ aggrCanonicalRoot64 L = r) := by
  cases o with
  | none =>
    exact ⟨trivial, fun _ => rfl, fun _ h => by cases h⟩
  | some r =>
    obtain ⟨hne, hs, hrt⟩ := aggrCheckCanonicalTree64_sound hok
    exact ⟨hs, (fun h => by cases h), (fun r' hr => by cases hr; exact ⟨hne, hrt⟩)⟩

/-- Pure 64-byte mirror of `Aggregation::aggr_assert_axioms_merge`. -/
def aggrAssertAxiomsMerge64 (left right output : Option Addr64)
    (leftTree rightTree outTree : ByteList) : Nat :=
  match left with
  | none => optAddr64Eq right output
  | some la =>
    match right with
    | none => optAddr64Eq (some la) output
    | some ra =>
      if la = ra then optAddr64Eq (some la) output
      else
        match output with
        | none => 0
        | some oa =>
          let cl := aggrCheckCanonicalTree64 la leftTree
          let cr := aggrCheckCanonicalTree64 ra rightTree
          let co := aggrCheckCanonicalTree64 oa outTree
          if cl.ok == 1 && cr.ok == 1 && co.ok == 1 then
            aggrAssertUnion64 cl.val cr.val co.val
          else 0

/-- **`Aggregation::aggr_load_optional_tree(o)`** on a represented 64-byte option:
`aggrCheckOptionalTree64 o` accepts the bytes the run reads, and the result represents its
leaves (`RepAL64`). -/
theorem load_optional_tree_refines (rbs : ReadByteStreamLeaf) {o : Option Addr64}
    {x r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} (hx : RepOptAddr64 h o x)
    (ob : ObsFn W "Aggregation::aggr_load_optional_tree" [x] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ (tb : List UInt8) (L : List Addr64),
      aggrCheckOptionalTree64 o (ofBytes tb) = ⟨1, L, .nil⟩ ∧ RepAL64 h' L r := by
  rcases «Aggregation::aggr_load_optional_tree».obs ob with
    ⟨ex, rfl, rfl, -⟩ | ⟨a, cs1, -, ex, lt, rfl⟩
  · subst ex
    obtain rfl := repOptAddr64_none_eq hx
    exact ⟨Heap.Extends.snoc _ _, [], [], rfl, repAL64_store_nil h⟩
  · subst ex
    obtain ⟨d, rfl, hd⟩ := repOptAddr64_some_eq hx
    obtain ⟨e, tb, L, hc, hL⟩ :=
      load_canonical_tree_refines rbs hd lt (hb.mono fun y hy => by simp [hy])
    exact ⟨e, tb, L, hc, hL⟩

/-- **`Aggregation::aggr_assert_axioms_merge(l, r, o)`** on represented 64-byte options:
`aggrAssertAxiomsMerge64 l r o` accepts on the tree bytes the run reads. -/
theorem assert_axioms_merge_refines (rbs : ReadByteStreamLeaf) {l m o : Option Addr64}
    {x y z r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} (hx : RepOptAddr64 h l x)
    (hy : RepOptAddr64 h m y) (hz : RepOptAddr64 h o z)
    (ob : ObsFn W "Aggregation::aggr_assert_axioms_merge" [x, y, z] h r h' cs)
    (hb : FieldArgsBounded cs callBound) :
    Heap.Extends h h' ∧ ∃ tl tm to_ : List UInt8,
      aggrAssertAxiomsMerge64 l m o (ofBytes tl) (ofBytes tm) (ofBytes to_) = 1 := by
  rcases «Aggregation::aggr_assert_axioms_merge».obs ob with
    ⟨v, m1, cs1, ex, ev, hv, rfl, rfl, -⟩ |
    ⟨la, v, m1, cs1, -, ex, ey, ev, hv, rfl, rfl, -⟩ |
    ⟨la, ra, m1, cs1, v, m2, cs2, -, ex, -, ey, eq1, ev, hv, rfl, rfl, -⟩ |
    ⟨la, ra, v, m1, cs1, oa, v1, m2, cs2, v2, m3, cs3, v3, m4, cs4, cs5, -, ex, -, ey, eq1, hne, ez,
      t1, t2, t3, un, rfl⟩
  · subst ex hv
    obtain rfl := repOptAddr64_none_eq hx
    obtain ⟨hr, rfl⟩ := opt_address_eq_refines hy hz ev
    have hmo : m = o := by by_contra hne'; simp [hne'] at hr
    exact ⟨Heap.Extends.refl _, [], [], [], by simp [aggrAssertAxiomsMerge64, optAddr64Eq, hmo]⟩
  · subst ex ey hv
    obtain ⟨d, rfl, hd⟩ := repOptAddr64_some_eq hx
    obtain rfl := repOptAddr64_none_eq hy
    obtain ⟨hr, rfl⟩ := opt_address_eq_refines (o := some d) ⟨la, by rw [optNames_eq], hd⟩ hz ev
    have hdo : some d = o := by by_contra hne'; simp [hne'] at hr
    exact ⟨Heap.Extends.refl _, [], [], [], by simp [aggrAssertAxiomsMerge64, optAddr64Eq, hdo]⟩
  · subst ex ey hv
    obtain ⟨d, rfl, hd⟩ := repOptAddr64_some_eq hx
    obtain ⟨e, rfl, he⟩ := repOptAddr64_some_eq hy
    obtain ⟨hr, rfl⟩ := address64_eq_refines hd he eq1
    have hde : d = e := by by_contra hne'; simp [hne'] at hr
    obtain ⟨hr2, rfl⟩ := opt_address_eq_refines (o := some d) ⟨la, by rw [optNames_eq], hd⟩ hz ev
    have hdo : some d = o := by by_contra hne'; simp [hne'] at hr2
    subst hde
    exact ⟨Heap.Extends.refl _, [], [], [], by simp [aggrAssertAxiomsMerge64, optAddr64Eq, hdo]⟩
  · subst ex ey ez
    obtain ⟨d, rfl, hd⟩ := repOptAddr64_some_eq hx
    obtain ⟨e, rfl, he⟩ := repOptAddr64_some_eq hy
    obtain ⟨f, rfl, hf⟩ := repOptAddr64_some_eq hz
    obtain ⟨hr, rfl⟩ := address64_eq_refines hd he eq1
    have hde : d ≠ e := fun heq => hne (by subst heq; simp [hr])
    obtain ⟨e1, tl, L, hcl, hL⟩ :=
      load_canonical_tree_refines rbs hd t1 (hb.mono fun y hy => by simp [hy])
    obtain ⟨e2, tm, M, hcm, hM⟩ :=
      load_canonical_tree_refines rbs (he.mono e1) t2 (hb.mono fun y hy => by simp [hy])
    obtain ⟨e3, to_, O, hco, hO⟩ :=
      load_canonical_tree_refines rbs (hf.mono (e1.trans e2)) t3 (hb.mono fun y hy => by simp [hy])
    obtain ⟨hu, rfl⟩ := assert_union_refines' (repAL64_mono (e2.trans e3) hL)
      (repAL64_mono e3 hM) hO un
    refine ⟨e1.trans (e2.trans e3), tl, tm, to_, ?_⟩
    simp [aggrAssertAxiomsMerge64, hde, hcl, hcm, hco, hu]

/-- info: 'Refine.Aggregation.load_optional_tree_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms load_optional_tree_refines

/-- info: 'Refine.Aggregation.assert_axioms_merge_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms assert_axioms_merge_refines

end Refine.Aggregation
