import IxCCAiur.Compression.Refine.Aggr.ShapesRead

/-! # Set operations on sorted address lists (`Refine.Aggregation`)

The shapes compare sets of content addresses held as strictly sorted lists
(`Lists::List<Bytes::AddressRef>`). This file relates the deployed list functions to the
mirror's (`AggregatePure`), over lists represented by `RepList addrNodeEnum RepAddr`:

* `assert_same_list_refines`: `aggr_assert_same_list` is `aggrAssertSameList`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.Aggregation

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire AggregatePure
open MultiStark (F)
open MultiStarkSource.Aggregate.Obs

/-- A deployed list of addresses holding the mirror addresses `L`. -/
abbrev RepAL (h : Heap F) (L : List DigestBytes) (v : SourceValue F) : Prop :=
  Aiur.Library.List.RepList addrNodeEnum RepAddr h L v

theorem addrNode_eq : Names.«Lists::Node<&[Field; 32]>» = addrNodeEnum := by decide +kernel

theorem repAL_nil {h : Heap F} {L : List DigestBytes} {v : SourceValue F} (hv : RepAL h L v)
    (ld : loadValue h v = .ok (.construct Names.«Lists::Node<&[Field; 32]>» "Nil" [])) :
    L = [] := by
  rw [addrNode_eq] at ld
  exact IxVM.Refinement.Lib.rep_nil_of_load hv ld

theorem repAL_cons {h : Heap F} {L : List DigestBytes} {v x y : SourceValue F}
    (hv : RepAL h L v)
    (ld : loadValue h v = .ok (.construct Names.«Lists::Node<&[Field; 32]>» "Cons" [x, y])) :
    ∃ d D, L = d :: D ∧ RepAddr h d x ∧ RepAL h D y := by
  rw [addrNode_eq] at ld
  exact IxVM.Refinement.Lib.rep_cons_of_load hv ld

/-- **`Aggregation::aggr_assert_same_list`** on represented lists: they are equal
(`aggrAssertSameList = 1`); no allocation. -/
theorem assert_same_list_refines : ∀ (L : List DigestBytes) {M : List DigestBytes}
    {x y r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepAL h L x → RepAL h M y →
    ObsFn W "Aggregation::aggr_assert_same_list" [x, y] h r h' cs →
    aggrAssertSameList (ofL L) (ofL M) = 1 ∧ h' = h := by
  intro L
  induction L with
  | nil =>
    intro M x y r h h' cs hx hy ob
    rcases «Aggregation::aggr_assert_same_list».obs ob with
      ⟨lx, ly, -, rfl, -⟩ | ⟨a, ar, b, br, v, m, cs1, cs2, lx, ly, ev, e, rec, -⟩
    · obtain rfl := repAL_nil hy ly
      exact ⟨rfl, rfl⟩
    · obtain ⟨d, D, he, -, -⟩ := repAL_cons hx lx
      cases he
  | cons d D ih =>
    intro M x y r h h' cs hx hy ob
    rcases «Aggregation::aggr_assert_same_list».obs ob with
      ⟨lx, ly, -, rfl, -⟩ | ⟨a, ar, b, br, v, m, cs1, cs2, lx, ly, ev, e, rec, -⟩
    · cases repAL_nil hx lx
    · obtain ⟨d', D', he, hd, hD⟩ := repAL_cons hx lx
      cases he
      obtain ⟨e', E', rfl, he', hE'⟩ := repAL_cons hy ly
      obtain ⟨rfl, rfl⟩ := address_eq_refines hd he' ev
      have q := eq_one_of_natV (digestBytesEq_01 _ _) e
      obtain ⟨hrec, rfl⟩ := ih hD hE' rec
      refine ⟨?_, rfl⟩
      simp [ofL, aggrAssertSameList, q, hrec]

end Refine.Aggregation
