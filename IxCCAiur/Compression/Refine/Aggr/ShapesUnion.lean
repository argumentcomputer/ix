import IxCCAiur.Compression.Refine.Aggr.ShapesOrder
import IxCCAiur.Compression.Refine.Aggr.ShapesSets

/-! # Unions of sorted address lists (`Refine.Aggregation`)

`assert_union_refines`: `Aggregation::aggr_assert_union(left, right, output)` is the mirror's
`aggrAssertUnionFuel` at every fuel above `|left| + |right|`, in particular at the fuel
`aggrAssertUnion` uses. Each step of the deployed merge removes the head of `left` or of `right`
(or both), so the recursion is bounded by the two lengths. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.Aggregation

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire AggregatePure
open MultiStark (F)
open MultiStarkSource.Aggregate.Obs

theorem ordStep_le {x y k : Nat} (hk : k ≤ 2) : ordStep x y k ≤ 2 := by
  unfold ordStep; split_ifs <;> omega

theorem aggrAddressOrder_le (d e : DigestBytes) : aggrAddressOrder d e ≤ 2 := by
  rw [aggrAddressOrder_cmpThen]
  simp only [cmpThen_eq, cmp_last]
  repeat' first | apply ordStep_le | decide

/-- A small natural is determined by its field element. -/
theorem small_of_natV {n k : Nat} (hn : n ≤ 2) (hk : k ≤ 2) (e : natV n = .field (k : F)) :
    n = k :=
  natCast_inj (lt_of_le_of_lt hn (by decide)) (lt_of_le_of_lt hk (by decide)) (Value.field.inj e)

theorem order_eq_zero {d e : DigestBytes} (h : natV (aggrAddressOrder d e) = .field 0) :
    aggrAddressOrder d e = 0 :=
  small_of_natV (aggrAddressOrder_le d e) (k := 0) (by omega) (by simpa using h)

theorem order_eq_one {d e : DigestBytes} (h : natV (aggrAddressOrder d e) = .field 1) :
    aggrAddressOrder d e = 1 :=
  small_of_natV (aggrAddressOrder_le d e) (k := 1) (by omega) (by simpa using h)

theorem order_ne {d e : DigestBytes} {k : Nat} (h : natV (aggrAddressOrder d e) ≠ .field (k : F)) :
    aggrAddressOrder d e ≠ k := by
  intro hk; apply h; rw [hk]

/-- **`Aggregation::aggr_assert_union`** on represented lists is `aggrAssertUnionFuel` at every
fuel above the two input lengths; no allocation. -/
theorem assert_union_refines : ∀ (n : Nat) (L M O : List DigestBytes)
    {x y z r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    L.length + M.length < n → RepAL h L x → RepAL h M y → RepAL h O z →
    ObsFn W "Aggregation::aggr_assert_union" [x, y, z] h r h' cs →
    aggrAssertUnionFuel n (ofL L) (ofL M) (ofL O) = 1 ∧ h' = h := by
  intro n
  induction n with
  | zero => intro L M O x y z r h h' cs hn; omega
  | succ n ih =>
    intro L M O x y z r h h' cs hn hx hy hz ob
    rcases «Aggregation::aggr_assert_union».obs ob with
      ⟨v, cs1, lx, ly, ev, -⟩ | ⟨v, cs1, lx, ly, ev, -⟩ |
      ⟨a, ar, b, br, o, orr, m1, cs1, v2, m2, cs2, cs3, lx, ly, lz, eo, eq, e, rec, -⟩ |
      ⟨a, ar, b, br, o, orr, m1, cs1, v2, m2, cs2, cs3, lx, ly, lz, eo, eq, e, rec, -⟩ |
      ⟨a, ar, b, br, o, orr, vo, m1, cs1, v2, m2, cs2, cs3, lx, ly, lz, eo, n0, n1, eq, e, rec, -⟩
    · obtain rfl := repAL_nil hx lx
      obtain ⟨hs, rfl⟩ := assert_same_list_refines M hy hz ev
      exact ⟨by simpa [aggrAssertUnionFuel, ofL] using hs, rfl⟩
    · obtain rfl := repAL_nil hy ly
      obtain ⟨hs, rfl⟩ := assert_same_list_refines L hx hz ev
      refine ⟨?_, rfl⟩
      cases L with
      | nil => simpa [aggrAssertUnionFuel, ofL] using hs
      | cons d D => simpa [aggrAssertUnionFuel, ofL] using hs
    · obtain ⟨d, D, rfl, hd, hD⟩ := repAL_cons hx lx
      obtain ⟨g, G, rfl, hg, hG⟩ := repAL_cons hy ly
      obtain ⟨f, Fs, rfl, hf, hF⟩ := repAL_cons hz lz
      obtain ⟨ho, rfl⟩ := address_order_refines hd hg eo
      have hord := order_eq_zero ho.symm
      obtain ⟨rfl, rfl⟩ := address_eq_refines hd hf eq
      have heq := eq_one_of_natV (digestBytesEq_01 _ _) e
      obtain ⟨hrec, rfl⟩ := ih D (g :: G) Fs (by simp at hn ⊢; omega) hD hy hF rec
      refine ⟨?_, rfl⟩
      simp only [ofL] at hrec
      simp [aggrAssertUnionFuel, ofL, hord, heq, hrec]
    · obtain ⟨d, D, rfl, hd, hD⟩ := repAL_cons hx lx
      obtain ⟨g, G, rfl, hg, hG⟩ := repAL_cons hy ly
      obtain ⟨f, Fs, rfl, hf, hF⟩ := repAL_cons hz lz
      obtain ⟨ho, rfl⟩ := address_order_refines hd hg eo
      have hord := order_eq_one ho.symm
      obtain ⟨rfl, rfl⟩ := address_eq_refines hd hf eq
      have heq := eq_one_of_natV (digestBytesEq_01 _ _) e
      obtain ⟨hrec, rfl⟩ := ih D G Fs (by simp at hn ⊢; omega) hD hG hF rec
      refine ⟨?_, rfl⟩
      simp [aggrAssertUnionFuel, ofL, hord, heq, hrec]
    · obtain ⟨d, D, rfl, hd, hD⟩ := repAL_cons hx lx
      obtain ⟨g, G, rfl, hg, hG⟩ := repAL_cons hy ly
      obtain ⟨f, Fs, rfl, hf, hF⟩ := repAL_cons hz lz
      obtain ⟨rfl, rfl⟩ := address_order_refines hd hg eo
      have h0 := order_ne (k := 0) (by simpa using n0)
      have h1 := order_ne (k := 1) (by simpa using n1)
      obtain ⟨rfl, rfl⟩ := address_eq_refines hg hf eq
      have heq := eq_one_of_natV (digestBytesEq_01 _ _) e
      obtain ⟨hrec, rfl⟩ := ih (d :: D) G Fs (by simp at hn ⊢; omega) hx hG hF rec
      refine ⟨?_, rfl⟩
      simp only [ofL] at hrec
      simp [aggrAssertUnionFuel, ofL, h0, h1, heq, hrec]

theorem listLen_ofL (L : List DigestBytes) : digestBytesListLen (ofL L) = L.length := by
  induction L with
  | nil => rfl
  | cons _ _ ih => simp only [ofL, digestBytesListLen, ih, List.length_cons]; omega

/-- **`aggr_assert_union` is `aggrAssertUnion`.** -/
theorem assert_union_refines' {L M O : List DigestBytes} {x y z r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hx : RepAL h L x) (hy : RepAL h M y) (hz : RepAL h O z)
    (ob : ObsFn W "Aggregation::aggr_assert_union" [x, y, z] h r h' cs) :
    aggrAssertUnion (ofL L) (ofL M) (ofL O) = 1 ∧ h' = h := by
  unfold aggrAssertUnion
  rw [listLen_ofL, listLen_ofL]
  exact assert_union_refines _ L M O (by omega) hx hy hz ob

/-- **`Aggregation::aggr_assert_disjoint_union`** on represented lists is
`aggrAssertDisjointUnionFuel` at every fuel above the two input lengths; no allocation. -/
theorem assert_disjoint_union_refines : ∀ (n : Nat) (L M O : List DigestBytes)
    {x y z r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    L.length + M.length < n → RepAL h L x → RepAL h M y → RepAL h O z →
    ObsFn W "Aggregation::aggr_assert_disjoint_union" [x, y, z] h r h' cs →
    aggrAssertDisjointUnionFuel n (ofL L) (ofL M) (ofL O) = 1 ∧ h' = h := by
  intro n
  induction n with
  | zero => intro L M O x y z r h h' cs hn; omega
  | succ n ih =>
    intro L M O x y z r h h' cs hn hx hy hz ob
    rcases «Aggregation::aggr_assert_disjoint_union».obs ob with
      ⟨v, cs1, lx, ly, ev, -⟩ | ⟨v, cs1, lx, ly, ev, -⟩ |
      ⟨a, ar, b, br, o, orr, m1, cs1, v2, m2, cs2, cs3, lx, ly, lz, eo, eq, e, rec, -⟩ |
      ⟨a, ar, b, br, o, orr, m1, cs1, lx, ly, lz, eo, bad, -⟩ |
      ⟨a, ar, b, br, o, orr, vo, m1, cs1, v2, m2, cs2, cs3, lx, ly, lz, eo, n0, n1, eq, e, rec, -⟩
    · obtain rfl := repAL_nil hx lx
      obtain ⟨hs, rfl⟩ := assert_same_list_refines M hy hz ev
      exact ⟨by simpa [aggrAssertDisjointUnionFuel, ofL] using hs, rfl⟩
    · obtain rfl := repAL_nil hy ly
      obtain ⟨hs, rfl⟩ := assert_same_list_refines L hx hz ev
      refine ⟨?_, rfl⟩
      cases L with
      | nil => simpa [aggrAssertDisjointUnionFuel, ofL] using hs
      | cons d D => simpa [aggrAssertDisjointUnionFuel, ofL] using hs
    · obtain ⟨d, D, rfl, hd, hD⟩ := repAL_cons hx lx
      obtain ⟨g, G, rfl, hg, hG⟩ := repAL_cons hy ly
      obtain ⟨f, Fs, rfl, hf, hF⟩ := repAL_cons hz lz
      obtain ⟨ho, rfl⟩ := address_order_refines hd hg eo
      have hord := order_eq_zero ho.symm
      obtain ⟨rfl, rfl⟩ := address_eq_refines hd hf eq
      have heq := eq_one_of_natV (digestBytesEq_01 _ _) e
      obtain ⟨hrec, rfl⟩ := ih D (g :: G) Fs (by simp at hn ⊢; omega) hD hy hF rec
      refine ⟨?_, rfl⟩
      simp only [ofL] at hrec
      simp [aggrAssertDisjointUnionFuel, ofL, hord, heq, hrec]
    · exact absurd (Value.field.inj bad) (by simp)
    · obtain ⟨d, D, rfl, hd, hD⟩ := repAL_cons hx lx
      obtain ⟨g, G, rfl, hg, hG⟩ := repAL_cons hy ly
      obtain ⟨f, Fs, rfl, hf, hF⟩ := repAL_cons hz lz
      obtain ⟨rfl, rfl⟩ := address_order_refines hd hg eo
      have h0 := order_ne (k := 0) (by simpa using n0)
      have h1 := order_ne (k := 1) (by simpa using n1)
      obtain ⟨rfl, rfl⟩ := address_eq_refines hg hf eq
      have heq := eq_one_of_natV (digestBytesEq_01 _ _) e
      obtain ⟨hrec, rfl⟩ := ih (d :: D) G Fs (by simp at hn ⊢; omega) hx hG hF rec
      refine ⟨?_, rfl⟩
      simp only [ofL] at hrec
      simp [aggrAssertDisjointUnionFuel, ofL, h0, h1, heq, hrec]

/-- **`aggr_assert_disjoint_union` is `aggrAssertDisjointUnion`.** -/
theorem assert_disjoint_union_refines' {L M O : List DigestBytes} {x y z r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hx : RepAL h L x) (hy : RepAL h M y) (hz : RepAL h O z)
    (ob : ObsFn W "Aggregation::aggr_assert_disjoint_union" [x, y, z] h r h' cs) :
    aggrAssertDisjointUnion (ofL L) (ofL M) (ofL O) = 1 ∧ h' = h := by
  unfold aggrAssertDisjointUnion
  rw [listLen_ofL, listLen_ofL]
  exact assert_disjoint_union_refines _ L M O (by omega) hx hy hz ob

/-- **`Aggregation::aggr_assert_disjoint`** on represented lists is `aggrAssertDisjointFuel` at
every fuel above the two lengths; no allocation. -/
theorem assert_disjoint_refines : ∀ (n : Nat) (L M : List DigestBytes)
    {x y r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    L.length + M.length < n → RepAL h L x → RepAL h M y →
    ObsFn W "Aggregation::aggr_assert_disjoint" [x, y] h r h' cs →
    aggrAssertDisjointFuel n (ofL L) (ofL M) = 1 ∧ h' = h := by
  intro n
  induction n with
  | zero => intro L M x y r h h' cs hn; omega
  | succ n ih =>
    intro L M x y r h h' cs hn hx hy ob
    rcases «Aggregation::aggr_assert_disjoint».obs ob with
      ⟨v, lx, ly, -, rfl, -⟩ | ⟨v, lx, ly, -, rfl, -⟩ |
      ⟨a, ar, b, br, m1, cs1, cs2, lx, ly, eo, rec, -⟩ |
      ⟨a, ar, b, br, m1, cs1, lx, ly, eo, bad, -, -, -⟩ |
      ⟨a, ar, b, br, vo, m1, cs1, cs2, lx, ly, eo, n0, n1, rec, -⟩
    · obtain rfl := repAL_nil hx lx
      exact ⟨by simp [aggrAssertDisjointFuel, ofL], rfl⟩
    · obtain rfl := repAL_nil hy ly
      refine ⟨?_, rfl⟩
      cases L <;> simp [aggrAssertDisjointFuel, ofL]
    · obtain ⟨d, D, rfl, hd, hD⟩ := repAL_cons hx lx
      obtain ⟨g, G, rfl, hg, hG⟩ := repAL_cons hy ly
      obtain ⟨ho, rfl⟩ := address_order_refines hd hg eo
      have hord := order_eq_zero ho.symm
      obtain ⟨hrec, rfl⟩ := ih D (g :: G) (by simp at hn ⊢; omega) hD hy rec
      refine ⟨?_, rfl⟩
      simp only [ofL] at hrec
      simp [aggrAssertDisjointFuel, ofL, hord, hrec]
    · exact absurd (Value.field.inj bad) (by simp)
    · obtain ⟨d, D, rfl, hd, hD⟩ := repAL_cons hx lx
      obtain ⟨g, G, rfl, hg, hG⟩ := repAL_cons hy ly
      obtain ⟨rfl, rfl⟩ := address_order_refines hd hg eo
      have h0 := order_ne (k := 0) (by simpa using n0)
      have h1 := order_ne (k := 1) (by simpa using n1)
      obtain ⟨hrec, rfl⟩ := ih (d :: D) G (by simp at hn ⊢; omega) hx hG rec
      refine ⟨?_, rfl⟩
      simp only [ofL] at hrec
      simp [aggrAssertDisjointFuel, ofL, h0, h1, hrec]

/-- **`aggr_assert_disjoint` is `aggrAssertDisjoint`.** -/
theorem assert_disjoint_refines' {L M : List DigestBytes} {x y r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hx : RepAL h L x) (hy : RepAL h M y)
    (ob : ObsFn W "Aggregation::aggr_assert_disjoint" [x, y] h r h' cs) :
    aggrAssertDisjoint (ofL L) (ofL M) = 1 ∧ h' = h := by
  unfold aggrAssertDisjoint
  rw [listLen_ofL, listLen_ofL]
  exact assert_disjoint_refines _ L M (by omega) hx hy ob

end Refine.Aggregation
