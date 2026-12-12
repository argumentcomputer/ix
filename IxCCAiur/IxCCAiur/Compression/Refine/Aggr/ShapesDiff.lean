import IxCCAiur.Compression.Refine.Aggr.ShapesUnion

/-! # The flat assumption difference (`Refine.Aggregation`)

`Aggregation::aggr_assert_difference(left, right, left_subjects, output)` merges two sorted
assumption lists (`aggr_next_assumption`), drops every right-only candidate (`source = 2`) found
in the sorted subject list (`aggr_seek_subject`), preserves all left-only (`source = 0`) and
shared (`source = 1`) candidates, and checks that the remaining candidates are `output`, in order.
Against the mirror:

* `next_assumption_refines`: `aggr_next_assumption` is `aggrNextAssumption` (`RepNext`);
* `seek_subject_refines`: `aggr_seek_subject` is `aggrSeekSubject`;
* `assert_difference_refines`: `aggr_assert_difference` is `aggrAssertDifferenceFuel` at every
  fuel above the two assumption lengths (each step removes at least one candidate), in particular
  `aggrAssertDifference`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.Aggregation

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire AggregatePure
open MultiStark (F)
open MultiStarkSource.Aggregate.Obs

/-- The deployed enum `Aggregation::AggrNextAssumption`. -/
def nextEnum : String := "Aggregation::AggrNextAssumption"

@[simp] theorem toL_nil : DigestBytesList.nil.toL = [] := rfl

@[simp] theorem toL_cons (d : DigestBytes) (D : DigestBytesList) :
    (DigestBytesList.cons d D).toL = d :: D.toL := rfl

/-- **A deployed merge step** holding the mirror's `NextAssumption`. -/
def RepNext (h : Heap F) : NextAssumption → SourceValue F → Prop
  | .done, v => v = .construct nextEnum "Done" []
  | .more c s lr rr, v => ∃ cv lv rv, v = .construct nextEnum "More" [cv, natV s, lv, rv] ∧
      RepAddr h c cv ∧ RepAL h lr.toL lv ∧ RepAL h rr.toL rv

theorem order_eq_two {d e : DigestBytes} (n0 : aggrAddressOrder d e ≠ 0)
    (n1 : aggrAddressOrder d e ≠ 1) : aggrAddressOrder d e = 2 := by
  have := aggrAddressOrder_le d e; omega

/-- **`Aggregation::aggr_next_assumption`** on represented lists is `aggrNextAssumption`; no
allocation. -/
theorem next_assumption_refines {L M : List DigestBytes} {x y r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hx : RepAL h L x) (hy : RepAL h M y)
    (ob : ObsFn W "Aggregation::aggr_next_assumption" [x, y] h r h' cs) :
    h' = h ∧ RepNext h (aggrNextAssumption (ofL L) (ofL M)) r := by
  rcases «Aggregation::aggr_next_assumption».obs ob with
    ⟨lx, ly, rfl, rfl, -⟩ | ⟨a, ar, lx, ly, rfl, rfl, -⟩ | ⟨b, br, lx, ly, rfl, rfl, -⟩ |
    ⟨a, ar, b, br, m, cs1, lx, ly, eo, rfl, rfl, -⟩ |
    ⟨a, ar, b, br, m, cs1, lx, ly, eo, rfl, rfl, -⟩ |
    ⟨a, ar, b, br, v, m, cs1, lx, ly, eo, n0, n1, rfl, rfl, -⟩
  · obtain rfl := repAL_nil hx lx
    obtain rfl := repAL_nil hy ly
    exact ⟨rfl, by simp [aggrNextAssumption, ofL, RepNext, nextEnum]⟩
  · obtain ⟨d, D, rfl, hd, hD⟩ := repAL_cons hx lx
    obtain rfl := repAL_nil hy ly
    refine ⟨rfl, ?_⟩
    simp only [aggrNextAssumption, ofL, RepNext]
    exact ⟨a, ar, y, by simp [nextEnum], hd, by simpa using hD, hy⟩
  · obtain rfl := repAL_nil hx lx
    obtain ⟨g, G, rfl, hg, hG⟩ := repAL_cons hy ly
    refine ⟨rfl, ?_⟩
    simp only [aggrNextAssumption, ofL, RepNext]
    exact ⟨b, x, br, by simp [nextEnum], hg, hx, by simpa using hG⟩
  · obtain ⟨d, D, rfl, hd, hD⟩ := repAL_cons hx lx
    obtain ⟨g, G, rfl, hg, hG⟩ := repAL_cons hy ly
    obtain ⟨ho, rfl⟩ := address_order_refines hd hg eo
    have hord := order_eq_zero ho.symm
    refine ⟨rfl, ?_⟩
    simp only [aggrNextAssumption, ofL, hord, RepNext, beq_self_eq_true, ↓reduceIte]
    exact ⟨a, ar, y, by simp [nextEnum], hd, by simpa using hD, by simpa [ofL] using hy⟩
  · obtain ⟨d, D, rfl, hd, hD⟩ := repAL_cons hx lx
    obtain ⟨g, G, rfl, hg, hG⟩ := repAL_cons hy ly
    obtain ⟨ho, rfl⟩ := address_order_refines hd hg eo
    have hord := order_eq_one ho.symm
    refine ⟨rfl, ?_⟩
    simp only [aggrNextAssumption, ofL, hord, RepNext]
    exact ⟨a, ar, br, by simp [nextEnum], hd, by simpa using hD, by simpa using hG⟩
  · obtain ⟨d, D, rfl, hd, hD⟩ := repAL_cons hx lx
    obtain ⟨g, G, rfl, hg, hG⟩ := repAL_cons hy ly
    obtain ⟨rfl, rfl⟩ := address_order_refines hd hg eo
    have h0 := order_ne (k := 0) (by simpa using n0)
    have h1 := order_ne (k := 1) (by simpa using n1)
    have hord := order_eq_two h0 h1
    refine ⟨rfl, ?_⟩
    simp only [aggrNextAssumption, ofL, hord, RepNext]
    exact ⟨b, x, br, by simp [nextEnum], hg, by simpa [ofL] using hx, by simpa using hG⟩

/-- Each merge step removes at least one candidate. -/
theorem next_len (L M : List DigestBytes) {c : DigestBytes} {s : Nat}
    {lr rr : DigestBytesList} (e : aggrNextAssumption (ofL L) (ofL M) = .more c s lr rr) :
    lr.toL.length + rr.toL.length < L.length + M.length := by
  cases L with
  | nil =>
    cases M with
    | nil => simp [aggrNextAssumption, ofL] at e
    | cons g G =>
      simp only [aggrNextAssumption, ofL, NextAssumption.more.injEq] at e
      obtain ⟨-, -, rfl, rfl⟩ := e
      simp [DigestBytesList.toL]
  | cons d D =>
    cases M with
    | nil =>
      simp only [aggrNextAssumption, ofL, NextAssumption.more.injEq] at e
      obtain ⟨-, -, rfl, rfl⟩ := e
      simp [DigestBytesList.toL]
    | cons g G =>
      simp only [aggrNextAssumption, ofL] at e
      split_ifs at e <;> simp only [NextAssumption.more.injEq] at e <;>
        obtain ⟨-, -, rfl, rfl⟩ := e
      all_goals simp only [toL_cons, toL_ofL, List.length_cons]
      all_goals omega

/-- The source tag produced by `aggrNextAssumption` is in `{0, 1, 2}`. -/
theorem next_src_le (L M : List DigestBytes) {c : DigestBytes} {s : Nat}
    {lr rr : DigestBytesList} (e : aggrNextAssumption (ofL L) (ofL M) = .more c s lr rr) :
    s ≤ 2 := by
  cases L with
  | nil =>
    cases M with
    | nil => simp [aggrNextAssumption, ofL] at e
    | cons g G =>
      simp only [aggrNextAssumption, ofL, NextAssumption.more.injEq] at e
      omega
  | cons d D =>
    cases M with
    | nil =>
      simp only [aggrNextAssumption, ofL, NextAssumption.more.injEq] at e
      omega
    | cons g G =>
      simp only [aggrNextAssumption, ofL] at e
      split_ifs at e <;> simp only [NextAssumption.more.injEq] at e <;> omega

private theorem src_eq_two_of_isZero_one {s : Nat} (hs : s ≤ 2) {vsub : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hsub : evalBinOp BinOp.sub (natV s) (.field 2) = .ok vsub)
    (hiz : ObsFn W "Fields::is_zero" [vsub] h (.field 1) h' cs) :
    s = 2 ∧ h' = h := by
  simp only [evalBinOp, Except.ok.injEq] at hsub
  subst hsub
  obtain ⟨heq, rfl⟩ := MultiStarkSource.Aggregate.Keyed.fields_isZero_k' hiz
  have hzero : (s : F) - 2 = 0 := by
    by_contra hne
    simp only [hne, ↓reduceIte, Value.field.injEq] at heq
    exact one_ne_zero heq
  have hcast : natV s = .field ((2 : Nat) : F) := by
    simp only [natV, Value.field.injEq, Nat.cast_ofNat]
    exact sub_eq_zero.mp hzero
  exact ⟨small_of_natV hs (k := 2) (by omega) hcast, rfl⟩

private theorem src_ne_two_of_isZero_ne_one {s : Nat} {vsub viz : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hsub : evalBinOp BinOp.sub (natV s) (.field 2) = .ok vsub)
    (hiz : ObsFn W "Fields::is_zero" [vsub] h viz h' cs)
    (hne : viz ≠ .field 1) :
    s ≠ 2 ∧ h' = h := by
  simp only [evalBinOp, Except.ok.injEq] at hsub
  subst hsub
  obtain ⟨rfl, rfl⟩ := MultiStarkSource.Aggregate.Keyed.fields_isZero_k' hiz
  refine ⟨?_, rfl⟩
  intro hs2
  apply hne
  subst hs2
  simp

theorem seek_found_01 (t : DigestBytes) : ∀ S : DigestBytesList,
    (aggrSeekSubject t S).found = 0 ∨ (aggrSeekSubject t S).found = 1
  | .nil => by simp [aggrSeekSubject]
  | .cons a S => by
    simp only [aggrSeekSubject]
    split_ifs
    · exact seek_found_01 t S
    · simp
    · simp

/-- **`Aggregation::aggr_seek_subject(target, subjects)`** is `aggrSeekSubject`; no allocation. -/
theorem seek_subject_refines {t : DigestBytes} {tv : SourceValue F} :
    ∀ (S : List DigestBytes) {sv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepAddr h t tv → RepAL h S sv →
    ObsFn W "Aggregation::aggr_seek_subject" [tv, sv] h r h' cs →
    h' = h ∧ ∃ rv, r = .tuple [natV (aggrSeekSubject t (ofL S)).found, rv] ∧
      RepAL h (aggrSeekSubject t (ofL S)).rest.toL rv := by
  intro S
  induction S with
  | nil =>
    intro sv r h h' cs ht hs ob
    rcases «Aggregation::aggr_seek_subject».obs ob with
      ⟨ld, rfl, rfl, -⟩ | ⟨a, ar, m, cs1, cs2, ld, -⟩ | ⟨a, ar, m, cs1, ld, -⟩ |
      ⟨a, ar, v, m, cs1, ld, -⟩
    · exact ⟨rfl, sv, by simp [aggrSeekSubject, ofL], by simpa [aggrSeekSubject, ofL] using hs⟩
    all_goals
      obtain ⟨_, _, he, -, -⟩ := repAL_cons hs ld
      cases he
  | cons d D ih =>
    intro sv r h h' cs ht hs ob
    rcases «Aggregation::aggr_seek_subject».obs ob with
      ⟨ld, rfl, rfl, -⟩ | ⟨a, ar, m, cs1, cs2, ld, eo, rec, -⟩ |
      ⟨a, ar, m, cs1, ld, eo, rfl, rfl, -⟩ | ⟨a, ar, v, m, cs1, ld, eo, n0, n1, rfl, rfl, -⟩
    · cases repAL_nil hs ld
    · obtain ⟨d', D', he, hd, hD⟩ := repAL_cons hs ld
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      obtain ⟨ho, rfl⟩ := address_order_refines hd ht eo
      have hord := order_eq_zero ho.symm
      have e : aggrSeekSubject t (ofL (d :: D)) = aggrSeekSubject t (ofL D) := by
        simp [aggrSeekSubject, ofL, hord]
      rw [e]
      exact ih ht hD rec
    · obtain ⟨d', D', he, hd, hD⟩ := repAL_cons hs ld
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      obtain ⟨ho, rfl⟩ := address_order_refines hd ht eo
      have hord := order_eq_one ho.symm
      have e : aggrSeekSubject t (ofL (d :: D)) = { found := 1, rest := ofL D } := by
        simp [aggrSeekSubject, ofL, hord]
      rw [e]
      exact ⟨rfl, ar, by simp, by simpa using hD⟩
    · obtain ⟨d', D', he, hd, hD⟩ := repAL_cons hs ld
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      obtain ⟨rfl, rfl⟩ := address_order_refines hd ht eo
      have h0 := order_ne (k := 0) (by simpa using n0)
      have h1 := order_ne (k := 1) (by simpa using n1)
      have e : aggrSeekSubject t (ofL (d :: D)) = { found := 0, rest := ofL (d :: D) } := by
        simp [aggrSeekSubject, ofL, h0, h1]
      rw [e]
      exact ⟨rfl, sv, by simp, by simpa using hs⟩

/-- **`Aggregation::aggr_assert_difference`** on represented lists is
`aggrAssertDifferenceFuel` at every fuel above the two assumption lengths; no allocation. -/
theorem assert_difference_refines : ∀ (n : Nat) (L M S O : List DigestBytes)
    {x y z o r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    L.length + M.length < n → RepAL h L x → RepAL h M y → RepAL h S z → RepAL h O o →
    ObsFn W "Aggregation::aggr_assert_difference" [x, y, z, o] h r h' cs →
    aggrAssertDifferenceFuel n (ofL L) (ofL M) (ofL S) (ofL O) = 1 ∧ h' = h := by
  intro n
  induction n with
  | zero => intro L M S O x y z o r h h' cs hn; omega
  | succ n ih =>
    intro L M S O x y z o r h h' cs hn hx hy hz ho ob
    cases «Aggregation::aggr_assert_difference».obs ob with
    | Done m cs1 nx ld _ hh _ =>
      subst hh
      obtain ⟨rfl, hN⟩ := next_assumption_refines hx hy nx
      obtain rfl := repAL_nil ho ld
      refine ⟨?_, rfl⟩
      generalize hgN : aggrNextAssumption (ofL L) (ofL M) = N at hN
      cases N with
      | done => simp [aggrAssertDifferenceFuel, hgN, ofL]
      | more c s lr' rr' =>
        obtain ⟨_, _, _, he, -⟩ := hN
        simp [nextEnum] at he
    | More_n1_n1 m cs1 cand src lr rr m1 cs2 vsub m2 cs3 srest cs4 nx hsub hiz sk rec _ =>
      obtain ⟨rfl, hN⟩ := next_assumption_refines hx hy nx
      generalize hgN : aggrNextAssumption (ofL L) (ofL M) = N at hN
      cases N with
      | done => simp [RepNext, nextEnum] at hN
      | more c s lr' rr' =>
        obtain ⟨cv, lv, rv, he, hc, hl, hr⟩ := hN
        simp only [nextEnum, Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
        obtain ⟨rfl, rfl, rfl, rfl⟩ := he
        obtain ⟨hs2, rfl⟩ := src_eq_two_of_isZero_one (next_src_le L M hgN) hsub hiz
        obtain ⟨rfl, sv, hsv, hsr⟩ := seek_subject_refines S hc hz sk
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hsv
        obtain ⟨hf, rfl⟩ := hsv
        have hf1 := eq_one_of_natV (seek_found_01 _ _) hf.symm
        have hlen := next_len L M hgN
        obtain ⟨hrec, rfl⟩ := ih lr'.toL rr'.toL _ O (by omega) hl hr hsr ho rec
        refine ⟨?_, rfl⟩
        simp only [ofL_toL] at hrec
        simp [aggrAssertDifferenceFuel, hgN, hs2, hf1, hrec]
    | More_n1_other m cs1 cand src lr rr m1 cs2 vsub m2 cs3 disc srest act orest v m3 cs4 cs5
        nx hsub hiz sk hne ld eq e1 rec _ =>
      obtain ⟨rfl, hN⟩ := next_assumption_refines hx hy nx
      generalize hgN : aggrNextAssumption (ofL L) (ofL M) = N at hN
      cases N with
      | done => simp [RepNext, nextEnum] at hN
      | more c s lr' rr' =>
        obtain ⟨cv, lv, rv, he, hc, hl, hr⟩ := hN
        simp only [nextEnum, Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
        obtain ⟨rfl, rfl, rfl, rfl⟩ := he
        obtain ⟨hs2, rfl⟩ := src_eq_two_of_isZero_one (next_src_le L M hgN) hsub hiz
        obtain ⟨rfl, sv, hsv, hsr⟩ := seek_subject_refines S hc hz sk
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hsv
        obtain ⟨rfl, rfl⟩ := hsv
        have hf1 : (aggrSeekSubject c (ofL S)).found ≠ 1 := fun e => hne (by rw [e]; simp)
        obtain ⟨g, G, rfl, hg, hG⟩ := repAL_cons ho ld
        obtain ⟨rfl, rfl⟩ := address_eq_refines hc hg eq
        have heq := eq_one_of_natV (digestBytesEq_01 _ _) e1
        have hlen := next_len L M hgN
        obtain ⟨hrec, rfl⟩ := ih lr'.toL rr'.toL _ G (by omega) hl hr hsr hG rec
        refine ⟨?_, rfl⟩
        simp only [ofL_toL] at hrec
        simp [aggrAssertDifferenceFuel, hgN, hs2, hf1, heq, hrec, ofL]
    | More_other m cs1 cand src lr rr viz m1 cs2 vsub act orest v m2 cs3 cs4
        nx hsub hiz hne ld eq e1 rec _ =>
      obtain ⟨rfl, hN⟩ := next_assumption_refines hx hy nx
      generalize hgN : aggrNextAssumption (ofL L) (ofL M) = N at hN
      cases N with
      | done => simp [RepNext, nextEnum] at hN
      | more c s lr' rr' =>
        obtain ⟨cv, lv, rv, he, hc, hl, hr⟩ := hN
        simp only [nextEnum, Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
        obtain ⟨rfl, rfl, rfl, rfl⟩ := he
        obtain ⟨hs2, rfl⟩ := src_ne_two_of_isZero_ne_one hsub hiz hne
        obtain ⟨g, G, rfl, hg, hG⟩ := repAL_cons ho ld
        obtain ⟨rfl, rfl⟩ := address_eq_refines hc hg eq
        have heq := eq_one_of_natV (digestBytesEq_01 _ _) e1
        have hlen := next_len L M hgN
        obtain ⟨hrec, rfl⟩ := ih lr'.toL rr'.toL S G (by omega) hl hr hz hG rec
        refine ⟨?_, rfl⟩
        simp only [ofL_toL] at hrec
        simp [aggrAssertDifferenceFuel, hgN, hs2, heq, hrec, ofL]

/-- **`aggr_assert_difference` is `aggrAssertDifference`.** -/
theorem assert_difference_refines' {L M S O : List DigestBytes} {x y z o r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hx : RepAL h L x) (hy : RepAL h M y)
    (hz : RepAL h S z) (ho : RepAL h O o)
    (ob : ObsFn W "Aggregation::aggr_assert_difference" [x, y, z, o] h r h' cs) :
    aggrAssertDifference (ofL L) (ofL M) (ofL S) (ofL O) = 1 ∧ h' = h := by
  unfold aggrAssertDifference
  rw [listLen_ofL, listLen_ofL]
  exact assert_difference_refines _ L M S O (by omega) hx hy hz ho ob

end Refine.Aggregation
