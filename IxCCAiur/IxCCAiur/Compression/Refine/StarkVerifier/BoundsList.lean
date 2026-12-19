import IxCCAiur.Compression.Refine.StarkVerifier.BoundsBasic

/-! # List checks of the batch verifier (`Refine.StarkVerifier.BoundsList`)

`assert_bits`, `count_ones`, `assert_same_bits`, `assert_same_limbs`, `assert_same_claims`,
`assert_same_cap`, `assert_log_degrees_ok` and `last_acc` walk represented lists node by node;
each lemma inducts on the mirror list. A derivation of a check returns `1` and makes the
mirror's check `1`; none of them touches the heap. -/

set_option autoImplicit false

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate.Obs.Names
open Refine.ProofDes (digestsL extsL)

/-! ## Inverting represented lists -/

theorem u64NodeEnum_eq' : u64NodeEnum = «Lists::Node<[Field; 8]>» := by decide +kernel
theorem digNodeEnum_eq : digNodeEnum = «Lists::Node<&[[Field; 8]; 4]>» := by decide +kernel

theorem natL_nil {h : Heap F} {l : NatList} {v : SourceValue F} (hl : RepNatList h l v)
    (ld : loadValue h v = .ok (.construct «Lists::Node<Field>» "Nil" [])) : l = .nil := by
  unfold RepNatList at hl
  rw [Refine.StarkVerifier.fieldNodeEnum_eq] at hl
  have e := repList_nil hl ld
  cases l with
  | nil => rfl
  | cons _ _ => simp [NatList.toL] at e

theorem natL_cons {h : Heap F} {l : NatList} {v x y : SourceValue F} (hl : RepNatList h l v)
    (ld : loadValue h v = .ok (.construct «Lists::Node<Field>» "Cons" [x, y])) :
    ∃ n l', l = .cons n l' ∧ x = natV n ∧ Canon n ∧ RepNatList h l' y := by
  unfold RepNatList at hl
  rw [Refine.StarkVerifier.fieldNodeEnum_eq] at hl
  obtain ⟨z, zs, he, ⟨hx, hc⟩, ht⟩ := repList_cons hl ld
  cases l with
  | nil => simp [NatList.toL] at he
  | cons n l' =>
    simp only [NatList.toL, List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨n, l', rfl, hx, hc, ?_⟩
    unfold RepNatList
    rw [Refine.StarkVerifier.fieldNodeEnum_eq]
    exact ht

theorem u64L_nil {h : Heap F} {l : U64List} {v : SourceValue F} (hl : RepU64List h l v)
    (ld : loadValue h v = .ok (.construct «Lists::Node<[Field; 8]>» "Nil" [])) : l = .nil := by
  unfold RepU64List at hl
  rw [u64NodeEnum_eq'] at hl
  have e := repList_nil hl ld
  cases l with
  | nil => rfl
  | cons _ _ => simp [U64List.toL] at e

theorem u64L_cons {h : Heap F} {l : U64List} {v x y : SourceValue F} (hl : RepU64List h l v)
    (ld : loadValue h v = .ok (.construct «Lists::Node<[Field; 8]>» "Cons" [x, y])) :
    ∃ w l', l = .cons w l' ∧ x = u64V w ∧ U64Ok w ∧ RepU64List h l' y := by
  unfold RepU64List at hl
  rw [u64NodeEnum_eq'] at hl
  obtain ⟨z, zs, he, ⟨hx, hc⟩, ht⟩ := repList_cons hl ld
  cases l with
  | nil => simp [U64List.toL] at he
  | cons w l' =>
    simp only [U64List.toL, List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨w, l', rfl, hx, hc, ?_⟩
    unfold RepU64List
    rw [u64NodeEnum_eq']
    exact ht

theorem u64LL_nil {h : Heap F} {l : U64ListList} {v : SourceValue F} (hl : RepU64ListList h l v)
    (ld : loadValue h v = .ok (.construct «Lists::Node<&Lists::Node<[Field; 8]>>» "Nil" [])) :
    l = .nil := by
  unfold RepU64ListList at hl
  rw [Refine.StarkVerifier.u64ListNodeEnum_eq] at hl
  have e := repList_nil hl ld
  cases l with
  | nil => rfl
  | cons _ _ => simp [U64ListList.toL] at e

theorem u64LL_cons {h : Heap F} {l : U64ListList} {v x y : SourceValue F}
    (hl : RepU64ListList h l v)
    (ld : loadValue h v = .ok (.construct «Lists::Node<&Lists::Node<[Field; 8]>>» "Cons" [x, y])) :
    ∃ w l', l = .cons w l' ∧ RepU64List h w x ∧ RepU64ListList h l' y := by
  unfold RepU64ListList at hl
  rw [Refine.StarkVerifier.u64ListNodeEnum_eq] at hl
  obtain ⟨z, zs, he, hx, ht⟩ := repList_cons hl ld
  cases l with
  | nil => simp [U64ListList.toL] at he
  | cons w l' =>
    simp only [U64ListList.toL, List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨w, l', rfl, hx, ?_⟩
    unfold RepU64ListList
    rw [Refine.StarkVerifier.u64ListNodeEnum_eq]
    exact ht

theorem digL_nil {h : Heap F} {l : DigestBytesList} {v : SourceValue F}
    (hl : RepDigestList h l v)
    (ld : loadValue h v = .ok (.construct «Lists::Node<&[[Field; 8]; 4]>» "Nil" [])) :
    l = .nil := by
  unfold RepDigestList at hl
  rw [digNodeEnum_eq] at hl
  have e := repList_nil hl ld
  cases l with
  | nil => rfl
  | cons _ _ => simp [digestsL] at e

theorem digL_cons {h : Heap F} {l : DigestBytesList} {v x y : SourceValue F}
    (hl : RepDigestList h l v)
    (ld : loadValue h v = .ok (.construct «Lists::Node<&[[Field; 8]; 4]>» "Cons" [x, y])) :
    ∃ d l', l = .cons d l' ∧ RepDigestP h d x ∧ RepDigestList h l' y := by
  unfold RepDigestList at hl
  rw [digNodeEnum_eq] at hl
  obtain ⟨z, zs, he, hx, ht⟩ := repList_cons hl ld
  cases l with
  | nil => simp [digestsL] at he
  | cons d l' =>
    simp only [digestsL, List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨d, l', rfl, hx, ?_⟩
    unfold RepDigestList
    rw [digNodeEnum_eq]
    exact ht

theorem extL_nil {h : Heap F} {l : ExtGlList} {v : SourceValue F} (hl : RepExtList h l v)
    (ld : loadValue h v = .ok (.construct «Lists::Node<[Field; 3]>» "Nil" [])) : l = .nil := by
  unfold RepExtList at hl
  rw [Refine.StarkVerifier.extNodeEnum_eq] at hl
  have e := repList_nil hl ld
  cases l with
  | nil => rfl
  | cons _ _ => simp [extsL] at e

theorem extL_cons {h : Heap F} {l : ExtGlList} {v x y : SourceValue F} (hl : RepExtList h l v)
    (ld : loadValue h v = .ok (.construct «Lists::Node<[Field; 3]>» "Cons" [x, y])) :
    ∃ e l', l = .cons e l' ∧ RepExt h e x ∧ RepExtList h l' y := by
  unfold RepExtList at hl
  rw [Refine.StarkVerifier.extNodeEnum_eq] at hl
  obtain ⟨z, zs, he, hx, ht⟩ := repList_cons hl ld
  cases l with
  | nil => simp [extsL] at he
  | cons e l' =>
    simp only [extsL, List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨e, l', rfl, hx, ?_⟩
    unfold RepExtList
    rw [Refine.StarkVerifier.extNodeEnum_eq]
    exact ht

/-! ## Flags -/

theorem zero_ne_one_F : (0 : F) ≠ 1 := by decide

/-- A `0`/`1` flag that is `1` holds. -/
theorem flag_one {c : Prop} [Decidable c]
    (e : (.field (if c then 1 else 0) : SourceValue F) = .field 1) : c := by
  by_contra hc
  simp only [hc, ↓reduceIte] at e
  exact zero_ne_one_F (Value.field.inj e)

theorem u64BytesEq_self (x : U64Bytes) : u64BytesEq x x = 1 := by
  simp [u64BytesEq]

theorem digestBytesEq_self (d : DigestBytes) : digestBytesEq d d = 1 := by
  simp [digestBytesEq, u64BytesEq_self]

/-! ## `assert_bits`, `count_ones` -/

/-- **`StarkVerifier::assert_bits(l)`** returns `1` and every element is a bit. -/
theorem assert_bits_refines (l : NatList) : ∀ {v r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}, RepNatList h l v →
    ObsFn W "StarkVerifier::assert_bits" [v] h r h' cs →
    h' = h ∧ r = .field 1 ∧ assertBits l = 1 := by
  induction l with
  | nil =>
    intro v r h h' cs hl ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::assert_bits».obs ob with
      ⟨ld, hr, hh, -⟩ | ⟨b, rest, w, y, cs1, ld, hsub, hmul, hw, ob1, -⟩
    · exact ⟨hh, hr, rfl⟩
    · obtain ⟨n, l', he, -⟩ := natL_cons hl ld
      cases he
  | cons n l' ih =>
    intro v r h h' cs hl ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::assert_bits».obs ob with
      ⟨ld, hr, hh, -⟩ | ⟨b, rest, w, y, cs1, ld, hsub, hmul, hw, ob1, -⟩
    · cases natL_nil hl ld
    · obtain ⟨n2, l2, he, rfl, hc, hl2⟩ := natL_cons hl ld
      cases he
      simp only [natV] at hsub hmul
      rw [sub_field] at hsub
      cases hsub
      rw [mul_field] at hmul
      cases hmul
      obtain ⟨hh, hr, hb⟩ := ih hl2 ob1
      refine ⟨hh, hr, ?_⟩
      have hm : (n : F) * ((n : F) - 1) = 0 := Value.field.inj hw
      rcases mul_eq_zero.mp hm with h0 | h1
      · have : n = 0 := natCast_inj hc (canon_of_lt (by omega)) (by simpa using h0)
        subst this
        simp [assertBits, hb]
      · have : n = 1 :=
          natCast_inj hc (canon_of_lt (by omega)) (by simpa using sub_eq_zero.mp h1)
        subst this
        simp [assertBits, hb]

/-- **`StarkVerifier::count_ones(bits)`** is the field element of `countOnes bits`. -/
theorem count_ones_refines (l : NatList) : ∀ {v r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}, RepNatList h l v →
    ObsFn W "StarkVerifier::count_ones" [v] h r h' cs →
    h' = h ∧ r = .field ((countOnes l : Nat) : F) := by
  induction l with
  | nil =>
    intro v r h h' cs hl ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::count_ones».obs ob with
      ⟨ld, hr, hh, -⟩ | ⟨b, rest, y, cs1, ld, ob1, hop, -⟩
    · exact ⟨hh, by simp [hr, countOnes]⟩
    · obtain ⟨n, l', he, -⟩ := natL_cons hl ld
      cases he
  | cons n l' ih =>
    intro v r h h' cs hl ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::count_ones».obs ob with
      ⟨ld, hr, hh, -⟩ | ⟨b, rest, y, cs1, ld, ob1, hop, -⟩
    · cases natL_nil hl ld
    · obtain ⟨n2, l2, he, rfl, hc, hl2⟩ := natL_cons hl ld
      cases he
      obtain ⟨hh, rfl⟩ := ih hl2 ob1
      simp only [natV] at hop
      rw [add_field] at hop
      cases hop
      exact ⟨hh, by simp [countOnes]⟩

/-! ## Comparisons -/

/-- **`StarkVerifier::assert_same_bits(a, b)`** returns `1` and the lists are equal. -/
theorem assert_same_bits_refines (a : NatList) : ∀ {b : NatList} {av bv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, RepNatList h a av → RepNatList h b bv →
    ObsFn W "StarkVerifier::assert_same_bits" [av, bv] h r h' cs →
    h' = h ∧ r = .field 1 ∧ assertSameNatList a b = 1 := by
  induction a with
  | nil =>
    intro b av bv r h h' cs ha hb ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::assert_same_bits».obs ob with
      ⟨lda, ldb, hr, hh, -⟩ | ⟨x, ra, y, rb, cs1, lda, ldb, hxy, ob1, -⟩
    · cases natL_nil hb ldb
      exact ⟨hh, hr, rfl⟩
    · obtain ⟨n, l', he, -⟩ := natL_cons ha lda
      cases he
  | cons n a' ih =>
    intro b av bv r h h' cs ha hb ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::assert_same_bits».obs ob with
      ⟨lda, ldb, hr, hh, -⟩ | ⟨x, ra, y, rb, cs1, lda, ldb, hxy, ob1, -⟩
    · cases natL_nil ha lda
    · obtain ⟨n2, a2, he, rfl, hc, ha2⟩ := natL_cons ha lda
      cases he
      obtain ⟨m, b', rfl, rfl, hm, hb'⟩ := natL_cons hb ldb
      have hnm : n = m := natV_inj hc hm hxy
      subst hnm
      obtain ⟨hh, hr, hs⟩ := ih ha2 hb' ob1
      exact ⟨hh, hr, by simp [assertSameNatList, hs]⟩

/-- **`StarkVerifier::assert_same_limbs(a, b)`** returns `1` and the word lists are equal. -/
theorem assert_same_limbs_refines (a : U64List) : ∀ {b : U64List} {av bv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, RepU64List h a av → RepU64List h b bv →
    ObsFn W "StarkVerifier::assert_same_limbs" [av, bv] h r h' cs →
    h' = h ∧ r = .field 1 ∧ assertSameLimbs a b = 1 := by
  induction a with
  | nil =>
    intro b av bv r h h' cs ha hb ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::assert_same_limbs».obs ob with
      ⟨lda, ldb, hr, hh, -⟩ | ⟨x, ra, y, rb, v, m, cs1, cs2, lda, ldb, eeq, hv, ob1, -⟩
    · cases u64L_nil hb ldb
      exact ⟨hh, hr, by simp [assertSameLimbs]⟩
    · obtain ⟨w, l', he, -⟩ := u64L_cons ha lda
      cases he
  | cons w a' ih =>
    intro b av bv r h h' cs ha hb ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::assert_same_limbs».obs ob with
      ⟨lda, ldb, hr, hh, -⟩ | ⟨x, ra, y, rb, v, m, cs1, cs2, lda, ldb, eeq, hv, ob1, -⟩
    · cases u64L_nil ha lda
    · obtain ⟨w2, a2, he, rfl, hw, ha2⟩ := u64L_cons ha lda
      cases he
      obtain ⟨z, b', rfl, rfl, hz, hb'⟩ := u64L_cons hb ldb
      obtain ⟨rfl, rfl⟩ := u64_eq hw hz eeq.erase
      have hwz : w = z := (u64Nat_inj hw hz).mp (flag_one hv)
      subst hwz
      obtain ⟨hh, hr, hs⟩ := ih ha2 hb' ob1
      exact ⟨hh, hr, by simp [assertSameLimbs, u64BytesEq_self, hs]⟩

/-- **`StarkVerifier::assert_same_claims(a, b)`** returns `1` and the claims are equal. -/
theorem assert_same_claims_refines (a : U64ListList) : ∀ {b : U64ListList}
    {av bv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepU64ListList h a av → RepU64ListList h b bv →
    ObsFn W "StarkVerifier::assert_same_claims" [av, bv] h r h' cs →
    h' = h ∧ r = .field 1 ∧ assertSameClaims a b = 1 := by
  induction a with
  | nil =>
    intro b av bv r h h' cs ha hb ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::assert_same_claims».obs ob with
      ⟨lda, ldb, hr, hh, -⟩ | ⟨x, ra, y, rb, v, m, cs1, cs2, lda, ldb, e1, hv, ob1, -⟩
    · cases u64LL_nil hb ldb
      exact ⟨hh, hr, by simp [assertSameClaims]⟩
    · obtain ⟨w, l', he, -⟩ := u64LL_cons ha lda
      cases he
  | cons w a' ih =>
    intro b av bv r h h' cs ha hb ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::assert_same_claims».obs ob with
      ⟨lda, ldb, hr, hh, -⟩ | ⟨x, ra, y, rb, v, m, cs1, cs2, lda, ldb, e1, hv, ob1, -⟩
    · cases u64LL_nil ha lda
    · obtain ⟨w2, a2, he, hw, ha2⟩ := u64LL_cons ha lda
      cases he
      obtain ⟨z, b', rfl, hz, hb'⟩ := u64LL_cons hb ldb
      obtain ⟨rfl, -, hs1⟩ := assert_same_limbs_refines w hw hz e1
      obtain ⟨hh, hr, hs⟩ := ih ha2 hb' ob1
      exact ⟨hh, hr, by simp [assertSameClaims, hs1, hs]⟩

theorem load_ptr {h : Heap F} {t : Aiur.Ty} {a : Nat} {w v : SourceValue F}
    (ha : h[a]? = some w) (ld : loadValue h (.ptr t a) = .ok v) : v = w := by
  have e : loadValue h (.ptr t a) =
      (if w.type ≠ t then .error (.memoryTypeMismatch t w.type) else .ok w) := by
    simp only [loadValue, ha]
    split_ifs <;> rfl
  rw [e] at ld
  split_ifs at ld
  exact (Except.ok.inj ld).symm

theorem proj_digest (d : DigestBytes) :
    projectValue (digestV d : SourceValue F) 0 = .ok (u64V d.d0) ∧
      projectValue (digestV d : SourceValue F) 1 = .ok (u64V d.d1) ∧
      projectValue (digestV d : SourceValue F) 2 = .ok (u64V d.d2) ∧
      projectValue (digestV d : SourceValue F) 3 = .ok (u64V d.d3) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **`StarkVerifier::assert_same_cap(a, b)`** returns `1` and the digest lists are equal. -/
theorem assert_same_cap_refines (a : DigestBytesList) : ∀ {b : DigestBytesList}
    {av bv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepDigestList h a av → RepDigestList h b bv →
    ObsFn W "StarkVerifier::assert_same_cap" [av, bv] h r h' cs →
    h' = h ∧ r = .field 1 ∧ assertSameCap a b = 1 := by
  induction a with
  | nil =>
    intro b av bv r h h' cs ha hb ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::assert_same_cap».obs ob with
      ⟨lda, ldb, hr, hh, -⟩ |
      ⟨xd, ra, xe, rb, vd, ve, e0, m0, cs0, p0, q0, e1, m1, cs1, p1, q1, e2, m2, cs2, p2, q2, e3,
        m3, cs3, p3, q3, cs4, lda, ldb, -⟩
    · cases digL_nil hb ldb
      exact ⟨hh, hr, by simp [assertSameCap]⟩
    · obtain ⟨w, l', he, -⟩ := digL_cons ha lda
      cases he
  | cons d a' ih =>
    intro b av bv r h h' cs ha hb ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::assert_same_cap».obs ob with
      ⟨lda, ldb, hr, hh, -⟩ |
      ⟨xd, ra, xe, rb, vd, ve, e0, m0, cs0, p0, q0, e1, m1, cs1, p1, q1, e2, m2, cs2, p2, q2, e3,
        m3, cs3, p3, q3, cs4, lda, ldb, ldd, lde, pd0, pe0, eq0, he0, pd1, pe1, eq1, he1, pd2, pe2,
        eq2, he2, pd3, pe3, eq3, he3, ob1, -⟩
    · cases digL_nil ha lda
    · obtain ⟨d2, a2, he, ⟨okd, td, ad, rfl, had⟩, ha2⟩ := digL_cons ha lda
      cases he
      obtain ⟨g, b', rfl, ⟨okg, tg, ag, rfl, hag⟩, hb'⟩ := digL_cons hb ldb
      obtain rfl := load_ptr had ldd
      obtain rfl := load_ptr hag lde
      obtain ⟨d0, d1, d2', d3⟩ := proj_digest d
      obtain ⟨g0, g1, g2, g3⟩ := proj_digest g
      rw [d0] at pd0; rw [d1] at pd1; rw [d2'] at pd2; rw [d3] at pd3
      rw [g0] at pe0; rw [g1] at pe1; rw [g2] at pe2; rw [g3] at pe3
      cases pd0; cases pd1; cases pd2; cases pd3; cases pe0; cases pe1; cases pe2; cases pe3
      obtain ⟨ok0, ok1, ok2, ok3⟩ := okd
      obtain ⟨ok0', ok1', ok2', ok3'⟩ := okg
      obtain ⟨rfl, rfl⟩ := u64_eq ok0 ok0' eq0.erase
      obtain ⟨rfl, rfl⟩ := u64_eq ok1 ok1' eq1.erase
      obtain ⟨rfl, rfl⟩ := u64_eq ok2 ok2' eq2.erase
      obtain ⟨rfl, rfl⟩ := u64_eq ok3 ok3' eq3.erase
      have q0 := (u64Nat_inj ok0 ok0').mp (flag_one he0)
      have q1 := (u64Nat_inj ok1 ok1').mp (flag_one he1)
      have q2 := (u64Nat_inj ok2 ok2').mp (flag_one he2)
      have q3 := (u64Nat_inj ok3 ok3').mp (flag_one he3)
      have hdg : d = g := by
        rcases d with ⟨_, _, _, _⟩
        rcases g with ⟨_, _, _, _⟩
        simp only at q0 q1 q2 q3
        subst q0 q1 q2 q3
        rfl
      subst hdg
      obtain ⟨hh, hr, hs⟩ := ih ha2 hb' ob1
      exact ⟨hh, hr, by simp [assertSameCap, digestBytesEq_self, hs]⟩

/-- **`StarkVerifier::assert_log_degrees_ok(lds)`** returns `1` and every height is at most
`32`. -/
theorem assert_log_degrees_ok_refines (l : NatList) : ∀ {v r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}, RepNatList h l v →
    ObsFn W "StarkVerifier::assert_log_degrees_ok" [v] h r h' cs →
    h' = h ∧ r = .field 1 ∧ assertLogDegreesOk l = 1 := by
  induction l with
  | nil =>
    intro v r h h' cs hl ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::assert_log_degrees_ok».obs ob with
      ⟨ld, hr, hh, -⟩ | ⟨x, rest, w, m, cs1, cs2, ld, e1, hw, ob1, -⟩
    · exact ⟨hh, hr, rfl⟩
    · obtain ⟨n, l', he, -⟩ := natL_cons hl ld
      cases he
  | cons n l' ih =>
    intro v r h h' cs hl ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::assert_log_degrees_ok».obs ob with
      ⟨ld, hr, hh, -⟩ | ⟨x, rest, w, m, cs1, cs2, ld, e1, hw, ob1, -⟩
    · cases natL_nil hl ld
    · obtain ⟨n2, l2, he, rfl, hc, hl2⟩ := natL_cons hl ld
      cases he
      obtain ⟨rfl, rfl⟩ := log_degree_ok_refines hc e1.erase
      have hle : n ≤ 32 := by
        by_contra hgt
        simp only [hgt, ↓reduceIte, natV, Nat.cast_zero] at hw
        exact zero_ne_one_F (Value.field.inj hw)
      obtain ⟨hh, hr, hs⟩ := ih hl2 ob1
      exact ⟨hh, hr, by simp [assertLogDegreesOk, hle, hs]⟩

/-- **`StarkVerifier::last_acc(accs)`** on a nonempty list returns its last element. -/
theorem last_acc_refines (l : ExtGlList) : ∀ {v r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}, RepExtList h l v →
    ObsFn W "StarkVerifier::last_acc" [v] h r h' cs →
    h' = h ∧ l ≠ .nil ∧ RepExt h (lastAcc l) r := by
  induction l with
  | nil =>
    intro v r h h' cs hl ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::last_acc».obs ob with
      ⟨x, rest, ld, ldr, hr, hh, -⟩ | ⟨x, rest, w, cs1, ld, ldr, hne, ob1, -⟩
    · obtain ⟨e, l', he, -⟩ := extL_cons hl ld
      cases he
    · obtain ⟨e, l', he, -⟩ := extL_cons hl ld
      cases he
  | cons e l' ih =>
    intro v r h h' cs hl ob
    rcases MultiStarkSource.Aggregate.Obs.«StarkVerifier::last_acc».obs ob with
      ⟨x, rest, ld, ldr, hr, hh, -⟩ | ⟨x, rest, w, cs1, ld, ldr, hne, ob1, -⟩
    · obtain ⟨e2, l2, he, hx, hl2⟩ := extL_cons hl ld
      cases he
      cases extL_nil hl2 ldr
      subst hr
      exact ⟨hh, by simp, by simpa [lastAcc] using hx⟩
    · obtain ⟨e2, l2, he, hx, hl2⟩ := extL_cons hl ld
      cases he
      obtain ⟨hh, hne', hr⟩ := ih hl2 ob1
      refine ⟨hh, by simp, ?_⟩
      cases l' with
      | nil => exact absurd rfl hne'
      | cons e3 l3 => simpa [lastAcc] using hr

end Refine.StarkVerifier
