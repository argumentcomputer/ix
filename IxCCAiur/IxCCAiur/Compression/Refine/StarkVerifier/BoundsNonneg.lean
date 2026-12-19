import IxCCAiur.Compression.Refine.StarkVerifier.BoundsBoolFacts

/-! # Non-negative DAG upper-bound prover (`Refine.StarkVerifier.BoundsNonneg`)

Refinement proofs for `StarkVerifier::aff_nonneg_ub_core`, `score_mbool_peel`,
`pick_best_mbool`, `peel_mbools_loop`, `aff_nonneg_ub`, `node_nonneg_ub`, and all of their
callees (`collect_ancestors`, `anc_disj_one`, `anc_disj_lists`, `vars_disjoint`,
`all_disj_with`, `all_pairs_disjoint`, `aff_drop_zeros`, `push_copies`,
`partition_aff_terms`, `insert_clique`, `build_cliques`, `sum_cliques_ub`,
`push_buckets`, `expand_pos_buckets`, `place_neg_in_buckets`, `match_all_negs`,
`has_zwo_aff`). -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000

namespace Refine.StarkVerifier

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open MultiStarkSource.Aggregate.Obs.Names
open Aiur.Library.List (RepList nodeEnumName)

/-! ## Shared local helpers -/

private theorem canon16 {x : Nat} (hx : x < 2 ^ 16) : Canon x := by
  unfold Canon; rw [p_eq]; omega

private theorem bit_eq1 {b : Nat} (hb : b ≤ 1) : (natV b : SourceValue F) = .field 1 ↔ b = 1 := by
  constructor
  · intro e; exact natCast_inj (canon_of_lt (by omega)) (canon_of_lt (by omega)) (by simpa [natV] using e)
  · intro e; rw [e]; rfl

private theorem bit_ne1 {b : Nat} (hb : b ≤ 1) : (natV b : SourceValue F) ≠ .field 1 ↔ b ≠ 1 := by
  rw [not_iff_not]; exact bit_eq1 hb

private theorem bit_eq0 {b : Nat} (hb : b ≤ 1) : (natV b : SourceValue F) = .field 0 ↔ b = 0 := by
  constructor
  · intro e; exact natCast_inj (canon_of_lt (by omega)) (canon_of_lt (by omega)) (by simpa [natV] using e)
  · intro e; rw [e]; rfl

private theorem bit_ne0 {b : Nat} (hb : b ≤ 1) : (natV b : SourceValue F) ≠ .field 0 ↔ b ≠ 0 := by
  rw [not_iff_not]; exact bit_eq0 hb

private theorem natV_eq_iff {a b : Nat} (ha : Canon a) (hb : Canon b) :
    (natV a : SourceValue F) = natV b ↔ a = b :=
  ⟨fun e => natCast_inj ha hb (Value.field.inj e), fun e => by rw [e]⟩

private theorem bit_sub1_natV {b : Nat} (hb : b ≤ 1) {v : SourceValue F}
    (h : evalBinOp .sub (.field 1 : SourceValue F) (natV b) = .ok v) : v = natV (1 - b) := by
  simp only [natV, sub_field, Except.ok.injEq] at h
  rw [← h, natV]; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;> simp

private theorem bit_or_eq {a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1) :
    1 - (1 - a) * (1 - b) = if a == 1 || b == 1 then 1 else 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;> simp

private theorem fieldLength_name' :
    «Lists::length<Field>» = (Instance.mk "Lists::length" [.field]).symbol := by decide +kernel

private theorem fieldNode_name' :
    fieldNodeEnum = «Lists::Node<Field>» := by decide +kernel

private theorem heap_extends_snoc2 (h : Heap F) (a b : SourceValue F) :
    Heap.Extends h ((h ++ [a]) ++ [b]) :=
  (Heap.Extends.snoc h a).trans (Heap.Extends.snoc (h ++ [a]) b)

private theorem heap_extends_trans_snoc2 {h0 h1 : Heap F} (e : Heap.Extends h0 h1) (a b : SourceValue F) :
    Heap.Extends h0 ((h1 ++ [a]) ++ [b]) :=
  (e.trans (Heap.Extends.snoc h1 a)).trans (Heap.Extends.snoc (h1 ++ [a]) b)

private theorem pairInList_le_one (ps : FieldPairList) (a b : Nat) : pairInList ps a b ≤ 1 := by
  induction ps with
  | nil => simp [pairInList]
  | cons _ _ ih => unfold pairInList; split <;> omega

private theorem affEqUpToSign_le_one (ca : Nat) (ta : AffTermList) (cb : Nat) (tb : AffTermList) :
    affEqUpToSign ca ta cb tb ≤ 1 := by
  unfold affEqUpToSign; split
  · omega
  · split <;> omega

private theorem lookupSysNode' {ns : SysNodeList} {i : Nat} {nv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hi : Canon i) (hns : RepSysNodes h ns nv)
    (ob : ObsFn W «Lists::lookup<SystemDeserialize::SysNode>» [nv, natV i] h r h' cs) :
    h' = h ∧ i < (sysNodesL ns).length ∧ RepSysNode h (sysNodeLookup ns i) r ∧
      sysNodeLookup ns i ∈ sysNodesL ns := by
  rw [lookupNode_name] at ob
  obtain ⟨rfl, hlt, hn⟩ := listLookup_obs _ hi hns ob
  have hget := sysNodeLookup_get ns i hlt
  exact ⟨rfl, hlt, hget ▸ hn, hget ▸ List.getElem_mem hlt⟩

private theorem natListLen_eq_len : ∀ l : NatList, natListLen l = l.toL.length
  | .nil => rfl
  | .cons _ rest => by simp [natListLen, NatList.toL, natListLen_eq_len rest]; omega

private theorem fieldLeU24_le_one (x : Nat) : fieldLeU24 x ≤ 1 := by
  unfold fieldLeU24; split <;> omega

private theorem fieldLeU24_eq_one_iff {x : Nat} : fieldLeU24 x = 1 ↔ x ≤ 16777216 := by
  unfold fieldLeU24; split <;> simp_all

private theorem fieldLe64_le_one (x : Nat) : fieldLe64 x ≤ 1 := by
  unfold fieldLe64; split <;> omega

private theorem fieldLe64_eq_one_iff {x : Nat} : fieldLe64 x = 1 ↔ x ≤ 64 := by
  unfold fieldLe64; split <;> simp_all

private theorem fieldIsNegLe64_inv (x : Nat) :
    (fieldIsNegLe64 x).fst ≤ 1 ∧ (fieldIsNegLe64 x).snd ≤ 64 := by
  unfold fieldIsNegLe64; dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
    exact ⟨le_refl _, h.2⟩
  · simp

private theorem natL_not_nil {h : Heap F} {l : NatList} {v w : SourceValue F}
    (hl : RepNatList h l v) (ld : loadValue h v = .ok w)
    (hne : ∀ vs : List (SourceValue F), vs.length = 0 →
      w ≠ .construct «Lists::Node<Field>» "Nil" vs) :
    ∃ x l', l = .cons x l' := by
  unfold RepNatList at hl
  rcases repList_load hl ld with ⟨-, hEq⟩ | ⟨a, as, _, _, hEq, -, -, -⟩
  · rw [fieldNode_name'] at hEq
    exact absurd hEq (hne [] rfl)
  · cases l with
    | nil => simp [NatList.toL] at hEq
    | cons x l' => exact ⟨x, l', rfl⟩

private theorem affTermL_not_cons' {h : Heap F} {l : AffTermList} {v w : SourceValue F}
    (hl : RepAffTermList h l v) (ld : loadValue h v = .ok w)
    (hne : ∀ vs : List (SourceValue F), vs.length = 2 →
      w ≠ .construct «Lists::Node<StarkVerifier::AffTerm>» "Cons" vs) : l = .nil := by
  unfold RepAffTermList at hl
  rcases repList_load hl ld with ⟨he, -⟩ | ⟨_, _, hv, tp, -, rfl, -, -⟩
  · cases l with
    | nil => rfl
    | cons _ _ => simp [affTermsL] at he
  · exact absurd rfl (hne [hv, tp] rfl)

private theorem tuple4 {a b c d x y z w : SourceValue F}
    (h : Value.tuple [a, b, c, d] = Value.tuple [x, y, z, w]) :
    a = x ∧ b = y ∧ c = z ∧ d = w := by
  simpa only [Value.tuple.injEq, List.cons.injEq, and_true] using h

private theorem affNodeL_not_nil {h : Heap F} {l : AffNodeList} {v w : SourceValue F}
    (hl : RepAffNodeList h l v) (ld : loadValue h v = .ok w)
    (hne : ∀ vs : List (SourceValue F), vs.length = 0 →
      w ≠ .construct «Lists::Node<StarkVerifier::AffNode>» "Nil" vs) :
    ∃ nd l', l = .cons nd l' := by
  unfold RepAffNodeList at hl
  rcases repList_load hl ld with ⟨-, hEq⟩ | ⟨a, as, _, _, hEq, -, -, -⟩
  · exact absurd hEq (hne [] rfl)
  · cases l with
    | nil => simp [affNodesL] at hEq
    | cons nd l' => exact ⟨nd, l', rfl⟩

private theorem affTermsAddFuel_ok_le_one : ∀ (fuel : Nat) (a b : AffTermList) (rem : Nat),
    (affTermsAddFuel fuel a b rem).ok ≤ 1
  | _, .nil, .nil, _ => by simp [affTermsAddFuel]
  | 0, .nil, .cons _ _, _ => by simp [affTermsAddFuel]
  | _ + 1, .nil, .cons _ _, 0 => by simp [affTermsAddFuel]
  | f + 1, .nil, .cons _ br, rem + 1 => by
    simpa [affTermsAddFuel] using affTermsAddFuel_ok_le_one f .nil br rem
  | 0, .cons _ _, .nil, _ => by simp [affTermsAddFuel]
  | _ + 1, .cons _ _, .nil, 0 => by simp [affTermsAddFuel]
  | f + 1, .cons _ ar, .nil, rem + 1 => by
    simpa [affTermsAddFuel] using affTermsAddFuel_ok_le_one f ar .nil rem
  | 0, .cons _ _, .cons _ _, _ => by simp [affTermsAddFuel]
  | _ + 1, .cons _ _, .cons _ _, 0 => by simp [affTermsAddFuel]
  | f + 1, .cons ta ar, .cons tb br, rem + 1 => by
    simp only [affTermsAddFuel]
    split
    · split
      · exact affTermsAddFuel_ok_le_one f ar br (rem + 1)
      · exact affTermsAddFuel_ok_le_one f ar br rem
    · split
      · exact affTermsAddFuel_ok_le_one f ar (.cons tb br) rem
      · exact affTermsAddFuel_ok_le_one f (.cons ta ar) br rem

private theorem affTermsAdd_ok_le_one' (a b : AffTermList) (rem : Nat) :
    (affTermsAdd a b rem).ok ≤ 1 :=
  affTermsAddFuel_ok_le_one _ a b rem

/-! ## Disjointness queries (`collect_ancestors` .. `all_pairs_disjoint`) -/

theorem collect_ancestors_refines (zwo : FieldPairList) : ∀ {vbool acc : NatList} {col : Nat}
    {zwv vbv accv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    Canon col → RepFieldPairList h zwo zwv → RepNatList h vbool vbv → RepNatList h acc accv →
    ObsFn W "StarkVerifier::collect_ancestors" [zwv, vbv, natV col, accv] h r h' cs →
    Heap.Extends h h' ∧ RepNatList h' (collectAncestors zwo vbool col acc) r := by
  induction zwo with
  | nil =>
    intro vbool acc col zwv vbv accv r h h' cs _ hzw _ hacc ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::collect_ancestors».obs ob with
    | Nil => rename_i _ hr hh _; subst hr hh; exact ⟨Heap.Extends.refl _, hacc⟩
    | Cons => rename_i ld _ _ _; obtain ⟨_, _, he, -⟩ := fieldPairL_cons hzw ld; cases he
  | cons pr rest ih =>
    intro vbool acc col zwv vbv accv r h h' cs hcol hzw hvb hacc ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::collect_ancestors».obs ob with
    | Nil => rename_i ld _ _ _; cases fieldPairL_nil hzw ld
    | Cons =>
      rename_i ld seg rec _
      obtain ⟨pr', rest', he, ⟨hpr, hps, hpc⟩, hrest⟩ := fieldPairL_cons hzw ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hpr
      obtain ⟨rfl, rfl⟩ := hpr
      have hS1 : ∀ {xrest m0 vres m1 cs1},
          MultiStarkSource.Aggregate.Obs.«StarkVerifier::collect_ancestors».Seg_lxtdgkjg
            (natV pr.fst) (natV pr.snd) (.construct "StarkVerifier::FieldPair" "Mk" [natV pr.fst, natV pr.snd])
            xrest zwv vbv (natV col) accv m0 vres m1 cs1 →
          RepNatList m0 vbool vbv → RepNatList m0 acc accv →
          Heap.Extends m0 m1 ∧ RepNatList m1
            (if pr.snd == col && natInList vbool pr.fst == 1 then addFieldUniq acc pr.fst else acc) vres := by
        intro xrest m0 vres m1 cs1 sg hvb0 hacc0
        cases sg with
        | n1 =>
          rename_i hsub ez ein hmul eadd _
          rw [natV_glSub] at hsub; cases hsub
          obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez; rw [glIsZero_sub_eq_glEq] at hmul
          obtain ⟨rfl, rfl⟩ := field_in_list_refines vbool hps hvb0 ein
          have hm := byte_mul_natV hmul
          have hm1 : glEq pr.snd col * natInList vbool pr.fst = 1 :=
            (bit_eq1 (bit_mul_le_one (glEq_le_one _ _) (natInList_le_one _ _))).mp hm.symm
          obtain ⟨h1, h2⟩ := bit_mul_eq_one (glEq_le_one _ _) hm1
          have h1' : pr.snd = col := (glEq_canon_iff hpc hcol).mp h1
          obtain ⟨ext, ha⟩ := add_field_uniq_refines hps hacc0 eadd
          exact ⟨ext, by simpa [h1', h2] using ha⟩
        | other =>
          rename_i hsub ez ein hmul hne hr' hh' _
          rw [natV_glSub] at hsub; cases hsub
          obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez; rw [glIsZero_sub_eq_glEq] at hmul
          obtain ⟨rfl, rfl⟩ := field_in_list_refines vbool hps hvb0 ein
          obtain rfl := byte_mul_natV hmul
          have hnot : (pr.snd == col && natInList vbool pr.fst == 1) = false := by
            cases hc : (pr.snd == col && natInList vbool pr.fst == 1)
            · rfl
            · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at hc
              apply hne; rw [(glEq_canon_iff hpc hcol).mpr hc.1, hc.2]; rfl
          subst hr' hh'
          exact ⟨Heap.Extends.refl _, by simp only [hnot, Bool.false_eq_true, ↓reduceIte]; exact hacc0⟩
      obtain ⟨ext1, hacc1⟩ := hS1 seg hvb hacc
      obtain ⟨ext2, hres⟩ := ih hcol (repFieldPairList_mono ext1 hrest) (repNatList_mono ext1 hvb) hacc1 rec
      exact ⟨ext1.trans ext2, hres⟩

theorem ancDisjOne_le_one (a : Nat) (bs : NatList) (disj : FieldPairList) :
    ancDisjOne a bs disj ≤ 1 := by
  induction bs with
  | nil => simp [ancDisjOne]
  | cons _ _ ih => unfold ancDisjOne; split <;> [omega; exact ih]

theorem anc_disj_one_refines (bs : NatList) : ∀ {a : Nat} {disj : FieldPairList}
    {bv djv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    Canon a → RepNatList h bs bv → RepFieldPairList h disj djv →
    ObsFn W "StarkVerifier::anc_disj_one" [natV a, bv, djv] h r h' cs →
    h' = h ∧ r = natV (ancDisjOne a bs disj) := by
  induction bs with
  | nil =>
    intro a disj bv djv r h h' cs _ hbs _ ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::anc_disj_one».obs ob with
    | Nil => rename_i _ hr hh _; exact ⟨hh, by rw [hr]; rfl⟩
    | Cons_n1 => rename_i ld _ _ _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := natL_cons hbs ld; cases he
    | Cons_other => rename_i ld _ _ _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := natL_cons hbs ld; cases he
  | cons b rest ih =>
    intro a disj bv djv r h h' cs ha hbs hdj ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::anc_disj_one».obs ob with
    | Nil => rename_i ld _ _ _; cases natL_nil hbs ld
    | Cons_n1 =>
      rename_i ld ep1 hs1 ep2 hs2 hmul hs3 hr hh _
      obtain ⟨b', rest', he, rfl, hbc, -⟩ := natL_cons hbs ld; cases he
      obtain ⟨rfl, rfl⟩ := pair_in_list_refines disj ha hbc hdj ep1
      obtain rfl := bit_sub1_natV (pairInList_le_one disj a b) hs1
      obtain ⟨rfl, rfl⟩ := pair_in_list_refines disj hbc ha hdj ep2
      obtain rfl := bit_sub1_natV (pairInList_le_one disj b a) hs2
      obtain rfl := byte_mul_natV hmul
      have h1 := bit_sub1_natV (bit_mul_le_one (by have := pairInList_le_one disj a b; omega)
        (by have := pairInList_le_one disj b a; omega)) hs3
      rw [bit_or_eq (pairInList_le_one disj a b) (pairInList_le_one disj b a)] at h1
      have hor : (pairInList disj a b == 1 || pairInList disj b a == 1) = true := by
        cases hb : (pairInList disj a b == 1 || pairInList disj b a == 1)
        · rw [hb] at h1; simp [natV] at h1
        · rfl
      exact ⟨hh, by rw [hr]; simp [ancDisjOne, hor, natV]⟩
    | Cons_other =>
      rename_i ld ep1 hs1 ep2 hs2 hmul hs3 hne rec _
      obtain ⟨b', rest', he, rfl, hbc, hrest⟩ := natL_cons hbs ld; cases he
      obtain ⟨rfl, rfl⟩ := pair_in_list_refines disj ha hbc hdj ep1
      obtain rfl := bit_sub1_natV (pairInList_le_one disj a b) hs1
      obtain ⟨rfl, rfl⟩ := pair_in_list_refines disj hbc ha hdj ep2
      obtain rfl := bit_sub1_natV (pairInList_le_one disj b a) hs2
      obtain rfl := byte_mul_natV hmul
      obtain rfl := bit_sub1_natV (bit_mul_le_one (by have := pairInList_le_one disj a b; omega)
        (by have := pairInList_le_one disj b a; omega)) hs3
      rw [bit_or_eq (pairInList_le_one disj a b) (pairInList_le_one disj b a)] at hne
      have hor : (pairInList disj a b == 1 || pairInList disj b a == 1) = false := by
        cases hb : (pairInList disj a b == 1 || pairInList disj b a == 1)
        · rfl
        · rw [hb] at hne; exact (hne rfl).elim
      obtain ⟨hh, hr⟩ := ih ha hrest hdj rec
      exact ⟨hh, by simpa [ancDisjOne, hor] using hr⟩

theorem ancDisjLists_le_one (as_ bs : NatList) (disj : FieldPairList) :
    ancDisjLists as_ bs disj ≤ 1 := by
  induction as_ with
  | nil => simp [ancDisjLists]
  | cons _ _ ih => unfold ancDisjLists; split <;> [omega; exact ih]

theorem anc_disj_lists_refines (as_ : NatList) : ∀ {bs : NatList} {disj : FieldPairList}
    {av bv djv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepNatList h as_ av → RepNatList h bs bv → RepFieldPairList h disj djv →
    ObsFn W "StarkVerifier::anc_disj_lists" [av, bv, djv] h r h' cs →
    h' = h ∧ r = natV (ancDisjLists as_ bs disj) := by
  induction as_ with
  | nil =>
    intro bs disj av bv djv r h h' cs has _ _ ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::anc_disj_lists».obs ob with
    | Nil => rename_i _ hr hh _; exact ⟨hh, by rw [hr]; rfl⟩
    | Cons_n1 => rename_i ld _ _ _ _; obtain ⟨_, _, he, -⟩ := natL_cons has ld; cases he
    | Cons_other => rename_i ld _ _ _ _; obtain ⟨_, _, he, -⟩ := natL_cons has ld; cases he
  | cons a rest ih =>
    intro bs disj av bv djv r h h' cs has hbs hdj ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::anc_disj_lists».obs ob with
    | Nil => rename_i ld _ _ _; cases natL_nil has ld
    | Cons_n1 =>
      rename_i ld eone hr hh _
      obtain ⟨a', rest', he, rfl, hac, -⟩ := natL_cons has ld; cases he
      obtain ⟨rfl, he1⟩ := anc_disj_one_refines bs hac hbs hdj eone
      have h1 : ancDisjOne a bs disj = 1 := (bit_eq1 (ancDisjOne_le_one _ _ _)).mp he1.symm
      exact ⟨hh, by rw [hr]; simp [ancDisjLists, h1, natV]⟩
    | Cons_other =>
      rename_i ld eone hne rec _
      obtain ⟨a', rest', he, rfl, hac, hrest⟩ := natL_cons has ld; cases he
      obtain ⟨rfl, rfl⟩ := anc_disj_one_refines bs hac hbs hdj eone
      have hne1 : ancDisjOne a bs disj ≠ 1 := (bit_ne1 (ancDisjOne_le_one _ _ _)).mp hne
      obtain ⟨hh, hr⟩ := ih hrest hbs hdj rec
      exact ⟨hh, by simpa [ancDisjLists, hne1] using hr⟩

theorem varsDisjoint_le_one (facts : BoolFacts) (u v : Nat) : varsDisjoint facts u v ≤ 1 := by
  unfold varsDisjoint; split
  · omega
  · exact ancDisjLists_le_one _ _ _

theorem vars_disjoint_refines {facts : BoolFacts} {u v : Nat} {fv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hu : Canon u) (hv : Canon v) (hf : RepBoolFacts h facts fv)
    (ob : ObsFn W "StarkVerifier::vars_disjoint" [fv, natV u, natV v] h r h' cs) :
    Heap.Extends h h' ∧ r = natV (varsDisjoint facts u v) := by
  cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::vars_disjoint».obs ob with
  | n1 =>
    rename_i hsub ez hr hh _
    rw [natV_glSub] at hsub; cases hsub
    obtain ⟨rfl, he1⟩ := fields_is_zero_natV ez; rw [glIsZero_sub_eq_glEq] at he1
    have huv : u = v := (glEq_canon_iff hu hv).mp ((bit_eq1 (glEq_le_one _ _)).mp he1.symm)
    subst hr hh
    exact ⟨Heap.Extends.refl _, by simp [varsDisjoint, huv, natV]⟩
  | other =>
    rename_i hsub ez hne hmk hmU2 hmU1 ecU hmV2 hmV1 ecV edl _
    rw [natV_glSub] at hsub; cases hsub
    obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez; rw [glIsZero_sub_eq_glEq] at hne
    have huv : u ≠ v := fun e => hne (by rw [(glEq_canon_iff hu hv).mpr e]; rfl)
    obtain ⟨zv, vb, zw, dj, za, mb, hfv, -, hvb, hzw, hdj, -, -⟩ := hf
    rw [hfv] at hmk
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hmk
    subst hmU1 hmU2
    obtain ⟨extU, hau⟩ := collect_ancestors_refines facts.zwo hu
      (repFieldPairList_mono (heap_extends_snoc2 _ _ _) hzw)
      (repNatList_mono (heap_extends_snoc2 _ _ _) hvb)
      (natL_store_cons hu (natL_store_nil _)) ecU
    subst hmV1 hmV2
    obtain ⟨extV, hav⟩ := collect_ancestors_refines facts.zwo hv
      (repFieldPairList_mono (heap_extends_trans_snoc2 ((heap_extends_snoc2 _ _ _).trans extU) _ _) hzw)
      (repNatList_mono (heap_extends_trans_snoc2 ((heap_extends_snoc2 _ _ _).trans extU) _ _) hvb)
      (natL_store_cons hv (natL_store_nil _)) ecV
    obtain ⟨rfl, hr⟩ := anc_disj_lists_refines _
      (repNatList_mono ((heap_extends_snoc2 _ _ _).trans extV) hau) hav
      (repFieldPairList_mono ((heap_extends_trans_snoc2 ((heap_extends_snoc2 _ _ _).trans extU) _ _).trans extV) hdj) edl
    exact ⟨(heap_extends_trans_snoc2 ((heap_extends_snoc2 _ _ _).trans extU) _ _).trans extV,
      by simpa [varsDisjoint, huv] using hr⟩

theorem allDisjWith_le_one (facts : BoolFacts) (col : Nat) (cols : NatList) :
    allDisjWith facts col cols ≤ 1 := by
  induction cols with
  | nil => simp [allDisjWith]
  | cons _ _ ih => unfold allDisjWith; split <;> [exact ih; omega]

theorem all_disj_with_refines (cols : NatList) : ∀ {facts : BoolFacts} {col : Nat}
    {fv cv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    Canon col → RepBoolFacts h facts fv → RepNatList h cols cv →
    ObsFn W "StarkVerifier::all_disj_with" [fv, natV col, cv] h r h' cs →
    Heap.Extends h h' ∧ r = natV (allDisjWith facts col cols) := by
  induction cols with
  | nil =>
    intro facts col fv cv r h h' cs _ _ hcs ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::all_disj_with».obs ob with
    | Nil => rename_i _ hr hh _; subst hr hh; exact ⟨Heap.Extends.refl _, rfl⟩
    | Cons_n1 => rename_i ld _ _ _; obtain ⟨_, _, he, -⟩ := natL_cons hcs ld; cases he
    | Cons_other => rename_i ld _ _ _ _ _; obtain ⟨_, _, he, -⟩ := natL_cons hcs ld; cases he
  | cons c rest ih =>
    intro facts col fv cv r h h' cs hcol hf hcs ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::all_disj_with».obs ob with
    | Nil => rename_i ld _ _ _; cases natL_nil hcs ld
    | Cons_n1 =>
      rename_i ld evd rec _
      obtain ⟨c', rest', he, rfl, hcc, hrest⟩ := natL_cons hcs ld; cases he
      obtain ⟨ext1, hd1⟩ := vars_disjoint_refines hcol hcc hf evd
      have h1 : varsDisjoint facts col c = 1 := (bit_eq1 (varsDisjoint_le_one _ _ _)).mp hd1.symm
      obtain ⟨ext2, hr⟩ := ih hcol (repBoolFacts_mono ext1 hf) (repNatList_mono ext1 hrest) rec
      exact ⟨ext1.trans ext2, by simpa [allDisjWith, h1] using hr⟩
    | Cons_other =>
      rename_i ld evd hne hr hh _
      obtain ⟨c', rest', he, rfl, hcc, -⟩ := natL_cons hcs ld; cases he
      obtain ⟨ext1, rfl⟩ := vars_disjoint_refines hcol hcc hf evd
      have hne1 : varsDisjoint facts col c ≠ 1 := (bit_ne1 (varsDisjoint_le_one _ _ _)).mp hne
      subst hr hh
      exact ⟨ext1, by simp [allDisjWith, hne1, natV]⟩

theorem allPairsDisjoint_le_one (facts : BoolFacts) (xs : NatList) :
    allPairsDisjoint facts xs ≤ 1 := by
  induction xs with
  | nil => simp [allPairsDisjoint]
  | cons _ _ ih => unfold allPairsDisjoint; split <;> [exact ih; omega]

theorem all_pairs_disjoint_refines (xs : NatList) : ∀ {facts : BoolFacts}
    {fv xv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepBoolFacts h facts fv → RepNatList h xs xv →
    ObsFn W "StarkVerifier::all_pairs_disjoint" [fv, xv] h r h' cs →
    Heap.Extends h h' ∧ r = natV (allPairsDisjoint facts xs) := by
  induction xs with
  | nil =>
    intro facts fv xv r h h' cs _ hxs ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::all_pairs_disjoint».obs ob with
    | Nil => rename_i _ hr hh _; subst hr hh; exact ⟨Heap.Extends.refl _, rfl⟩
    | Cons_n1 => rename_i ld _ _ _; obtain ⟨_, _, he, -⟩ := natL_cons hxs ld; cases he
    | Cons_other => rename_i ld _ _ _ _ _; obtain ⟨_, _, he, -⟩ := natL_cons hxs ld; cases he
  | cons x rest ih =>
    intro facts fv xv r h h' cs hf hxs ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::all_pairs_disjoint».obs ob with
    | Nil => rename_i ld _ _ _; cases natL_nil hxs ld
    | Cons_n1 =>
      rename_i ld ead rec _
      obtain ⟨x', rest', he, rfl, hxc, hrest⟩ := natL_cons hxs ld; cases he
      obtain ⟨ext1, hd1⟩ := all_disj_with_refines rest hxc hf hrest ead
      have h1 : allDisjWith facts x rest = 1 := (bit_eq1 (allDisjWith_le_one _ _ _)).mp hd1.symm
      obtain ⟨ext2, hr⟩ := ih (repBoolFacts_mono ext1 hf) (repNatList_mono ext1 hrest) rec
      exact ⟨ext1.trans ext2, by simpa [allPairsDisjoint, h1] using hr⟩
    | Cons_other =>
      rename_i ld ead hne hr hh _
      obtain ⟨x', rest', he, rfl, hxc, hrest⟩ := natL_cons hxs ld; cases he
      obtain ⟨ext1, rfl⟩ := all_disj_with_refines rest hxc hf hrest ead
      have hne1 : allDisjWith facts x rest ≠ 1 := (bit_ne1 (allDisjWith_le_one _ _ _)).mp hne
      subst hr hh
      exact ⟨ext1, by simp [allPairsDisjoint, hne1, natV]⟩

/-! ## `aff_drop_zeros`, `push_copies`, `partition_aff_terms` -/

theorem affDropZeros_len_le (ts : AffTermList) (zvars : NatList) :
    (affTermsL (affDropZeros ts zvars)).length ≤ (affTermsL ts).length := by
  induction ts with
  | nil => simp [affDropZeros, affTermsL]
  | cons t rest ih =>
    unfold affDropZeros; split <;> simp [affTermsL] <;> omega

theorem aff_drop_zeros_refines (ts : AffTermList) : ∀ {zvars : NatList} {tv zv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)},
    RepAffTermList h ts tv → RepNatList h zvars zv →
    ObsFn W "StarkVerifier::aff_drop_zeros" [tv, zv] h r h' cs →
    Heap.Extends h h' ∧ RepAffTermList h' (affDropZeros ts zvars) r := by
  induction ts with
  | nil =>
    intro zvars tv zv r h h' cs hts _ ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_drop_zeros».obs ob with
    | Nil =>
      rename_i _ hr hh _; subst hr hh
      exact ⟨Heap.Extends.snoc _ _, repList_store_nil _⟩
    | Cons_n1 => rename_i ld _ _ _; obtain ⟨_, _, he, -⟩ := affTermL_cons hts ld; cases he
    | Cons_other => rename_i ld _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := affTermL_cons hts ld; cases he
  | cons t0 rest ih =>
    intro zvars tv zv r h h' cs hts hzv ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_drop_zeros».obs ob with
    | Nil => rename_i ld _ _ _; cases affTermL_nil hts ld
    | Cons_n1 =>
      rename_i ld ein rec _
      obtain ⟨t0', rest', he, ⟨ht0v, ht0c, -⟩, hrest⟩ := affTermL_cons hts ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at ht0v
      obtain ⟨rfl, rfl⟩ := ht0v
      obtain ⟨rfl, he1⟩ := field_in_list_refines zvars (canon16 ht0c) hzv ein
      have h1 : natInList zvars t0.col = 1 := (bit_eq1 (natInList_le_one _ _)).mp he1.symm
      obtain ⟨ext, hr⟩ := ih hrest hzv rec
      exact ⟨ext, by simpa [affDropZeros, h1] using hr⟩
    | Cons_other =>
      rename_i ld ein hne hr hh rec _
      obtain ⟨t0', rest', he, ⟨ht0v, ht0c, ht0k⟩, hrest⟩ := affTermL_cons hts ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at ht0v
      obtain ⟨rfl, rfl⟩ := ht0v
      obtain ⟨rfl, rfl⟩ := field_in_list_refines zvars (canon16 ht0c) hzv ein
      have hne1 : natInList zvars t0.col ≠ 1 := (bit_ne1 (natInList_le_one _ _)).mp hne
      obtain ⟨ext, hrec⟩ := ih hrest hzv rec
      subst hr hh
      refine ⟨ext.trans (Heap.Extends.snoc _ _), ?_⟩
      simp only [affDropZeros, hne1, beq_iff_eq, ↓reduceIte]
      exact repList_store_cons repAffTerm_mono ⟨rfl, ht0c, ht0k⟩ hrec

theorem pushCopies_len (col : Nat) : ∀ (rem : Nat) (tail : NatList),
    (pushCopies col rem tail).toL.length = rem + tail.toL.length
  | 0, tail => by simp [pushCopies]
  | rem + 1, tail => by simp [pushCopies, NatList.toL, pushCopies_len col rem tail]; omega

theorem push_copies_refines : ∀ (rem : Nat) {col : Nat} {tail : NatList} {tv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)},
    Canon col → Canon rem → RepNatList h tail tv →
    ObsFn W "StarkVerifier::push_copies" [natV col, natV rem, tv] h r h' cs →
    Heap.Extends h h' ∧ RepNatList h' (pushCopies col rem tail) r
  | 0, col, tail, tv, r, h, h', cs, _, _, ht, ob => by
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::push_copies».obs ob with
    | n0 => rename_i _ hr hh _; subst hr hh; exact ⟨Heap.Extends.refl _, ht⟩
    | other => rename_i hne _ _ _ _ _; exact (hne rfl).elim
  | rem + 1, col, tail, tv, r, h, h', cs, hcol, hrem, ht, ob => by
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::push_copies».obs ob with
    | n0 =>
      rename_i h0 _ _ _
      have := (natV_eq_iff hrem (canon_of_lt (n := 0) (by omega))).mp h0; omega
    | other =>
      rename_i _ hr hh hsub rec _
      have hsubr : evalBinOp .sub (natV (rem + 1) : SourceValue F) (.field 1) = .ok (natV rem) := by
        simp [natV, sub_field]
      rw [hsubr] at hsub; cases hsub
      obtain ⟨ext, hrec⟩ := push_copies_refines rem hcol (by unfold Canon at hrem ⊢; omega) ht rec
      subst hr hh
      exact ⟨ext.trans (Heap.Extends.snoc _ _), natL_store_cons hcol hrec⟩

theorem partitionAffTerms_inv (ts : AffTermList) (vbool : NatList) :
    let r := partitionAffTerms ts vbool
    r.ok ≤ 1 ∧ r.posSmall ≤ 1 ∧
      (∀ t ∈ affTermsL r.posTerms, t.coeff ≤ 2 ^ 24) ∧
      (r.posSmall = 1 → ∀ t ∈ affTermsL r.posTerms, t.coeff ≤ 64) ∧
      r.negCols.toL.length ≤ 64 * (affTermsL ts).length := by
  induction ts with
  | nil => simp [partitionAffTerms, affTermsL, NatList.toL]
  | cons t rest ih =>
    obtain ⟨ihOk, ihSm, ihU24, ih64, ihLen⟩ := ih
    simp only [partitionAffTerms, affTermsL, List.length_cons]
    split
    · simp [affTermsL, NatList.toL]
    · split
      · simp [affTermsL, NatList.toL]
      · split
        · rename_i hpos
          simp only [Bool.and_eq_true, beq_iff_eq] at hpos
          have htU24 : t.coeff ≤ 2 ^ 24 := fieldLeU24_eq_one_iff.mp hpos.2
          refine ⟨by simp, by dsimp only; split <;> omega, ?_, ?_, by dsimp only; omega⟩
          · intro x hx
            simp only [affTermsL, List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact htU24
            · exact ihU24 x hx
          · intro hsm x hx
            have hboth : fieldLe64 t.coeff = 1 ∧ (partitionAffTerms rest vbool).posSmall = 1 := by
              dsimp only at hsm; split at hsm
              · rename_i hb; simpa [Bool.and_eq_true, beq_iff_eq] using hb
              · omega
            simp only [affTermsL, List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact fieldLe64_eq_one_iff.mp hboth.1
            · exact ih64 hboth.2 x hx
        · split
          · have hng := fieldIsNegLe64_inv t.coeff
            refine ⟨by simp, ihSm, ihU24, ih64, ?_⟩
            rw [pushCopies_len]; omega
          · simp [affTermsL, NatList.toL]

theorem partition_aff_terms_refines (ts : AffTermList) : ∀ {vbool : NatList}
    {tv vbv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepAffTermList h ts tv → RepNatList h vbool vbv →
    ObsFn W "StarkVerifier::partition_aff_terms" [tv, vbv] h r h' cs →
    Heap.Extends h h' ∧
      let out := partitionAffTerms ts vbool
      ∃ pv nv, r = .tuple [natV out.ok, pv, nv, natV out.posSmall] ∧
        RepAffTermList h' out.posTerms pv ∧ RepNatList h' out.negCols nv := by
  induction ts with
  | nil =>
    intro vbool tv vbv r h h' cs hts _ ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::partition_aff_terms».obs ob with
    | Nil =>
      rename_i _ hr hm1 hm2 hh _
      subst hr hm1 hm2 hh
      let h1 : Heap F := h ++ [.construct «Lists::Node<StarkVerifier::AffTerm>» "Nil" []]
      have e1 : Heap.Extends h h1 := Heap.Extends.snoc h _
      have e2 : Heap.Extends h1 (h1 ++ [.construct «Lists::Node<Field>» "Nil" []]) := Heap.Extends.snoc h1 _
      simp only [partitionAffTerms]
      exact ⟨e1.trans e2, _, _, rfl, repAffTermList_mono e2 (repList_store_nil h), natL_store_nil h1⟩
    | Cons_n0 => rename_i ld _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := affTermL_cons hts ld; cases he
    | Cons_other_n0 => rename_i ld _ _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := affTermL_cons hts ld; cases he
    | Cons_other_other_n1 => rename_i ld _ _ _ _ _ _ _ _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := affTermL_cons hts ld; cases he
    | Cons_other_other_other_n1 => rename_i ld _ _ _ _ _ _ _ _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := affTermL_cons hts ld; cases he
    | Cons_other_other_other_other => rename_i ld _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := affTermL_cons hts ld; cases he
  | cons t0 rest ih =>
    intro vbool tv vbv r h h' cs hts hvb ob
    have inv := partitionAffTerms_inv rest vbool
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::partition_aff_terms».obs ob with
    | Nil => rename_i ld _ _ _ _ _; cases affTermL_nil hts ld
    | Cons_n0 =>
      rename_i ld ein hr hm1 hm2 hh _
      obtain ⟨t0', rest', he, ⟨ht0v, ht0c, -⟩, -⟩ := affTermL_cons hts ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at ht0v
      obtain ⟨rfl, rfl⟩ := ht0v
      obtain ⟨rfl, he0⟩ := field_in_list_refines vbool (canon16 ht0c) hvb ein
      have h0 : natInList vbool t0.col = 0 := (bit_eq0 (natInList_le_one _ _)).mp he0.symm
      subst hr hm1 hm2 hh
      simp only [partitionAffTerms, h0, beq_self_eq_true, ↓reduceIte]
      exact ⟨(Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _), _, _, rfl,
        repAffTermList_mono (Heap.Extends.snoc _ _) (repList_store_nil _), natL_store_nil _⟩
    | Cons_other_n0 =>
      rename_i ld ein hne0 rec hr hm1 hm2 hh _
      obtain ⟨t0', rest', he, ⟨ht0v, ht0c, -⟩, hrest⟩ := affTermL_cons hts ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at ht0v
      obtain ⟨rfl, rfl⟩ := ht0v
      obtain ⟨rfl, rfl⟩ := field_in_list_refines vbool (canon16 ht0c) hvb ein
      have hin : natInList vbool t0.col ≠ 0 := (bit_ne0 (natInList_le_one _ _)).mp hne0
      obtain ⟨ext1, pv, nv, et, -, -⟩ := ih hrest hvb rec
      obtain ⟨eo0, rfl, rfl, rfl⟩ := tuple4 et
      have hok0 : (partitionAffTerms rest vbool).ok = 0 := (bit_eq0 inv.1).mp eo0.symm
      subst hr hm1 hm2 hh
      simp only [partitionAffTerms, hin, hok0, beq_iff_eq, beq_self_eq_true, ↓reduceIte]
      exact ⟨ext1.trans ((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)), _, _, rfl,
        repAffTermList_mono (Heap.Extends.snoc _ _) (repList_store_nil _), natL_store_nil _⟩
    | Cons_other_other_n1 =>
      rename_i ld ein hne0 rec hokNe ez hsub1 eu24 hmul1 e64 hmulSm hr hmCons hh _
      obtain ⟨t0', rest', he, ⟨ht0v, ht0c, ht0k⟩, hrest⟩ := affTermL_cons hts ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at ht0v
      obtain ⟨rfl, rfl⟩ := ht0v
      obtain ⟨rfl, rfl⟩ := field_in_list_refines vbool (canon16 ht0c) hvb ein
      have hin : natInList vbool t0.col ≠ 0 := (bit_ne0 (natInList_le_one _ _)).mp hne0
      obtain ⟨ext1, pv, nv, et, hpv, hnv⟩ := ih hrest hvb rec
      obtain ⟨rfl, rfl, rfl, rfl⟩ := tuple4 et
      have hokNe0 : (partitionAffTerms rest vbool).ok ≠ 0 := (bit_ne0 inv.1).mp hokNe
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez
      obtain rfl := bit_sub1_natV (glIsZero_le_one t0.coeff) hsub1
      obtain ⟨rfl, rfl⟩ := field_le_u24_refines ht0k eu24
      have hm := byte_mul_natV hmul1
      have hle1 : (1 - glIsZero t0.coeff) * fieldLeU24 t0.coeff ≤ 1 :=
        bit_mul_le_one (by have := glIsZero_le_one t0.coeff; omega) (fieldLeU24_le_one t0.coeff)
      have hm1 : (1 - glIsZero t0.coeff) * fieldLeU24 t0.coeff = 1 := (bit_eq1 hle1).mp hm.symm
      obtain ⟨h1, h2⟩ := bit_mul_eq_one (show 1 - glIsZero t0.coeff ≤ 1 by omega) hm1
      have h1' : glIsZero t0.coeff = 0 := by have := glIsZero_le_one t0.coeff; omega
      obtain ⟨rfl, rfl⟩ := field_le_64_refines ht0k e64
      obtain rfl := byte_mul_natV hmulSm
      have hsmEq : fieldLe64 t0.coeff * (partitionAffTerms rest vbool).posSmall =
          if fieldLe64 t0.coeff == 1 && (partitionAffTerms rest vbool).posSmall == 1 then 1 else 0 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (fieldLe64_le_one t0.coeff) with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp inv.2.1 with e2 | e2 <;> simp [e1, e2]
      subst hr hmCons hh
      simp only [partitionAffTerms, hin, hokNe0, h1', h2, beq_iff_eq, beq_self_eq_true, Bool.and_self, ↓reduceIte, hsmEq]
      exact ⟨ext1.trans (Heap.Extends.snoc _ _), _, _, rfl,
        repList_store_cons repAffTerm_mono ⟨rfl, ht0c, ht0k⟩ hpv,
        repNatList_mono (Heap.Extends.snoc _ _) hnv⟩
    | Cons_other_other_other_n1 =>
      rename_i ld ein hne0 rec hokNe ez hsub1 eu24 hmul1 hnePos eneg hr epush hh _
      obtain ⟨t0', rest', he, ⟨ht0v, ht0c, ht0k⟩, hrest⟩ := affTermL_cons hts ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at ht0v
      obtain ⟨rfl, rfl⟩ := ht0v
      obtain ⟨rfl, rfl⟩ := field_in_list_refines vbool (canon16 ht0c) hvb ein
      have hin : natInList vbool t0.col ≠ 0 := (bit_ne0 (natInList_le_one _ _)).mp hne0
      obtain ⟨ext1, pv, nv, et, hpv, hnv⟩ := ih hrest hvb rec
      obtain ⟨rfl, rfl, rfl, rfl⟩ := tuple4 et
      have hokNe0 : (partitionAffTerms rest vbool).ok ≠ 0 := (bit_ne0 inv.1).mp hokNe
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez
      obtain rfl := bit_sub1_natV (glIsZero_le_one t0.coeff) hsub1
      obtain ⟨rfl, rfl⟩ := field_le_u24_refines ht0k eu24
      obtain rfl := byte_mul_natV hmul1
      have hnotPos : (glIsZero t0.coeff == 0 && fieldLeU24 t0.coeff == 1) = false := by
        cases hc : (glIsZero t0.coeff == 0 && fieldLeU24 t0.coeff == 1)
        · rfl
        · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at hc; apply hnePos; rw [hc.1, hc.2]; rfl
      obtain ⟨rfl, etN⟩ := field_is_neg_le_64_refines ht0k eneg
      obtain ⟨en1, rfl⟩ := tuple2 etN
      have hng := fieldIsNegLe64_inv t0.coeff
      have hng1 : (fieldIsNegLe64 t0.coeff).fst = 1 := (bit_eq1 hng.1).mp en1.symm
      obtain ⟨ext2, hnv2⟩ := push_copies_refines (fieldIsNegLe64 t0.coeff).snd
        (canon16 ht0c) (canon_of_lt (by omega)) hnv epush
      subst hr hh
      simp only [partitionAffTerms, hin, hokNe0, hnotPos, hng1, beq_iff_eq, Bool.false_eq_true, ↓reduceIte]
      exact ⟨ext1.trans ext2, _, _, rfl, repAffTermList_mono ext2 hpv, hnv2⟩
    | Cons_other_other_other_other =>
      rename_i ld ein hne0 rec hokNe ez hsub1 eu24 hmul1 hnePos eneg hneNeg hr hm1 hm2 hh _
      obtain ⟨t0', rest', he, ⟨ht0v, ht0c, ht0k⟩, hrest⟩ := affTermL_cons hts ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at ht0v
      obtain ⟨rfl, rfl⟩ := ht0v
      obtain ⟨rfl, rfl⟩ := field_in_list_refines vbool (canon16 ht0c) hvb ein
      have hin : natInList vbool t0.col ≠ 0 := (bit_ne0 (natInList_le_one _ _)).mp hne0
      obtain ⟨ext1, pv, nv, et, -, -⟩ := ih hrest hvb rec
      obtain ⟨rfl, rfl, rfl, rfl⟩ := tuple4 et
      have hokNe0 : (partitionAffTerms rest vbool).ok ≠ 0 := (bit_ne0 inv.1).mp hokNe
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez
      obtain rfl := bit_sub1_natV (glIsZero_le_one t0.coeff) hsub1
      obtain ⟨rfl, rfl⟩ := field_le_u24_refines ht0k eu24
      obtain rfl := byte_mul_natV hmul1
      have hnotPos : (glIsZero t0.coeff == 0 && fieldLeU24 t0.coeff == 1) = false := by
        cases hc : (glIsZero t0.coeff == 0 && fieldLeU24 t0.coeff == 1)
        · rfl
        · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at hc; apply hnePos; rw [hc.1, hc.2]; rfl
      obtain ⟨rfl, etN⟩ := field_is_neg_le_64_refines ht0k eneg
      obtain ⟨rfl, rfl⟩ := tuple2 etN
      have hng := fieldIsNegLe64_inv t0.coeff
      have hngNe : (fieldIsNegLe64 t0.coeff).fst ≠ 1 := (bit_ne1 hng.1).mp hneNeg
      subst hr hm1 hm2 hh
      simp only [partitionAffTerms, hin, hokNe0, hnotPos, hngNe, beq_iff_eq, Bool.false_eq_true, ↓reduceIte]
      exact ⟨ext1.trans ((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)), _, _, rfl,
        repAffTermList_mono (Heap.Extends.snoc _ _) (repList_store_nil _), natL_store_nil _⟩

/-! ## Clique cover (`insert_clique`, `build_cliques`, `sum_cliques_ub`) -/

theorem insert_clique_refines (cliques : CliqueList) : ∀ {facts : BoolFacts} {col coeff : Nat}
    {fv clv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    Canon col → coeff ≤ 2 ^ 24 → RepBoolFacts h facts fv → RepCliqueList h cliques clv →
    ObsFn W "StarkVerifier::insert_clique" [fv, clv, natV col, natV coeff] h r h' cs →
    Heap.Extends h h' ∧ RepCliqueList h' (insertClique facts cliques col coeff) r := by
  induction cliques with
  | nil =>
    intro facts col coeff fv clv r h h' cs hcol hcoeff _ hcl ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::insert_clique».obs ob with
    | Nil =>
      rename_i _ hr hh hm2 hm1 hm3 _
      subst hr hh hm1 hm2 hm3
      let h1 : Heap F := h ++ [.construct «Lists::Node<Field>» "Nil" []]
      let h2 : Heap F := h1 ++ [.construct «Lists::Node<Field>» "Cons" [natV col, .ptr (.enum «Lists::Node<Field>») h.length]]
      let h3 : Heap F := h2 ++ [.construct «Lists::Node<StarkVerifier::Clique>» "Nil" []]
      have e1 : Heap.Extends h h1 := Heap.Extends.snoc h _
      have e2 : Heap.Extends h1 h2 := Heap.Extends.snoc h1 _
      have e3 : Heap.Extends h2 h3 := Heap.Extends.snoc h2 _
      have hcols : RepNatList h3 (.cons col .nil) (.ptr (.enum «Lists::Node<Field>») h1.length) :=
        repNatList_mono e3 (natL_store_cons hcol (natL_store_nil h))
      exact ⟨((e1.trans e2).trans e3).trans (Heap.Extends.snoc h3 _),
        repList_store_cons repClique_mono (x := { cols := .cons col .nil, maxCoeff := coeff })
          ⟨_, rfl, hcols, hcoeff⟩ (repList_store_nil h2)⟩
    | Cons_n1 => rename_i ld _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := cliqueL_cons hcl ld; cases he
    | Cons_other => rename_i ld _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := cliqueL_cons hcl ld; cases he
  | cons cl rest ih =>
    intro facts col coeff fv clv r h h' cs hcol hcoeff hf hcl ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::insert_clique».obs ob with
    | Nil => rename_i ld _ _ _ _ _ _; cases cliqueL_nil hcl ld
    | Cons_n1 =>
      rename_i ld ead hr hh hm1 efm _
      obtain ⟨cl', rest', he, ⟨cv, hclv, hcv, hmc⟩, hrest⟩ := cliqueL_cons hcl ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hclv
      obtain ⟨rfl, rfl⟩ := hclv
      obtain ⟨ext1, hd1⟩ := all_disj_with_refines cl.cols hcol hf hcv ead
      have h1 : allDisjWith facts col cl.cols = 1 := (bit_eq1 (allDisjWith_le_one _ _ _)).mp hd1.symm
      subst hm1
      obtain ⟨rfl, -, -, rfl⟩ := field_max_refines (canon_of_lt (by omega)) (canon_of_lt (by omega)) efm.erase
      subst hr hh
      refine ⟨(ext1.trans (Heap.Extends.snoc _ _)).trans (Heap.Extends.snoc _ _), ?_⟩
      simp only [insertClique, h1, beq_self_eq_true, ↓reduceIte]
      have hmaxLe : (if cl.maxCoeff < coeff then coeff else cl.maxCoeff) ≤ 2 ^ 24 := by
        split <;> omega
      exact repList_store_cons repClique_mono
        (x := { cols := .cons col cl.cols, maxCoeff := if cl.maxCoeff < coeff then coeff else cl.maxCoeff })
        ⟨_, rfl, natL_store_cons hcol (repNatList_mono ext1 hcv), hmaxLe⟩
        (repCliqueList_mono (ext1.trans (Heap.Extends.snoc _ _)) hrest)
    | Cons_other =>
      rename_i ld ead hne hr hh rec _
      obtain ⟨cl', rest', he, ⟨cv, hclv, hcv, hmc⟩, hrest⟩ := cliqueL_cons hcl ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hclv
      obtain ⟨rfl, rfl⟩ := hclv
      obtain ⟨ext1, rfl⟩ := all_disj_with_refines cl.cols hcol hf hcv ead
      have hne1 : allDisjWith facts col cl.cols ≠ 1 := (bit_ne1 (allDisjWith_le_one _ _ _)).mp hne
      obtain ⟨ext2, hrec⟩ := ih hcol hcoeff (repBoolFacts_mono ext1 hf) (repCliqueList_mono ext1 hrest) rec
      subst hr hh
      refine ⟨(ext1.trans ext2).trans (Heap.Extends.snoc _ _), ?_⟩
      simp only [insertClique, hne1, beq_iff_eq, ↓reduceIte]
      exact repList_store_cons repClique_mono ⟨_, rfl, repNatList_mono (ext1.trans ext2) hcv, hmc⟩ hrec

theorem build_cliques_refines (posTerms : AffTermList) : ∀ {facts : BoolFacts}
    {cliques : CliqueList} {fv ptv clv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    (∀ t ∈ affTermsL posTerms, t.coeff ≤ 2 ^ 24) →
    RepBoolFacts h facts fv → RepAffTermList h posTerms ptv → RepCliqueList h cliques clv →
    ObsFn W "StarkVerifier::build_cliques" [fv, ptv, clv] h r h' cs →
    Heap.Extends h h' ∧ RepCliqueList h' (buildCliques facts posTerms cliques) r := by
  induction posTerms with
  | nil =>
    intro facts cliques fv ptv clv r h h' cs _ _ hpt hcl ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::build_cliques».obs ob with
    | Nil => rename_i _ hr hh _; subst hr hh; exact ⟨Heap.Extends.refl _, hcl⟩
    | Cons => rename_i ld _ _ _; obtain ⟨_, _, he, -⟩ := affTermL_cons hpt ld; cases he
  | cons t0 rest ih =>
    intro facts cliques fv ptv clv r h h' cs hu24 hf hpt hcl ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::build_cliques».obs ob with
    | Nil => rename_i ld _ _ _; cases affTermL_nil hpt ld
    | Cons =>
      rename_i ld eins rec _
      obtain ⟨t0', rest', he, ⟨ht0v, ht0c, -⟩, hrest⟩ := affTermL_cons hpt ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at ht0v
      obtain ⟨rfl, rfl⟩ := ht0v
      have ht0u24 : t0.coeff ≤ 2 ^ 24 := hu24 t0 (by simp [affTermsL])
      have hrestu24 : ∀ t ∈ affTermsL rest, t.coeff ≤ 2 ^ 24 := fun t hm => hu24 t (by simp [affTermsL, hm])
      obtain ⟨ext1, hcl1⟩ := insert_clique_refines cliques (canon16 ht0c) ht0u24 hf hcl eins
      obtain ⟨ext2, hres⟩ := ih hrestu24 (repBoolFacts_mono ext1 hf) (repAffTermList_mono ext1 hrest) hcl1 rec
      exact ⟨ext1.trans ext2, hres⟩

theorem sumCliquesUb_inv (cliques : CliqueList) : ∀ (acc : Nat), acc ≤ 2 ^ 24 →
    (sumCliquesUb cliques acc).fst ≤ 1 ∧ (sumCliquesUb cliques acc).snd ≤ 2 ^ 24 := by
  induction cliques with
  | nil => intro acc hacc; simp [sumCliquesUb, fieldLeU24_le_one]; omega
  | cons cl rest ih =>
    intro acc _
    unfold sumCliquesUb; dsimp only; split
    · rename_i hle
      exact ih (acc + cl.maxCoeff) (fieldLeU24_eq_one_iff.mp (by simpa using hle))
    · simp

theorem sum_cliques_ub_refines (cliques : CliqueList) : ∀ {acc : Nat} {clv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)},
    acc ≤ 2 ^ 24 → RepCliqueList h cliques clv →
    ObsFn W "StarkVerifier::sum_cliques_ub" [clv, natV acc] h r h' cs →
    h' = h ∧ r = .tuple [natV (sumCliquesUb cliques acc).fst, natV (sumCliquesUb cliques acc).snd] := by
  induction cliques with
  | nil =>
    intro acc clv r h h' cs hacc hcl ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::sum_cliques_ub».obs ob with
    | Nil =>
      rename_i _ hr eu24 hh _
      obtain ⟨rfl, rfl⟩ := field_le_u24_refines (canon_of_lt (by omega)) eu24
      exact ⟨hh, by rw [hr]; rfl⟩
    | Cons_n1 => rename_i ld _ _ _ _; obtain ⟨_, _, he, -⟩ := cliqueL_cons hcl ld; cases he
    | Cons_other => rename_i ld _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := cliqueL_cons hcl ld; cases he
  | cons cl rest ih =>
    intro acc clv r h h' cs hacc hcl ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::sum_cliques_ub».obs ob with
    | Nil => rename_i ld _ _ _ _; cases cliqueL_nil hcl ld
    | Cons_n1 =>
      rename_i ld hadd eu24 rec _
      obtain ⟨cl', rest', he, ⟨cv, hclv, -, hmc⟩, hrest⟩ := cliqueL_cons hcl ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hclv
      obtain ⟨rfl, rfl⟩ := hclv
      obtain rfl := byte_add_natV hadd
      have hsumC : Canon (acc + cl.maxCoeff) := canon_of_lt (by omega)
      obtain ⟨rfl, he1⟩ := field_le_u24_refines hsumC eu24
      have h1 : fieldLeU24 (acc + cl.maxCoeff) = 1 := (bit_eq1 (fieldLeU24_le_one _)).mp he1.symm
      obtain ⟨hh, hr⟩ := ih (fieldLeU24_eq_one_iff.mp h1) hrest rec
      exact ⟨hh, by simpa [sumCliquesUb, h1] using hr⟩
    | Cons_other =>
      rename_i ld hadd eu24 hne hr hh _
      obtain ⟨cl', rest', he, ⟨cv, hclv, -, hmc⟩, -⟩ := cliqueL_cons hcl ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hclv
      obtain ⟨rfl, rfl⟩ := hclv
      obtain rfl := byte_add_natV hadd
      have hsumC : Canon (acc + cl.maxCoeff) := canon_of_lt (by omega)
      obtain ⟨rfl, rfl⟩ := field_le_u24_refines hsumC eu24
      have hne1 : fieldLeU24 (acc + cl.maxCoeff) ≠ 1 := (bit_ne1 (fieldLeU24_le_one _)).mp hne
      exact ⟨hh, by rw [hr]; simp [sumCliquesUb, hne1, natV]⟩

/-! ## Bucket matching (`push_buckets`, `expand_pos_buckets`, `place_neg_in_buckets`, `match_all_negs`, `has_zwo_aff`) -/

theorem push_buckets_refines : ∀ (rem : Nat) {col : Nat} {tail : NegBucketList} {tv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)},
    Canon col → Canon rem → RepNegBucketList h tail tv →
    ObsFn W "StarkVerifier::push_buckets" [natV col, natV rem, tv] h r h' cs →
    Heap.Extends h h' ∧ RepNegBucketList h' (pushBuckets col rem tail) r
  | 0, col, tail, tv, r, h, h', cs, _, _, ht, ob => by
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::push_buckets».obs ob with
    | n0 => rename_i _ hr hh _; subst hr hh; exact ⟨Heap.Extends.refl _, ht⟩
    | other => rename_i hne _ _ _ _ _ _; exact (hne rfl).elim
  | rem + 1, col, tail, tv, r, h, h', cs, hcol, hrem, ht, ob => by
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::push_buckets».obs ob with
    | n0 =>
      rename_i h0 _ _ _
      have := (natV_eq_iff hrem (canon_of_lt (n := 0) (by omega))).mp h0; omega
    | other =>
      rename_i _ hr hh hm1 hsub rec _
      have hsubr : evalBinOp .sub (natV (rem + 1) : SourceValue F) (.field 1) = .ok (natV rem) := by
        simp [natV, sub_field]
      rw [hsubr] at hsub; cases hsub
      subst hm1
      have ext0 : Heap.Extends h (h ++ [.construct «Lists::Node<Field>» "Nil" []]) := Heap.Extends.snoc h _
      obtain ⟨ext1, hrec⟩ := push_buckets_refines rem hcol (by unfold Canon at hrem ⊢; omega)
        (repNegBucketList_mono ext0 ht) rec
      subst hr hh
      exact ⟨(ext0.trans ext1).trans (Heap.Extends.snoc _ _),
        repList_store_cons repNegBucket_mono (x := { posCol := col, placed := .nil })
          ⟨_, rfl, hcol, repNatList_mono ext1 (natL_store_nil h)⟩ hrec⟩

theorem expand_pos_buckets_refines (posTerms : AffTermList) : ∀ {ptv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)},
    RepAffTermList h posTerms ptv →
    ObsFn W "StarkVerifier::expand_pos_buckets" [ptv] h r h' cs →
    Heap.Extends h h' ∧ RepNegBucketList h' (expandPosBuckets posTerms) r := by
  induction posTerms with
  | nil =>
    intro ptv r h h' cs hpt ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::expand_pos_buckets».obs ob with
    | Nil => rename_i _ hr hh _; subst hr hh; exact ⟨Heap.Extends.snoc _ _, repList_store_nil _⟩
    | Cons => rename_i ld _ _ _; obtain ⟨_, _, he, -⟩ := affTermL_cons hpt ld; cases he
  | cons t0 rest ih =>
    intro ptv r h h' cs hpt ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::expand_pos_buckets».obs ob with
    | Nil => rename_i ld _ _ _; cases affTermL_nil hpt ld
    | Cons =>
      rename_i ld rec epush _
      obtain ⟨t0', rest', he, ⟨ht0v, ht0c, ht0k⟩, hrest⟩ := affTermL_cons hpt ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at ht0v
      obtain ⟨rfl, rfl⟩ := ht0v
      obtain ⟨ext1, hrec⟩ := ih hrest rec
      obtain ⟨ext2, hpb⟩ := push_buckets_refines t0.coeff (canon16 ht0c) ht0k hrec epush
      exact ⟨ext1.trans ext2, hpb⟩

theorem placeNegInBuckets_ok_le (facts : BoolFacts) (zwo : FieldPairList)
    (buckets : NegBucketList) (n : Nat) : (placeNegInBuckets facts zwo buckets n).ok ≤ 1 := by
  induction buckets with
  | nil => simp [placeNegInBuckets]
  | cons _ _ ih => unfold placeNegInBuckets; dsimp only; split <;> [simp; exact ih]

theorem place_neg_in_buckets_refines (buckets : NegBucketList) : ∀ {facts : BoolFacts}
    {zwo : FieldPairList} {n : Nat} {fv zwv bkv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    Canon n → RepBoolFacts h facts fv → RepFieldPairList h zwo zwv → RepNegBucketList h buckets bkv →
    ObsFn W "StarkVerifier::place_neg_in_buckets" [fv, zwv, bkv, natV n] h r h' cs →
    Heap.Extends h h' ∧
      let out := placeNegInBuckets facts zwo buckets n
      ∃ bv', r = .tuple [natV out.ok, bv'] ∧ RepNegBucketList h' out.buckets bv' := by
  induction buckets with
  | nil =>
    intro facts zwo n fv zwv bkv r h h' cs _ _ _ hbk ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::place_neg_in_buckets».obs ob with
    | Nil =>
      rename_i _ hr hm hh _; subst hr hm hh
      simp only [placeNegInBuckets]
      exact ⟨Heap.Extends.snoc _ _, _, rfl, repList_store_nil _⟩
    | Cons_n1 => rename_i ld _ _ _ _ _ _ _ _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := negBucketL_cons hbk ld; cases he
    | Cons_other => rename_i ld _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := negBucketL_cons hbk ld; cases he
  | cons bk rest ih =>
    intro facts zwo n fv zwv bkv r h h' cs hn hf hzw hbk ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::place_neg_in_buckets».obs ob with
    | Nil => rename_i ld _ _ _ _; cases negBucketL_nil hbk ld
    | Cons_n1 =>
      rename_i ld hsub ez hs1 epil hs2 hm1 hs3 ead hm2 hr hmB hmP hh _
      obtain ⟨bk', rest', he, ⟨pv, hbkv, hpc, hpv⟩, hrest⟩ := negBucketL_cons hbk ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hbkv
      obtain ⟨rfl, rfl⟩ := hbkv
      rw [natV_glSub] at hsub; cases hsub
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez; rw [glIsZero_sub_eq_glEq] at hs1
      obtain rfl := bit_sub1_natV (glEq_le_one n bk.posCol) hs1
      obtain ⟨rfl, rfl⟩ := pair_in_list_refines zwo hpc hn hzw epil
      obtain rfl := bit_sub1_natV (pairInList_le_one zwo bk.posCol n) hs2
      obtain rfl := byte_mul_natV hm1
      obtain rfl := bit_sub1_natV (bit_mul_le_one (by have := glEq_le_one n bk.posCol; omega)
        (by have := pairInList_le_one zwo bk.posCol n; omega)) hs3
      rw [bit_or_eq (glEq_le_one n bk.posCol) (pairInList_le_one zwo bk.posCol n)] at hm2
      obtain ⟨ext1, rfl⟩ := all_disj_with_refines bk.placed hn hf hpv ead
      have hm := byte_mul_natV hm2
      have hleDom : (if glEq n bk.posCol == 1 || pairInList zwo bk.posCol n == 1 then 1 else 0) ≤ 1 := by
        split <;> omega
      have hmul1 : (if glEq n bk.posCol == 1 || pairInList zwo bk.posCol n == 1 then 1 else 0) *
          allDisjWith facts n bk.placed = 1 :=
        (bit_eq1 (bit_mul_le_one hleDom (allDisjWith_le_one _ _ _))).mp hm.symm
      obtain ⟨hdom1, had1⟩ := bit_mul_eq_one hleDom hmul1
      have hdomB : (n == bk.posCol || pairInList zwo bk.posCol n == 1) = true := by
        have hor : (glEq n bk.posCol == 1 || pairInList zwo bk.posCol n == 1) = true := by
          cases hb : (glEq n bk.posCol == 1 || pairInList zwo bk.posCol n == 1)
          · simp [hb] at hdom1
          · rfl
        simp only [Bool.or_eq_true, beq_iff_eq] at hor ⊢
        exact hor.imp (glEq_canon_iff hn hpc).mp id
      subst hr hmP hmB hh
      simp only [placeNegInBuckets, hdomB, had1, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      exact ⟨(ext1.trans (Heap.Extends.snoc _ _)).trans (Heap.Extends.snoc _ _), _, rfl,
        repList_store_cons repNegBucket_mono (x := { posCol := bk.posCol, placed := .cons n bk.placed })
          ⟨_, rfl, hpc, natL_store_cons hn (repNatList_mono ext1 hpv)⟩
          (repNegBucketList_mono (ext1.trans (Heap.Extends.snoc _ _)) hrest)⟩
    | Cons_other =>
      rename_i ld hsub ez hs1 epil hs2 hm1 hs3 ead hm2 hne rec hr hmB hh _
      obtain ⟨bk', rest', he, ⟨pv, hbkv, hpc, hpv⟩, hrest⟩ := negBucketL_cons hbk ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hbkv
      obtain ⟨rfl, rfl⟩ := hbkv
      rw [natV_glSub] at hsub; cases hsub
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez; rw [glIsZero_sub_eq_glEq] at hs1
      obtain rfl := bit_sub1_natV (glEq_le_one n bk.posCol) hs1
      obtain ⟨rfl, rfl⟩ := pair_in_list_refines zwo hpc hn hzw epil
      obtain rfl := bit_sub1_natV (pairInList_le_one zwo bk.posCol n) hs2
      obtain rfl := byte_mul_natV hm1
      obtain rfl := bit_sub1_natV (bit_mul_le_one (by have := glEq_le_one n bk.posCol; omega)
        (by have := pairInList_le_one zwo bk.posCol n; omega)) hs3
      rw [bit_or_eq (glEq_le_one n bk.posCol) (pairInList_le_one zwo bk.posCol n)] at hm2
      obtain ⟨ext1, rfl⟩ := all_disj_with_refines bk.placed hn hf hpv ead
      obtain rfl := byte_mul_natV hm2
      have hnot : ((n == bk.posCol || pairInList zwo bk.posCol n == 1) &&
          allDisjWith facts n bk.placed == 1) = false := by
        cases hc : ((n == bk.posCol || pairInList zwo bk.posCol n == 1) &&
            allDisjWith facts n bk.placed == 1)
        · rfl
        · exfalso; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
          have hor : (glEq n bk.posCol == 1 || pairInList zwo bk.posCol n == 1) = true := by
            simp only [Bool.or_eq_true, beq_iff_eq]
            exact hc.1.imp (glEq_canon_iff hn hpc).mpr id
          apply hne; rw [hor, hc.2]; rfl
      obtain ⟨ext2, bv2, et2, hbv2⟩ := ih hn (repBoolFacts_mono ext1 hf)
        (repFieldPairList_mono ext1 hzw) (repNegBucketList_mono ext1 hrest) rec
      obtain ⟨rfl, rfl⟩ := tuple2 et2
      subst hr hmB hh
      simp only [placeNegInBuckets, hnot, Bool.false_eq_true, ↓reduceIte]
      exact ⟨(ext1.trans ext2).trans (Heap.Extends.snoc _ _), _, rfl,
        repList_store_cons repNegBucket_mono ⟨_, rfl, hpc, repNatList_mono (ext1.trans ext2) hpv⟩ hbv2⟩

theorem matchAllNegs_le_one (facts : BoolFacts) (zwo : FieldPairList)
    (buckets : NegBucketList) (negs : NatList) : matchAllNegs facts zwo buckets negs ≤ 1 := by
  induction negs generalizing buckets with
  | nil => simp [matchAllNegs]
  | cons _ _ ih => unfold matchAllNegs; dsimp only; split <;> [exact ih _; omega]

theorem match_all_negs_refines (negs : NatList) : ∀ {facts : BoolFacts} {zwo : FieldPairList}
    {buckets : NegBucketList} {fv zwv bkv nv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepBoolFacts h facts fv → RepFieldPairList h zwo zwv →
    RepNegBucketList h buckets bkv → RepNatList h negs nv →
    ObsFn W "StarkVerifier::match_all_negs" [fv, zwv, bkv, nv] h r h' cs →
    Heap.Extends h h' ∧ r = natV (matchAllNegs facts zwo buckets negs) := by
  induction negs with
  | nil =>
    intro facts zwo buckets fv zwv bkv nv r h h' cs _ _ _ hnv ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::match_all_negs».obs ob with
    | Nil => rename_i _ hr hh _; subst hr hh; exact ⟨Heap.Extends.refl _, rfl⟩
    | Cons_n1 => rename_i ld _ _ _; obtain ⟨_, _, he, -⟩ := natL_cons hnv ld; cases he
    | Cons_other => rename_i ld _ _ _ _ _; obtain ⟨_, _, he, -⟩ := natL_cons hnv ld; cases he
  | cons n rest ih =>
    intro facts zwo buckets fv zwv bkv nv r h h' cs hf hzw hbk hnv ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::match_all_negs».obs ob with
    | Nil => rename_i ld _ _ _; cases natL_nil hnv ld
    | Cons_n1 =>
      rename_i ld epl rec _
      obtain ⟨n', rest', he, rfl, hnc, hrest⟩ := natL_cons hnv ld; cases he
      obtain ⟨ext1, bv2, et1, hbv2⟩ := place_neg_in_buckets_refines buckets hnc hf hzw hbk epl
      obtain ⟨eo1, rfl⟩ := tuple2 et1
      have hok1 : (placeNegInBuckets facts zwo buckets n).ok = 1 :=
        (bit_eq1 (placeNegInBuckets_ok_le _ _ _ _)).mp eo1.symm
      obtain ⟨ext2, hr⟩ := ih (repBoolFacts_mono ext1 hf) (repFieldPairList_mono ext1 hzw)
        hbv2 (repNatList_mono ext1 hrest) rec
      exact ⟨ext1.trans ext2, by simpa [matchAllNegs, hok1] using hr⟩
    | Cons_other =>
      rename_i ld epl hne hr hh _
      obtain ⟨n', rest', he, rfl, hnc, -⟩ := natL_cons hnv ld; cases he
      obtain ⟨ext1, bv2, et1, _⟩ := place_neg_in_buckets_refines buckets hnc hf hzw hbk epl
      obtain ⟨rfl, rfl⟩ := tuple2 et1
      have hne1 : (placeNegInBuckets facts zwo buckets n).ok ≠ 1 :=
        (bit_ne1 (placeNegInBuckets_ok_le _ _ _ _)).mp hne
      subst hr hh
      exact ⟨ext1, by simp [matchAllNegs, hne1, natV]⟩

theorem hasZwoAff_le_one (zaffs : ZwoAffList) (s c : Nat) (ts : AffTermList) :
    hasZwoAff zaffs s c ts ≤ 1 := by
  induction zaffs with
  | nil => simp [hasZwoAff]
  | cons _ _ ih => unfold hasZwoAff; split <;> [omega; exact ih]

theorem has_zwo_aff_refines (zaffs : ZwoAffList) : ∀ {s c : Nat} {ts : AffTermList}
    {zav tv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    Canon s → Canon c → RepZwoAffList h zaffs zav → RepAffTermList h ts tv →
    ObsFn W "StarkVerifier::has_zwo_aff" [zav, natV s, natV c, tv] h r h' cs →
    Heap.Extends h h' ∧ r = natV (hasZwoAff zaffs s c ts) := by
  induction zaffs with
  | nil =>
    intro s c ts zav tv r h h' cs _ _ hza _ ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::has_zwo_aff».obs ob with
    | Nil => rename_i _ hr hh _; subst hr hh; exact ⟨Heap.Extends.refl _, rfl⟩
    | Cons_n1 => rename_i ld _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := zwoAffL_cons hza ld; cases he
    | Cons_other => rename_i ld _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := zwoAffL_cons hza ld; cases he
  | cons za rest ih =>
    intro s c ts zav tv r h h' cs hs hc hza hts ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::has_zwo_aff».obs ob with
    | Nil => rename_i ld _ _ _; cases zwoAffL_nil hza ld
    | Cons_n1 =>
      rename_i ld hsub ez eeq hmul hr hh _
      obtain ⟨za', rest', he, ⟨ztv, hzav, hzs, hzc, hzt, -⟩, -⟩ := zwoAffL_cons hza ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hzav
      obtain ⟨rfl, rfl, rfl⟩ := hzav
      rw [natV_glSub] at hsub; cases hsub
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez; rw [glIsZero_sub_eq_glEq] at hmul
      obtain ⟨ext1, rfl⟩ := aff_eq_up_to_sign_refines hc hzc hts hzt eeq
      have hm := byte_mul_natV hmul
      have hm1 : glEq za.sCol s * affEqUpToSign c ts za.c za.ts = 1 :=
        (bit_eq1 (bit_mul_le_one (glEq_le_one _ _) (affEqUpToSign_le_one _ _ _ _))).mp hm.symm
      obtain ⟨h1, h2⟩ := bit_mul_eq_one (glEq_le_one _ _) hm1
      have h1' : za.sCol = s := (glEq_canon_iff hzs hs).mp h1
      subst hr hh
      exact ⟨ext1, by simp [hasZwoAff, h1', h2, natV]⟩
    | Cons_other =>
      rename_i ld hsub ez eeq hmul hne rec _
      obtain ⟨za', rest', he, ⟨ztv, hzav, hzs, hzc, hzt, -⟩, hrest⟩ := zwoAffL_cons hza ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hzav
      obtain ⟨rfl, rfl, rfl⟩ := hzav
      rw [natV_glSub] at hsub; cases hsub
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez; rw [glIsZero_sub_eq_glEq] at hmul
      obtain ⟨ext1, rfl⟩ := aff_eq_up_to_sign_refines hc hzc hts hzt eeq
      obtain rfl := byte_mul_natV hmul
      have hnot : (za.sCol == s && affEqUpToSign c ts za.c za.ts == 1) = false := by
        cases hcond : (za.sCol == s && affEqUpToSign c ts za.c za.ts == 1)
        · rfl
        · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          apply hne; rw [(glEq_canon_iff hzs hs).mpr hcond.1, hcond.2]; rfl
      obtain ⟨ext2, hr⟩ := ih hs hc (repZwoAffList_mono ext1 hrest) (repAffTermList_mono ext1 hts) rec
      exact ⟨ext1.trans ext2, by simpa [hasZwoAff, hnot] using hr⟩

/-! ## Top-level `aff_nonneg_ub_core`, `mbools` peeling, `aff_nonneg_ub`, and `node_nonneg_ub` -/

theorem affNonnegUbCore_inv (facts : BoolFacts) (c : Nat) (ts : AffTermList) :
    (affNonnegUbCore facts c ts).fst ≤ 1 ∧ (affNonnegUbCore facts c ts).snd ≤ 2 ^ 24 := by
  unfold affNonnegUbCore; dsimp only
  split
  · dsimp only
    refine ⟨fieldLeU24_le_one c, ?_⟩
    split
    · rename_i h; exact fieldLeU24_eq_one_iff.mp (by simpa using h)
    · omega
  · split
    · simp
    · rename_i hnot
      have hcU24 : c ≤ 2 ^ 24 := by
        have : fieldLeU24 c ≠ 0 := by
          intro h0; apply hnot; simp [h0]
        have := fieldLeU24_le_one c
        exact fieldLeU24_eq_one_iff.mp (by omega)
      have hcu := sumCliquesUb_inv (buildCliques facts (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).posTerms .nil) c hcU24
      split
      · simp
      · split
        · exact ⟨by simp, hcu.2⟩
        · split
          · simp
          · generalize (if glIsZero c == 1 then 0 else if natListLen (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).negCols ≤ c then 1 else allPairsDisjoint facts (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).negCols) = r1
            split
            · exact ⟨by simp, hcu.2⟩
            · generalize (if glIsZero c == 1 then match (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).posTerms with | .cons pt0 .nil => if glEq pt0.coeff 1 == 1 && hasZwoAff facts.zaffs pt0.col c (affDropZeros ts facts.zvars) == 1 && allPairsDisjoint facts (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).negCols == 1 then 1 else 0 | _ => 0 else 0) = r2
              split
              · simp
              · refine ⟨matchAllNegs_le_one _ _ _ _, ?_⟩
                split
                · exact hcu.2
                · simp

private theorem affNonnegUbCore_cons {facts : BoolFacts} {c : Nat} {ts : AffTermList}
    {t0 : AffTerm} {r0 : AffTermList} (hts1 : affDropZeros ts facts.zvars = .cons t0 r0) :
    affNonnegUbCore facts c ts =
      let ts1 := affDropZeros ts facts.zvars
      let p := partitionAffTerms ts1 facts.vbool
      if p.ok == 0 || fieldLeU24 c == 0 then { fst := 0, snd := 0 }
      else
        let cliques := buildCliques facts p.posTerms .nil
        let cu := sumCliquesUb cliques c
        if cu.fst == 0 then { fst := 0, snd := 0 }
        else
          match p.negCols with
          | .nil => { fst := 1, snd := cu.snd }
          | .cons _ _ =>
            if fieldLe64 c == 0 || p.posSmall == 0 then { fst := 0, snd := 0 }
            else
              let r1 :=
                if glIsZero c == 1 then 0
                else if natListLen p.negCols ≤ c then 1
                else allPairsDisjoint facts p.negCols
              if r1 == 1 then { fst := 1, snd := cu.snd }
              else
                let r2 :=
                  if glIsZero c == 1 then
                    match p.posTerms with
                    | .cons pt0 .nil =>
                      if glEq pt0.coeff 1 == 1 &&
                         hasZwoAff facts.zaffs pt0.col c ts1 == 1 &&
                         allPairsDisjoint facts p.negCols == 1 then 1 else 0
                    | _ => 0
                  else 0
                if r2 == 1 then { fst := 1, snd := 1 }
                else
                  let buckets := expandPosBuckets p.posTerms
                  let okM := matchAllNegs facts facts.zwo buckets p.negCols
                  { fst := okM, snd := if okM == 1 then cu.snd else 0 } := by
  unfold affNonnegUbCore; dsimp only; split
  · rename_i h; rw [hts1] at h; cases h
  · rfl

private theorem affNonnegUbCore_cons_negCons {facts : BoolFacts} {c : Nat} {ts : AffTermList}
    {t0 : AffTerm} {r0 : AffTermList} {n0 : Nat} {nr0 : NatList}
    (hts1 : affDropZeros ts facts.zvars = .cons t0 r0)
    (hok1 : (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).ok = 1)
    (hc1 : fieldLeU24 c = 1)
    (hcuNe0 : (sumCliquesUb (buildCliques facts (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).posTerms .nil) c).fst ≠ 0)
    (hneg : (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).negCols = .cons n0 nr0) :
    affNonnegUbCore facts c ts =
      let ts1 := affDropZeros ts facts.zvars
      let p := partitionAffTerms ts1 facts.vbool
      let cu := sumCliquesUb (buildCliques facts p.posTerms .nil) c
      if fieldLe64 c == 0 || p.posSmall == 0 then { fst := 0, snd := 0 }
      else
        let r1 :=
          if glIsZero c == 1 then 0
          else if natListLen p.negCols ≤ c then 1
          else allPairsDisjoint facts p.negCols
        if r1 == 1 then { fst := 1, snd := cu.snd }
        else
          let r2 :=
            if glIsZero c == 1 then
              match p.posTerms with
              | .cons pt0 .nil =>
                if glEq pt0.coeff 1 == 1 &&
                   hasZwoAff facts.zaffs pt0.col c ts1 == 1 &&
                   allPairsDisjoint facts p.negCols == 1 then 1 else 0
              | _ => 0
            else 0
          if r2 == 1 then { fst := 1, snd := 1 }
          else
            let buckets := expandPosBuckets p.posTerms
            let okM := matchAllNegs facts facts.zwo buckets p.negCols
            { fst := okM, snd := if okM == 1 then cu.snd else 0 } := by
  rw [affNonnegUbCore_cons hts1]; dsimp only
  simp only [hok1, hc1, hcuNe0, beq_iff_eq, Nat.one_ne_zero, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i h; rw [hneg] at h; cases h
  · rfl

/-- **`StarkVerifier::aff_nonneg_ub_core(facts, c, ts)`** refines `CompressWrapPure.affNonnegUbCore`. -/
theorem aff_nonneg_ub_core_refines {facts : BoolFacts} {c : Nat} {ts : AffTermList}
    {fv tv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hc : Canon c) (hlen : (affTermsL ts).length ≤ 128)
    (hf : RepBoolFacts h facts fv) (hts : RepAffTermList h ts tv)
    (ob : ObsFn W "StarkVerifier::aff_nonneg_ub_core" [fv, natV c, tv] h r h' cs) :
    Heap.Extends h h' ∧
      r = .tuple [natV (affNonnegUbCore facts c ts).fst, natV (affNonnegUbCore facts c ts).snd] := by
  obtain ⟨zv, vb, zw, dj, za, mb, hfv, hzv, hvb, hzw, hdj, hza, hmb⟩ := hf
  have hts1Len : (affTermsL (affDropZeros ts facts.zvars)).length ≤ 128 :=
    Nat.le_trans (affDropZeros_len_le ts facts.zvars) hlen
  have hpInv := partitionAffTerms_inv (affDropZeros ts facts.zvars) facts.vbool
  let r1Val : Nat :=
    if glIsZero c == 1 then 0
    else if natListLen (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).negCols ≤ c then 1
    else allPairsDisjoint facts (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).negCols
  have hr1Le : r1Val ≤ 1 := by
    dsimp only [r1Val]; split
    · omega
    · split
      · omega
      · exact allPairsDisjoint_le_one _ _
  let r2Val : Nat :=
    if glIsZero c == 1 then
      match (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).posTerms with
      | .cons pt0 .nil =>
        if glEq pt0.coeff 1 == 1 &&
           hasZwoAff facts.zaffs pt0.col c (affDropZeros ts facts.zvars) == 1 &&
           allPairsDisjoint facts (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).negCols == 1
        then 1 else 0
      | _ => 0
    else 0
  have hr2Le : r2Val ≤ 1 := by
    dsimp only [r2Val]; split
    · split
      · split <;> omega
      · omega
    · omega
  have hSeg1 : ∀ {a0 a1 a2 a3 a4 a5 a6 a7 m0 vres m1 cs1},
      MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_nonneg_ub_core».Seg_nzyjznon
        a0 a1 a2 a3 a4 a5 a6 a7 zv vb zw dj za mb fv (natV c) tv m0 vres m1 cs1 →
      c ≤ 64 → RepBoolFacts m0 facts fv →
      RepNatList m0 (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).negCols a5 →
      Heap.Extends m0 m1 ∧ vres = natV r1Val := by
    intro a0 a1 a2 a3 a4 a5 a6 a7 m0 vres m1 cs1 sg hc64 hf0 hneg0
    have hnegLen : (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).negCols.toL.length ≤ 8192 := by
      have := hpInv.2.2.2.2; omega
    cases sg with
    | n1 =>
      rename_i ez hr hh _
      obtain ⟨rfl, he1⟩ := fields_is_zero_natV ez
      have hz1 : glIsZero c = 1 := (bit_eq1 (glIsZero_le_one c)).mp he1.symm
      subst hr hh
      exact ⟨Heap.Extends.refl _, by simp [r1Val, hz1, natV]⟩
    | other_n1 =>
      rename_i ez hne elen hadd1 elt hr hh _
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez
      have hzNe : glIsZero c ≠ 1 := (bit_ne1 (glIsZero_le_one c)).mp hne
      rw [fieldLength_name'] at elen
      obtain ⟨rfl, rfl⟩ := listLength_obs _ hneg0 elen
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl] at hadd1
      obtain rfl := byte_add_natV hadd1
      obtain ⟨-, -, hltV, rfl⟩ := less_than_fields elt.erase
      have hlenC : Canon (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).negCols.toL.length :=
        canon_of_lt (by omega)
      have hc1C : Canon (c + 1) := canon_of_lt (by omega)
      have hlt : (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).negCols.toL.length < c + 1 := by
        have hv := flag_one hltV.symm
        rw [val_natCast hlenC, val_natCast hc1C] at hv; exact hv
      have hle : natListLen (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).negCols ≤ c := by
        rw [natListLen_eq_len]; omega
      subst hr hh
      exact ⟨Heap.Extends.refl _, by simp [r1Val, hzNe, hle, natV]⟩
    | other_other =>
      rename_i ez hne elen hadd1 elt hneLt eapd _
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez
      have hzNe : glIsZero c ≠ 1 := (bit_ne1 (glIsZero_le_one c)).mp hne
      rw [fieldLength_name'] at elen
      obtain ⟨rfl, rfl⟩ := listLength_obs _ hneg0 elen
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl] at hadd1
      obtain rfl := byte_add_natV hadd1
      obtain ⟨-, -, rfl, rfl⟩ := less_than_fields elt.erase
      have hlenC : Canon (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).negCols.toL.length :=
        canon_of_lt (by omega)
      have hc1C : Canon (c + 1) := canon_of_lt (by omega)
      have hgt : ¬ natListLen (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).negCols ≤ c := by
        intro hle; apply hneLt
        rw [val_natCast hlenC, val_natCast hc1C]
        have : (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).negCols.toL.length < c + 1 := by
          rw [natListLen_eq_len] at hle; omega
        simp [this]
      obtain ⟨ext, hr⟩ := all_pairs_disjoint_refines _ hf0 hneg0 eapd
      exact ⟨ext, by simpa [r1Val, hzNe, hgt] using hr⟩
  have hSeg2 : ∀ {vr1 a0 a1 a2 a3 a4 a5 a6 a7 m0 vres m1 cs1},
      MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_nonneg_ub_core».Seg_ugeejrwm
        vr1 a0 a1 a2 a3 a4 a5 a6 a7 zv vb zw dj za mb fv (natV c) tv m0 vres m1 cs1 →
      RepBoolFacts m0 facts fv → RepZwoAffList m0 facts.zaffs za →
      RepAffTermList m0 (affDropZeros ts facts.zvars) a7 →
      RepAffTermList m0 (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).posTerms a4 →
      RepNatList m0 (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).negCols a5 →
      Heap.Extends m0 m1 ∧ vres = natV r2Val := by
    intro vr1 a0 a1 a2 a3 a4 a5 a6 a7 m0 vres m1 cs1 sg hf0 hza0 hts10 hpos0 hneg0
    cases sg with
    | n1_Cons_Nil =>
      rename_i ez ld1 ld2 hsub1 ez1 ehza hm1 eapd hm2 _
      obtain ⟨rfl, he1⟩ := fields_is_zero_natV ez
      have hz1 : glIsZero c = 1 := (bit_eq1 (glIsZero_le_one c)).mp he1.symm
      obtain ⟨pt0, pr1, hposEq, ⟨hptv, hptc, -⟩, hpr1⟩ := affTermL_cons hpos0 ld1
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hptv
      obtain ⟨rfl, rfl⟩ := hptv
      obtain rfl := affTermL_nil hpr1 ld2
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at hsub1; cases hsub1
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez1; rw [glIsZero_sub_eq_glEq] at hm1
      obtain ⟨ext1, rfl⟩ := has_zwo_aff_refines facts.zaffs (canon16 hptc) hc hza0 hts10 ehza
      obtain rfl := byte_mul_natV hm1
      obtain ⟨ext2, rfl⟩ := all_pairs_disjoint_refines _ (repBoolFacts_mono ext1 hf0)
        (repNatList_mono ext1 hneg0) eapd
      obtain rfl := byte_mul_natV hm2
      refine ⟨ext1.trans ext2, ?_⟩
      dsimp only [r2Val]
      simp only [hz1, beq_self_eq_true, ↓reduceIte, hposEq]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glEq_le_one pt0.coeff 1) with e1 | e1 <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hasZwoAff_le_one facts.zaffs pt0.col c (affDropZeros ts facts.zvars)) with e2 | e2 <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (allPairsDisjoint_le_one facts (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).negCols) with e3 | e3 <;>
        simp [e1, e2, e3]
    | n1_Cons_other =>
      rename_i ez ld1 ld2 hneNil hr hh _
      obtain ⟨rfl, he1⟩ := fields_is_zero_natV ez
      have hz1 : glIsZero c = 1 := (bit_eq1 (glIsZero_le_one c)).mp he1.symm
      obtain ⟨pt0, pr1, hposEq, -, hpr1⟩ := affTermL_cons hpos0 ld1
      obtain ⟨t1, r2, hpr1Eq⟩ := affTermL_not_nil hpr1 ld2 (fun e => hneNil [] rfl e)
      subst hr hh
      exact ⟨Heap.Extends.refl _, by dsimp only [r2Val]; simp [hz1, hposEq, hpr1Eq, natV]⟩
    | n1_other =>
      rename_i ez ld1 hneCons hr hh _
      obtain ⟨rfl, he1⟩ := fields_is_zero_natV ez
      have hz1 : glIsZero c = 1 := (bit_eq1 (glIsZero_le_one c)).mp he1.symm
      have hnil := affTermL_not_cons' hpos0 ld1 hneCons
      subst hr hh
      exact ⟨Heap.Extends.refl _, by dsimp only [r2Val]; simp [hz1, hnil, natV]⟩
    | other =>
      rename_i ez hne hr hh _
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez
      have hzNe : glIsZero c ≠ 1 := (bit_ne1 (glIsZero_le_one c)).mp hne
      subst hr hh
      exact ⟨Heap.Extends.refl _, by dsimp only [r2Val]; simp [hzNe, natV]⟩
  cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_nonneg_ub_core».obs ob with
  | Nil =>
    rename_i hmk edz ld eu24 hr hmul hh _
    rw [hfv] at hmk
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hmk
    obtain ⟨ext1, hts1⟩ := aff_drop_zeros_refines ts hts hzv edz
    have hnil := affTermL_nil hts1 ld
    obtain ⟨rfl, rfl⟩ := field_le_u24_refines hc eu24
    obtain rfl := byte_mul_natV hmul
    subst hr hh
    refine ⟨ext1, ?_⟩
    unfold affNonnegUbCore; dsimp only; rw [hnil]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (fieldLeU24_le_one c) with e | e <;> simp [e, natV]
  | other_n0 =>
    rename_i hmk edz ld hneNil epart eu24 hmul0 hr hh _
    rw [hfv] at hmk
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hmk
    obtain ⟨ext1, hts1⟩ := aff_drop_zeros_refines ts hts hzv edz
    obtain ⟨t0, r0, hts1Eq⟩ := affTermL_not_nil hts1 ld (fun e => hneNil [] rfl e)
    obtain ⟨ext2, pv, nv, etP, -, -⟩ := partition_aff_terms_refines _ hts1 (repNatList_mono ext1 hvb) epart
    obtain ⟨rfl, rfl, rfl, rfl⟩ := tuple4 etP
    obtain ⟨rfl, rfl⟩ := field_le_u24_refines hc eu24
    have hm := byte_mul_natV hmul0
    have hm0 : (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).ok * fieldLeU24 c = 0 :=
      (bit_eq0 (bit_mul_le_one hpInv.1 (fieldLeU24_le_one c))).mp hm.symm
    have hor0 : ((partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).ok == 0 ||
        fieldLeU24 c == 0) = true := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hpInv.1 with e1 | e1 <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (fieldLeU24_le_one c) with e2 | e2 <;>
        simp [e1, e2] at hm0 ⊢
    subst hr hh
    refine ⟨ext1.trans ext2, ?_⟩
    rw [affNonnegUbCore_cons hts1Eq]; dsimp only
    simp [hor0, natV]
  | other_other_n0 =>
    rename_i hmk edz ld hneNil epart eu24 hmul hne0 hmNil ebc esc hr hh _
    rw [hfv] at hmk
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hmk
    obtain ⟨ext1, hts1⟩ := aff_drop_zeros_refines ts hts hzv edz
    obtain ⟨t0, r0, hts1Eq⟩ := affTermL_not_nil hts1 ld (fun e => hneNil [] rfl e)
    obtain ⟨ext2, pv, nv, etP, hpv, -⟩ := partition_aff_terms_refines _ hts1 (repNatList_mono ext1 hvb) epart
    obtain ⟨rfl, rfl, rfl, rfl⟩ := tuple4 etP
    obtain ⟨rfl, rfl⟩ := field_le_u24_refines hc eu24
    obtain rfl := byte_mul_natV hmul
    have hmul1 : (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).ok * fieldLeU24 c = 1 := by
      have hle := bit_mul_le_one hpInv.1 (fieldLeU24_le_one c)
      have hnz := (bit_ne0 hle).mp hne0; omega
    obtain ⟨hok1, hc1⟩ := bit_mul_eq_one hpInv.1 hmul1
    have hcU24 : c ≤ 2 ^ 24 := fieldLeU24_eq_one_iff.mp hc1
    subst hmNil
    have extPre := (ext1.trans ext2).trans (Heap.Extends.snoc _ (.construct «Lists::Node<StarkVerifier::Clique>» "Nil" []))
    obtain ⟨ext3, hcl⟩ := build_cliques_refines _ (cliques := .nil) hpInv.2.2.1
      (repBoolFacts_mono extPre ⟨zv, vb, zw, dj, za, mb, hfv, hzv, hvb, hzw, hdj, hza, hmb⟩)
      (repAffTermList_mono (Heap.Extends.snoc _ _) hpv) (repList_store_nil _) ebc
    obtain ⟨rfl, etS⟩ := sum_cliques_ub_refines _ hcU24 hcl esc
    obtain ⟨es0, rfl⟩ := tuple2 etS
    have hcuInv := sumCliquesUb_inv (buildCliques facts (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).posTerms .nil) c hcU24
    have hcu0 : (sumCliquesUb (buildCliques facts (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).posTerms .nil) c).fst = 0 :=
      (bit_eq0 hcuInv.1).mp es0.symm
    subst hr hh
    refine ⟨extPre.trans ext3, ?_⟩
    rw [affNonnegUbCore_cons hts1Eq]; dsimp only
    simp [hok1, hc1, hcu0, natV]
  | other_other_other_Nil =>
    rename_i hmk edz ld hneNil epart eu24 hmul hne0 hmNil ebc esc hcuNe ldN hr hh _
    rw [hfv] at hmk
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hmk
    obtain ⟨ext1, hts1⟩ := aff_drop_zeros_refines ts hts hzv edz
    obtain ⟨t0, r0, hts1Eq⟩ := affTermL_not_nil hts1 ld (fun e => hneNil [] rfl e)
    obtain ⟨ext2, pv, nv, etP, hpv, hnv⟩ := partition_aff_terms_refines _ hts1 (repNatList_mono ext1 hvb) epart
    obtain ⟨rfl, rfl, rfl, rfl⟩ := tuple4 etP
    obtain ⟨rfl, rfl⟩ := field_le_u24_refines hc eu24
    obtain rfl := byte_mul_natV hmul
    have hmul1 : (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).ok * fieldLeU24 c = 1 := by
      have hle := bit_mul_le_one hpInv.1 (fieldLeU24_le_one c)
      have hnz := (bit_ne0 hle).mp hne0; omega
    obtain ⟨hok1, hc1⟩ := bit_mul_eq_one hpInv.1 hmul1
    have hcU24 : c ≤ 2 ^ 24 := fieldLeU24_eq_one_iff.mp hc1
    subst hmNil
    have extPre := (ext1.trans ext2).trans (Heap.Extends.snoc _ (.construct «Lists::Node<StarkVerifier::Clique>» "Nil" []))
    obtain ⟨ext3, hcl⟩ := build_cliques_refines _ (cliques := .nil) hpInv.2.2.1
      (repBoolFacts_mono extPre ⟨zv, vb, zw, dj, za, mb, hfv, hzv, hvb, hzw, hdj, hza, hmb⟩)
      (repAffTermList_mono (Heap.Extends.snoc _ _) hpv) (repList_store_nil _) ebc
    obtain ⟨rfl, etS⟩ := sum_cliques_ub_refines _ hcU24 hcl esc
    obtain ⟨rfl, rfl⟩ := tuple2 etS
    have hcuInv := sumCliquesUb_inv (buildCliques facts (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).posTerms .nil) c hcU24
    have hcuNe0 : (sumCliquesUb (buildCliques facts (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).posTerms .nil) c).fst ≠ 0 :=
      (bit_ne0 hcuInv.1).mp hcuNe
    have hnegNil := natL_nil (repNatList_mono ((Heap.Extends.snoc _ _).trans ext3) hnv) ldN
    subst hr hh
    refine ⟨extPre.trans ext3, ?_⟩
    rw [affNonnegUbCore_cons hts1Eq]; dsimp only
    simp [hok1, hc1, hcuNe0, hnegNil, natV]
  | other_other_other_other_n0 =>
    rename_i hmk edz ld hneNil epart eu24 hmul hne0 hmNil ebc esc hcuNe ldN hneN e64 hmulSm hr hh _
    rw [hfv] at hmk
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hmk
    obtain ⟨ext1, hts1⟩ := aff_drop_zeros_refines ts hts hzv edz
    obtain ⟨t0, r0, hts1Eq⟩ := affTermL_not_nil hts1 ld (fun e => hneNil [] rfl e)
    obtain ⟨ext2, pv, nv, etP, hpv, hnv⟩ := partition_aff_terms_refines _ hts1 (repNatList_mono ext1 hvb) epart
    obtain ⟨rfl, rfl, rfl, rfl⟩ := tuple4 etP
    obtain ⟨rfl, rfl⟩ := field_le_u24_refines hc eu24
    obtain rfl := byte_mul_natV hmul
    have hmul1 : (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).ok * fieldLeU24 c = 1 := by
      have hle := bit_mul_le_one hpInv.1 (fieldLeU24_le_one c)
      have hnz := (bit_ne0 hle).mp hne0; omega
    obtain ⟨hok1, hc1⟩ := bit_mul_eq_one hpInv.1 hmul1
    have hcU24 : c ≤ 2 ^ 24 := fieldLeU24_eq_one_iff.mp hc1
    subst hmNil
    have extPre := (ext1.trans ext2).trans (Heap.Extends.snoc _ (.construct «Lists::Node<StarkVerifier::Clique>» "Nil" []))
    obtain ⟨ext3, hcl⟩ := build_cliques_refines _ (cliques := .nil) hpInv.2.2.1
      (repBoolFacts_mono extPre ⟨zv, vb, zw, dj, za, mb, hfv, hzv, hvb, hzw, hdj, hza, hmb⟩)
      (repAffTermList_mono (Heap.Extends.snoc _ _) hpv) (repList_store_nil _) ebc
    obtain ⟨rfl, etS⟩ := sum_cliques_ub_refines _ hcU24 hcl esc
    obtain ⟨rfl, rfl⟩ := tuple2 etS
    have hcuInv := sumCliquesUb_inv (buildCliques facts (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).posTerms .nil) c hcU24
    have hcuNe0 : (sumCliquesUb (buildCliques facts (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).posTerms .nil) c).fst ≠ 0 :=
      (bit_ne0 hcuInv.1).mp hcuNe
    obtain ⟨n0, nr0, hnegEq⟩ := natL_not_nil (repNatList_mono ((Heap.Extends.snoc _ _).trans ext3) hnv) ldN hneN
    obtain ⟨rfl, rfl⟩ := field_le_64_refines hc e64
    have hm := byte_mul_natV hmulSm
    have hm0 : fieldLe64 c * (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).posSmall = 0 :=
      (bit_eq0 (bit_mul_le_one (fieldLe64_le_one c) hpInv.2.1)).mp hm.symm
    have hor0 : (fieldLe64 c == 0 ||
        (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).posSmall == 0) = true := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (fieldLe64_le_one c) with e1 | e1 <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hpInv.2.1 with e2 | e2 <;>
        simp [e1, e2] at hm0 ⊢
    subst hr hh
    refine ⟨extPre.trans ext3, ?_⟩
    rw [affNonnegUbCore_cons_negCons hts1Eq hok1 hc1 hcuNe0 hnegEq]; dsimp only
    simp [hor0, natV]
  | other_other_other_other_other_n1 =>
    rename_i hmk edz ld hneNil epart eu24 hmul hne0 hmNil ebc esc hcuNe ldN hneN e64 hmulSm hsmNe seg1 hr hh _
    rw [hfv] at hmk
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hmk
    obtain ⟨ext1, hts1⟩ := aff_drop_zeros_refines ts hts hzv edz
    obtain ⟨t0, r0, hts1Eq⟩ := affTermL_not_nil hts1 ld (fun e => hneNil [] rfl e)
    obtain ⟨ext2, pv, nv, etP, hpv, hnv⟩ := partition_aff_terms_refines _ hts1 (repNatList_mono ext1 hvb) epart
    obtain ⟨rfl, rfl, rfl, rfl⟩ := tuple4 etP
    obtain ⟨rfl, rfl⟩ := field_le_u24_refines hc eu24
    obtain rfl := byte_mul_natV hmul
    have hmul1 : (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).ok * fieldLeU24 c = 1 := by
      have hle := bit_mul_le_one hpInv.1 (fieldLeU24_le_one c)
      have hnz := (bit_ne0 hle).mp hne0; omega
    obtain ⟨hok1, hc1⟩ := bit_mul_eq_one hpInv.1 hmul1
    have hcU24 : c ≤ 2 ^ 24 := fieldLeU24_eq_one_iff.mp hc1
    subst hmNil
    have extPre := (ext1.trans ext2).trans (Heap.Extends.snoc _ (.construct «Lists::Node<StarkVerifier::Clique>» "Nil" []))
    obtain ⟨ext3, hcl⟩ := build_cliques_refines _ (cliques := .nil) hpInv.2.2.1
      (repBoolFacts_mono extPre ⟨zv, vb, zw, dj, za, mb, hfv, hzv, hvb, hzw, hdj, hza, hmb⟩)
      (repAffTermList_mono (Heap.Extends.snoc _ _) hpv) (repList_store_nil _) ebc
    obtain ⟨rfl, etS⟩ := sum_cliques_ub_refines _ hcU24 hcl esc
    obtain ⟨rfl, rfl⟩ := tuple2 etS
    have hcuInv := sumCliquesUb_inv (buildCliques facts (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).posTerms .nil) c hcU24
    have hcuNe0 : (sumCliquesUb (buildCliques facts (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).posTerms .nil) c).fst ≠ 0 :=
      (bit_ne0 hcuInv.1).mp hcuNe
    obtain ⟨n0, nr0, hnegEq⟩ := natL_not_nil (repNatList_mono ((Heap.Extends.snoc _ _).trans ext3) hnv) ldN hneN
    obtain ⟨rfl, rfl⟩ := field_le_64_refines hc e64
    obtain rfl := byte_mul_natV hmulSm
    have hsm1 : fieldLe64 c * (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).posSmall = 1 := by
      have hle := bit_mul_le_one (fieldLe64_le_one c) hpInv.2.1
      have hnz := (bit_ne0 hle).mp hsmNe; omega
    obtain ⟨hc64_1, hps1⟩ := bit_mul_eq_one (fieldLe64_le_one c) hsm1
    have hc64 : c ≤ 64 := fieldLe64_eq_one_iff.mp hc64_1
    have extPre3 := extPre.trans ext3
    obtain ⟨ext4, hr1Eq⟩ := hSeg1 seg1 hc64
      (repBoolFacts_mono extPre3 ⟨zv, vb, zw, dj, za, mb, hfv, hzv, hvb, hzw, hdj, hza, hmb⟩)
      (repNatList_mono ((Heap.Extends.snoc _ _).trans ext3) hnv)
    have hr1_1 : r1Val = 1 := (bit_eq1 hr1Le).mp hr1Eq.symm
    subst hr hh
    refine ⟨extPre3.trans ext4, ?_⟩
    rw [affNonnegUbCore_cons_negCons hts1Eq hok1 hc1 hcuNe0 hnegEq]; dsimp only
    have hSmF : (fieldLe64 c == 0 || (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).posSmall == 0) = false := by
      simp [hc64_1, hps1]
    simp only [hSmF, Bool.false_eq_true, ↓reduceIte]
    have hr1t : ((if glIsZero c == 1 then 0 else if natListLen (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).negCols ≤ c then 1 else allPairsDisjoint facts (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).negCols) == 1) = true :=
      beq_iff_eq.mpr hr1_1
    rw [hr1t]; simp [natV]
  | other_other_other_other_other_other_n1 =>
    rename_i hmk edz ld hneNil epart eu24 hmul hne0 hmNil ebc esc hcuNe ldN hneN e64 hmulSm hsmNe
      seg1 hneR1 seg2 hr hh _
    rw [hfv] at hmk
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hmk
    obtain ⟨ext1, hts1⟩ := aff_drop_zeros_refines ts hts hzv edz
    obtain ⟨t0, r0, hts1Eq⟩ := affTermL_not_nil hts1 ld (fun e => hneNil [] rfl e)
    obtain ⟨ext2, pv, nv, etP, hpv, hnv⟩ := partition_aff_terms_refines _ hts1 (repNatList_mono ext1 hvb) epart
    obtain ⟨rfl, rfl, rfl, rfl⟩ := tuple4 etP
    obtain ⟨rfl, rfl⟩ := field_le_u24_refines hc eu24
    obtain rfl := byte_mul_natV hmul
    have hmul1 : (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).ok * fieldLeU24 c = 1 := by
      have hle := bit_mul_le_one hpInv.1 (fieldLeU24_le_one c)
      have hnz := (bit_ne0 hle).mp hne0; omega
    obtain ⟨hok1, hc1⟩ := bit_mul_eq_one hpInv.1 hmul1
    have hcU24 : c ≤ 2 ^ 24 := fieldLeU24_eq_one_iff.mp hc1
    subst hmNil
    have extPre := (ext1.trans ext2).trans (Heap.Extends.snoc _ (.construct «Lists::Node<StarkVerifier::Clique>» "Nil" []))
    obtain ⟨ext3, hcl⟩ := build_cliques_refines _ (cliques := .nil) hpInv.2.2.1
      (repBoolFacts_mono extPre ⟨zv, vb, zw, dj, za, mb, hfv, hzv, hvb, hzw, hdj, hza, hmb⟩)
      (repAffTermList_mono (Heap.Extends.snoc _ _) hpv) (repList_store_nil _) ebc
    obtain ⟨rfl, etS⟩ := sum_cliques_ub_refines _ hcU24 hcl esc
    obtain ⟨rfl, rfl⟩ := tuple2 etS
    have hcuInv := sumCliquesUb_inv (buildCliques facts (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).posTerms .nil) c hcU24
    have hcuNe0 : (sumCliquesUb (buildCliques facts (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).posTerms .nil) c).fst ≠ 0 :=
      (bit_ne0 hcuInv.1).mp hcuNe
    obtain ⟨n0, nr0, hnegEq⟩ := natL_not_nil (repNatList_mono ((Heap.Extends.snoc _ _).trans ext3) hnv) ldN hneN
    obtain ⟨rfl, rfl⟩ := field_le_64_refines hc e64
    obtain rfl := byte_mul_natV hmulSm
    have hsm1 : fieldLe64 c * (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).posSmall = 1 := by
      have hle := bit_mul_le_one (fieldLe64_le_one c) hpInv.2.1
      have hnz := (bit_ne0 hle).mp hsmNe; omega
    obtain ⟨hc64_1, hps1⟩ := bit_mul_eq_one (fieldLe64_le_one c) hsm1
    have hc64 : c ≤ 64 := fieldLe64_eq_one_iff.mp hc64_1
    have extPre3 := extPre.trans ext3
    obtain ⟨ext4, rfl⟩ := hSeg1 seg1 hc64
      (repBoolFacts_mono extPre3 ⟨zv, vb, zw, dj, za, mb, hfv, hzv, hvb, hzw, hdj, hza, hmb⟩)
      (repNatList_mono ((Heap.Extends.snoc _ _).trans ext3) hnv)
    have hr1Ne : r1Val ≠ 1 := (bit_ne1 hr1Le).mp hneR1
    have extPre4 := extPre3.trans ext4
    have extP4 := ((Heap.Extends.snoc _ _).trans ext3).trans ext4
    obtain ⟨ext5, hr2Eq⟩ := hSeg2 seg2
      (repBoolFacts_mono extPre4 ⟨zv, vb, zw, dj, za, mb, hfv, hzv, hvb, hzw, hdj, hza, hmb⟩)
      (repZwoAffList_mono extPre4 hza)
      (repAffTermList_mono (ext2.trans extP4) hts1)
      (repAffTermList_mono extP4 hpv)
      (repNatList_mono extP4 hnv)
    have hr2_1 : r2Val = 1 := (bit_eq1 hr2Le).mp hr2Eq.symm
    subst hr hh
    refine ⟨extPre4.trans ext5, ?_⟩
    rw [affNonnegUbCore_cons_negCons hts1Eq hok1 hc1 hcuNe0 hnegEq]; dsimp only
    have hSmF : (fieldLe64 c == 0 || (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).posSmall == 0) = false := by
      simp [hc64_1, hps1]
    simp only [hSmF, Bool.false_eq_true, ↓reduceIte]
    have hr1f : ((if glIsZero c == 1 then 0 else if natListLen (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).negCols ≤ c then 1 else allPairsDisjoint facts (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).negCols) == 1) = false :=
      beq_eq_false_iff_ne.mpr hr1Ne
    have hr2t : ((if glIsZero c == 1 then match (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).posTerms with | .cons pt0 .nil => if glEq pt0.coeff 1 == 1 && hasZwoAff facts.zaffs pt0.col c (affDropZeros ts facts.zvars) == 1 && allPairsDisjoint facts (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).negCols == 1 then 1 else 0 | _ => 0 else 0) == 1) = true :=
      beq_iff_eq.mpr hr2_1
    rw [hr1f, hr2t]; simp [natV]
  | other_other_other_other_other_other_other =>
    rename_i hmk edz ld hneNil epart eu24 hmul hne0 hmNil ebc esc hcuNe ldN hneN e64 hmulSm hsmNe
      seg1 hneR1 seg2 hneR2 eepb eman hr hmulOk hh _
    rw [hfv] at hmk
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hmk
    obtain ⟨ext1, hts1⟩ := aff_drop_zeros_refines ts hts hzv edz
    obtain ⟨t0, r0, hts1Eq⟩ := affTermL_not_nil hts1 ld (fun e => hneNil [] rfl e)
    obtain ⟨ext2, pv, nv, etP, hpv, hnv⟩ := partition_aff_terms_refines _ hts1 (repNatList_mono ext1 hvb) epart
    obtain ⟨rfl, rfl, rfl, rfl⟩ := tuple4 etP
    obtain ⟨rfl, rfl⟩ := field_le_u24_refines hc eu24
    obtain rfl := byte_mul_natV hmul
    have hmul1 : (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).ok * fieldLeU24 c = 1 := by
      have hle := bit_mul_le_one hpInv.1 (fieldLeU24_le_one c)
      have hnz := (bit_ne0 hle).mp hne0; omega
    obtain ⟨hok1, hc1⟩ := bit_mul_eq_one hpInv.1 hmul1
    have hcU24 : c ≤ 2 ^ 24 := fieldLeU24_eq_one_iff.mp hc1
    subst hmNil
    have extPre := (ext1.trans ext2).trans (Heap.Extends.snoc _ (.construct «Lists::Node<StarkVerifier::Clique>» "Nil" []))
    obtain ⟨ext3, hcl⟩ := build_cliques_refines _ (cliques := .nil) hpInv.2.2.1
      (repBoolFacts_mono extPre ⟨zv, vb, zw, dj, za, mb, hfv, hzv, hvb, hzw, hdj, hza, hmb⟩)
      (repAffTermList_mono (Heap.Extends.snoc _ _) hpv) (repList_store_nil _) ebc
    obtain ⟨rfl, etS⟩ := sum_cliques_ub_refines _ hcU24 hcl esc
    obtain ⟨rfl, rfl⟩ := tuple2 etS
    have hcuInv := sumCliquesUb_inv (buildCliques facts (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).posTerms .nil) c hcU24
    have hcuNe0 : (sumCliquesUb (buildCliques facts (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).posTerms .nil) c).fst ≠ 0 :=
      (bit_ne0 hcuInv.1).mp hcuNe
    obtain ⟨n0, nr0, hnegEq⟩ := natL_not_nil (repNatList_mono ((Heap.Extends.snoc _ _).trans ext3) hnv) ldN hneN
    obtain ⟨rfl, rfl⟩ := field_le_64_refines hc e64
    obtain rfl := byte_mul_natV hmulSm
    have hsm1 : fieldLe64 c * (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).posSmall = 1 := by
      have hle := bit_mul_le_one (fieldLe64_le_one c) hpInv.2.1
      have hnz := (bit_ne0 hle).mp hsmNe; omega
    obtain ⟨hc64_1, hps1⟩ := bit_mul_eq_one (fieldLe64_le_one c) hsm1
    have hc64 : c ≤ 64 := fieldLe64_eq_one_iff.mp hc64_1
    have extPre3 := extPre.trans ext3
    obtain ⟨ext4, rfl⟩ := hSeg1 seg1 hc64
      (repBoolFacts_mono extPre3 ⟨zv, vb, zw, dj, za, mb, hfv, hzv, hvb, hzw, hdj, hza, hmb⟩)
      (repNatList_mono ((Heap.Extends.snoc _ _).trans ext3) hnv)
    have hr1Ne : r1Val ≠ 1 := (bit_ne1 hr1Le).mp hneR1
    have extPre4 := extPre3.trans ext4
    have extP4 := ((Heap.Extends.snoc _ _).trans ext3).trans ext4
    obtain ⟨ext5, rfl⟩ := hSeg2 seg2
      (repBoolFacts_mono extPre4 ⟨zv, vb, zw, dj, za, mb, hfv, hzv, hvb, hzw, hdj, hza, hmb⟩)
      (repZwoAffList_mono extPre4 hza)
      (repAffTermList_mono (ext2.trans extP4) hts1)
      (repAffTermList_mono extP4 hpv)
      (repNatList_mono extP4 hnv)
    have hr2Ne : r2Val ≠ 1 := (bit_ne1 hr2Le).mp hneR2
    obtain ⟨ext6, hbk⟩ := expand_pos_buckets_refines _ (repAffTermList_mono (extP4.trans ext5) hpv) eepb
    have extPre6 := (extPre4.trans ext5).trans ext6
    obtain ⟨ext7, rfl⟩ := match_all_negs_refines _
      (repBoolFacts_mono extPre6 ⟨zv, vb, zw, dj, za, mb, hfv, hzv, hvb, hzw, hdj, hza, hmb⟩)
      (repFieldPairList_mono extPre6 hzw) hbk
      (repNatList_mono ((extP4.trans ext5).trans ext6) hnv) eman
    obtain rfl := byte_mul_natV hmulOk
    subst hr hh
    refine ⟨extPre6.trans ext7, ?_⟩
    set okM := matchAllNegs facts facts.zwo
      (expandPosBuckets (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).posTerms)
      (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).negCols
    have hokMLe : okM ≤ 1 := matchAllNegs_le_one _ _ _ _
    have hmulEq : okM * (sumCliquesUb (buildCliques facts (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).posTerms .nil) c).snd =
        if okM == 1 then (sumCliquesUb (buildCliques facts (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).posTerms .nil) c).snd else 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hokMLe with e | e <;> simp [e]
    rw [affNonnegUbCore_cons_negCons hts1Eq hok1 hc1 hcuNe0 hnegEq]; dsimp only
    have hSmF : (fieldLe64 c == 0 || (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).posSmall == 0) = false := by
      simp [hc64_1, hps1]
    simp only [hSmF, Bool.false_eq_true, ↓reduceIte]
    have hr1f : ((if glIsZero c == 1 then 0 else if natListLen (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).negCols ≤ c then 1 else allPairsDisjoint facts (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).negCols) == 1) = false :=
      beq_eq_false_iff_ne.mpr hr1Ne
    have hr2f : ((if glIsZero c == 1 then match (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).posTerms with | .cons pt0 .nil => if glEq pt0.coeff 1 == 1 && hasZwoAff facts.zaffs pt0.col c (affDropZeros ts facts.zvars) == 1 && allPairsDisjoint facts (partitionAffTerms (affDropZeros ts facts.zvars) facts.vbool).negCols == 1 then 1 else 0 | _ => 0 else 0) == 1) = false :=
      beq_eq_false_iff_ne.mpr hr2Ne
    rw [hr1f, hr2f]; simp [okM, hmulEq]

theorem scoreMboolPeel_inv : ∀ (n : Nat) (cur mb : AffTermList) (vbool : NatList)
    (negH unexpH exactH : Nat),
    affTermListLen cur + affTermListLen mb ≤ n →
    negH + affTermListLen mb ≤ 128 →
    unexpH + affTermListLen mb ≤ 128 →
    exactH + affTermListLen mb ≤ 128 →
    (scoreMboolPeel cur mb vbool negH unexpH exactH).fst ≤ 1 ∧
      (scoreMboolPeel cur mb vbool negH unexpH exactH).snd < 2 ^ 24
  | n, cur, mb, vbool, negH, unexpH, exactH, hn, hneg, hunexp, hexact => by
    unfold scoreMboolPeel
    cases mb with
    | nil =>
      dsimp only [affTermListLen] at hneg hunexp hexact ⊢
      split
      · simp
      · simp; omega
    | cons tm mbr =>
      cases n with
      | zero => simp [affTermListLen] at hn
      | succ n' =>
        simp only [affTermListLen] at hn hneg hunexp hexact
        cases cur with
        | nil =>
          dsimp only
          split
          · exact scoreMboolPeel_inv n' .nil mbr vbool negH unexpH exactH
              (by simp [affTermListLen]; omega) (by omega) (by omega) (by omega)
          · simp
        | cons tc curr =>
          dsimp only
          split
          · split
            · have hzLe := glIsZero_le_one (glAdd tc.coeff 1)
              have huLe : (if glIsZero tc.coeff == 0 && fieldLe64 tc.coeff == 1 && natInList vbool tm.col == 1 then 0 else 1) ≤ 1 := by
                split <;> omega
              exact scoreMboolPeel_inv n' curr mbr vbool
                (negH + glIsZero (glAdd tc.coeff 1))
                (unexpH + if glIsZero tc.coeff == 0 && fieldLe64 tc.coeff == 1 && natInList vbool tm.col == 1 then 0 else 1)
                (exactH + 1)
                (by simp [affTermListLen] at hn ⊢; omega) (by omega) (by omega) (by omega)
            · split
              · have huLe : (if glIsZero tc.coeff == 0 && fieldLe64 tc.coeff == 1 && natInList vbool tm.col == 1 then 0 else 1) ≤ 1 := by
                  split <;> omega
                exact scoreMboolPeel_inv n' curr mbr vbool negH
                  (unexpH + if glIsZero tc.coeff == 0 && fieldLe64 tc.coeff == 1 && natInList vbool tm.col == 1 then 0 else 1)
                  exactH
                  (by simp [affTermListLen] at hn ⊢; omega) (by omega) (by omega) (by omega)
              · split
                · exact scoreMboolPeel_inv n' curr mbr vbool negH unexpH exactH
                    (by simp [affTermListLen] at hn ⊢; omega) (by omega) (by omega) (by omega)
                · simp
          · split
            · exact scoreMboolPeel_inv n' curr (.cons tm mbr) vbool negH unexpH exactH
                (by simp [affTermListLen] at hn ⊢; omega)
                (by simp [affTermListLen]; omega) (by simp [affTermListLen]; omega) (by simp [affTermListLen]; omega)
            · split
              · exact scoreMboolPeel_inv n' (.cons tc curr) mbr vbool negH unexpH exactH
                  (by simp [affTermListLen] at hn ⊢; omega) (by omega) (by omega) (by omega)
              · simp

private theorem scoreMboolPeel_nil (cur : AffTermList) (vbool : NatList) (negH unexpH exactH : Nat) :
    scoreMboolPeel cur .nil vbool negH unexpH exactH =
      if unexpH == 0 then { fst := 0, snd := 0 }
      else { fst := 1, snd := negH * 65536 + unexpH * 256 + exactH } := by
  rw [scoreMboolPeel]

private theorem scoreMboolPeel_cons_nil (tm : AffTerm) (mbr : AffTermList) (vbool : NatList)
    (negH unexpH exactH : Nat) :
    scoreMboolPeel .nil (.cons tm mbr) vbool negH unexpH exactH =
      if glIsZero (glAdd tm.coeff 1) == 1 && natInList vbool tm.col == 1 then
        scoreMboolPeel .nil mbr vbool negH unexpH exactH
      else { fst := 0, snd := 0 } := by
  rw [scoreMboolPeel]

private theorem scoreMboolPeel_cons_cons (tc : AffTerm) (curr : AffTermList) (tm : AffTerm)
    (mbr : AffTermList) (vbool : NatList) (negH unexpH exactH : Nat) :
    scoreMboolPeel (.cons tc curr) (.cons tm mbr) vbool negH unexpH exactH =
      if tc.col == tm.col then
        let isVb := natInList vbool tm.col
        let isUnexp := if glIsZero tc.coeff == 0 && fieldLe64 tc.coeff == 1 && isVb == 1 then 0 else 1
        if glEq tc.coeff tm.coeff == 1 then
          let nh1 := negH + glIsZero (glAdd tc.coeff 1)
          scoreMboolPeel curr mbr vbool nh1 (unexpH + isUnexp) (exactH + 1)
        else if glIsZero tm.coeff == 0 && fieldLe64 tm.coeff == 1 && fieldLe128 tc.coeff == 1 &&
            tm.coeff < tc.coeff then
          scoreMboolPeel curr mbr vbool negH (unexpH + isUnexp) exactH
        else if glIsZero (glAdd tm.coeff 1) == 1 && fieldLe64 (glAdd tc.coeff 1) == 1 &&
            isVb == 1 then
          scoreMboolPeel curr mbr vbool negH unexpH exactH
        else { fst := 0, snd := 0 }
      else if tc.col < tm.col then
        scoreMboolPeel curr (.cons tm mbr) vbool negH unexpH exactH
      else if glIsZero (glAdd tm.coeff 1) == 1 && natInList vbool tm.col == 1 then
        scoreMboolPeel (.cons tc curr) mbr vbool negH unexpH exactH
      else { fst := 0, snd := 0 } := by
  rw [scoreMboolPeel]

private theorem score_isUnexp_eq {a b c : Nat} (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) :
    1 - (1 - a) * b * c = if a == 0 && b == 1 && c == 1 then 0 else 1 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with rfl | rfl <;> rfl

private theorem score_mbool_peel_seg_refines {tc tm : AffTerm}
    {a0 a1 a4 a5 a8 a9 curv mbv vbv vneg vunexp vexact vres : SourceValue F}
    {m0 m1 : Heap F} {cs1 : List (Call F)}
    (sg : MultiStarkSource.Aggregate.Obs.«StarkVerifier::score_mbool_peel».Seg_wgzimpjg
      a0 a1 (natV tc.col) (natV tc.coeff) a4 a5 (natV tm.col) (natV tm.coeff) a8 a9
      curv mbv vbv vneg vunexp vexact m0 vres m1 cs1)
    (hcc : Canon tc.coeff) (hcm : Canon tm.coeff) :
    m1 = m0 ∧ vres = natV (if glIsZero tm.coeff == 0 && fieldLe64 tm.coeff == 1 &&
        fieldLe128 tc.coeff == 1 && tm.coeff < tc.coeff then 1 else 0) := by
  cases sg with
  | n1 =>
    rename_i ez hsub e64 hmul1 e128 hmul2 elt _
    obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez
    obtain rfl := bit_sub1_natV (glIsZero_le_one tm.coeff) hsub
    obtain ⟨rfl, rfl⟩ := field_le_64_refines hcm e64
    obtain rfl := byte_mul_natV hmul1
    obtain ⟨rfl, rfl⟩ := field_le_128_refines hcc e128
    have hm := byte_mul_natV hmul2
    have hle1 : (1 - glIsZero tm.coeff) * fieldLe64 tm.coeff ≤ 1 :=
      bit_mul_le_one (by have := glIsZero_le_one tm.coeff; omega) (fieldLe64_le_one tm.coeff)
    have hm1 : (1 - glIsZero tm.coeff) * fieldLe64 tm.coeff * fieldLe128 tc.coeff = 1 :=
      (bit_eq1 (bit_mul_le_one hle1 (fieldLe128_le_one tc.coeff))).mp hm.symm
    obtain ⟨h12, hcc128⟩ := bit_mul_eq_one hle1 hm1
    obtain ⟨hcmNz', hcm64⟩ := bit_mul_eq_one (by have := glIsZero_le_one tm.coeff; omega) h12
    have hcmNz : glIsZero tm.coeff = 0 := by have := glIsZero_le_one tm.coeff; omega
    obtain ⟨-, -, rfl, rfl⟩ := less_than_fields elt.erase
    refine ⟨rfl, ?_⟩
    rw [val_natCast hcm, val_natCast hcc]
    simp only [hcmNz, hcm64, hcc128, beq_self_eq_true, Bool.true_and]
    by_cases hlt : tm.coeff < tc.coeff <;> simp [hlt, natV]
  | other =>
    rename_i ez hsub e64 hmul1 e128 hmul2 hne hr hh _
    obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez
    obtain rfl := bit_sub1_natV (glIsZero_le_one tm.coeff) hsub
    obtain ⟨rfl, rfl⟩ := field_le_64_refines hcm e64
    obtain rfl := byte_mul_natV hmul1
    obtain ⟨rfl, rfl⟩ := field_le_128_refines hcc e128
    obtain rfl := byte_mul_natV hmul2
    have hle1 : (1 - glIsZero tm.coeff) * fieldLe64 tm.coeff ≤ 1 :=
      bit_mul_le_one (by have := glIsZero_le_one tm.coeff; omega) (fieldLe64_le_one tm.coeff)
    have hne1 : (1 - glIsZero tm.coeff) * fieldLe64 tm.coeff * fieldLe128 tc.coeff ≠ 1 :=
      (bit_ne1 (bit_mul_le_one hle1 (fieldLe128_le_one tc.coeff))).mp hne
    have hfalse : (glIsZero tm.coeff == 0 && fieldLe64 tm.coeff == 1 &&
        fieldLe128 tc.coeff == 1 && decide (tm.coeff < tc.coeff)) = false := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glIsZero_le_one tm.coeff) with e1 | e1 <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (fieldLe64_le_one tm.coeff) with e2 | e2 <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (fieldLe128_le_one tc.coeff) with e3 | e3 <;>
        simp [e1, e2, e3] at hne1 ⊢
    subst hr hh
    exact ⟨rfl, by simp [hfalse, natV]⟩

set_option maxHeartbeats 800000 in
/-- **`StarkVerifier::score_mbool_peel(cur, mb, vbool, neg_h, unexp_h, exact_h)`** refines
`CompressWrapPure.scoreMboolPeel`. -/
theorem score_mbool_peel_refines : ∀ (n : Nat) (cur mb : AffTermList) {vbool : NatList}
    {negH unexpH exactH : Nat} {curv mbv vbv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)},
    affTermListLen cur + affTermListLen mb ≤ n →
    negH + affTermListLen mb ≤ 128 →
    unexpH + affTermListLen mb ≤ 128 →
    exactH + affTermListLen mb ≤ 128 →
    RepAffTermList h cur curv → RepAffTermList h mb mbv → RepNatList h vbool vbv →
    ObsFn W "StarkVerifier::score_mbool_peel"
      [curv, mbv, vbv, natV negH, natV unexpH, natV exactH] h r h' cs →
    h' = h ∧
      r = .tuple [natV (scoreMboolPeel cur mb vbool negH unexpH exactH).fst,
        natV (scoreMboolPeel cur mb vbool negH unexpH exactH).snd]
  | n, cur, mb, vbool, negH, unexpH, exactH, curv, mbv, vbv, r, h, h', cs,
    hn, hneg, hunexp, hexact, hcur, hmb, hvb, ob => by
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::score_mbool_peel».obs ob with
    | Nil =>
      rename_i ld ez hsub1 hr hmul1 hmul2 hadd1 hadd2 hmulOk hh _
      cases affTermL_nil hmb ld
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez
      obtain rfl := bit_sub1_natV (glIsZero_le_one unexpH) hsub1
      rw [show (Value.field 65536 : SourceValue F) = natV 65536 by rfl] at hmul1
      rw [show (Value.field 256 : SourceValue F) = natV 256 by rfl] at hmul2
      obtain rfl := byte_mul_natV hmul1
      obtain rfl := byte_mul_natV hmul2
      obtain rfl := byte_add_natV hadd1
      obtain rfl := byte_add_natV hadd2
      obtain rfl := byte_mul_natV hmulOk
      subst hr hh
      refine ⟨rfl, ?_⟩
      rw [scoreMboolPeel_nil]
      have huLt : unexpH < p := by rw [p_eq]; simp [affTermListLen] at hunexp; omega
      by_cases hu0 : unexpH = 0
      · have hz : glIsZero unexpH = 1 := by simp [glIsZero, hu0]
        rw [hz]; simp [hu0, natV]
      · have hz : glIsZero unexpH = 0 := by
          unfold glIsZero; rw [glPrime_eq_p, Nat.mod_eq_of_lt huLt]; simp [hu0]
        rw [hz]; simp [hu0, natV]
    | Cons_Nil_n1 =>
      rename_i ldm ldc hadd1 ez ein hmul rec _
      obtain ⟨tm, mbr, rfl, ⟨htmv, htmcol, htmc⟩, hmbr⟩ := affTermL_cons hmb ldm
      cases affTermL_nil hcur ldc
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at htmv
      obtain ⟨rfl, rfl⟩ := htmv
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glAdd] at hadd1; cases hadd1
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez
      obtain ⟨rfl, rfl⟩ := field_in_list_refines vbool (canon16 htmcol) hvb ein
      have hm := byte_mul_natV hmul
      have hm1 : glIsZero (glAdd tm.coeff 1) * natInList vbool tm.col = 1 :=
        (bit_eq1 (bit_mul_le_one (glIsZero_le_one _) (natInList_le_one _ _))).mp hm.symm
      obtain ⟨h1, h2⟩ := bit_mul_eq_one (glIsZero_le_one _) hm1
      cases n with
      | zero => simp [affTermListLen] at hn
      | succ n' =>
        obtain ⟨rfl, hr⟩ := score_mbool_peel_refines n' .nil mbr
          (by simp [affTermListLen] at hn ⊢; omega)
          (by simp [affTermListLen] at hneg ⊢; omega)
          (by simp [affTermListLen] at hunexp ⊢; omega)
          (by simp [affTermListLen] at hexact ⊢; omega)
          hcur hmbr hvb rec
        refine ⟨rfl, ?_⟩
        rw [scoreMboolPeel_cons_nil]
        simpa [h1, h2] using hr
    | Cons_Nil_other =>
      rename_i ldm ldc hadd1 ez ein hmul hne hr hh _
      obtain ⟨tm, mbr, rfl, ⟨htmv, htmcol, htmc⟩, hmbr⟩ := affTermL_cons hmb ldm
      cases affTermL_nil hcur ldc
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at htmv
      obtain ⟨rfl, rfl⟩ := htmv
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glAdd] at hadd1; cases hadd1
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez
      obtain ⟨rfl, rfl⟩ := field_in_list_refines vbool (canon16 htmcol) hvb ein
      obtain rfl := byte_mul_natV hmul
      have hne1 : glIsZero (glAdd tm.coeff 1) * natInList vbool tm.col ≠ 1 :=
        (bit_ne1 (bit_mul_le_one (glIsZero_le_one _) (natInList_le_one _ _))).mp hne
      have hfalse : (glIsZero (glAdd tm.coeff 1) == 1 && natInList vbool tm.col == 1) = false := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glIsZero_le_one (glAdd tm.coeff 1)) with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (natInList_le_one vbool tm.col) with e2 | e2 <;>
          simp [e1, e2] at hne1 ⊢
      subst hr hh
      refine ⟨rfl, ?_⟩
      rw [scoreMboolPeel_cons_nil]
      simp [hfalse, natV]
    | Cons_Cons_n1_n1 =>
      rename_i ldm ldc hsubK ezK ein ezC hsubZ e64 hmul1 hmul2 hsubU hsubC ezCeq haddC1 ezC1
        haddN haddU haddE rec _
      obtain ⟨tm, mbr, rfl, ⟨htmv, htmcol, htmc⟩, hmbr⟩ := affTermL_cons hmb ldm
      obtain ⟨tc, curr, rfl, ⟨htcv, htccol, htcc⟩, hcurr⟩ := affTermL_cons hcur ldc
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at htmv htcv
      obtain ⟨rfl, rfl⟩ := htmv; obtain ⟨rfl, rfl⟩ := htcv
      rw [natV_glSub] at hsubK; cases hsubK
      obtain ⟨rfl, heK⟩ := fields_is_zero_natV ezK
      rw [glIsZero_sub_eq_glEq] at heK
      have hcolEq : tc.col = tm.col :=
        (glEq_canon_iff (canon16 htccol) (canon16 htmcol)).mp ((bit_eq1 (glEq_le_one _ _)).mp heK.symm)
      obtain ⟨rfl, rfl⟩ := field_in_list_refines vbool (canon16 htmcol) hvb ein
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezC
      obtain rfl := bit_sub1_natV (glIsZero_le_one tc.coeff) hsubZ
      obtain ⟨rfl, rfl⟩ := field_le_64_refines htcc e64
      obtain rfl := byte_mul_natV hmul1
      obtain rfl := byte_mul_natV hmul2
      have hmulLe : (1 - glIsZero tc.coeff) * fieldLe64 tc.coeff * natInList vbool tm.col ≤ 1 :=
        bit_mul_le_one (bit_mul_le_one (by have := glIsZero_le_one tc.coeff; omega) (fieldLe64_le_one tc.coeff))
          (natInList_le_one _ _)
      obtain rfl := bit_sub1_natV hmulLe hsubU
      have hUnexpEq := score_isUnexp_eq (glIsZero_le_one tc.coeff) (fieldLe64_le_one tc.coeff)
        (natInList_le_one vbool tm.col)
      rw [natV_glSub] at hsubC; cases hsubC
      obtain ⟨rfl, heC⟩ := fields_is_zero_natV ezCeq
      rw [glIsZero_sub_eq_glEq] at heC
      have hcoeffEq : glEq tc.coeff tm.coeff = 1 := (bit_eq1 (glEq_le_one _ _)).mp heC.symm
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glAdd] at haddC1; cases haddC1
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezC1
      obtain rfl := byte_add_natV haddN
      obtain rfl := byte_add_natV haddU
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl] at haddE
      obtain rfl := byte_add_natV haddE
      cases n with
      | zero => simp [affTermListLen] at hn
      | succ n' =>
        have hz1Le := glIsZero_le_one (glAdd tc.coeff 1)
        obtain ⟨rfl, hr⟩ := score_mbool_peel_refines n' curr mbr
          (by simp [affTermListLen] at hn ⊢; omega)
          (by simp [affTermListLen] at hneg ⊢; omega)
          (by simp [affTermListLen] at hunexp ⊢; omega)
          (by simp [affTermListLen] at hexact ⊢; omega)
          hcurr hmbr hvb rec
        refine ⟨rfl, ?_⟩
        rw [scoreMboolPeel_cons_cons]; dsimp only
        rw [hUnexpEq] at hr
        simpa [hcolEq, hcoeffEq] using hr
    | Cons_Cons_n1_other_n1 =>
      rename_i ldm ldc hsubK ezK ein ezC hsubZ e64 hmul1 hmul2 hsubU hsubC ezCeq hneCeq seg haddU rec _
      obtain ⟨tm, mbr, rfl, ⟨htmv, htmcol, htmc⟩, hmbr⟩ := affTermL_cons hmb ldm
      obtain ⟨tc, curr, rfl, ⟨htcv, htccol, htcc⟩, hcurr⟩ := affTermL_cons hcur ldc
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at htmv htcv
      obtain ⟨rfl, rfl⟩ := htmv; obtain ⟨rfl, rfl⟩ := htcv
      rw [natV_glSub] at hsubK; cases hsubK
      obtain ⟨rfl, heK⟩ := fields_is_zero_natV ezK
      rw [glIsZero_sub_eq_glEq] at heK
      have hcolEq : tc.col = tm.col :=
        (glEq_canon_iff (canon16 htccol) (canon16 htmcol)).mp ((bit_eq1 (glEq_le_one _ _)).mp heK.symm)
      obtain ⟨rfl, rfl⟩ := field_in_list_refines vbool (canon16 htmcol) hvb ein
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezC
      obtain rfl := bit_sub1_natV (glIsZero_le_one tc.coeff) hsubZ
      obtain ⟨rfl, rfl⟩ := field_le_64_refines htcc e64
      obtain rfl := byte_mul_natV hmul1
      obtain rfl := byte_mul_natV hmul2
      have hmulLe : (1 - glIsZero tc.coeff) * fieldLe64 tc.coeff * natInList vbool tm.col ≤ 1 :=
        bit_mul_le_one (bit_mul_le_one (by have := glIsZero_le_one tc.coeff; omega) (fieldLe64_le_one tc.coeff))
          (natInList_le_one _ _)
      obtain rfl := bit_sub1_natV hmulLe hsubU
      have hUnexpEq := score_isUnexp_eq (glIsZero_le_one tc.coeff) (fieldLe64_le_one tc.coeff)
        (natInList_le_one vbool tm.col)
      rw [natV_glSub] at hsubC; cases hsubC
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezCeq
      rw [glIsZero_sub_eq_glEq] at hneCeq
      have hcoeffNe : glEq tc.coeff tm.coeff ≠ 1 := (bit_ne1 (glEq_le_one _ _)).mp hneCeq
      obtain ⟨rfl, hseg1⟩ := score_mbool_peel_seg_refines seg htcc htmc
      have hPos1 : (if glIsZero tm.coeff == 0 && fieldLe64 tm.coeff == 1 &&
          fieldLe128 tc.coeff == 1 && tm.coeff < tc.coeff then 1 else 0) = 1 :=
        (bit_eq1 (by split <;> omega)).mp hseg1.symm
      have hPosCond : (glIsZero tm.coeff == 0 && fieldLe64 tm.coeff == 1 &&
          fieldLe128 tc.coeff == 1 && decide (tm.coeff < tc.coeff)) = true := by
        cases h : (glIsZero tm.coeff == 0 && fieldLe64 tm.coeff == 1 &&
            fieldLe128 tc.coeff == 1 && decide (tm.coeff < tc.coeff))
        · simp [h] at hPos1
        · rfl
      obtain rfl := byte_add_natV haddU
      cases n with
      | zero => simp [affTermListLen] at hn
      | succ n' =>
        obtain ⟨rfl, hr⟩ := score_mbool_peel_refines n' curr mbr
          (by simp [affTermListLen] at hn ⊢; omega)
          (by simp [affTermListLen] at hneg ⊢; omega)
          (by simp [affTermListLen] at hunexp ⊢; omega)
          (by simp [affTermListLen] at hexact ⊢; omega)
          hcurr hmbr hvb rec
        refine ⟨rfl, ?_⟩
        rw [scoreMboolPeel_cons_cons]; dsimp only
        rw [hUnexpEq] at hr
        simp only [hcolEq, beq_self_eq_true, ↓reduceIte, hcoeffNe, beq_iff_eq]
        simpa [hPosCond] using hr
    | Cons_Cons_n1_other_other_n1 =>
      rename_i ldm ldc hsubK ezK ein ezC hsubZ e64 hmul1 hmul2 hsubU hsubC ezCeq hneCeq seg hnePos
        haddM1 ezM1 haddC1 e64C1 hmulB1 hmulB2 rec _
      obtain ⟨tm, mbr, rfl, ⟨htmv, htmcol, htmc⟩, hmbr⟩ := affTermL_cons hmb ldm
      obtain ⟨tc, curr, rfl, ⟨htcv, htccol, htcc⟩, hcurr⟩ := affTermL_cons hcur ldc
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at htmv htcv
      obtain ⟨rfl, rfl⟩ := htmv; obtain ⟨rfl, rfl⟩ := htcv
      rw [natV_glSub] at hsubK; cases hsubK
      obtain ⟨rfl, heK⟩ := fields_is_zero_natV ezK
      rw [glIsZero_sub_eq_glEq] at heK
      have hcolEq : tc.col = tm.col :=
        (glEq_canon_iff (canon16 htccol) (canon16 htmcol)).mp ((bit_eq1 (glEq_le_one _ _)).mp heK.symm)
      obtain ⟨rfl, rfl⟩ := field_in_list_refines vbool (canon16 htmcol) hvb ein
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezC
      obtain rfl := bit_sub1_natV (glIsZero_le_one tc.coeff) hsubZ
      obtain ⟨rfl, rfl⟩ := field_le_64_refines htcc e64
      obtain rfl := byte_mul_natV hmul1
      obtain rfl := byte_mul_natV hmul2
      have hmulLe : (1 - glIsZero tc.coeff) * fieldLe64 tc.coeff * natInList vbool tm.col ≤ 1 :=
        bit_mul_le_one (bit_mul_le_one (by have := glIsZero_le_one tc.coeff; omega) (fieldLe64_le_one tc.coeff))
          (natInList_le_one _ _)
      obtain rfl := bit_sub1_natV hmulLe hsubU
      rw [natV_glSub] at hsubC; cases hsubC
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezCeq
      rw [glIsZero_sub_eq_glEq] at hneCeq
      have hcoeffNe : glEq tc.coeff tm.coeff ≠ 1 := (bit_ne1 (glEq_le_one _ _)).mp hneCeq
      obtain ⟨rfl, rfl⟩ := score_mbool_peel_seg_refines seg htcc htmc
      have hPosNe : (if glIsZero tm.coeff == 0 && fieldLe64 tm.coeff == 1 &&
          fieldLe128 tc.coeff == 1 && tm.coeff < tc.coeff then 1 else 0) ≠ 1 :=
        (bit_ne1 (by split <;> omega)).mp hnePos
      have hPosFalse : (glIsZero tm.coeff == 0 && fieldLe64 tm.coeff == 1 &&
          fieldLe128 tc.coeff == 1 && decide (tm.coeff < tc.coeff)) = false := by
        cases h : (glIsZero tm.coeff == 0 && fieldLe64 tm.coeff == 1 &&
            fieldLe128 tc.coeff == 1 && decide (tm.coeff < tc.coeff))
        · rfl
        · exfalso; apply hPosNe; simp [h]
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glAdd] at haddM1; cases haddM1
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezM1
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glAdd] at haddC1; cases haddC1
      obtain ⟨rfl, rfl⟩ := field_le_64_refines (glAdd_canon tc.coeff 1) e64C1
      obtain rfl := byte_mul_natV hmulB1
      have hbm := byte_mul_natV hmulB2
      have hble1 := bit_mul_le_one (glIsZero_le_one (glAdd tm.coeff 1)) (fieldLe64_le_one (glAdd tc.coeff 1))
      have hbm1 : glIsZero (glAdd tm.coeff 1) * fieldLe64 (glAdd tc.coeff 1) * natInList vbool tm.col = 1 :=
        (bit_eq1 (bit_mul_le_one hble1 (natInList_le_one _ _))).mp hbm.symm
      obtain ⟨hb12, hvb1⟩ := bit_mul_eq_one hble1 hbm1
      obtain ⟨hm1, hc1⟩ := bit_mul_eq_one (glIsZero_le_one _) hb12
      cases n with
      | zero => simp [affTermListLen] at hn
      | succ n' =>
        obtain ⟨rfl, hr⟩ := score_mbool_peel_refines n' curr mbr
          (by simp [affTermListLen] at hn ⊢; omega)
          (by simp [affTermListLen] at hneg ⊢; omega)
          (by simp [affTermListLen] at hunexp ⊢; omega)
          (by simp [affTermListLen] at hexact ⊢; omega)
          hcurr hmbr hvb rec
        refine ⟨rfl, ?_⟩
        rw [scoreMboolPeel_cons_cons]; dsimp only
        simp only [hcolEq, beq_self_eq_true, ↓reduceIte, hcoeffNe, beq_iff_eq]
        simp only [hPosFalse, Bool.false_eq_true, ↓reduceIte, hm1, hc1, hvb1, Bool.and_self]
        exact hr
    | Cons_Cons_n1_other_other_other =>
      rename_i ldm ldc hsubK ezK ein ezC hsubZ e64 hmul1 hmul2 hsubU hsubC ezCeq hneCeq seg hnePos
        haddM1 ezM1 haddC1 e64C1 hmulB1 hmulB2 hneBump hr hh _
      obtain ⟨tm, mbr, rfl, ⟨htmv, htmcol, htmc⟩, hmbr⟩ := affTermL_cons hmb ldm
      obtain ⟨tc, curr, rfl, ⟨htcv, htccol, htcc⟩, hcurr⟩ := affTermL_cons hcur ldc
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at htmv htcv
      obtain ⟨rfl, rfl⟩ := htmv; obtain ⟨rfl, rfl⟩ := htcv
      rw [natV_glSub] at hsubK; cases hsubK
      obtain ⟨rfl, heK⟩ := fields_is_zero_natV ezK
      rw [glIsZero_sub_eq_glEq] at heK
      have hcolEq : tc.col = tm.col :=
        (glEq_canon_iff (canon16 htccol) (canon16 htmcol)).mp ((bit_eq1 (glEq_le_one _ _)).mp heK.symm)
      obtain ⟨rfl, rfl⟩ := field_in_list_refines vbool (canon16 htmcol) hvb ein
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezC
      obtain rfl := bit_sub1_natV (glIsZero_le_one tc.coeff) hsubZ
      obtain ⟨rfl, rfl⟩ := field_le_64_refines htcc e64
      obtain rfl := byte_mul_natV hmul1
      obtain rfl := byte_mul_natV hmul2
      have hmulLe : (1 - glIsZero tc.coeff) * fieldLe64 tc.coeff * natInList vbool tm.col ≤ 1 :=
        bit_mul_le_one (bit_mul_le_one (by have := glIsZero_le_one tc.coeff; omega) (fieldLe64_le_one tc.coeff))
          (natInList_le_one _ _)
      obtain rfl := bit_sub1_natV hmulLe hsubU
      rw [natV_glSub] at hsubC; cases hsubC
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezCeq
      rw [glIsZero_sub_eq_glEq] at hneCeq
      have hcoeffNe : glEq tc.coeff tm.coeff ≠ 1 := (bit_ne1 (glEq_le_one _ _)).mp hneCeq
      obtain ⟨rfl, rfl⟩ := score_mbool_peel_seg_refines seg htcc htmc
      have hPosNe : (if glIsZero tm.coeff == 0 && fieldLe64 tm.coeff == 1 &&
          fieldLe128 tc.coeff == 1 && tm.coeff < tc.coeff then 1 else 0) ≠ 1 :=
        (bit_ne1 (by split <;> omega)).mp hnePos
      have hPosFalse : (glIsZero tm.coeff == 0 && fieldLe64 tm.coeff == 1 &&
          fieldLe128 tc.coeff == 1 && decide (tm.coeff < tc.coeff)) = false := by
        cases h : (glIsZero tm.coeff == 0 && fieldLe64 tm.coeff == 1 &&
            fieldLe128 tc.coeff == 1 && decide (tm.coeff < tc.coeff))
        · rfl
        · exfalso; apply hPosNe; simp [h]
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glAdd] at haddM1; cases haddM1
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezM1
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glAdd] at haddC1; cases haddC1
      obtain ⟨rfl, rfl⟩ := field_le_64_refines (glAdd_canon tc.coeff 1) e64C1
      obtain rfl := byte_mul_natV hmulB1
      obtain rfl := byte_mul_natV hmulB2
      have hble1 := bit_mul_le_one (glIsZero_le_one (glAdd tm.coeff 1)) (fieldLe64_le_one (glAdd tc.coeff 1))
      have hneB1 : glIsZero (glAdd tm.coeff 1) * fieldLe64 (glAdd tc.coeff 1) * natInList vbool tm.col ≠ 1 :=
        (bit_ne1 (bit_mul_le_one hble1 (natInList_le_one _ _))).mp hneBump
      have hBumpF : (glIsZero (glAdd tm.coeff 1) == 1 && fieldLe64 (glAdd tc.coeff 1) == 1 &&
          natInList vbool tm.col == 1) = false := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glIsZero_le_one (glAdd tm.coeff 1)) with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (fieldLe64_le_one (glAdd tc.coeff 1)) with e2 | e2 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (natInList_le_one vbool tm.col) with e3 | e3 <;>
          simp [e1, e2, e3] at hneB1 ⊢
      subst hr hh
      refine ⟨rfl, ?_⟩
      rw [scoreMboolPeel_cons_cons]; dsimp only
      simp only [hcolEq, beq_self_eq_true, ↓reduceIte, hcoeffNe, beq_iff_eq, hPosFalse,
        Bool.false_eq_true, hBumpF, natV]; rfl
    | Cons_Cons_other_n1 =>
      rename_i ldm ldc hsubK ezK hneK elt rec _
      obtain ⟨tm, mbr, rfl, ⟨htmv, htmcol, htmc⟩, hmbr⟩ := affTermL_cons hmb ldm
      obtain ⟨tc, curr, rfl, ⟨htcv, htccol, htcc⟩, hcurr⟩ := affTermL_cons hcur ldc
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at htmv htcv
      obtain ⟨rfl, rfl⟩ := htmv; obtain ⟨rfl, rfl⟩ := htcv
      rw [natV_glSub] at hsubK; cases hsubK
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezK
      rw [glIsZero_sub_eq_glEq] at hneK
      have hcolNe : tc.col ≠ tm.col := fun e =>
        hneK (by rw [(glEq_canon_iff (canon16 htccol) (canon16 htmcol)).mpr e]; rfl)
      obtain ⟨-, -, hltV, rfl⟩ := less_than_fields elt.erase
      have hlt : tc.col < tm.col := by
        have hv := flag_one hltV.symm
        rw [val_natCast (canon16 htccol), val_natCast (canon16 htmcol)] at hv; exact hv
      cases n with
      | zero => simp [affTermListLen] at hn
      | succ n' =>
        obtain ⟨rfl, hr⟩ := score_mbool_peel_refines n' curr (.cons tm mbr)
          (by simp [affTermListLen] at hn ⊢; omega)
          (by simp [affTermListLen] at hneg ⊢; omega)
          (by simp [affTermListLen] at hunexp ⊢; omega)
          (by simp [affTermListLen] at hexact ⊢; omega)
          hcurr hmb hvb rec
        refine ⟨rfl, ?_⟩
        rw [scoreMboolPeel_cons_cons]
        simpa [hcolNe, hlt] using hr
    | Cons_Cons_other_other_n1 =>
      rename_i ldm ldc hsubK ezK hneK elt hneLt hadd1 ezM1 ein hmul rec _
      obtain ⟨tm, mbr, rfl, ⟨htmv, htmcol, htmc⟩, hmbr⟩ := affTermL_cons hmb ldm
      obtain ⟨tc, curr, rfl, ⟨htcv, htccol, htcc⟩, hcurr⟩ := affTermL_cons hcur ldc
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at htmv htcv
      obtain ⟨rfl, rfl⟩ := htmv; obtain ⟨rfl, rfl⟩ := htcv
      rw [natV_glSub] at hsubK; cases hsubK
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezK
      rw [glIsZero_sub_eq_glEq] at hneK
      have hcolNe : tc.col ≠ tm.col := fun e =>
        hneK (by rw [(glEq_canon_iff (canon16 htccol) (canon16 htmcol)).mpr e]; rfl)
      obtain ⟨-, -, rfl, rfl⟩ := less_than_fields elt.erase
      have hnotLt : ¬ tc.col < tm.col := by
        intro hlt; apply hneLt
        rw [val_natCast (canon16 htccol), val_natCast (canon16 htmcol)]; simp [hlt]
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glAdd] at hadd1; cases hadd1
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezM1
      obtain ⟨rfl, rfl⟩ := field_in_list_refines vbool (canon16 htmcol) hvb ein
      have hm := byte_mul_natV hmul
      have hm1 : glIsZero (glAdd tm.coeff 1) * natInList vbool tm.col = 1 :=
        (bit_eq1 (bit_mul_le_one (glIsZero_le_one _) (natInList_le_one _ _))).mp hm.symm
      obtain ⟨h1, h2⟩ := bit_mul_eq_one (glIsZero_le_one _) hm1
      cases n with
      | zero => simp [affTermListLen] at hn
      | succ n' =>
        obtain ⟨rfl, hr⟩ := score_mbool_peel_refines n' (.cons tc curr) mbr
          (by simp [affTermListLen] at hn ⊢; omega)
          (by simp [affTermListLen] at hneg ⊢; omega)
          (by simp [affTermListLen] at hunexp ⊢; omega)
          (by simp [affTermListLen] at hexact ⊢; omega)
          hcur hmbr hvb rec
        refine ⟨rfl, ?_⟩
        rw [scoreMboolPeel_cons_cons]
        simpa [hcolNe, hnotLt, h1, h2] using hr
    | Cons_Cons_other_other_other =>
      rename_i ldm ldc hsubK ezK hneK elt hneLt hadd1 ezM1 ein hmul hne hr hh _
      obtain ⟨tm, mbr, rfl, ⟨htmv, htmcol, htmc⟩, hmbr⟩ := affTermL_cons hmb ldm
      obtain ⟨tc, curr, rfl, ⟨htcv, htccol, htcc⟩, hcurr⟩ := affTermL_cons hcur ldc
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at htmv htcv
      obtain ⟨rfl, rfl⟩ := htmv; obtain ⟨rfl, rfl⟩ := htcv
      rw [natV_glSub] at hsubK; cases hsubK
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezK
      rw [glIsZero_sub_eq_glEq] at hneK
      have hcolNe : tc.col ≠ tm.col := fun e =>
        hneK (by rw [(glEq_canon_iff (canon16 htccol) (canon16 htmcol)).mpr e]; rfl)
      obtain ⟨-, -, rfl, rfl⟩ := less_than_fields elt.erase
      have hnotLt : ¬ tc.col < tm.col := by
        intro hlt; apply hneLt
        rw [val_natCast (canon16 htccol), val_natCast (canon16 htmcol)]; simp [hlt]
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glAdd] at hadd1; cases hadd1
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezM1
      obtain ⟨rfl, rfl⟩ := field_in_list_refines vbool (canon16 htmcol) hvb ein
      obtain rfl := byte_mul_natV hmul
      have hne1 : glIsZero (glAdd tm.coeff 1) * natInList vbool tm.col ≠ 1 :=
        (bit_ne1 (bit_mul_le_one (glIsZero_le_one _) (natInList_le_one _ _))).mp hne
      have hfalse : (glIsZero (glAdd tm.coeff 1) == 1 && natInList vbool tm.col == 1) = false := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (glIsZero_le_one (glAdd tm.coeff 1)) with e1 | e1 <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (natInList_le_one vbool tm.col) with e2 | e2 <;>
          simp [e1, e2] at hne1 ⊢
      subst hr hh
      refine ⟨rfl, ?_⟩
      rw [scoreMboolPeel_cons_cons]
      simp [hcolNe, hnotLt, hfalse, natV]

theorem pickBestMbool_ok_le_one (cur : AffTermList) (mbools : AffNodeList) (vbool : NatList) :
    ∀ (bestOk bestScore : Nat) (bestMb : AffTermList),
    bestOk ≤ 1 →
    (pickBestMbool cur mbools vbool bestOk bestScore bestMb).ok ≤ 1 := by
  induction mbools with
  | nil => intro bestOk bestScore bestMb hok; simpa [pickBestMbool] using hok
  | cons nd rest ih =>
    intro bestOk bestScore bestMb hok
    unfold pickBestMbool; dsimp only
    generalize (if (scoreMboolPeel cur nd.ts vbool 0 0 0).fst == 1 then
        if bestOk == 0 then 1
        else if bestScore < (scoreMboolPeel cur nd.ts vbool 0 0 0).snd then 1 else 0
      else 0) = take
    split
    · exact ih 1 _ nd.ts (le_refl 1)
    · exact ih bestOk bestScore bestMb hok

/-- **`StarkVerifier::pick_best_mbool(cur, mbools, vbool, best_ok, best_score, best_mb)`** refines
`CompressWrapPure.pickBestMbool`. -/
theorem pick_best_mbool_refines (mbools : AffNodeList) :
    ∀ {cur bestMb : AffTermList} {vbool : NatList} {bestOk bestScore : Nat}
      {curv mbv vbv bmbv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    bestOk ≤ 1 → bestScore < 2 ^ 24 →
    RepAffTermList h cur curv → RepAffNodeList h mbools mbv → RepNatList h vbool vbv →
    RepAffTermList h bestMb bmbv →
    ObsFn W "StarkVerifier::pick_best_mbool"
      [curv, mbv, vbv, natV bestOk, natV bestScore, bmbv] h r h' cs →
    h' = h ∧
      let out := pickBestMbool cur mbools vbool bestOk bestScore bestMb
      ∃ ov, r = .tuple [natV out.ok, ov] ∧ RepAffTermList h out.mb ov := by
  induction mbools with
  | nil =>
    intro cur bestMb vbool bestOk bestScore curv mbv vbv bmbv r h h' cs
      _ _ _ hmb _ hbmb ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::pick_best_mbool».obs ob with
    | Nil =>
      rename_i _ hr hh _; subst hr hh
      exact ⟨rfl, bmbv, rfl, hbmb⟩
    | Cons_n1 => rename_i ld _ _ _ _; obtain ⟨_, _, he, -⟩ := affNodeL_cons hmb ld; cases he
    | Cons_other => rename_i ld _ _ _ _ _; obtain ⟨_, _, he, -⟩ := affNodeL_cons hmb ld; cases he
  | cons nd rest ih =>
    intro cur bestMb vbool bestOk bestScore curv mbv vbv bmbv r h h' cs
      hbok hbsc hcur hmb hvb hbmb ob
    let sc := scoreMboolPeel cur nd.ts vbool 0 0 0
    let takeVal : Nat :=
      if sc.fst == 1 then
        if bestOk == 0 then 1
        else if bestScore < sc.snd then 1 else 0
      else 0
    have hTakeLe : takeVal ≤ 1 := by
      dsimp only [takeVal]; split
      · split
        · omega
        · split <;> omega
      · omega
    have hSegTake : ∀ {a2 a3 a4 a5 m0 vres m1 cs1},
        MultiStarkSource.Aggregate.Obs.«StarkVerifier::pick_best_mbool».Seg_ojrmicmz
          (natV sc.fst) (natV sc.snd) a2 a3 a4 a5 curv mbv vbv (natV bestOk) (natV bestScore) bmbv
          m0 vres m1 cs1 →
        sc.fst ≤ 1 → sc.snd < 2 ^ 24 →
        m1 = m0 ∧ vres = natV takeVal := by
      intro a2 a3 a4 a5 m0 vres m1 cs1 sg hsc1 hscLt
      cases sg with
      | n1_n0 =>
        rename_i eok eb0 hr hh _
        have hok1 : sc.fst = 1 := (bit_eq1 hsc1).mp eok
        have hbo0 : bestOk = 0 := (bit_eq0 hbok).mp eb0
        subst hr hh
        exact ⟨rfl, by simp [takeVal, hok1, hbo0, natV]⟩
      | n1_other =>
        rename_i eok hne0 elt _
        have hok1 : sc.fst = 1 := (bit_eq1 hsc1).mp eok
        have hboNe0 : bestOk ≠ 0 := (bit_ne0 hbok).mp hne0
        obtain ⟨-, -, rfl, rfl⟩ := less_than_fields elt.erase
        refine ⟨rfl, ?_⟩
        rw [val_natCast (canon_of_lt (by omega)), val_natCast (canon_of_lt (by omega))]
        dsimp only [takeVal]
        simp only [hok1, beq_self_eq_true, ↓reduceIte, hboNe0, beq_iff_eq]
        by_cases hlt : bestScore < sc.snd <;> simp [hlt, natV]
      | other =>
        rename_i hne1 hr hh _
        have hokNe1 : sc.fst ≠ 1 := (bit_ne1 hsc1).mp hne1
        subst hr hh
        exact ⟨rfl, by simp [takeVal, hokNe1, natV]⟩
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::pick_best_mbool».obs ob with
    | Nil => rename_i ld _ _ _; cases affNodeL_nil hmb ld
    | Cons_n1 =>
      rename_i ld escore seg rec _
      obtain ⟨nd', rest', he, ⟨tv, hndv, _, hnts, hntsLen⟩, hrest⟩ := affNodeL_cons hmb ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hndv
      obtain ⟨rfl, rfl⟩ := hndv
      have hlenN : affTermListLen nd.ts ≤ 128 := by rw [affTermListLen_eq]; exact hntsLen
      have hscInv := scoreMboolPeel_inv (affTermListLen cur + affTermListLen nd.ts) cur nd.ts vbool 0 0 0
        (le_refl _) (by omega) (by omega) (by omega)
      rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at escore
      obtain ⟨rfl, etSc⟩ := score_mbool_peel_refines (affTermListLen cur + affTermListLen nd.ts) cur nd.ts
        (le_refl _) (by omega) (by omega) (by omega) hcur hnts hvb escore
      obtain ⟨rfl, rfl⟩ := tuple2 etSc
      obtain ⟨rfl, htakeEq⟩ := hSegTake seg hscInv.1 hscInv.2
      have htake1 : takeVal = 1 := (bit_eq1 hTakeLe).mp htakeEq.symm
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl] at rec
      obtain ⟨rfl, ov, hr, hov⟩ := ih (le_refl 1) hscInv.2 hcur hrest hvb hnts rec
      have hpk : pickBestMbool cur (.cons nd rest) vbool bestOk bestScore bestMb =
          pickBestMbool cur rest vbool 1 sc.snd nd.ts := by
        rw [pickBestMbool]
        change (if takeVal == 1 then _ else _) = _
        simp [htake1]; rfl
      rw [hpk]
      exact ⟨rfl, ov, hr, hov⟩
    | Cons_other =>
      rename_i ld escore seg hneT rec _
      obtain ⟨nd', rest', he, ⟨tv, hndv, _, hnts, hntsLen⟩, hrest⟩ := affNodeL_cons hmb ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hndv
      obtain ⟨rfl, rfl⟩ := hndv
      have hlenN : affTermListLen nd.ts ≤ 128 := by rw [affTermListLen_eq]; exact hntsLen
      have hscInv := scoreMboolPeel_inv (affTermListLen cur + affTermListLen nd.ts) cur nd.ts vbool 0 0 0
        (le_refl _) (by omega) (by omega) (by omega)
      rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at escore
      obtain ⟨rfl, etSc⟩ := score_mbool_peel_refines (affTermListLen cur + affTermListLen nd.ts) cur nd.ts
        (le_refl _) (by omega) (by omega) (by omega) hcur hnts hvb escore
      obtain ⟨rfl, rfl⟩ := tuple2 etSc
      obtain ⟨rfl, rfl⟩ := hSegTake seg hscInv.1 hscInv.2
      have htakeNe1 : takeVal ≠ 1 := (bit_ne1 hTakeLe).mp hneT
      obtain ⟨rfl, ov, hr, hov⟩ := ih hbok hbsc hcur hrest hvb hbmb rec
      have hpk : pickBestMbool cur (.cons nd rest) vbool bestOk bestScore bestMb =
          pickBestMbool cur rest vbool bestOk bestScore bestMb := by
        rw [pickBestMbool]
        change (if takeVal == 1 then _ else _) = _
        simp [htakeNe1]
      rw [hpk]
      exact ⟨rfl, ov, hr, hov⟩

theorem peelMboolsLoop_inv (facts : BoolFacts) (c : Nat) :
    ∀ (fuel : Nat) (cur : AffTermList) (mbools : AffNodeList) (vbool : NatList) (peeled : Nat),
    (peelMboolsLoop facts c cur mbools vbool peeled fuel).fst ≤ 1 ∧
      (peelMboolsLoop facts c cur mbools vbool peeled fuel).snd ≤ 2 ^ 24
  | 0, _, _, _, _ => by simp [peelMboolsLoop]
  | fuel' + 1, cur, mbools, vbool, peeled => by
    unfold peelMboolsLoop; dsimp only
    split
    · simp
    · split
      · simp
      · split
        · split
          · rename_i h; exact ⟨by simp, fieldLeU24_eq_one_iff.mp (by simpa using h)⟩
          · simp
        · exact peelMboolsLoop_inv facts c fuel' _ mbools vbool (peeled + 1)

/-- **`StarkVerifier::peel_mbools_loop(facts, c, cur, mbools, vbool, peeled, fuel)`** refines
`CompressWrapPure.peelMboolsLoop`. -/
theorem peel_mbools_loop_refines : ∀ (fuel : Nat) {facts : BoolFacts} {c peeled : Nat}
    {cur : AffTermList} {mbools : AffNodeList} {vbool : NatList}
    {fv curv mbv vbv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    Canon c → peeled + fuel ≤ 16 → (affTermsL cur).length ≤ 128 →
    RepBoolFacts h facts fv → RepAffTermList h cur curv →
    RepAffNodeList h mbools mbv → RepNatList h vbool vbv →
    ObsFn W "StarkVerifier::peel_mbools_loop"
      [fv, natV c, curv, mbv, vbv, natV peeled, natV fuel] h r h' cs →
    Heap.Extends h h' ∧
      r = .tuple [natV (peelMboolsLoop facts c cur mbools vbool peeled fuel).fst,
        natV (peelMboolsLoop facts c cur mbools vbool peeled fuel).snd]
  | 0, facts, c, peeled, cur, mbools, vbool, fv, curv, mbv, vbv, r, h, h', cs,
    _, _, _, _, _, _, _, ob => by
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::peel_mbools_loop».obs ob with
    | n0 => rename_i _ hr hh _; subst hr hh; exact ⟨Heap.Extends.refl _, by simp [peelMboolsLoop, natV]⟩
    | other_n0 => rename_i hne _ _ _ _ _; exact (hne rfl).elim
    | other_other_n0 => rename_i hne _ _ _ _ _ _ _ _ _; exact (hne rfl).elim
    | other_other_other_n1 => rename_i hne _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; exact (hne rfl).elim
    | other_other_other_other => rename_i hne _ _ _ _ _ _ _ _ _ _ _ _ _; exact (hne rfl).elim
  | fuel' + 1, facts, c, peeled, cur, mbools, vbool, fv, curv, mbv, vbv, r, h, h', cs,
    hc, hpf, hcurLen, hf, hcur, hmb, hvb, ob => by
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::peel_mbools_loop».obs ob with
    | n0 =>
      rename_i h0 _ _ _
      have := (natV_eq_iff (canon_of_lt (by omega)) (canon_of_lt (n := 0) (by omega))).mp h0; omega
    | other_n0 =>
      rename_i _ hmNil epick hr hh _
      subst hmNil
      have ext1 := Heap.Extends.snoc h (.construct «Lists::Node<StarkVerifier::AffTerm>» "Nil" [])
      rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at epick
      obtain ⟨rfl, ov, etP, _⟩ := pick_best_mbool_refines mbools (cur := cur) (bestMb := .nil)
        (vbool := vbool) (bestOk := 0) (bestScore := 0) (by omega) (by omega)
        (repAffTermList_mono ext1 hcur) (repAffNodeList_mono ext1 hmb)
        (repNatList_mono ext1 hvb) (repList_store_nil h) epick
      obtain ⟨eb0, rfl⟩ := tuple2 etP
      have hbest0 : (pickBestMbool cur mbools vbool 0 0 .nil).ok = 0 :=
        (bit_eq0 (pickBestMbool_ok_le_one cur mbools vbool 0 0 .nil (by omega))).mp eb0.symm
      subst hr hh
      refine ⟨ext1, ?_⟩
      simp [peelMboolsLoop, hbest0, natV]
    | other_other_n0 =>
      rename_i _ hmNil epick hfoundNe hneg escale eadd hr hh _
      subst hmNil
      have ext1 := Heap.Extends.snoc h (.construct «Lists::Node<StarkVerifier::AffTerm>» "Nil" [])
      rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at epick
      obtain ⟨rfl, ov, etP, hbestMb⟩ := pick_best_mbool_refines mbools (cur := cur) (bestMb := .nil)
        (vbool := vbool) (bestOk := 0) (bestScore := 0) (by omega) (by omega)
        (repAffTermList_mono ext1 hcur) (repAffNodeList_mono ext1 hmb)
        (repNatList_mono ext1 hvb) (repList_store_nil h) epick
      obtain ⟨rfl, rfl⟩ := tuple2 etP
      have hbestNe0 : (pickBestMbool cur mbools vbool 0 0 .nil).ok ≠ 0 :=
        (bit_ne0 (pickBestMbool_ok_le_one cur mbools vbool 0 0 .nil (by omega))).mp hfoundNe
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glNeg] at hneg; cases hneg
      obtain ⟨ext2, hscaled⟩ := aff_terms_scale_refines _ (glNeg_canon 1) hbestMb escale
      rw [show (Value.field 128 : SourceValue F) = natV 128 by rfl] at eadd
      obtain ⟨ext3, tv1, etAdd, _⟩ := aff_terms_add_refines
        (affTermListLen cur + affTermListLen (affTermsScale (pickBestMbool cur mbools vbool 0 0 .nil).mb (glNeg 1)))
        cur (affTermsScale (pickBestMbool cur mbools vbool 0 0 .nil).mb (glNeg 1))
        (le_refl _) (by omega) (repAffTermList_mono (ext1.trans ext2) hcur) hscaled eadd
      obtain ⟨esub0, rfl⟩ := tuple2 etAdd
      have hsub0 : (affTermsAdd cur (affTermsScale (pickBestMbool cur mbools vbool 0 0 .nil).mb (glNeg 1)) 128).ok = 0 :=
        (bit_eq0 (affTermsAdd_ok_le_one' _ _ _)).mp esub0.symm
      subst hr hh
      refine ⟨(ext1.trans ext2).trans ext3, ?_⟩
      simp [peelMboolsLoop, hbestNe0, hsub0, natV]
    | other_other_other_n1 =>
      rename_i _ hmNil epick hfoundNe hneg escale eadd hsubNe haddP ecore haddTot eu24 hr hmul hh _
      subst hmNil
      have ext1 := Heap.Extends.snoc h (.construct «Lists::Node<StarkVerifier::AffTerm>» "Nil" [])
      rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at epick
      obtain ⟨rfl, ov, etP, hbestMb⟩ := pick_best_mbool_refines mbools (cur := cur) (bestMb := .nil)
        (vbool := vbool) (bestOk := 0) (bestScore := 0) (by omega) (by omega)
        (repAffTermList_mono ext1 hcur) (repAffNodeList_mono ext1 hmb)
        (repNatList_mono ext1 hvb) (repList_store_nil h) epick
      obtain ⟨rfl, rfl⟩ := tuple2 etP
      have hbestNe0 : (pickBestMbool cur mbools vbool 0 0 .nil).ok ≠ 0 :=
        (bit_ne0 (pickBestMbool_ok_le_one cur mbools vbool 0 0 .nil (by omega))).mp hfoundNe
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glNeg] at hneg; cases hneg
      obtain ⟨ext2, hscaled⟩ := aff_terms_scale_refines _ (glNeg_canon 1) hbestMb escale
      rw [show (Value.field 128 : SourceValue F) = natV 128 by rfl] at eadd
      obtain ⟨ext3, tv1, etAdd, hcur1⟩ := aff_terms_add_refines
        (affTermListLen cur + affTermListLen (affTermsScale (pickBestMbool cur mbools vbool 0 0 .nil).mb (glNeg 1)))
        cur (affTermsScale (pickBestMbool cur mbools vbool 0 0 .nil).mb (glNeg 1))
        (le_refl _) (by omega) (repAffTermList_mono (ext1.trans ext2) hcur) hscaled eadd
      obtain ⟨rfl, rfl⟩ := tuple2 etAdd
      have hsubOkLe := affTermsAdd_ok_le_one' cur
        (affTermsScale (pickBestMbool cur mbools vbool 0 0 .nil).mb (glNeg 1)) 128
      have hsubNe0 : (affTermsAdd cur (affTermsScale (pickBestMbool cur mbools vbool 0 0 .nil).mb (glNeg 1)) 128).ok ≠ 0 :=
        (bit_ne0 hsubOkLe).mp hsubNe
      have hsub1 : (affTermsAdd cur (affTermsScale (pickBestMbool cur mbools vbool 0 0 .nil).mb (glNeg 1)) 128).ok = 1 := by
        omega
      have hcur1Len : (affTermsL (affTermsAdd cur (affTermsScale (pickBestMbool cur mbools vbool 0 0 .nil).mb (glNeg 1)) 128).terms).length ≤ 128 :=
        affTermsAdd_len_le _ _ 128 hsub1
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl] at haddP
      obtain rfl := byte_add_natV haddP
      have ext13 := (ext1.trans ext2).trans ext3
      obtain ⟨ext4, etCore⟩ := aff_nonneg_ub_core_refines hc hcur1Len
        (repBoolFacts_mono ext13 hf) hcur1 ecore
      obtain ⟨er1, rfl⟩ := tuple2 etCore
      have hrInv := affNonnegUbCore_inv facts c
        (affTermsAdd cur (affTermsScale (pickBestMbool cur mbools vbool 0 0 .nil).mb (glNeg 1)) 128).terms
      have hr1 : (affNonnegUbCore facts c
          (affTermsAdd cur (affTermsScale (pickBestMbool cur mbools vbool 0 0 .nil).mb (glNeg 1)) 128).terms).fst = 1 :=
        (bit_eq1 hrInv.1).mp er1.symm
      obtain rfl := byte_add_natV haddTot
      have htotC : Canon (peeled + 1 + (affNonnegUbCore facts c
          (affTermsAdd cur (affTermsScale (pickBestMbool cur mbools vbool 0 0 .nil).mb (glNeg 1)) 128).terms).snd) :=
        canon_of_lt (by have := hrInv.2; omega)
      obtain ⟨rfl, rfl⟩ := field_le_u24_refines htotC eu24
      obtain rfl := byte_mul_natV hmul
      subst hr hh
      refine ⟨ext13.trans ext4, ?_⟩
      simp only [peelMboolsLoop, hbestNe0, hsubNe0, hr1, beq_iff_eq, ↓reduceIte]
      set tot := peeled + 1 + (affNonnegUbCore facts c
        (affTermsAdd cur (affTermsScale (pickBestMbool cur mbools vbool 0 0 .nil).mb (glNeg 1)) 128).terms).snd
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (fieldLeU24_le_one tot) with e | e <;> simp [e, natV]
    | other_other_other_other =>
      rename_i _ hmNil epick hfoundNe hneg escale eadd hsubNe haddP ecore hokrNe hsubF rec _
      subst hmNil
      have ext1 := Heap.Extends.snoc h (.construct «Lists::Node<StarkVerifier::AffTerm>» "Nil" [])
      rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at epick
      obtain ⟨rfl, ov, etP, hbestMb⟩ := pick_best_mbool_refines mbools (cur := cur) (bestMb := .nil)
        (vbool := vbool) (bestOk := 0) (bestScore := 0) (by omega) (by omega)
        (repAffTermList_mono ext1 hcur) (repAffNodeList_mono ext1 hmb)
        (repNatList_mono ext1 hvb) (repList_store_nil h) epick
      obtain ⟨rfl, rfl⟩ := tuple2 etP
      have hbestNe0 : (pickBestMbool cur mbools vbool 0 0 .nil).ok ≠ 0 :=
        (bit_ne0 (pickBestMbool_ok_le_one cur mbools vbool 0 0 .nil (by omega))).mp hfoundNe
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glNeg] at hneg; cases hneg
      obtain ⟨ext2, hscaled⟩ := aff_terms_scale_refines _ (glNeg_canon 1) hbestMb escale
      rw [show (Value.field 128 : SourceValue F) = natV 128 by rfl] at eadd
      obtain ⟨ext3, tv1, etAdd, hcur1⟩ := aff_terms_add_refines
        (affTermListLen cur + affTermListLen (affTermsScale (pickBestMbool cur mbools vbool 0 0 .nil).mb (glNeg 1)))
        cur (affTermsScale (pickBestMbool cur mbools vbool 0 0 .nil).mb (glNeg 1))
        (le_refl _) (by omega) (repAffTermList_mono (ext1.trans ext2) hcur) hscaled eadd
      obtain ⟨rfl, rfl⟩ := tuple2 etAdd
      have hsubOkLe := affTermsAdd_ok_le_one' cur
        (affTermsScale (pickBestMbool cur mbools vbool 0 0 .nil).mb (glNeg 1)) 128
      have hsubNe0 : (affTermsAdd cur (affTermsScale (pickBestMbool cur mbools vbool 0 0 .nil).mb (glNeg 1)) 128).ok ≠ 0 :=
        (bit_ne0 hsubOkLe).mp hsubNe
      have hsub1 : (affTermsAdd cur (affTermsScale (pickBestMbool cur mbools vbool 0 0 .nil).mb (glNeg 1)) 128).ok = 1 := by
        omega
      have hcur1Len : (affTermsL (affTermsAdd cur (affTermsScale (pickBestMbool cur mbools vbool 0 0 .nil).mb (glNeg 1)) 128).terms).length ≤ 128 :=
        affTermsAdd_len_le _ _ 128 hsub1
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl] at haddP
      obtain rfl := byte_add_natV haddP
      have ext13 := (ext1.trans ext2).trans ext3
      obtain ⟨ext4, etCore⟩ := aff_nonneg_ub_core_refines hc hcur1Len
        (repBoolFacts_mono ext13 hf) hcur1 ecore
      obtain ⟨rfl, rfl⟩ := tuple2 etCore
      have hrInv := affNonnegUbCore_inv facts c
        (affTermsAdd cur (affTermsScale (pickBestMbool cur mbools vbool 0 0 .nil).mb (glNeg 1)) 128).terms
      have hrNe1 : (affNonnegUbCore facts c
          (affTermsAdd cur (affTermsScale (pickBestMbool cur mbools vbool 0 0 .nil).mb (glNeg 1)) 128).terms).fst ≠ 1 :=
        (bit_ne1 hrInv.1).mp hokrNe
      have hsubFr : evalBinOp .sub (natV (fuel' + 1) : SourceValue F) (.field 1) = .ok (natV fuel') := by
        simp [natV, sub_field]
      rw [hsubFr] at hsubF; cases hsubF
      have ext14 := ext13.trans ext4
      obtain ⟨ext5, hr⟩ := peel_mbools_loop_refines fuel' hc (by omega) hcur1Len
        (repBoolFacts_mono ext14 hf) (repAffTermList_mono ext4 hcur1)
        (repAffNodeList_mono ext14 hmb) (repNatList_mono ext14 hvb) rec
      refine ⟨ext14.trans ext5, ?_⟩
      simpa [peelMboolsLoop, hbestNe0, hsubNe0, hrNe1] using hr

theorem affNonnegUb_inv (facts : BoolFacts) (c : Nat) (ts : AffTermList) :
    (affNonnegUb facts c ts).fst ≤ 1 ∧ (affNonnegUb facts c ts).snd ≤ 2 ^ 24 := by
  unfold affNonnegUb; dsimp only
  split
  · exact ⟨by simp, (affNonnegUbCore_inv facts c ts).2⟩
  · split
    · simp
    · split
      · exact peelMboolsLoop_inv facts c 16 _ _ _ 0
      · simp

/-- **`StarkVerifier::aff_nonneg_ub(facts, c, ts)`** refines `CompressWrapPure.affNonnegUb`. -/
theorem aff_nonneg_ub_refines {facts : BoolFacts} {c : Nat} {ts : AffTermList}
    {fv tv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hc : Canon c) (hlen : (affTermsL ts).length ≤ 128)
    (hf : RepBoolFacts h facts fv) (hts : RepAffTermList h ts tv)
    (ob : ObsFn W "StarkVerifier::aff_nonneg_ub" [fv, natV c, tv] h r h' cs) :
    Heap.Extends h h' ∧
      r = .tuple [natV (affNonnegUb facts c ts).fst, natV (affNonnegUb facts c ts).snd] := by
  cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_nonneg_ub».obs ob with
  | n1 =>
    rename_i ecore hr hh _
    obtain ⟨ext1, etCore⟩ := aff_nonneg_ub_core_refines hc hlen hf hts ecore
    obtain ⟨eo1, rfl⟩ := tuple2 etCore
    have h1 : (affNonnegUbCore facts c ts).fst = 1 :=
      (bit_eq1 (affNonnegUbCore_inv facts c ts).1).mp eo1.symm
    subst hr hh
    exact ⟨ext1, by simp [affNonnegUb, h1, natV]⟩
  | other_Nil =>
    rename_i ecore hne1 hmk ld hr hh _
    obtain ⟨ext1, etCore⟩ := aff_nonneg_ub_core_refines hc hlen hf hts ecore
    obtain ⟨rfl, rfl⟩ := tuple2 etCore
    have hne : (affNonnegUbCore facts c ts).fst ≠ 1 :=
      (bit_ne1 (affNonnegUbCore_inv facts c ts).1).mp hne1
    obtain ⟨zv, vb, zw, dj, za, mb, hfv, -, -, -, -, -, hmb⟩ := hf
    rw [hfv] at hmk
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hmk
    have hmbNil := affNodeL_nil (repAffNodeList_mono ext1 hmb) ld
    subst hr hh
    exact ⟨ext1, by simp [affNonnegUb, hne, hmbNil, natV]⟩
  | other_other_n1 =>
    rename_i ecore hne1 hmk ld hneNil e64 edz epeel _
    obtain ⟨ext1, etCore⟩ := aff_nonneg_ub_core_refines hc hlen hf hts ecore
    obtain ⟨rfl, rfl⟩ := tuple2 etCore
    have hne : (affNonnegUbCore facts c ts).fst ≠ 1 :=
      (bit_ne1 (affNonnegUbCore_inv facts c ts).1).mp hne1
    obtain ⟨zv, vb, zw, dj, za, mb, hfv, hzv, hvb, hzw, hdj, hza, hmb⟩ := hf
    rw [hfv] at hmk
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hmk
    obtain ⟨nd, rest, hmbCons⟩ := affNodeL_not_nil (repAffNodeList_mono ext1 hmb) ld hneNil
    obtain ⟨rfl, he64⟩ := field_le_64_refines hc e64
    have hc64 : fieldLe64 c = 1 := (bit_eq1 (fieldLe64_le_one c)).mp he64.symm
    obtain ⟨ext2, hts1⟩ := aff_drop_zeros_refines ts
      (repAffTermList_mono ext1 hts) (repNatList_mono ext1 hzv) edz
    have hts1Len : (affTermsL (affDropZeros ts facts.zvars)).length ≤ 128 :=
      Nat.le_trans (affDropZeros_len_le ts facts.zvars) hlen
    have ext12 := ext1.trans ext2
    have hf12 : RepBoolFacts _ facts fv :=
      repBoolFacts_mono ext12 ⟨zv, vb, zw, dj, za, mb, hfv, hzv, hvb, hzw, hdj, hza, hmb⟩
    rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl,
      show (Value.field 16 : SourceValue F) = natV 16 by rfl] at epeel
    obtain ⟨ext3, hr⟩ := peel_mbools_loop_refines 16 hc (by omega) hts1Len hf12 hts1
      (repAffNodeList_mono ext12 hmb) (repNatList_mono ext12 hvb) epeel
    refine ⟨ext12.trans ext3, ?_⟩
    simpa [affNonnegUb, hne, hmbCons, hc64] using hr
  | other_other_other =>
    rename_i ecore hne1 hmk ld hneNil e64 hne64 hr hh _
    obtain ⟨ext1, etCore⟩ := aff_nonneg_ub_core_refines hc hlen hf hts ecore
    obtain ⟨rfl, rfl⟩ := tuple2 etCore
    have hne : (affNonnegUbCore facts c ts).fst ≠ 1 :=
      (bit_ne1 (affNonnegUbCore_inv facts c ts).1).mp hne1
    obtain ⟨zv, vb, zw, dj, za, mb, hfv, -, -, -, -, -, hmb⟩ := hf
    rw [hfv] at hmk
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmk
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hmk
    obtain ⟨nd, rest, hmbCons⟩ := affNodeL_not_nil (repAffNodeList_mono ext1 hmb) ld hneNil
    obtain ⟨rfl, rfl⟩ := field_le_64_refines hc e64
    have hc64Ne : fieldLe64 c ≠ 1 := (bit_ne1 (fieldLe64_le_one c)).mp hne64
    subst hr hh
    exact ⟨ext1, by simp [affNonnegUb, hne, hmbCons, hc64Ne, natV]⟩

private theorem nodeNonnegUb_aff_eq1 (nodes : SysNodeList) (nc : Nat) (affsRev : OptAffList)
    (facts : BoolFacts) (id fuel : Nat)
    (h1 : (match priorAff affsRev nc id with | .some c ts => affNonnegUb facts c ts | .none => { fst := 0, snd := 0 }).fst = 1) :
    nodeNonnegUb nodes nc affsRev facts id fuel =
      { fst := 1, snd := (match priorAff affsRev nc id with | .some c ts => affNonnegUb facts c ts | .none => { fst := 0, snd := 0 }).snd } := by
  cases fuel <;> (unfold nodeNonnegUb; dsimp only; cases hpa : priorAff affsRev nc id <;> simp_all)

private theorem nodeNonnegUb_aff_ne1_zero (nodes : SysNodeList) (nc : Nat) (affsRev : OptAffList)
    (facts : BoolFacts) (id : Nat)
    (hne : (match priorAff affsRev nc id with | .some c ts => affNonnegUb facts c ts | .none => { fst := 0, snd := 0 }).fst ≠ 1) :
    nodeNonnegUb nodes nc affsRev facts id 0 = { fst := 0, snd := 0 } := by
  unfold nodeNonnegUb; dsimp only; cases hpa : priorAff affsRev nc id <;> simp_all

private theorem nodeNonnegUb_aff_ne1_succ (nodes : SysNodeList) (nc : Nat) (affsRev : OptAffList)
    (facts : BoolFacts) (id f : Nat)
    (hne : (match priorAff affsRev nc id with | .some c ts => affNonnegUb facts c ts | .none => { fst := 0, snd := 0 }).fst ≠ 1) :
    nodeNonnegUb nodes nc affsRev facts id (f + 1) =
      match sysNodeLookup nodes id with
      | .add x y =>
        let r1 := nodeNonnegUb nodes nc affsRev facts x f
        if r1.fst == 1 then
          let r2 := nodeNonnegUb nodes nc affsRev facts y f
          let s := r1.snd + r2.snd
          if r2.fst == 1 && fieldLeU24 s == 1 then { fst := 1, snd := s }
          else { fst := 0, snd := 0 }
        else { fst := 0, snd := 0 }
      | .mul x y =>
        let r1 := nodeNonnegUb nodes nc affsRev facts x f
        if r1.fst == 1 then
          let r2 := nodeNonnegUb nodes nc affsRev facts y f
          let pr := r1.snd * r2.snd
          if r2.fst == 1 && fieldLeU24 pr == 1 then { fst := 1, snd := pr }
          else { fst := 0, snd := 0 }
        else { fst := 0, snd := 0 }
      | _ => { fst := 0, snd := 0 } := by
  rw [nodeNonnegUb]; dsimp only
  cases hpa : priorAff affsRev nc id with
  | none =>
    simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    rfl
  | some c ts =>
    rw [hpa] at hne
    have hf : ((affNonnegUb facts c ts).fst == 1) = false := by simpa [beq_eq_false_iff_ne] using hne
    rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
    rfl

theorem nodeNonnegUb_inv (nodes : SysNodeList) (nc : Nat) (affsRev : OptAffList)
    (facts : BoolFacts) : ∀ (fuel id : Nat),
    (nodeNonnegUb nodes nc affsRev facts id fuel).fst ≤ 1 ∧
      (nodeNonnegUb nodes nc affsRev facts id fuel).snd ≤ 2 ^ 24
  | fuel, id => by
    by_cases h1 : (match priorAff affsRev nc id with | .some c ts => affNonnegUb facts c ts | .none => { fst := 0, snd := 0 }).fst = 1
    · rw [nodeNonnegUb_aff_eq1 nodes nc affsRev facts id fuel h1]
      refine ⟨by simp, ?_⟩
      cases priorAff affsRev nc id with
      | none => simp
      | some c ts => exact (affNonnegUb_inv facts c ts).2
    · cases fuel with
      | zero => rw [nodeNonnegUb_aff_ne1_zero nodes nc affsRev facts id h1]; simp
      | succ f =>
        rw [nodeNonnegUb_aff_ne1_succ nodes nc affsRev facts id f h1]
        cases sysNodeLookup nodes id with
        | add x y =>
          dsimp only; split
          · split
            · rename_i h
              simp only [Bool.and_eq_true, beq_iff_eq] at h
              exact ⟨by simp, fieldLeU24_eq_one_iff.mp h.2⟩
            · simp
          · simp
        | mul x y =>
          dsimp only; split
          · split
            · rename_i h
              simp only [Bool.and_eq_true, beq_iff_eq] at h
              exact ⟨by simp, fieldLeU24_eq_one_iff.mp h.2⟩
            · simp
          · simp
        | _ => simp

/-- **`StarkVerifier::node_nonneg_ub(nodes, nc, affs_rev, facts, id, fuel)`** refines
`CompressWrapPure.nodeNonnegUb`. -/
theorem node_nonneg_ub_refines : ∀ (fuel : Nat) {nodes : SysNodeList} {nc id : Nat}
    {affsRev : OptAffList} {facts : BoolFacts} {nv av fv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)},
    Canon fuel → nc < 2 ^ 16 → id < 2 ^ 16 → (optAffsL affsRev).length = nc →
    RepSysNodes h nodes nv → (∀ nd ∈ sysNodesL nodes, NodeDagOk nd) →
    RepOptAffList h affsRev av → RepBoolFacts h facts fv →
    ObsFn W "StarkVerifier::node_nonneg_ub" [nv, natV nc, av, fv, natV id, natV fuel] h r h' cs →
    Heap.Extends h h' ∧
      r = .tuple [natV (nodeNonnegUb nodes nc affsRev facts id fuel).fst,
        natV (nodeNonnegUb nodes nc affsRev facts id fuel).snd]
  | fuel, nodes, nc, id, affsRev, facts, nv, av, fv, r, h, h', cs,
    hfuel, hnc, hid, hlen, hns, hdag, hav, hf, ob => by
    let affRes : NatPair := match priorAff affsRev nc id with
      | .some c ts => affNonnegUb facts c ts
      | .none => { fst := 0, snd := 0 }
    have hAffLe : affRes.fst ≤ 1 := by
      dsimp only [affRes]; split
      · exact (affNonnegUb_inv facts _ _).1
      · simp
    have hSegAff : ∀ {m0 vres m1 cs1},
        MultiStarkSource.Aggregate.Obs.«StarkVerifier::node_nonneg_ub».Seg_oszvfxqw
          nv (natV nc) av fv (natV id) (natV fuel) m0 vres m1 cs1 →
        RepOptAffList m0 affsRev av → RepBoolFacts m0 facts fv →
        Heap.Extends m0 m1 ∧ vres = .tuple [natV affRes.fst, natV affRes.snd] := by
      intro m0 vres m1 cs1 sg hav0 hf0
      cases sg with
      | Some =>
        rename_i epa eanu _
        obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc hid hlen hav0 epa
        cases he : priorAff affsRev nc id with
        | none => rw [he] at hoa; exact (ctor_ne (by decide) hoa).elim
        | some c ts =>
          rw [he] at hoa
          obtain ⟨tv, hv, hc, hts, htsLen⟩ := hoa
          simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv
          obtain ⟨rfl, rfl⟩ := hv
          obtain ⟨ext, hr⟩ := aff_nonneg_ub_refines hc htsLen hf0 hts eanu
          exact ⟨ext, by simpa [affRes, he] using hr⟩
      | other =>
        rename_i epa hne hr hh _
        obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc hid hlen hav0 epa
        cases he : priorAff affsRev nc id with
        | some c ts => rw [he] at hoa; obtain ⟨tv, hv, -⟩ := hoa; exact (hne [natV c, tv] rfl hv).elim
        | none =>
          subst hr hh
          exact ⟨Heap.Extends.refl _, by simp [affRes, he, natV]⟩
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::node_nonneg_ub».obs ob with
    | n1 =>
      rename_i seg hr hh _
      obtain ⟨ext1, et⟩ := hSegAff seg hav hf
      obtain ⟨eo1, rfl⟩ := tuple2 et
      have h1 : (match priorAff affsRev nc id with | .some c ts => affNonnegUb facts c ts | .none => { fst := 0, snd := 0 }).fst = 1 :=
        (bit_eq1 hAffLe).mp eo1.symm
      subst hr hh
      refine ⟨ext1, ?_⟩
      rw [nodeNonnegUb_aff_eq1 nodes nc affsRev facts id fuel h1]; rfl
    | other_n0 =>
      rename_i seg hne1 hf0 hr hh _
      obtain ⟨ext1, et⟩ := hSegAff seg hav hf
      obtain ⟨rfl, rfl⟩ := tuple2 et
      have hne : (match priorAff affsRev nc id with | .some c ts => affNonnegUb facts c ts | .none => { fst := 0, snd := 0 }).fst ≠ 1 :=
        (bit_ne1 hAffLe).mp hne1
      have hfEq0 : fuel = 0 := (natV_eq_iff hfuel (canon_of_lt (n := 0) (by omega))).mp hf0
      subst hfEq0 hr hh
      rw [nodeNonnegUb_aff_ne1_zero nodes nc affsRev facts id hne]
      exact ⟨ext1, rfl⟩
    | other_other_Add_n1 =>
      rename_i seg hne1 hfne elkp hsub1 rec1 hsub2 rec2 hadd1 eu24 hmOk hr hadd2 hmVal hh _
      obtain ⟨ext1, et⟩ := hSegAff seg hav hf
      obtain ⟨rfl, rfl⟩ := tuple2 et
      have hne : (match priorAff affsRev nc id with | .some c ts => affNonnegUb facts c ts | .none => { fst := 0, snd := 0 }).fst ≠ 1 :=
        (bit_ne1 hAffLe).mp hne1
      cases fuel with
      | zero => exact (hfne rfl).elim
      | succ f =>
        obtain ⟨rfl, -, hnd, hmem⟩ := lookupSysNode' (canon16 hid) (repSysNodes_mono ext1 hns) elkp
        have hdk := hdag _ hmem
        have hsubf : evalBinOp .sub (natV (f + 1) : SourceValue F) (.field 1) = .ok (natV f) := by
          simp [natV, sub_field]
        rw [hsubf] at hsub1 hsub2; cases hsub1; cases hsub2
        have hfC : Canon f := by unfold Canon at hfuel ⊢; omega
        revert hnd hdk
        cases heNd : sysNodeLookup nodes id with
        | add x y =>
          rintro ⟨hv, -, -⟩ ⟨hx16, hy16⟩
          simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv
          obtain ⟨rfl, rfl⟩ := hv
          obtain ⟨ext2, et1⟩ := node_nonneg_ub_refines f hfC hnc hx16 hlen
            (repSysNodes_mono ext1 hns) hdag (repOptAffList_mono ext1 hav) (repBoolFacts_mono ext1 hf) rec1
          obtain ⟨eo1, rfl⟩ := tuple2 et1
          have inv1 := nodeNonnegUb_inv nodes nc affsRev facts f x
          have hr1_1 : (nodeNonnegUb nodes nc affsRev facts x f).fst = 1 := (bit_eq1 inv1.1).mp eo1.symm
          obtain ⟨ext3, et2⟩ := node_nonneg_ub_refines f hfC hnc hy16 hlen
            (repSysNodes_mono (ext1.trans ext2) hns) hdag
            (repOptAffList_mono (ext1.trans ext2) hav) (repBoolFacts_mono (ext1.trans ext2) hf) rec2
          obtain ⟨rfl, rfl⟩ := tuple2 et2
          have inv2 := nodeNonnegUb_inv nodes nc affsRev facts f y
          obtain rfl := byte_add_natV hadd1
          obtain rfl := byte_add_natV hadd2
          have hsC : Canon ((nodeNonnegUb nodes nc affsRev facts x f).snd +
              (nodeNonnegUb nodes nc affsRev facts y f).snd) := canon_of_lt (by omega)
          obtain ⟨rfl, rfl⟩ := field_le_u24_refines hsC eu24
          obtain rfl := byte_mul_natV hmOk
          obtain rfl := byte_mul_natV hmVal
          subst hr hh
          refine ⟨(ext1.trans ext2).trans ext3, ?_⟩
          rw [nodeNonnegUb_aff_ne1_succ nodes nc affsRev facts id f hne, heNd]
          dsimp only
          set r1 := nodeNonnegUb nodes nc affsRev facts x f
          set r2 := nodeNonnegUb nodes nc affsRev facts y f
          set s := r1.snd + r2.snd
          have hokEq : r2.fst * fieldLeU24 s = if r2.fst == 1 && fieldLeU24 s == 1 then 1 else 0 := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp inv2.1 with e1 | e1 <;>
              rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (fieldLeU24_le_one s) with e2 | e2 <;> simp [e1, e2]
          have hvalEq : r2.fst * fieldLeU24 s * s = if r2.fst == 1 && fieldLeU24 s == 1 then s else 0 := by
            rw [hokEq]; split <;> simp
          simp only [hr1_1, beq_self_eq_true, ↓reduceIte, hokEq, hvalEq]
          by_cases hcond : r2.fst = 1 ∧ fieldLeU24 s = 1 <;> simp [hcond, natV]
        | _ =>
          intro hnd _; exfalso
          first | (obtain ⟨hv, -⟩ := hnd; exact ctor_ne (by decide) hv) | exact ctor_ne (by decide) hnd
    | other_other_Add_other =>
      rename_i seg hne1 hfne elkp hsub1 rec1 hok1Ne hr hh _
      obtain ⟨ext1, et⟩ := hSegAff seg hav hf
      obtain ⟨rfl, rfl⟩ := tuple2 et
      have hne : (match priorAff affsRev nc id with | .some c ts => affNonnegUb facts c ts | .none => { fst := 0, snd := 0 }).fst ≠ 1 :=
        (bit_ne1 hAffLe).mp hne1
      cases fuel with
      | zero => exact (hfne rfl).elim
      | succ f =>
        obtain ⟨rfl, -, hnd, hmem⟩ := lookupSysNode' (canon16 hid) (repSysNodes_mono ext1 hns) elkp
        have hdk := hdag _ hmem
        have hsubf : evalBinOp .sub (natV (f + 1) : SourceValue F) (.field 1) = .ok (natV f) := by
          simp [natV, sub_field]
        rw [hsubf] at hsub1; cases hsub1
        have hfC : Canon f := by unfold Canon at hfuel ⊢; omega
        revert hnd hdk
        cases heNd : sysNodeLookup nodes id with
        | add x y =>
          rintro ⟨hv, -, -⟩ ⟨hx16, -⟩
          simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv
          obtain ⟨rfl, rfl⟩ := hv
          obtain ⟨ext2, et1⟩ := node_nonneg_ub_refines f hfC hnc hx16 hlen
            (repSysNodes_mono ext1 hns) hdag (repOptAffList_mono ext1 hav) (repBoolFacts_mono ext1 hf) rec1
          obtain ⟨rfl, rfl⟩ := tuple2 et1
          have inv1 := nodeNonnegUb_inv nodes nc affsRev facts f x
          have hr1Ne : (nodeNonnegUb nodes nc affsRev facts x f).fst ≠ 1 := (bit_ne1 inv1.1).mp hok1Ne
          subst hr hh
          refine ⟨ext1.trans ext2, ?_⟩
          rw [nodeNonnegUb_aff_ne1_succ nodes nc affsRev facts id f hne, heNd]
          simp [hr1Ne, natV]
        | _ =>
          intro hnd _; exfalso
          first | (obtain ⟨hv, -⟩ := hnd; exact ctor_ne (by decide) hv) | exact ctor_ne (by decide) hnd
    | other_other_Mul_n1 =>
      rename_i seg hne1 hfne elkp hsub1 rec1 hsub2 rec2 hmul1 eu24 hmOk hr hmul2 hmVal hh _
      obtain ⟨ext1, et⟩ := hSegAff seg hav hf
      obtain ⟨rfl, rfl⟩ := tuple2 et
      have hne : (match priorAff affsRev nc id with | .some c ts => affNonnegUb facts c ts | .none => { fst := 0, snd := 0 }).fst ≠ 1 :=
        (bit_ne1 hAffLe).mp hne1
      cases fuel with
      | zero => exact (hfne rfl).elim
      | succ f =>
        obtain ⟨rfl, -, hnd, hmem⟩ := lookupSysNode' (canon16 hid) (repSysNodes_mono ext1 hns) elkp
        have hdk := hdag _ hmem
        have hsubf : evalBinOp .sub (natV (f + 1) : SourceValue F) (.field 1) = .ok (natV f) := by
          simp [natV, sub_field]
        rw [hsubf] at hsub1 hsub2; cases hsub1; cases hsub2
        have hfC : Canon f := by unfold Canon at hfuel ⊢; omega
        revert hnd hdk
        cases heNd : sysNodeLookup nodes id with
        | mul x y =>
          rintro ⟨hv, -, -⟩ ⟨hx16, hy16⟩
          simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv
          obtain ⟨rfl, rfl⟩ := hv
          obtain ⟨ext2, et1⟩ := node_nonneg_ub_refines f hfC hnc hx16 hlen
            (repSysNodes_mono ext1 hns) hdag (repOptAffList_mono ext1 hav) (repBoolFacts_mono ext1 hf) rec1
          obtain ⟨eo1, rfl⟩ := tuple2 et1
          have inv1 := nodeNonnegUb_inv nodes nc affsRev facts f x
          have hr1_1 : (nodeNonnegUb nodes nc affsRev facts x f).fst = 1 := (bit_eq1 inv1.1).mp eo1.symm
          obtain ⟨ext3, et2⟩ := node_nonneg_ub_refines f hfC hnc hy16 hlen
            (repSysNodes_mono (ext1.trans ext2) hns) hdag
            (repOptAffList_mono (ext1.trans ext2) hav) (repBoolFacts_mono (ext1.trans ext2) hf) rec2
          obtain ⟨rfl, rfl⟩ := tuple2 et2
          have inv2 := nodeNonnegUb_inv nodes nc affsRev facts f y
          obtain rfl := byte_mul_natV hmul1
          obtain rfl := byte_mul_natV hmul2
          have hpLt : (nodeNonnegUb nodes nc affsRev facts x f).snd *
              (nodeNonnegUb nodes nc affsRev facts y f).snd ≤ 2 ^ 48 := by
            have := Nat.mul_le_mul inv1.2 inv2.2; simpa using this
          have hpC : Canon ((nodeNonnegUb nodes nc affsRev facts x f).snd *
              (nodeNonnegUb nodes nc affsRev facts y f).snd) := by
            unfold Canon; rw [p_eq]; omega
          obtain ⟨rfl, rfl⟩ := field_le_u24_refines hpC eu24
          obtain rfl := byte_mul_natV hmOk
          obtain rfl := byte_mul_natV hmVal
          subst hr hh
          refine ⟨(ext1.trans ext2).trans ext3, ?_⟩
          rw [nodeNonnegUb_aff_ne1_succ nodes nc affsRev facts id f hne, heNd]
          dsimp only
          set r1 := nodeNonnegUb nodes nc affsRev facts x f
          set r2 := nodeNonnegUb nodes nc affsRev facts y f
          set pr := r1.snd * r2.snd
          have hokEq : r2.fst * fieldLeU24 pr = if r2.fst == 1 && fieldLeU24 pr == 1 then 1 else 0 := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp inv2.1 with e1 | e1 <;>
              rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (fieldLeU24_le_one pr) with e2 | e2 <;> simp [e1, e2]
          have hvalEq : r2.fst * fieldLeU24 pr * pr = if r2.fst == 1 && fieldLeU24 pr == 1 then pr else 0 := by
            rw [hokEq]; split <;> simp
          simp only [hr1_1, beq_self_eq_true, ↓reduceIte, hokEq, hvalEq]
          by_cases hcond : r2.fst = 1 ∧ fieldLeU24 pr = 1 <;> simp [hcond, natV]
        | _ =>
          intro hnd _; exfalso
          first | (obtain ⟨hv, -⟩ := hnd; exact ctor_ne (by decide) hv) | exact ctor_ne (by decide) hnd
    | other_other_Mul_other =>
      rename_i seg hne1 hfne elkp hsub1 rec1 hok1Ne hr hh _
      obtain ⟨ext1, et⟩ := hSegAff seg hav hf
      obtain ⟨rfl, rfl⟩ := tuple2 et
      have hne : (match priorAff affsRev nc id with | .some c ts => affNonnegUb facts c ts | .none => { fst := 0, snd := 0 }).fst ≠ 1 :=
        (bit_ne1 hAffLe).mp hne1
      cases fuel with
      | zero => exact (hfne rfl).elim
      | succ f =>
        obtain ⟨rfl, -, hnd, hmem⟩ := lookupSysNode' (canon16 hid) (repSysNodes_mono ext1 hns) elkp
        have hdk := hdag _ hmem
        have hsubf : evalBinOp .sub (natV (f + 1) : SourceValue F) (.field 1) = .ok (natV f) := by
          simp [natV, sub_field]
        rw [hsubf] at hsub1; cases hsub1
        have hfC : Canon f := by unfold Canon at hfuel ⊢; omega
        revert hnd hdk
        cases heNd : sysNodeLookup nodes id with
        | mul x y =>
          rintro ⟨hv, -, -⟩ ⟨hx16, -⟩
          simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv
          obtain ⟨rfl, rfl⟩ := hv
          obtain ⟨ext2, et1⟩ := node_nonneg_ub_refines f hfC hnc hx16 hlen
            (repSysNodes_mono ext1 hns) hdag (repOptAffList_mono ext1 hav) (repBoolFacts_mono ext1 hf) rec1
          obtain ⟨rfl, rfl⟩ := tuple2 et1
          have inv1 := nodeNonnegUb_inv nodes nc affsRev facts f x
          have hr1Ne : (nodeNonnegUb nodes nc affsRev facts x f).fst ≠ 1 := (bit_ne1 inv1.1).mp hok1Ne
          subst hr hh
          refine ⟨ext1.trans ext2, ?_⟩
          rw [nodeNonnegUb_aff_ne1_succ nodes nc affsRev facts id f hne, heNd]
          simp [hr1Ne, natV]
        | _ =>
          intro hnd _; exfalso
          first | (obtain ⟨hv, -⟩ := hnd; exact ctor_ne (by decide) hv) | exact ctor_ne (by decide) hnd
    | other_other_other =>
      rename_i seg hne1 hfne elkp hneA hneM hr hh _
      obtain ⟨ext1, et⟩ := hSegAff seg hav hf
      obtain ⟨rfl, rfl⟩ := tuple2 et
      have hne : (match priorAff affsRev nc id with | .some c ts => affNonnegUb facts c ts | .none => { fst := 0, snd := 0 }).fst ≠ 1 :=
        (bit_ne1 hAffLe).mp hne1
      cases fuel with
      | zero => exact (hfne rfl).elim
      | succ f =>
        obtain ⟨rfl, -, hnd, -⟩ := lookupSysNode' (canon16 hid) (repSysNodes_mono ext1 hns) elkp
        subst hr hh
        refine ⟨ext1, ?_⟩
        rw [nodeNonnegUb_aff_ne1_succ nodes nc affsRev facts id f hne]
        cases heNd : sysNodeLookup nodes id with
        | add a b => rw [heNd] at hnd; obtain ⟨hv, -⟩ := hnd; exact (hneA [natV a, natV b] rfl hv).elim
        | mul a b => rw [heNd] at hnd; obtain ⟨hv, -⟩ := hnd; exact (hneM [natV a, natV b] rfl hv).elim
        | _ => rfl

end Refine.StarkVerifier
