import IxCCAiur.Compression.Refine.StarkVerifier.BoundsAff

/-! # Boolean / disjointness fact extractor (`Refine.StarkVerifier.BoundsBoolFacts`)

Refinement proofs for `StarkVerifier::build_bool_facts`, `empty_bool_facts`, and all of their
callees (`aff_single_var`, `aff_one_minus_var`, `aff_uniform_vars`, `aff_uniform_cols`,
`aff_var_minus_const`, `aff_drop_term`, `aff_nodes_append`, `collect_mul_factors`,
`process_pair_dir`, `process_pair`, `scan_zeros_facts`, `zwo_step_inner`, `zwo_step`,
`zwo_close`, `aff_terms_zwo`, `aff_vanishes_at`, `try_lift_triple_perm`, `lift_triples`,
`all_in_list`, `add_pairs_with`, `add_clique_pairs`, `add_zwo_list`, `split_lin_sb`,
`lift_lins`, `lift_excls`, `lift_tags_inner`, `lift_tags`). -/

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

private theorem glEq1_add1_false (x : Nat) :
    ¬ (glEq x 1 = 1 ∧ glIsZero (glAdd x 1) = 1) := by
  rintro ⟨h1, h2⟩
  have hp : p = 18446744069414584321 := rfl
  unfold glEq at h1; unfold glIsZero glAdd at h2
  rw [glPrime_eq_p] at h1 h2
  have hm1 : x % p = 1 := by
    have : 1 % p = 1 := Nat.mod_eq_of_lt (by rw [hp]; omega)
    rw [this] at h1; split at h1 <;> simp_all
  have hm2 : (x + 1) % p = 0 := by split at h2 <;> simp_all
  have : (x + 1) % p = 2 := by
    rw [Nat.add_mod, hm1, Nat.mod_eq_of_lt (show 1 < p by rw [hp]; omega)]
    exact Nat.mod_eq_of_lt (by rw [hp]; omega)
  omega

private theorem bit_sum_eq1_iff {a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1) (hdisj : ¬ (a = 1 ∧ b = 1)) :
    a + b ≤ 1 ∧ (a + b = 1 ↔ (a == 1 || b == 1) = true) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;> simp_all

private theorem bit_sub1_natV {b : Nat} (hb : b ≤ 1) {v : SourceValue F}
    (h : evalBinOp .sub (.field 1 : SourceValue F) (natV b) = .ok v) : v = natV (1 - b) := by
  simp only [natV, sub_field, Except.ok.injEq] at h
  rw [← h, natV]; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;> simp

private theorem bit_or_eq {a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1) :
    1 - (1 - a) * (1 - b) = if a == 1 || b == 1 then 1 else 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;> simp

private theorem pairInList_le_one (ps : FieldPairList) (a b : Nat) : pairInList ps a b ≤ 1 := by
  induction ps with
  | nil => simp [pairInList]
  | cons _ _ ih => unfold pairInList; split <;> omega

private theorem affEqUpToSign_le_one (ca : Nat) (ta : AffTermList) (cb : Nat) (tb : AffTermList) :
    affEqUpToSign ca ta cb tb ≤ 1 := by
  unfold affEqUpToSign; split
  · omega
  · split <;> omega

private theorem tuple6 {a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : SourceValue F}
    (e : (Value.tuple [a1, a2, a3, a4, a5, a6] : SourceValue F) = .tuple [b1, b2, b3, b4, b5, b6]) :
    a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 ∧ a6 = b6 := by
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at e; exact e

private theorem tuple7 {a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 b5 b6 b7 : SourceValue F}
    (e : (Value.tuple [a1, a2, a3, a4, a5, a6, a7] : SourceValue F) =
      .tuple [b1, b2, b3, b4, b5, b6, b7]) :
    a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 ∧ a6 = b6 ∧ a7 = b7 := by
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at e; exact e

private theorem tuple9 {a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 b3 b4 b5 b6 b7 b8 b9 : SourceValue F}
    (e : (Value.tuple [a1, a2, a3, a4, a5, a6, a7, a8, a9] : SourceValue F) =
      .tuple [b1, b2, b3, b4, b5, b6, b7, b8, b9]) :
    a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 ∧ a6 = b6 ∧ a7 = b7 ∧ a8 = b8 ∧ a9 = b9 := by
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at e; exact e

private theorem lookupSysNode' {ns : SysNodeList} {i : Nat} {nv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hi : Canon i) (hns : RepSysNodes h ns nv)
    (ob : ObsFn W «Lists::lookup<SystemDeserialize::SysNode>» [nv, natV i] h r h' cs) :
    h' = h ∧ i < (sysNodesL ns).length ∧ RepSysNode h (sysNodeLookup ns i) r ∧
      sysNodeLookup ns i ∈ sysNodesL ns := by
  rw [lookupNode_name] at ob
  obtain ⟨rfl, hlt, hn⟩ := listLookup_obs _ hi hns ob
  have hget := sysNodeLookup_get ns i hlt
  exact ⟨rfl, hlt, hget ▸ hn, hget ▸ List.getElem_mem hlt⟩

/-! ## Affine shape extractors -/

theorem affSingleVar_le_one (c : Nat) (ts : AffTermList) : (affSingleVar c ts).fst ≤ 1 := by
  unfold affSingleVar; split
  · split
    · split <;> simp
    · simp
  · simp

theorem aff_single_var_refines {c : Nat} {ts : AffTermList} {tv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hts : RepAffTermList h ts tv)
    (ob : ObsFn W "StarkVerifier::aff_single_var" [natV c, tv] h r h' cs) :
    h' = h ∧ r = .tuple [natV (affSingleVar c ts).fst, natV (affSingleVar c ts).snd] ∧
      Canon (affSingleVar c ts).snd := by
  cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_single_var».obs ob with
  | other =>
    rename_i ez hne hr hh _
    obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez
    have hc : glIsZero c ≠ 1 := (bit_ne1 (glIsZero_le_one c)).mp hne
    exact ⟨hh, by rw [hr]; simp [affSingleVar, hc, natV],
      by simp only [affSingleVar, hc, beq_iff_eq, ↓reduceIte]; exact canon_of_lt (n := 0) (by omega)⟩
  | n1_other =>
    rename_i ez ld hne hr hh _
    obtain ⟨rfl, hez⟩ := fields_is_zero_natV ez
    obtain rfl := affTermL_not_cons' hts ld hne
    exact ⟨hh, by rw [hr]; simp [affSingleVar, natV],
      by simp only [affSingleVar]; split_ifs <;> exact canon_of_lt (n := 0) (by omega)⟩
  | n1_Cons_other =>
    rename_i ez ld1 ld2 hne hr hh _
    obtain ⟨rfl, -⟩ := fields_is_zero_natV ez
    obtain ⟨t0, r1, rfl, -, hr1⟩ := affTermL_cons hts ld1
    obtain ⟨_, _, rfl⟩ := affTermL_not_nil hr1 ld2 (fun e => hne [] rfl e)
    exact ⟨hh, by rw [hr]; simp [affSingleVar, natV],
      by simp only [affSingleVar]; split_ifs <;> exact canon_of_lt (n := 0) (by omega)⟩
  | n1_Cons_Nil =>
    rename_i ez ld1 ld2 subV ez1 addV ez2 hadd hr hmul hh _
    obtain ⟨rfl, hez⟩ := fields_is_zero_natV ez
    have hc0 : glIsZero c = 1 := (bit_eq1 (glIsZero_le_one c)).mp hez.symm
    obtain ⟨t0, r1, rfl, ⟨ht0v, ht0c, -⟩, hr1⟩ := affTermL_cons hts ld1
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at ht0v
    obtain ⟨rfl, rfl⟩ := ht0v
    obtain rfl := affTermL_nil hr1 ld2
    rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at subV; cases subV
    obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez1; rw [glIsZero_sub_eq_glEq] at hadd
    rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glAdd] at addV; cases addV
    obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez2
    obtain rfl := byte_add_natV hadd
    obtain rfl := byte_mul_natV hmul
    subst hr hh
    have h1 := glEq_le_one t0.coeff 1
    have h2 := glIsZero_le_one (glAdd t0.coeff 1)
    have hdisj := glEq1_add1_false t0.coeff
    refine ⟨rfl, ?_, ?_⟩
    · simp only [affSingleVar, hc0, beq_self_eq_true, ↓reduceIte]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h1 | h1 <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with h2 | h2
      · simp [h1, h2, natV]
      · simp [h1, h2, natV]
      · simp [h1, h2, natV]
      · exact (hdisj ⟨h1, h2⟩).elim
    · simp only [affSingleVar, hc0, beq_self_eq_true, ↓reduceIte]
      split_ifs
      · exact canon16 ht0c
      · exact canon_of_lt (n := 0) (by omega)

theorem affOneMinusVar_le_one (c : Nat) (ts : AffTermList) : (affOneMinusVar c ts).fst ≤ 1 := by
  unfold affOneMinusVar; split
  · split <;> simp
  · simp

theorem aff_one_minus_var_refines {c : Nat} {ts : AffTermList} {tv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hts : RepAffTermList h ts tv)
    (ob : ObsFn W "StarkVerifier::aff_one_minus_var" [natV c, tv] h r h' cs) :
    h' = h ∧ r = .tuple [natV (affOneMinusVar c ts).fst, natV (affOneMinusVar c ts).snd] ∧
      Canon (affOneMinusVar c ts).snd := by
  cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_one_minus_var».obs ob with
  | other =>
    rename_i ld hne hr hh _
    obtain rfl := affTermL_not_cons' hts ld hne
    exact ⟨hh, by rw [hr]; rfl, canon_of_lt (n := 0) (by omega)⟩
  | Cons_other =>
    rename_i ld1 ld2 hne hr hh _
    obtain ⟨t0, r1, rfl, -, hr1⟩ := affTermL_cons hts ld1
    obtain ⟨_, _, rfl⟩ := affTermL_not_nil hr1 ld2 (fun e => hne [] rfl e)
    exact ⟨hh, by rw [hr]; rfl, canon_of_lt (n := 0) (by omega)⟩
  | Cons_Nil =>
    rename_i ld1 ld2 subC ezC1 addV ezV1 mul1 addC ezC2 subV ezV2 mul2 add12 hr hmul hh _
    obtain ⟨t0, r1, rfl, ⟨ht0v, ht0c, -⟩, hr1⟩ := affTermL_cons hts ld1
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at ht0v
    obtain ⟨rfl, rfl⟩ := ht0v
    obtain rfl := affTermL_nil hr1 ld2
    rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at subC; cases subC
    obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezC1; rw [glIsZero_sub_eq_glEq] at mul1
    rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glAdd] at addV; cases addV
    obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezV1
    obtain rfl := byte_mul_natV mul1
    rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glAdd] at addC; cases addC
    obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezC2
    rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at subV; cases subV
    obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezV2; rw [glIsZero_sub_eq_glEq] at mul2
    obtain rfl := byte_mul_natV mul2
    obtain rfl := byte_add_natV add12
    obtain rfl := byte_mul_natV hmul
    subst hr hh
    have h1 := glEq_le_one c 1
    have h2 := glIsZero_le_one (glAdd t0.coeff 1)
    have h3 := glIsZero_le_one (glAdd c 1)
    have h4 := glEq_le_one t0.coeff 1
    have hdisj := glEq1_add1_false c
    refine ⟨rfl, ?_, ?_⟩
    · simp only [affOneMinusVar]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h1 | h1 <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with h2 | h2 <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with h3 | h3 <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4 with h4 | h4 <;>
        first | exact (hdisj ⟨h1, h3⟩).elim | simp [h1, h2, h3, h4, natV]
    · simp only [affOneMinusVar]
      split_ifs
      · exact canon16 ht0c
      · exact canon_of_lt (n := 0) (by omega)

theorem affUniformVars_ok_le (ts : AffTermList) (expV : Nat) : (affUniformVars ts expV).ok ≤ 1 := by
  induction ts with
  | nil => simp [affUniformVars]
  | cons _ _ ih => unfold affUniformVars; split <;> [exact ih; simp]

theorem aff_uniform_vars_refines (ts : AffTermList) : ∀ {expV : Nat} {tv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, RepAffTermList h ts tv →
    ObsFn W "StarkVerifier::aff_uniform_vars" [tv, natV expV] h r h' cs →
    Heap.Extends h h' ∧ ∃ cv, r = .tuple [natV (affUniformVars ts expV).ok, cv] ∧
      RepNatList h' (affUniformVars ts expV).cols cv := by
  induction ts with
  | nil =>
    intro expV tv r h h' cs hts ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_uniform_vars».obs ob with
    | Nil =>
      rename_i _ hr hm hh _
      subst hr hm hh
      exact ⟨Heap.Extends.snoc _ _, _, rfl, natL_store_nil h⟩
    | Cons_n1 => rename_i ld _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := affTermL_cons hts ld; cases he
    | Cons_other => rename_i ld _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := affTermL_cons hts ld; cases he
  | cons t0 rest ih =>
    intro expV tv r h h' cs hts ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_uniform_vars».obs ob with
    | Nil => rename_i ld _ _ _ _; cases affTermL_nil hts ld
    | Cons_n1 =>
      rename_i ld hsub ez rec hr hm hh _
      obtain ⟨t0', rest', he, ⟨ht0v, ht0c, -⟩, hrest⟩ := affTermL_cons hts ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at ht0v
      obtain ⟨rfl, rfl⟩ := ht0v
      rw [natV_glSub] at hsub; cases hsub
      obtain ⟨rfl, hez⟩ := fields_is_zero_natV ez
      rw [glIsZero_sub_eq_glEq] at hez
      have heq : glEq t0.coeff expV = 1 := (bit_eq1 (glEq_le_one _ _)).mp hez.symm
      obtain ⟨ext, cv, et, hcv⟩ := ih hrest rec
      obtain ⟨rfl, rfl⟩ := tuple2 et
      subst hr hm hh
      simp only [affUniformVars, heq, beq_self_eq_true, ↓reduceIte]
      exact ⟨ext.trans (Heap.Extends.snoc _ _), _, rfl, natL_store_cons (canon16 ht0c) hcv⟩
    | Cons_other =>
      rename_i ld hsub ez hne hr hm hh _
      obtain ⟨t0', rest', he, ⟨ht0v, -, -⟩, -⟩ := affTermL_cons hts ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at ht0v
      obtain ⟨rfl, rfl⟩ := ht0v
      rw [natV_glSub] at hsub; cases hsub
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez
      rw [glIsZero_sub_eq_glEq] at hne
      have hne' : glEq t0.coeff expV ≠ 1 := (bit_ne1 (glEq_le_one _ _)).mp hne
      subst hr hm hh
      simp only [affUniformVars, hne', beq_iff_eq, ↓reduceIte]
      exact ⟨Heap.Extends.snoc _ _, _, rfl, natL_store_nil _⟩

theorem affUniformCols_ok_le (c : Nat) (ts : AffTermList) : (affUniformCols c ts).ok ≤ 1 := by
  unfold affUniformCols; split
  · split
    · split
      · exact affUniformVars_ok_le _ _
      · simp
    · simp
  · simp

theorem aff_uniform_cols_refines {c : Nat} {ts : AffTermList} {tv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hts : RepAffTermList h ts tv)
    (ob : ObsFn W "StarkVerifier::aff_uniform_cols" [natV c, tv] h r h' cs) :
    Heap.Extends h h' ∧ ∃ cv, r = .tuple [natV (affUniformCols c ts).ok, cv] ∧
      RepNatList h' (affUniformCols c ts).cols cv := by
  cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_uniform_cols».obs ob with
  | other =>
    rename_i ez hne hr hm hh _
    obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez
    have hc : glIsZero c ≠ 1 := (bit_ne1 (glIsZero_le_one c)).mp hne
    subst hr hm hh
    simp only [affUniformCols, hc, beq_iff_eq, ↓reduceIte]
    exact ⟨Heap.Extends.snoc _ _, _, rfl, natL_store_nil _⟩
  | n1_other =>
    rename_i ez ld hne hr hm hh _
    obtain ⟨rfl, hez⟩ := fields_is_zero_natV ez
    have hc : glIsZero c = 1 := (bit_eq1 (glIsZero_le_one c)).mp hez.symm
    obtain rfl := affTermL_not_cons' hts ld hne
    subst hr hm hh
    simp only [affUniformCols, hc, beq_self_eq_true, ↓reduceIte]
    exact ⟨Heap.Extends.snoc _ _, _, rfl, natL_store_nil _⟩
  | n1_Cons_n1 =>
    rename_i ez ld subV ez1 addV ez2 hadd euv _
    obtain ⟨rfl, hez⟩ := fields_is_zero_natV ez
    have hc : glIsZero c = 1 := (bit_eq1 (glIsZero_le_one c)).mp hez.symm
    obtain ⟨t0, rest, rfl, ⟨ht0v, -, -⟩, -⟩ := affTermL_cons hts ld
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at ht0v
    obtain ⟨rfl, rfl⟩ := ht0v
    rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at subV; cases subV
    obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez1; rw [glIsZero_sub_eq_glEq] at hadd
    rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glAdd] at addV; cases addV
    obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez2
    have ha := byte_add_natV hadd
    have ⟨hle, hiff⟩ := bit_sum_eq1_iff (glEq_le_one t0.coeff 1) (glIsZero_le_one (glAdd t0.coeff 1))
      (glEq1_add1_false t0.coeff)
    have hpm : (glEq t0.coeff 1 == 1 || glIsZero (glAdd t0.coeff 1) == 1) = true :=
      hiff.mp ((bit_eq1 hle).mp ha.symm)
    obtain ⟨ext, cv, hr, hcv⟩ := aff_uniform_vars_refines (.cons t0 rest) hts euv
    exact ⟨ext, cv, by simpa [affUniformCols, hc, hpm] using hr,
      by simpa [affUniformCols, hc, hpm] using hcv⟩
  | n1_Cons_other =>
    rename_i ez ld subV ez1 addV ez2 hadd hne hr hm hh _
    obtain ⟨rfl, hez⟩ := fields_is_zero_natV ez
    have hc : glIsZero c = 1 := (bit_eq1 (glIsZero_le_one c)).mp hez.symm
    obtain ⟨t0, rest, rfl, ⟨ht0v, -, -⟩, -⟩ := affTermL_cons hts ld
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at ht0v
    obtain ⟨rfl, rfl⟩ := ht0v
    rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at subV; cases subV
    obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez1; rw [glIsZero_sub_eq_glEq] at hadd
    rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glAdd] at addV; cases addV
    obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez2
    obtain rfl := byte_add_natV hadd
    have ⟨hle, hiff⟩ := bit_sum_eq1_iff (glEq_le_one t0.coeff 1) (glIsZero_le_one (glAdd t0.coeff 1))
      (glEq1_add1_false t0.coeff)
    have hpm : (glEq t0.coeff 1 == 1 || glIsZero (glAdd t0.coeff 1) == 1) = false := by
      cases hb : (glEq t0.coeff 1 == 1 || glIsZero (glAdd t0.coeff 1) == 1)
      · rfl
      · exact ((bit_ne1 hle).mp hne (hiff.mpr hb)).elim
    subst hr hm hh
    simp only [affUniformCols, hc, hpm, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨Heap.Extends.snoc _ _, _, rfl, natL_store_nil _⟩

theorem affVarMinusConst_ok_le (c : Nat) (ts : AffTermList) : (affVarMinusConst c ts).ok ≤ 1 := by
  unfold affVarMinusConst; split
  · split
    · simp
    · split <;> simp
  · simp

theorem aff_var_minus_const_refines {c : Nat} {ts : AffTermList} {tv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hc : Canon c) (hts : RepAffTermList h ts tv)
    (ob : ObsFn W "StarkVerifier::aff_var_minus_const" [natV c, tv] h r h' cs) :
    h' = h ∧ r = .tuple [natV (affVarMinusConst c ts).ok, natV (affVarMinusConst c ts).col,
      natV (affVarMinusConst c ts).val] ∧
      Canon (affVarMinusConst c ts).col ∧ Canon (affVarMinusConst c ts).val := by
  cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_var_minus_const».obs ob with
  | other =>
    rename_i ld hne hr hh _
    obtain rfl := affTermL_not_cons' hts ld hne
    exact ⟨hh, by rw [hr]; rfl, canon_of_lt (n := 0) (by omega), canon_of_lt (n := 0) (by omega)⟩
  | Cons_other =>
    rename_i ld1 ld2 hne hr hh _
    obtain ⟨t0, r1, rfl, -, hr1⟩ := affTermL_cons hts ld1
    obtain ⟨_, _, rfl⟩ := affTermL_not_nil hr1 ld2 (fun e => hne [] rfl e)
    exact ⟨hh, by rw [hr]; rfl, canon_of_lt (n := 0) (by omega), canon_of_lt (n := 0) (by omega)⟩
  | Cons_Nil_n1 =>
    rename_i ld1 ld2 subV ez1 hr hneg hh _
    obtain ⟨t0, r1, rfl, ⟨ht0v, ht0c, -⟩, hr1⟩ := affTermL_cons hts ld1
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at ht0v
    obtain ⟨rfl, rfl⟩ := ht0v
    obtain rfl := affTermL_nil hr1 ld2
    rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at subV; cases subV
    obtain ⟨rfl, hez⟩ := fields_is_zero_natV ez1; rw [glIsZero_sub_eq_glEq] at hez
    have h1 : glEq t0.coeff 1 = 1 := (bit_eq1 (glEq_le_one _ _)).mp hez.symm
    rw [natV_glNeg] at hneg; cases hneg
    subst hr hh
    exact ⟨rfl, by simp [affVarMinusConst, h1, natV],
      by simpa [affVarMinusConst, h1] using canon16 ht0c,
      by simpa [affVarMinusConst, h1] using glNeg_canon c⟩
  | Cons_Nil_other_n1 =>
    rename_i ld1 ld2 subV ez1 hne1 addV ez2 hr hh _
    obtain ⟨t0, r1, rfl, ⟨ht0v, ht0c, -⟩, hr1⟩ := affTermL_cons hts ld1
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at ht0v
    obtain ⟨rfl, rfl⟩ := ht0v
    obtain rfl := affTermL_nil hr1 ld2
    rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at subV; cases subV
    obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez1; rw [glIsZero_sub_eq_glEq] at hne1
    have hne : glEq t0.coeff 1 ≠ 1 := (bit_ne1 (glEq_le_one _ _)).mp hne1
    rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glAdd] at addV; cases addV
    obtain ⟨rfl, hez2⟩ := fields_is_zero_natV ez2
    have h2 : glIsZero (glAdd t0.coeff 1) = 1 := (bit_eq1 (glIsZero_le_one _)).mp hez2.symm
    subst hr hh
    exact ⟨rfl, by simp [affVarMinusConst, hne, h2, natV],
      by simpa [affVarMinusConst, hne, h2] using canon16 ht0c,
      by simpa [affVarMinusConst, hne, h2] using hc⟩
  | Cons_Nil_other_other =>
    rename_i ld1 ld2 subV ez1 hne1 addV ez2 hne2 hr hh _
    obtain ⟨t0, r1, rfl, ⟨ht0v, -, -⟩, hr1⟩ := affTermL_cons hts ld1
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at ht0v
    obtain ⟨rfl, rfl⟩ := ht0v
    obtain rfl := affTermL_nil hr1 ld2
    rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at subV; cases subV
    obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez1; rw [glIsZero_sub_eq_glEq] at hne1
    have hne : glEq t0.coeff 1 ≠ 1 := (bit_ne1 (glEq_le_one _ _)).mp hne1
    rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glAdd] at addV; cases addV
    obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez2
    have h2 : glIsZero (glAdd t0.coeff 1) ≠ 1 := (bit_ne1 (glIsZero_le_one _)).mp hne2
    subst hr hh
    exact ⟨rfl, by simp [affVarMinusConst, hne, h2, natV],
      by simp only [affVarMinusConst, hne, h2, beq_iff_eq, ↓reduceIte]; exact canon_of_lt (n := 0) (by omega),
      by simp only [affVarMinusConst, hne, h2, beq_iff_eq, ↓reduceIte]; exact canon_of_lt (n := 0) (by omega)⟩

theorem affDropTerm_ok_le (ts : AffTermList) (u uCoeff : Nat) :
    (affDropTerm ts u uCoeff).ok ≤ 1 := by
  induction ts with
  | nil => simp [affDropTerm]
  | cons _ _ ih => unfold affDropTerm; split <;> [simp; exact ih]

theorem aff_drop_term_refines (ts : AffTermList) : ∀ {u uCoeff : Nat} {tv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, Canon u → RepAffTermList h ts tv →
    ObsFn W "StarkVerifier::aff_drop_term" [tv, natV u, natV uCoeff] h r h' cs →
    Heap.Extends h h' ∧ ∃ rv, r = .tuple [natV (affDropTerm ts u uCoeff).ok, rv] ∧
      RepAffTermList h' (affDropTerm ts u uCoeff).terms rv := by
  induction ts with
  | nil =>
    intro u uCoeff tv r h h' cs _ hts ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_drop_term».obs ob with
    | Nil =>
      rename_i _ hr hm hh _
      subst hr hm hh
      exact ⟨Heap.Extends.snoc _ _, _, rfl, repList_store_nil h⟩
    | Cons_n1 => rename_i ld _ _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := affTermL_cons hts ld; cases he
    | Cons_other => rename_i ld _ _ _ _ _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := affTermL_cons hts ld; cases he
  | cons t0 rest ih =>
    intro u uCoeff tv r h h' cs hu hts ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_drop_term».obs ob with
    | Nil => rename_i ld _ _ _ _; cases affTermL_nil hts ld
    | Cons_n1 =>
      rename_i ld subC ezC subV ezV hmul hr hh _
      obtain ⟨t0', rest', he, ⟨ht0v, ht0c, -⟩, hrest⟩ := affTermL_cons hts ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at ht0v
      obtain ⟨rfl, rfl⟩ := ht0v
      rw [natV_glSub] at subC subV; cases subC; cases subV
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezC
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezV
      rw [glIsZero_sub_eq_glEq, glIsZero_sub_eq_glEq] at hmul
      have hm := byte_mul_natV hmul
      have hm1 : glEq t0.col u * glEq t0.coeff uCoeff = 1 :=
        (bit_eq1 (bit_mul_le_one (glEq_le_one _ _) (glEq_le_one _ _))).mp hm.symm
      obtain ⟨h1, h2⟩ := bit_mul_eq_one (glEq_le_one _ _) hm1
      have hcol : t0.col = u := (glEq_canon_iff (canon16 ht0c) hu).mp h1
      subst hr hh
      simp only [affDropTerm, hcol, h2, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      exact ⟨Heap.Extends.refl _, _, rfl, hrest⟩
    | Cons_other =>
      rename_i ld subC ezC subV ezV hmul hne rec hr hm hh _
      obtain ⟨t0', rest', he, ⟨ht0v, ht0c, ht0k⟩, hrest⟩ := affTermL_cons hts ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at ht0v
      obtain ⟨rfl, rfl⟩ := ht0v
      rw [natV_glSub] at subC subV; cases subC; cases subV
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezC
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezV
      rw [glIsZero_sub_eq_glEq, glIsZero_sub_eq_glEq] at hmul
      obtain rfl := byte_mul_natV hmul
      have hnot : (t0.col == u && glEq t0.coeff uCoeff == 1) = false := by
        cases hc : (t0.col == u && glEq t0.coeff uCoeff == 1)
        · rfl
        · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at hc
          apply hne; rw [(glEq_canon_iff (canon16 ht0c) hu).mpr hc.1, hc.2]; rfl
      obtain ⟨ext, rv, et, hrv⟩ := ih hu hrest rec
      obtain ⟨rfl, rfl⟩ := tuple2 et
      subst hr hm hh
      simp only [affDropTerm, hnot, Bool.false_eq_true, ↓reduceIte]
      exact ⟨ext.trans (Heap.Extends.snoc _ _), _, rfl,
        repList_store_cons repAffTerm_mono ⟨rfl, ht0c, ht0k⟩ hrv⟩

/-! ## `aff_nodes_append`, `collect_mul_factors` -/

theorem affNodesAppend_len (a b : AffNodeList) :
    (affNodesL (affNodesAppend a b)).length = (affNodesL a).length + (affNodesL b).length := by
  induction a with
  | nil => simp [affNodesAppend, affNodesL]
  | cons _ rest ih => simp [affNodesAppend, affNodesL, ih]; omega

theorem aff_nodes_append_refines (a : AffNodeList) : ∀ {b : AffNodeList} {av bv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, RepAffNodeList h a av → RepAffNodeList h b bv →
    ObsFn W "StarkVerifier::aff_nodes_append" [av, bv] h r h' cs →
    Heap.Extends h h' ∧ RepAffNodeList h' (affNodesAppend a b) r := by
  induction a with
  | nil =>
    intro b av bv r h h' cs ha hb ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_nodes_append».obs ob with
    | Nil => rename_i _ hr hh _; subst hr hh; exact ⟨Heap.Extends.refl _, hb⟩
    | Cons => rename_i ld _ _ _ _; obtain ⟨_, _, he, -⟩ := affNodeL_cons ha ld; cases he
  | cons x rest ih =>
    intro b av bv r h h' cs ha hb ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_nodes_append».obs ob with
    | Nil => rename_i ld _ _ _; cases affNodeL_nil ha ld
    | Cons =>
      rename_i ld hr hh rec _
      obtain ⟨x', rest', he, hx, hrest⟩ := affNodeL_cons ha ld; cases he
      obtain ⟨ext, hrec⟩ := ih hrest hb rec
      subst hr hh
      exact ⟨ext.trans (Heap.Extends.snoc _ _),
        repList_store_cons repAffNode_mono (repAffNode_mono ext hx) hrec⟩

theorem collectMulFactors_inv (nodes : SysNodeList) (nc : Nat) (affsRev : OptAffList) :
    ∀ (fuel id : Nat),
      let r := collectMulFactors nodes nc affsRev id fuel
      r.ok ≤ 1 ∧ r.count < 4 ∧ (r.ok = 1 → (affNodesL r.factors).length = r.count)
  | 0, id => by
    simp only [collectMulFactors]
    split <;> simp [affNodesL]
  | fuel + 1, id => by
    simp only [collectMulFactors]
    split
    · simp [affNodesL]
    · split
      · exact collectMulFactors_inv nodes nc affsRev fuel _
      · rename_i a b _
        have ih1 := collectMulFactors_inv nodes nc affsRev fuel a
        have ih2 := collectMulFactors_inv nodes nc affsRev fuel b
        split
        · rename_i hok1
          split
          · rename_i hok2
            split
            · rename_i hlt
              refine ⟨by simp, by simpa using hlt, fun _ => ?_⟩
              rw [affNodesAppend_len, ih1.2.2 (by simpa using hok1), ih2.2.2 (by simpa using hok2)]
            · simp
          · simp
        · simp
      · simp

theorem collect_mul_factors_refines : ∀ (fuel : Nat) {nodes : SysNodeList} {nc id : Nat}
    {affsRev : OptAffList} {nv av r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    Canon fuel → nc < 2 ^ 16 → id < 2 ^ 16 → (optAffsL affsRev).length = nc →
    RepSysNodes h nodes nv → (∀ nd ∈ sysNodesL nodes, NodeDagOk nd) →
    RepOptAffList h affsRev av →
    ObsFn W "StarkVerifier::collect_mul_factors" [nv, natV nc, av, natV id, natV fuel] h r h' cs →
    Heap.Extends h h' ∧
      let out := collectMulFactors nodes nc affsRev id fuel
      ∃ fv, r = .tuple [natV out.ok, natV out.count, fv] ∧ RepAffNodeList h' out.factors fv
  | fuel, nodes, nc, id, affsRev, nv, av, r, h, h', cs, hfuel, hnc, hid, hlen, hns, hdag, hav, ob => by
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::collect_mul_factors».obs ob with
    | Some =>
      rename_i epa hr hm1 hm0 hh _
      obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc hid hlen hav epa
      cases he : priorAff affsRev nc id with
      | none => rw [he] at hoa; exact (ctor_ne (by decide) hoa).elim
      | some c ts =>
        rw [he] at hoa
        obtain ⟨tv, hv, hc, hts, htsLen⟩ := hoa
        simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv
        obtain ⟨rfl, rfl⟩ := hv
        subst hr hm1 hm0 hh
        have hrep : RepAffNodeList _ (.cons { c := c, ts := ts } .nil) _ :=
          repList_store_cons repAffNode_mono
            ⟨_, rfl, hc, repAffTermList_mono (Heap.Extends.snoc _ _) hts, htsLen⟩ (repList_store_nil _)
        cases fuel with
        | zero =>
          simp only [collectMulFactors, he]
          exact ⟨(Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _), _, rfl, hrep⟩
        | succ f =>
          simp only [collectMulFactors, he]
          exact ⟨(Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _), _, rfl, hrep⟩
    | other_n0 =>
      rename_i epa hne hf0 hr hm hh _
      obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc hid hlen hav epa
      cases he : priorAff affsRev nc id with
      | some c ts => rw [he] at hoa; obtain ⟨tv, hv, -⟩ := hoa; exact (hne [natV c, tv] rfl hv).elim
      | none =>
        have hfEq0 : fuel = 0 := (natV_eq_iff hfuel (canon_of_lt (n := 0) (by omega))).mp hf0
        subst hfEq0 hr hm hh
        simp only [collectMulFactors, he]
        exact ⟨Heap.Extends.snoc _ _, _, rfl, repList_store_nil _⟩
    | other_other_Neg =>
      rename_i epa hne hfne elkp hsub rec _
      obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc hid hlen hav epa
      cases he : priorAff affsRev nc id with
      | some c ts => rw [he] at hoa; obtain ⟨tv, hv, -⟩ := hoa; exact (hne [natV c, tv] rfl hv).elim
      | none =>
        cases fuel with
        | zero => exact (hfne rfl).elim
        | succ f =>
          obtain ⟨rfl, -, hnd, hmem⟩ := lookupSysNode' (canon16 hid) hns elkp
          have hdk := hdag _ hmem
          have hsubf : evalBinOp .sub (natV (f + 1) : SourceValue F) (.field 1) = .ok (natV f) := by
            simp [natV, sub_field]
          rw [hsubf] at hsub; cases hsub
          have hfC : Canon f := by unfold Canon at hfuel ⊢; omega
          simp only [collectMulFactors, he]
          revert hnd hdk
          cases sysNodeLookup nodes id with
          | neg a =>
            rintro ⟨hv, -⟩ ha16
            simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv
            subst hv
            exact collect_mul_factors_refines f hfC hnc ha16 hlen hns hdag hav rec
          | _ =>
            intro hnd _; exfalso
            first | (obtain ⟨hv, -⟩ := hnd; exact ctor_ne (by decide) hv) | exact ctor_ne (by decide) hnd
    | other_other_Mul_n1_n1_n1 =>
      rename_i epa hne hfne elkp hsub1 rec1 hsub2 rec2 hadd elt hr eapp hh _
      obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc hid hlen hav epa
      cases he : priorAff affsRev nc id with
      | some c ts => rw [he] at hoa; obtain ⟨tv, hv, -⟩ := hoa; exact (hne [natV c, tv] rfl hv).elim
      | none =>
        cases fuel with
        | zero => exact (hfne rfl).elim
        | succ f =>
          obtain ⟨rfl, -, hnd, hmem⟩ := lookupSysNode' (canon16 hid) hns elkp
          have hdk := hdag _ hmem
          have hsubf : evalBinOp .sub (natV (f + 1) : SourceValue F) (.field 1) = .ok (natV f) := by
            simp [natV, sub_field]
          rw [hsubf] at hsub1 hsub2; cases hsub1; cases hsub2
          have hfC : Canon f := by unfold Canon at hfuel ⊢; omega
          simp only [collectMulFactors, he]
          revert hnd hdk
          cases sysNodeLookup nodes id with
          | mul a b =>
            rintro ⟨hv, -, -⟩ ⟨ha16, hb16⟩
            simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv
            obtain ⟨rfl, rfl⟩ := hv
            obtain ⟨ext1, fv1, et1, hfv1⟩ := collect_mul_factors_refines f hfC hnc ha16 hlen hns hdag hav rec1
            obtain ⟨eo1, rfl, rfl⟩ := tuple3 et1
            have inv1 := collectMulFactors_inv nodes nc affsRev f a
            have hok1 : (collectMulFactors nodes nc affsRev a f).ok = 1 := (bit_eq1 inv1.1).mp eo1.symm
            obtain ⟨ext2, fv2, et2, hfv2⟩ := collect_mul_factors_refines f hfC hnc hb16 hlen
              (repSysNodes_mono ext1 hns) hdag (repOptAffList_mono ext1 hav) rec2
            obtain ⟨eo2, rfl, rfl⟩ := tuple3 et2
            have inv2 := collectMulFactors_inv nodes nc affsRev f b
            have hok2 : (collectMulFactors nodes nc affsRev b f).ok = 1 := (bit_eq1 inv2.1).mp eo2.symm
            obtain rfl := byte_add_natV hadd
            obtain ⟨-, -, hltV, rfl⟩ := less_than_fields elt.erase
            have htotC : Canon ((collectMulFactors nodes nc affsRev a f).count +
                (collectMulFactors nodes nc affsRev b f).count) := canon_of_lt (by omega)
            have htotLt : (collectMulFactors nodes nc affsRev a f).count +
                (collectMulFactors nodes nc affsRev b f).count < 4 := by
              have hval := flag_one hltV.symm
              rw [val_natCast htotC, show (4 : F).val = 4 from rfl] at hval; exact hval
            obtain ⟨ext3, happ⟩ := aff_nodes_append_refines _ (repAffNodeList_mono ext2 hfv1) hfv2 eapp
            subst hr hh
            simp only [hok1, hok2, htotLt, beq_self_eq_true, ↓reduceIte]
            exact ⟨(ext1.trans ext2).trans ext3, _, rfl, happ⟩
          | _ =>
            intro hnd _; exfalso
            first | (obtain ⟨hv, -⟩ := hnd; exact ctor_ne (by decide) hv) | exact ctor_ne (by decide) hnd
    | other_other_Mul_n1_n1_other =>
      rename_i epa hne hfne elkp hsub1 rec1 hsub2 rec2 hadd elt hneLt hr hm hh _
      obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc hid hlen hav epa
      cases he : priorAff affsRev nc id with
      | some c ts => rw [he] at hoa; obtain ⟨tv, hv, -⟩ := hoa; exact (hne [natV c, tv] rfl hv).elim
      | none =>
        cases fuel with
        | zero => exact (hfne rfl).elim
        | succ f =>
          obtain ⟨rfl, -, hnd, hmem⟩ := lookupSysNode' (canon16 hid) hns elkp
          have hdk := hdag _ hmem
          have hsubf : evalBinOp .sub (natV (f + 1) : SourceValue F) (.field 1) = .ok (natV f) := by
            simp [natV, sub_field]
          rw [hsubf] at hsub1 hsub2; cases hsub1; cases hsub2
          have hfC : Canon f := by unfold Canon at hfuel ⊢; omega
          simp only [collectMulFactors, he]
          revert hnd hdk
          cases sysNodeLookup nodes id with
          | mul a b =>
            rintro ⟨hv, -, -⟩ ⟨ha16, hb16⟩
            simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv
            obtain ⟨rfl, rfl⟩ := hv
            obtain ⟨ext1, fv1, et1, _⟩ := collect_mul_factors_refines f hfC hnc ha16 hlen hns hdag hav rec1
            obtain ⟨eo1, rfl, rfl⟩ := tuple3 et1
            have inv1 := collectMulFactors_inv nodes nc affsRev f a
            have hok1 : (collectMulFactors nodes nc affsRev a f).ok = 1 := (bit_eq1 inv1.1).mp eo1.symm
            obtain ⟨ext2, fv2, et2, _⟩ := collect_mul_factors_refines f hfC hnc hb16 hlen
              (repSysNodes_mono ext1 hns) hdag (repOptAffList_mono ext1 hav) rec2
            obtain ⟨eo2, rfl, rfl⟩ := tuple3 et2
            have inv2 := collectMulFactors_inv nodes nc affsRev f b
            have hok2 : (collectMulFactors nodes nc affsRev b f).ok = 1 := (bit_eq1 inv2.1).mp eo2.symm
            obtain rfl := byte_add_natV hadd
            obtain ⟨-, -, rfl, rfl⟩ := less_than_fields elt.erase
            have htotC : Canon ((collectMulFactors nodes nc affsRev a f).count +
                (collectMulFactors nodes nc affsRev b f).count) := canon_of_lt (by omega)
            have htotGe : ¬ ((collectMulFactors nodes nc affsRev a f).count +
                (collectMulFactors nodes nc affsRev b f).count < 4) := by
              intro hlt; apply hneLt
              rw [val_natCast htotC, show (4 : F).val = 4 from rfl]; simp [hlt]
            subst hr hm hh
            simp only [hok1, hok2, htotGe, beq_self_eq_true, ↓reduceIte]
            exact ⟨(ext1.trans ext2).trans (Heap.Extends.snoc _ _), _, rfl, repList_store_nil _⟩
          | _ =>
            intro hnd _; exfalso
            first | (obtain ⟨hv, -⟩ := hnd; exact ctor_ne (by decide) hv) | exact ctor_ne (by decide) hnd
    | other_other_Mul_n1_other =>
      rename_i epa hne hfne elkp hsub1 rec1 hsub2 rec2 hne2 hr hm hh _
      obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc hid hlen hav epa
      cases he : priorAff affsRev nc id with
      | some c ts => rw [he] at hoa; obtain ⟨tv, hv, -⟩ := hoa; exact (hne [natV c, tv] rfl hv).elim
      | none =>
        cases fuel with
        | zero => exact (hfne rfl).elim
        | succ f =>
          obtain ⟨rfl, -, hnd, hmem⟩ := lookupSysNode' (canon16 hid) hns elkp
          have hdk := hdag _ hmem
          have hsubf : evalBinOp .sub (natV (f + 1) : SourceValue F) (.field 1) = .ok (natV f) := by
            simp [natV, sub_field]
          rw [hsubf] at hsub1 hsub2; cases hsub1; cases hsub2
          have hfC : Canon f := by unfold Canon at hfuel ⊢; omega
          simp only [collectMulFactors, he]
          revert hnd hdk
          cases sysNodeLookup nodes id with
          | mul a b =>
            rintro ⟨hv, -, -⟩ ⟨ha16, hb16⟩
            simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv
            obtain ⟨rfl, rfl⟩ := hv
            obtain ⟨ext1, fv1, et1, _⟩ := collect_mul_factors_refines f hfC hnc ha16 hlen hns hdag hav rec1
            obtain ⟨eo1, rfl, rfl⟩ := tuple3 et1
            have inv1 := collectMulFactors_inv nodes nc affsRev f a
            have hok1 : (collectMulFactors nodes nc affsRev a f).ok = 1 := (bit_eq1 inv1.1).mp eo1.symm
            obtain ⟨ext2, fv2, et2, _⟩ := collect_mul_factors_refines f hfC hnc hb16 hlen
              (repSysNodes_mono ext1 hns) hdag (repOptAffList_mono ext1 hav) rec2
            obtain ⟨rfl, rfl, rfl⟩ := tuple3 et2
            have inv2 := collectMulFactors_inv nodes nc affsRev f b
            have hok2 : (collectMulFactors nodes nc affsRev b f).ok ≠ 1 := (bit_ne1 inv2.1).mp hne2
            subst hr hm hh
            simp only [hok1, hok2, beq_self_eq_true, beq_iff_eq, ↓reduceIte]
            exact ⟨(ext1.trans ext2).trans (Heap.Extends.snoc _ _), _, rfl, repList_store_nil _⟩
          | _ =>
            intro hnd _; exfalso
            first | (obtain ⟨hv, -⟩ := hnd; exact ctor_ne (by decide) hv) | exact ctor_ne (by decide) hnd
    | other_other_Mul_other =>
      rename_i epa hne hfne elkp hsub1 rec1 hne1 hr hm hh _
      obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc hid hlen hav epa
      cases he : priorAff affsRev nc id with
      | some c ts => rw [he] at hoa; obtain ⟨tv, hv, -⟩ := hoa; exact (hne [natV c, tv] rfl hv).elim
      | none =>
        cases fuel with
        | zero => exact (hfne rfl).elim
        | succ f =>
          obtain ⟨rfl, -, hnd, hmem⟩ := lookupSysNode' (canon16 hid) hns elkp
          have hdk := hdag _ hmem
          have hsubf : evalBinOp .sub (natV (f + 1) : SourceValue F) (.field 1) = .ok (natV f) := by
            simp [natV, sub_field]
          rw [hsubf] at hsub1; cases hsub1
          have hfC : Canon f := by unfold Canon at hfuel ⊢; omega
          simp only [collectMulFactors, he]
          revert hnd hdk
          cases sysNodeLookup nodes id with
          | mul a b =>
            rintro ⟨hv, -, -⟩ ⟨ha16, -⟩
            simp only [sysNodeE, Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv
            obtain ⟨rfl, rfl⟩ := hv
            obtain ⟨ext1, fv1, et1, _⟩ := collect_mul_factors_refines f hfC hnc ha16 hlen hns hdag hav rec1
            obtain ⟨rfl, rfl, rfl⟩ := tuple3 et1
            have inv1 := collectMulFactors_inv nodes nc affsRev f a
            have hok1 : (collectMulFactors nodes nc affsRev a f).ok ≠ 1 := (bit_ne1 inv1.1).mp hne1
            subst hr hm hh
            simp only [hok1, beq_iff_eq, ↓reduceIte]
            exact ⟨ext1.trans (Heap.Extends.snoc _ _), _, rfl, repList_store_nil _⟩
          | _ =>
            intro hnd _; exfalso
            first | (obtain ⟨hv, -⟩ := hnd; exact ctor_ne (by decide) hv) | exact ctor_ne (by decide) hnd
    | other_other_other =>
      rename_i epa hne hfne elkp hneN hneM hr hm hh _
      obtain ⟨rfl, -, hoa⟩ := prior_aff_refines hnc hid hlen hav epa
      cases he : priorAff affsRev nc id with
      | some c ts => rw [he] at hoa; obtain ⟨tv, hv, -⟩ := hoa; exact (hne [natV c, tv] rfl hv).elim
      | none =>
        cases fuel with
        | zero => exact (hfne rfl).elim
        | succ f =>
          obtain ⟨rfl, -, hnd, -⟩ := lookupSysNode' (canon16 hid) hns elkp
          subst hr hm hh
          simp only [collectMulFactors, he]
          cases he2 : sysNodeLookup nodes id with
          | neg a => rw [he2] at hnd; obtain ⟨hv, -⟩ := hnd; exact (hneN [natV a] rfl hv).elim
          | mul a b => rw [he2] at hnd; obtain ⟨hv, -⟩ := hnd; exact (hneM [natV a, natV b] rfl hv).elim
          | _ => exact ⟨Heap.Extends.snoc _ _, .ptr (.enum «Lists::Node<StarkVerifier::AffNode>») _, rfl, repList_store_nil _⟩

/-! ## `process_pair_dir`, `process_pair`, `scan_zeros_facts` -/

private def exclStep2 (cb : Nat) (tb : AffTermList) (u : Nat) (e1 : ExclEdgeList) : ExclEdgeList :=
  if glEq cb 1 == 1 || glIsZero (glAdd cb 1) == 1 then
    let dr := affDropTerm tb u (glNeg cb)
    if dr.ok == 1 then
      let ur := affUniformCols 0 dr.terms
      if ur.ok == 1 then .cons { uCol := u, cols := ur.cols } e1 else e1
    else e1
  else e1

private theorem process_pair_dir_excl2_refines {cb u : Nat} {tb : AffTermList} {e1 : ExclEdgeList}
    {tbv e1v r : SourceValue F} {h h' : Heap F} {cs1 cs2 : List (Call F)}
    (hu : Canon u) (htb : RepAffTermList h tb tbv) (he1 : RepExclEdgeList h e1 e1v)
    {v1 v2 x1 y1 m1 m2 : _}
    (sub1 : evalBinOp .sub (natV cb : SourceValue F) (.field 1) = .ok v1)
    (ez1 : ObsFn W "Fields::is_zero" [v1] h x1 m1 cs1)
    (add1 : evalBinOp .add (natV cb : SourceValue F) (.field 1) = .ok v2)
    (ez2 : ObsFn W "Fields::is_zero" [v2] m1 y1 m2 cs2)
    (hbranch :
      (evalBinOp .add x1 y1 = .ok (.field 1) ∧
        ∃ vn m3 r_ts cs3, evalBinOp .sub (.field 0) (natV cb) = .ok vn ∧
          ((ObsFn W "StarkVerifier::aff_drop_term" [tbv, natV u, vn] m2 (.tuple [.field 1, r_ts]) m3 cs3 ∧
            ∃ m4 r_cols cs4,
              ((ObsFn W "StarkVerifier::aff_uniform_cols" [.field 0, r_ts] m3 (.tuple [.field 1, r_cols]) m4 cs4 ∧
                r = .ptr (.enum «Lists::Node<StarkVerifier::ExclEdge>») m4.length ∧
                h' = m4 ++ [.construct «Lists::Node<StarkVerifier::ExclEdge>» "Cons"
                  [.construct "StarkVerifier::ExclEdge" "Mk" [natV u, r_cols], e1v]]) ∨
               (∃ is_ur, ObsFn W "StarkVerifier::aff_uniform_cols" [.field 0, r_ts] m3 (.tuple [is_ur, r_cols]) m4 cs4 ∧
                is_ur ≠ .field 1 ∧ r = e1v ∧ h' = m4))) ∨
           (∃ dropped, ObsFn W "StarkVerifier::aff_drop_term" [tbv, natV u, vn] m2 (.tuple [dropped, r_ts]) m3 cs3 ∧
            dropped ≠ .field 1 ∧ r = e1v ∧ h' = m3))) ∨
      (∃ vsum, evalBinOp .add x1 y1 = .ok vsum ∧ vsum ≠ .field 1 ∧ r = e1v ∧ h' = m2)) :
    Heap.Extends h h' ∧ RepExclEdgeList h' (exclStep2 cb tb u e1) r := by
  rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at sub1; cases sub1
  obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez1
  rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glAdd] at add1; cases add1
  obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez2
  have ⟨hle, hiff⟩ := bit_sum_eq1_iff (glEq_le_one cb 1) (glIsZero_le_one (glAdd cb 1)) (glEq1_add1_false cb)
  rcases hbranch with ⟨hadd, vn, m3, r_ts, cs3, hneg, hdrop⟩ | ⟨vsum, hadd, hne, rfl, rfl⟩
  · rw [glIsZero_sub_eq_glEq] at hadd
    have ha := byte_add_natV hadd
    have hpm : (glEq cb 1 == 1 || glIsZero (glAdd cb 1) == 1) = true := hiff.mp ((bit_eq1 hle).mp ha.symm)
    rw [natV_glNeg] at hneg; cases hneg
    rcases hdrop with ⟨edrop, m4, r_cols, cs4, hur⟩ | ⟨dropped, edrop, hneD, rfl, rfl⟩
    · obtain ⟨ext3, rv, etD, hrv⟩ := aff_drop_term_refines tb hu htb edrop
      obtain ⟨eoD, rfl⟩ := tuple2 etD
      have hokD : (affDropTerm tb u (glNeg cb)).ok = 1 := (bit_eq1 (affDropTerm_ok_le _ _ _)).mp eoD.symm
      rcases hur with ⟨euc, rfl, rfl⟩ | ⟨is_ur, euc, hneU, rfl, rfl⟩
      · rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at euc
        obtain ⟨ext4, cv, etU, hcv⟩ := aff_uniform_cols_refines hrv euc
        obtain ⟨eoU, rfl⟩ := tuple2 etU
        have hokU : (affUniformCols 0 (affDropTerm tb u (glNeg cb)).terms).ok = 1 :=
          (bit_eq1 (affUniformCols_ok_le _ _)).mp eoU.symm
        refine ⟨(ext3.trans ext4).trans (Heap.Extends.snoc _ _), ?_⟩
        simp only [exclStep2, hpm, hokD, hokU, beq_self_eq_true, ↓reduceIte]
        exact repList_store_cons repExclEdge_mono ⟨_, rfl, hu, hcv⟩ (repExclEdgeList_mono (ext3.trans ext4) he1)
      · rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at euc
        obtain ⟨ext4, cv, etU, _⟩ := aff_uniform_cols_refines hrv euc
        obtain ⟨rfl, rfl⟩ := tuple2 etU
        have hokU : (affUniformCols 0 (affDropTerm tb u (glNeg cb)).terms).ok ≠ 1 :=
          (bit_ne1 (affUniformCols_ok_le _ _)).mp hneU
        refine ⟨ext3.trans ext4, ?_⟩
        simp only [exclStep2, hpm, hokD, hokU, beq_iff_eq, ↓reduceIte]
        exact repExclEdgeList_mono (ext3.trans ext4) he1
    · obtain ⟨ext3, rv, etD, _⟩ := aff_drop_term_refines tb hu htb edrop
      obtain ⟨rfl, rfl⟩ := tuple2 etD
      have hokD : (affDropTerm tb u (glNeg cb)).ok ≠ 1 := (bit_ne1 (affDropTerm_ok_le _ _ _)).mp hneD
      refine ⟨ext3, ?_⟩
      simp only [exclStep2, hpm, hokD, beq_iff_eq, ↓reduceIte]
      exact repExclEdgeList_mono ext3 he1
  · rw [glIsZero_sub_eq_glEq] at hadd
    obtain rfl := byte_add_natV hadd
    have hpm : (glEq cb 1 == 1 || glIsZero (glAdd cb 1) == 1) = false := by
      cases hb : (glEq cb 1 == 1 || glIsZero (glAdd cb 1) == 1)
      · rfl
      · exact ((bit_ne1 hle).mp hne (hiff.mpr hb)).elim
    exact ⟨Heap.Extends.refl _, by simp only [exclStep2, hpm, Bool.false_eq_true, ↓reduceIte]; exact he1⟩

theorem process_pair_dir_refines {ca cb : Nat} {ta tb : AffTermList} {st : PairDirState}
    {tav tbv vbv zwv djv zav exv tgv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hcb : Canon cb) (hta : RepAffTermList h ta tav)
    (htb : RepAffTermList h tb tbv) (htbLen : (affTermsL tb).length ≤ 128)
    (hvb : RepNatList h st.vbool vbv) (hzw : RepFieldPairList h st.zwo zwv)
    (hdj : RepFieldPairList h st.disj djv) (hza : RepZwoAffList h st.zaffs zav)
    (hex : RepExclEdgeList h st.excls exv) (htg : RepTagEqList h st.tags tgv)
    (ob : ObsFn W "StarkVerifier::process_pair_dir"
      [natV ca, tav, natV cb, tbv, vbv, zwv, djv, zav, exv, tgv] h r h' cs) :
    Heap.Extends h h' ∧
      let out := processPairDir ca ta cb tb st
      ∃ vb1 zw1 dj1 za1 ex1 tg1, r = .tuple [vb1, zw1, dj1, za1, ex1, tg1] ∧
        RepNatList h' out.vbool vb1 ∧ RepFieldPairList h' out.zwo zw1 ∧
        RepFieldPairList h' out.disj dj1 ∧ RepZwoAffList h' out.zaffs za1 ∧
        RepExclEdgeList h' out.excls ex1 ∧ RepTagEqList h' out.tags tg1 := by
  cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::process_pair_dir».obs ob
  rename_i eomA esvB sZwo sZaff esvA eomB sVb sDj sEx sTg hr hh _
  obtain ⟨rfl, etOmA, homAC⟩ := aff_one_minus_var_refines hta eomA
  obtain ⟨rfl, rfl⟩ := tuple2 etOmA
  obtain ⟨rfl, etSvB, hsvBC⟩ := aff_single_var_refines htb esvB
  obtain ⟨rfl, rfl⟩ := tuple2 etSvB
  set om := affOneMinusVar ca ta
  set svB := affSingleVar cb tb
  -- Seg_xnjovwzt -> zwo1
  have hS1 : ∀ {m0 v1 m1 cs1},
      MultiStarkSource.Aggregate.Obs.«StarkVerifier::process_pair_dir».Seg_xnjovwzt
        (natV svB.fst) (natV svB.snd) (natV om.fst) (natV om.snd)
        (natV ca) tav (natV cb) tbv vbv zwv djv zav exv tgv m0 v1 m1 cs1 →
      RepFieldPairList m0 st.zwo zwv →
      Heap.Extends m0 m1 ∧ RepFieldPairList m1
        (if om.fst == 1 && svB.fst == 1 then addPairUniq st.zwo om.snd svB.snd else st.zwo) v1 := by
    intro m0 v1 m1 cs1 s hzw0
    cases s with
    | n1 =>
      rename_i hmul eadd _
      have hm := byte_mul_natV hmul
      have hm1 : om.fst * svB.fst = 1 :=
        (bit_eq1 (bit_mul_le_one (affOneMinusVar_le_one _ _) (affSingleVar_le_one _ _))).mp hm.symm
      obtain ⟨h1, h2⟩ := bit_mul_eq_one (affOneMinusVar_le_one _ _) hm1
      obtain ⟨ext, hr⟩ := add_pair_uniq_refines homAC hsvBC hzw0 eadd
      exact ⟨ext, by simpa [om, svB, h1, h2] using hr⟩
    | other =>
      rename_i hmul hne hr' hh' _
      obtain rfl := byte_mul_natV hmul
      have hnot : (om.fst == 1 && svB.fst == 1) = false := by
        cases hc : (om.fst == 1 && svB.fst == 1)
        · rfl
        · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at hc
          apply hne; rw [hc.1, hc.2]; rfl
      subst hr' hh'
      exact ⟨Heap.Extends.refl _, by simpa [hnot] using hzw0⟩
  obtain ⟨ext1, hzw1⟩ := hS1 sZwo hzw
  -- Seg_mevlvzgs -> zaffs1
  let zaffsStep : AffTermList → ZwoAffList := fun tb' =>
    if om.fst == 1 && svB.fst == 0 && glIsZero cb == 1 then
      match tb' with | .nil => st.zaffs | _ => .cons { sCol := om.snd, c := cb, ts := tb' } st.zaffs
    else st.zaffs
  have hS2 : ∀ {vp m0 v1 m1 cs1},
      MultiStarkSource.Aggregate.Obs.«StarkVerifier::process_pair_dir».Seg_mevlvzgs
        vp (natV svB.fst) (natV svB.snd) (natV om.fst) (natV om.snd)
        (natV ca) tav (natV cb) tbv vbv zwv djv zav exv tgv m0 v1 m1 cs1 →
      RepAffTermList m0 tb tbv → RepZwoAffList m0 st.zaffs zav →
      Heap.Extends m0 m1 ∧ RepZwoAffList m1 (zaffsStep tb) v1 := by
    intro vp m0 v1 m1 cs1 s htb0 hza0
    cases s with
    | n1_Nil =>
      rename_i hsub hmul1 ezB hmul2 ld hr' hh' _
      obtain rfl := bit_sub1_natV (affSingleVar_le_one cb tb) hsub
      obtain rfl := byte_mul_natV hmul1
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezB
      have hm := byte_mul_natV hmul2
      obtain rfl := affTermL_nil htb0 ld
      subst hr' hh'
      exact ⟨Heap.Extends.refl _, by dsimp only [zaffsStep]; split_ifs <;> exact hza0⟩
    | n1_other =>
      rename_i hsub hmul1 ezB hmul2 ld hneN hr' hh' _
      obtain rfl := bit_sub1_natV (affSingleVar_le_one cb tb) hsub
      obtain rfl := byte_mul_natV hmul1
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezB
      have hm := byte_mul_natV hmul2
      have hle1 : om.fst * (1 - svB.fst) ≤ 1 := bit_mul_le_one (affOneMinusVar_le_one _ _) (by omega)
      have hm1 : om.fst * (1 - svB.fst) * glIsZero cb = 1 :=
        (bit_eq1 (bit_mul_le_one hle1 (glIsZero_le_one _))).mp hm.symm
      obtain ⟨h12, h3⟩ := bit_mul_eq_one hle1 hm1
      obtain ⟨h1, h2⟩ := bit_mul_eq_one (affOneMinusVar_le_one _ _) h12
      have h1' : om.fst = 1 := h1
      have h2' : svB.fst = 0 := by have := affSingleVar_le_one cb tb; omega
      obtain ⟨t0, tr, htbEq⟩ := affTermL_not_nil htb0 ld (fun e => hneN [] rfl e)
      subst hr' hh'
      refine ⟨Heap.Extends.snoc _ _, ?_⟩
      simp only [zaffsStep, h1', h2', h3, beq_self_eq_true, Bool.and_self, ↓reduceIte, htbEq]
      exact repList_store_cons repZwoAff_mono (x := { sCol := om.snd, c := cb, ts := .cons t0 tr })
        ⟨tbv, rfl, homAC, hcb, htbEq ▸ htb0, htbEq ▸ htbLen⟩ hza0
    | other =>
      rename_i hsub hmul1 ezB hmul2 hne hr' hh' _
      obtain rfl := bit_sub1_natV (affSingleVar_le_one cb tb) hsub
      obtain rfl := byte_mul_natV hmul1
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezB
      obtain rfl := byte_mul_natV hmul2
      have hnot : (om.fst == 1 && svB.fst == 0 && glIsZero cb == 1) = false := by
        cases hc : (om.fst == 1 && svB.fst == 0 && glIsZero cb == 1)
        · rfl
        · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at hc
          apply hne; rw [hc.1.1, hc.1.2, hc.2]; rfl
      subst hr' hh'
      exact ⟨Heap.Extends.refl _, by simp only [zaffsStep, hnot, Bool.false_eq_true, ↓reduceIte]; exact hza0⟩
  obtain ⟨ext2, hza1⟩ := hS2 sZaff (repAffTermList_mono ext1 htb) (repZwoAffList_mono ext1 hza)
  have ext12 := ext1.trans ext2
  obtain ⟨rfl, etSvA, hsvAC⟩ := aff_single_var_refines (repAffTermList_mono ext12 hta) esvA
  obtain ⟨rfl, rfl⟩ := tuple2 etSvA
  obtain ⟨rfl, etOmB, homBC⟩ := aff_one_minus_var_refines (repAffTermList_mono ext12 htb) eomB
  obtain ⟨rfl, rfl⟩ := tuple2 etOmB
  set svA := affSingleVar ca ta
  set omB := affOneMinusVar cb tb
  -- Seg_hafzamhv -> vbool1
  have hS3 : ∀ {vq vp m0 v1 m1 cs1},
      MultiStarkSource.Aggregate.Obs.«StarkVerifier::process_pair_dir».Seg_hafzamhv
        (natV omB.fst) (natV omB.snd) (natV svA.fst) (natV svA.snd) vq vp
        (natV svB.fst) (natV svB.snd) (natV om.fst) (natV om.snd)
        (natV ca) tav (natV cb) tbv vbv zwv djv zav exv tgv m0 v1 m1 cs1 →
      RepNatList m0 st.vbool vbv →
      Heap.Extends m0 m1 ∧ RepNatList m1
        (if svA.fst == 1 && omB.fst == 1 && svA.snd == omB.snd then addFieldUniq st.vbool svA.snd else st.vbool) v1 := by
    intro vq vp m0 v1 m1 cs1 s hvb0
    cases s with
    | n1 =>
      rename_i hm1 hsub ez hm2 eadd _
      obtain rfl := byte_mul_natV hm1
      rw [natV_glSub] at hsub; cases hsub
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez; rw [glIsZero_sub_eq_glEq] at hm2
      have hm := byte_mul_natV hm2
      have hle1 := bit_mul_le_one (affSingleVar_le_one ca ta) (affOneMinusVar_le_one cb tb)
      have hm1' : svA.fst * omB.fst * glEq svA.snd omB.snd = 1 :=
        (bit_eq1 (bit_mul_le_one hle1 (glEq_le_one _ _))).mp hm.symm
      obtain ⟨h12, h3⟩ := bit_mul_eq_one hle1 hm1'
      obtain ⟨h1, h2⟩ := bit_mul_eq_one (affSingleVar_le_one _ _) h12
      have h3' : svA.snd = omB.snd := (glEq_canon_iff hsvAC homBC).mp h3
      obtain ⟨ext, hr⟩ := add_field_uniq_refines hsvAC hvb0 eadd
      exact ⟨ext, by simpa [svA, omB, h1, h2, h3'] using hr⟩
    | other =>
      rename_i hm1 hsub ez hm2 hne hr' hh' _
      obtain rfl := byte_mul_natV hm1
      rw [natV_glSub] at hsub; cases hsub
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez; rw [glIsZero_sub_eq_glEq] at hm2
      obtain rfl := byte_mul_natV hm2
      have hnot : (svA.fst == 1 && omB.fst == 1 && svA.snd == omB.snd) = false := by
        cases hc : (svA.fst == 1 && omB.fst == 1 && svA.snd == omB.snd)
        · rfl
        · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at hc
          apply hne; rw [hc.1.1, hc.1.2, (glEq_canon_iff hsvAC homBC).mpr hc.2]; rfl
      subst hr' hh'
      exact ⟨Heap.Extends.refl _, by simp only [hnot, Bool.false_eq_true, ↓reduceIte]; exact hvb0⟩
  obtain ⟨ext3, hvb1⟩ := hS3 sVb (repNatList_mono ext12 hvb)
  have ext13 := ext12.trans ext3
  -- Seg_jiylblyu -> disj1
  have hS4 : ∀ {vu vq vp m0 v1 m1 cs1},
      MultiStarkSource.Aggregate.Obs.«StarkVerifier::process_pair_dir».Seg_jiylblyu
        vu (natV omB.fst) (natV omB.snd) (natV svA.fst) (natV svA.snd) vq vp
        (natV svB.fst) (natV svB.snd) (natV om.fst) (natV om.snd)
        (natV ca) tav (natV cb) tbv vbv zwv djv zav exv tgv m0 v1 m1 cs1 →
      RepFieldPairList m0 st.disj djv →
      Heap.Extends m0 m1 ∧ RepFieldPairList m1
        (if svA.fst == 1 && svB.fst == 1 && svA.snd != svB.snd then addPairUniq st.disj svA.snd svB.snd else st.disj) v1 := by
    intro vu vq vp m0 v1 m1 cs1 s hdj0
    cases s with
    | n1 =>
      rename_i hm1 hsub ez hsub1 hm2 eadd _
      obtain rfl := byte_mul_natV hm1
      rw [natV_glSub] at hsub; cases hsub
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez; rw [glIsZero_sub_eq_glEq] at hsub1
      obtain rfl := bit_sub1_natV (glEq_le_one svA.snd svB.snd) hsub1
      have hm := byte_mul_natV hm2
      have hle1 := bit_mul_le_one (affSingleVar_le_one ca ta) (affSingleVar_le_one cb tb)
      have hm1' : svA.fst * svB.fst * (1 - glEq svA.snd svB.snd) = 1 :=
        (bit_eq1 (bit_mul_le_one hle1 (by omega))).mp hm.symm
      obtain ⟨h12, h3⟩ := bit_mul_eq_one hle1 hm1'
      obtain ⟨h1, h2⟩ := bit_mul_eq_one (affSingleVar_le_one _ _) h12
      have h3' : svA.snd ≠ svB.snd := by
        intro e; rw [(glEq_canon_iff hsvAC hsvBC).mpr e] at h3; omega
      obtain ⟨ext, hr⟩ := add_pair_uniq_refines hsvAC hsvBC hdj0 eadd
      exact ⟨ext, by simpa [svA, svB, h1, h2, h3'] using hr⟩
    | other =>
      rename_i hm1 hsub ez hsub1 hm2 hne hr' hh' _
      obtain rfl := byte_mul_natV hm1
      rw [natV_glSub] at hsub; cases hsub
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez; rw [glIsZero_sub_eq_glEq] at hsub1
      obtain rfl := bit_sub1_natV (glEq_le_one svA.snd svB.snd) hsub1
      obtain rfl := byte_mul_natV hm2
      have hnot : (svA.fst == 1 && svB.fst == 1 && svA.snd != svB.snd) = false := by
        cases hc : (svA.fst == 1 && svB.fst == 1 && svA.snd != svB.snd)
        · rfl
        · exfalso; simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
          have h0 : glEq svA.snd svB.snd = 0 := by
            have := glEq_le_one svA.snd svB.snd
            have hne' : glEq svA.snd svB.snd ≠ 1 := fun e => hc.2 ((glEq_canon_iff hsvAC hsvBC).mp e)
            omega
          apply hne; rw [hc.1.1, hc.1.2, h0]; rfl
      subst hr' hh'
      exact ⟨Heap.Extends.refl _, by simp only [hnot, Bool.false_eq_true, ↓reduceIte]; exact hdj0⟩
  obtain ⟨ext4, hdj1⟩ := hS4 sDj (repFieldPairList_mono ext13 hdj)
  have ext14 := ext13.trans ext4
  -- Seg_tzcnvvct -> excls1
  have hS5 : ∀ {vh vu vq vp m0 v1 m1 cs1},
      MultiStarkSource.Aggregate.Obs.«StarkVerifier::process_pair_dir».Seg_tzcnvvct
        vh vu (natV omB.fst) (natV omB.snd) (natV svA.fst) (natV svA.snd) vq vp
        (natV svB.fst) (natV svB.snd) (natV om.fst) (natV om.snd)
        (natV ca) tav (natV cb) tbv vbv zwv djv zav exv tgv m0 v1 m1 cs1 →
      RepAffTermList m0 tb tbv → RepExclEdgeList m0 st.excls exv →
      Heap.Extends m0 m1 ∧ RepExclEdgeList m1
        (if svA.fst == 1 then
          let uc := affUniformCols cb tb
          let e1 := if uc.ok == 1 then .cons { uCol := svA.snd, cols := uc.cols } st.excls else st.excls
          exclStep2 cb tb svA.snd e1
         else st.excls) v1 := by
    intro vh vu vq vp m0 v1 m1 cs1 s htb0 hex0
    cases s with
    | other =>
      rename_i hne hr' hh' _
      have h0 : svA.fst ≠ 1 := (bit_ne1 (affSingleVar_le_one _ _)).mp hne
      subst hr' hh'
      exact ⟨Heap.Extends.refl _, by simp only [h0, beq_iff_eq, ↓reduceIte]; exact hex0⟩
    | n1_n1_n1_n1_n1 =>
      rename_i h1 euc hm1 sub1 ez1 add1 ez2 hadd hneg edrop euc2 hr' hh' _
      have hsv1 : svA.fst = 1 := (bit_eq1 (affSingleVar_le_one _ _)).mp h1
      obtain ⟨extA, cvA, etA, hcvA⟩ := aff_uniform_cols_refines htb0 euc
      obtain ⟨eoA, rfl⟩ := tuple2 etA
      have hokA : (affUniformCols cb tb).ok = 1 := (bit_eq1 (affUniformCols_ok_le _ _)).mp eoA.symm
      subst hm1
      obtain ⟨extC, hres⟩ := process_pair_dir_excl2_refines
        (e1 := .cons { uCol := svA.snd, cols := (affUniformCols cb tb).cols } st.excls) hsvAC
        (repAffTermList_mono (extA.trans (Heap.Extends.snoc _ _)) htb0)
        (repList_store_cons repExclEdge_mono (x := { uCol := svA.snd, cols := (affUniformCols cb tb).cols })
          ⟨_, rfl, hsvAC, hcvA⟩ (repExclEdgeList_mono extA hex0))
        sub1 ez1 add1 ez2
        (Or.inl ⟨hadd, _, _, _, _, hneg, Or.inl ⟨edrop, _, _, _, Or.inl ⟨euc2, hr', hh'⟩⟩⟩)
      exact ⟨(extA.trans (Heap.Extends.snoc _ _)).trans extC, by simpa [hsv1, hokA] using hres⟩
    | n1_n1_n1_n1_other =>
      rename_i h1 euc hm1 sub1 ez1 add1 ez2 hadd hneg edrop euc2 hneU hr' hh' _
      have hsv1 : svA.fst = 1 := (bit_eq1 (affSingleVar_le_one _ _)).mp h1
      obtain ⟨extA, cvA, etA, hcvA⟩ := aff_uniform_cols_refines htb0 euc
      obtain ⟨eoA, rfl⟩ := tuple2 etA
      have hokA : (affUniformCols cb tb).ok = 1 := (bit_eq1 (affUniformCols_ok_le _ _)).mp eoA.symm
      subst hm1
      obtain ⟨extC, hres⟩ := process_pair_dir_excl2_refines
        (e1 := .cons { uCol := svA.snd, cols := (affUniformCols cb tb).cols } st.excls) hsvAC
        (repAffTermList_mono (extA.trans (Heap.Extends.snoc _ _)) htb0)
        (repList_store_cons repExclEdge_mono (x := { uCol := svA.snd, cols := (affUniformCols cb tb).cols })
          ⟨_, rfl, hsvAC, hcvA⟩ (repExclEdgeList_mono extA hex0))
        sub1 ez1 add1 ez2
        (Or.inl ⟨hadd, _, _, _, _, hneg, Or.inl ⟨edrop, _, _, _, Or.inr ⟨_, euc2, hneU, hr', hh'⟩⟩⟩)
      exact ⟨(extA.trans (Heap.Extends.snoc _ _)).trans extC, by simpa [hsv1, hokA] using hres⟩
    | n1_n1_n1_other =>
      rename_i h1 euc hm1 sub1 ez1 add1 ez2 hadd hneg edrop hneD hr' hh' _
      have hsv1 : svA.fst = 1 := (bit_eq1 (affSingleVar_le_one _ _)).mp h1
      obtain ⟨extA, cvA, etA, hcvA⟩ := aff_uniform_cols_refines htb0 euc
      obtain ⟨eoA, rfl⟩ := tuple2 etA
      have hokA : (affUniformCols cb tb).ok = 1 := (bit_eq1 (affUniformCols_ok_le _ _)).mp eoA.symm
      subst hm1
      obtain ⟨extC, hres⟩ := process_pair_dir_excl2_refines
        (e1 := .cons { uCol := svA.snd, cols := (affUniformCols cb tb).cols } st.excls) hsvAC
        (repAffTermList_mono (extA.trans (Heap.Extends.snoc _ _)) htb0)
        (repList_store_cons repExclEdge_mono (x := { uCol := svA.snd, cols := (affUniformCols cb tb).cols })
          ⟨_, rfl, hsvAC, hcvA⟩ (repExclEdgeList_mono extA hex0))
        sub1 ez1 add1 ez2
        (Or.inl ⟨hadd, _, _, _, _, hneg, Or.inr ⟨_, edrop, hneD, hr', hh'⟩⟩)
      exact ⟨(extA.trans (Heap.Extends.snoc _ _)).trans extC, by simpa [hsv1, hokA] using hres⟩
    | n1_n1_other =>
      rename_i h1 euc hm1 sub1 ez1 add1 ez2 hadd hne hr' hh' _
      have hsv1 : svA.fst = 1 := (bit_eq1 (affSingleVar_le_one _ _)).mp h1
      obtain ⟨extA, cvA, etA, hcvA⟩ := aff_uniform_cols_refines htb0 euc
      obtain ⟨eoA, rfl⟩ := tuple2 etA
      have hokA : (affUniformCols cb tb).ok = 1 := (bit_eq1 (affUniformCols_ok_le _ _)).mp eoA.symm
      subst hm1
      obtain ⟨extC, hres⟩ := process_pair_dir_excl2_refines
        (e1 := .cons { uCol := svA.snd, cols := (affUniformCols cb tb).cols } st.excls) hsvAC
        (repAffTermList_mono (extA.trans (Heap.Extends.snoc _ _)) htb0)
        (repList_store_cons repExclEdge_mono (x := { uCol := svA.snd, cols := (affUniformCols cb tb).cols })
          ⟨_, rfl, hsvAC, hcvA⟩ (repExclEdgeList_mono extA hex0))
        sub1 ez1 add1 ez2
        (Or.inr ⟨_, hadd, hne, hr', hh'⟩)
      exact ⟨(extA.trans (Heap.Extends.snoc _ _)).trans extC, by simpa [hsv1, hokA] using hres⟩
    | n1_other_n1_n1_n1 =>
      rename_i h1 euc hneA sub1 ez1 add1 ez2 hadd hneg edrop euc2 hr' hh' _
      have hsv1 : svA.fst = 1 := (bit_eq1 (affSingleVar_le_one _ _)).mp h1
      obtain ⟨extA, cvA, etA, _⟩ := aff_uniform_cols_refines htb0 euc
      obtain ⟨rfl, rfl⟩ := tuple2 etA
      have hokA : (affUniformCols cb tb).ok ≠ 1 := (bit_ne1 (affUniformCols_ok_le _ _)).mp hneA
      obtain ⟨extC, hres⟩ := process_pair_dir_excl2_refines hsvAC
        (repAffTermList_mono extA htb0) (repExclEdgeList_mono extA hex0) sub1 ez1 add1 ez2
        (Or.inl ⟨hadd, _, _, _, _, hneg, Or.inl ⟨edrop, _, _, _, Or.inl ⟨euc2, hr', hh'⟩⟩⟩)
      exact ⟨extA.trans extC, by simpa [hsv1, hokA] using hres⟩
    | n1_other_n1_n1_other =>
      rename_i h1 euc hneA sub1 ez1 add1 ez2 hadd hneg edrop euc2 hneU hr' hh' _
      have hsv1 : svA.fst = 1 := (bit_eq1 (affSingleVar_le_one _ _)).mp h1
      obtain ⟨extA, cvA, etA, _⟩ := aff_uniform_cols_refines htb0 euc
      obtain ⟨rfl, rfl⟩ := tuple2 etA
      have hokA : (affUniformCols cb tb).ok ≠ 1 := (bit_ne1 (affUniformCols_ok_le _ _)).mp hneA
      obtain ⟨extC, hres⟩ := process_pair_dir_excl2_refines hsvAC
        (repAffTermList_mono extA htb0) (repExclEdgeList_mono extA hex0) sub1 ez1 add1 ez2
        (Or.inl ⟨hadd, _, _, _, _, hneg, Or.inl ⟨edrop, _, _, _, Or.inr ⟨_, euc2, hneU, hr', hh'⟩⟩⟩)
      exact ⟨extA.trans extC, by simpa [hsv1, hokA] using hres⟩
    | n1_other_n1_other =>
      rename_i h1 euc hneA sub1 ez1 add1 ez2 hadd hneg edrop hneD hr' hh' _
      have hsv1 : svA.fst = 1 := (bit_eq1 (affSingleVar_le_one _ _)).mp h1
      obtain ⟨extA, cvA, etA, _⟩ := aff_uniform_cols_refines htb0 euc
      obtain ⟨rfl, rfl⟩ := tuple2 etA
      have hokA : (affUniformCols cb tb).ok ≠ 1 := (bit_ne1 (affUniformCols_ok_le _ _)).mp hneA
      obtain ⟨extC, hres⟩ := process_pair_dir_excl2_refines hsvAC
        (repAffTermList_mono extA htb0) (repExclEdgeList_mono extA hex0) sub1 ez1 add1 ez2
        (Or.inl ⟨hadd, _, _, _, _, hneg, Or.inr ⟨_, edrop, hneD, hr', hh'⟩⟩)
      exact ⟨extA.trans extC, by simpa [hsv1, hokA] using hres⟩
    | n1_other_other =>
      rename_i h1 euc hneA sub1 ez1 add1 ez2 hadd hne hr' hh' _
      have hsv1 : svA.fst = 1 := (bit_eq1 (affSingleVar_le_one _ _)).mp h1
      obtain ⟨extA, cvA, etA, _⟩ := aff_uniform_cols_refines htb0 euc
      obtain ⟨rfl, rfl⟩ := tuple2 etA
      have hokA : (affUniformCols cb tb).ok ≠ 1 := (bit_ne1 (affUniformCols_ok_le _ _)).mp hneA
      obtain ⟨extC, hres⟩ := process_pair_dir_excl2_refines hsvAC
        (repAffTermList_mono extA htb0) (repExclEdgeList_mono extA hex0) sub1 ez1 add1 ez2
        (Or.inr ⟨_, hadd, hne, hr', hh'⟩)
      exact ⟨extA.trans extC, by simpa [hsv1, hokA] using hres⟩
  obtain ⟨ext5, hex1⟩ := hS5 sEx (repAffTermList_mono ext14 htb) (repExclEdgeList_mono ext14 hex)
  have ext15 := ext14.trans ext5
  -- Seg_yzrdiqmh -> tags1
  have hS6 : ∀ {vj vh vu vq vp m0 v1 m1 cs1},
      MultiStarkSource.Aggregate.Obs.«StarkVerifier::process_pair_dir».Seg_yzrdiqmh
        vj vh vu (natV omB.fst) (natV omB.snd) (natV svA.fst) (natV svA.snd) vq vp
        (natV svB.fst) (natV svB.snd) (natV om.fst) (natV om.snd)
        (natV ca) tav (natV cb) tbv vbv zwv djv zav exv tgv m0 v1 m1 cs1 →
      RepAffTermList m0 tb tbv → RepTagEqList m0 st.tags tgv →
      Heap.Extends m0 m1 ∧ RepTagEqList m1
        (if svA.fst == 1 then
          let tv := affVarMinusConst cb tb
          if tv.ok == 1 then .cons { xCol := tv.col, uCol := svA.snd, val := tv.val } st.tags else st.tags
         else st.tags) v1 := by
    intro vj vh vu vq vp m0 v1 m1 cs1 s htb0 htg0
    cases s with
    | other =>
      rename_i hne hr' hh' _
      have h0 : svA.fst ≠ 1 := (bit_ne1 (affSingleVar_le_one _ _)).mp hne
      subst hr' hh'
      exact ⟨Heap.Extends.refl _, by simp only [h0, beq_iff_eq, ↓reduceIte]; exact htg0⟩
    | n1_n1 =>
      rename_i h1 evmc hr' hh' _
      have hsv1 : svA.fst = 1 := (bit_eq1 (affSingleVar_le_one _ _)).mp h1
      obtain ⟨rfl, et, hcolC, hvalC⟩ := aff_var_minus_const_refines hcb htb0 evmc
      obtain ⟨eo, rfl, rfl⟩ := tuple3 et
      have hok : (affVarMinusConst cb tb).ok = 1 := (bit_eq1 (affVarMinusConst_ok_le _ _)).mp eo.symm
      subst hr' hh'
      refine ⟨Heap.Extends.snoc _ _, ?_⟩
      simp only [hsv1, hok, beq_self_eq_true, ↓reduceIte]
      exact repList_store_cons repTagEq_mono ⟨rfl, hcolC, hsvAC, hvalC⟩ htg0
    | n1_other =>
      rename_i h1 evmc hne hr' hh' _
      have hsv1 : svA.fst = 1 := (bit_eq1 (affSingleVar_le_one _ _)).mp h1
      obtain ⟨rfl, et, -, -⟩ := aff_var_minus_const_refines hcb htb0 evmc
      obtain ⟨rfl, rfl, rfl⟩ := tuple3 et
      have hok : (affVarMinusConst cb tb).ok ≠ 1 := (bit_ne1 (affVarMinusConst_ok_le _ _)).mp hne
      subst hr' hh'
      exact ⟨Heap.Extends.refl _, by simp only [hsv1, hok, beq_iff_eq, ↓reduceIte]; exact htg0⟩
  obtain ⟨ext6, htg1⟩ := hS6 sTg (repAffTermList_mono ext15 htb) (repTagEqList_mono ext15 htg)
  subst hr hh
  refine ⟨ext15.trans ext6, _, _, _, _, _, _, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact repNatList_mono (ext4.trans (ext5.trans ext6)) hvb1
  · exact repFieldPairList_mono (ext2.trans (ext3.trans (ext4.trans (ext5.trans ext6)))) hzw1
  · exact repFieldPairList_mono (ext5.trans ext6) hdj1
  · exact repZwoAffList_mono (ext3.trans (ext4.trans (ext5.trans ext6))) hza1
  · exact repExclEdgeList_mono ext6 hex1
  · exact htg1

theorem process_pair_refines {a b : AffNode} {st : PairState}
    {av bv zvv vbv zwv djv zav exv tgv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ha : RepAffNode h a av) (hb : RepAffNode h b bv)
    (hzv : RepNatList h st.zvars zvv) (hvb : RepNatList h st.vbool vbv)
    (hzw : RepFieldPairList h st.zwo zwv) (hdj : RepFieldPairList h st.disj djv)
    (hza : RepZwoAffList h st.zaffs zav) (hex : RepExclEdgeList h st.excls exv)
    (htg : RepTagEqList h st.tags tgv)
    (ob : ObsFn W "StarkVerifier::process_pair" [av, bv, zvv, vbv, zwv, djv, zav, exv, tgv] h r h' cs) :
    Heap.Extends h h' ∧
      let out := processPair a b st
      ∃ zv2 vb2 zw2 dj2 za2 ex2 tg2, r = .tuple [zv2, vb2, zw2, dj2, za2, ex2, tg2] ∧
        RepNatList h' out.zvars zv2 ∧ RepNatList h' out.vbool vb2 ∧
        RepFieldPairList h' out.zwo zw2 ∧ RepFieldPairList h' out.disj dj2 ∧
        RepZwoAffList h' out.zaffs za2 ∧ RepExclEdgeList h' out.excls ex2 ∧
        RepTagEqList h' out.tags tg2 := by
  obtain ⟨tav, hav, hca, hta, htaLen⟩ := ha
  obtain ⟨tbv, hbv, hcb, htb, htbLen⟩ := hb
  cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::process_pair».obs ob
  rename_i haEq hbEq esvA segZ ed1 ed2 hr hh _
  rw [hav] at haEq; simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at haEq
  obtain ⟨rfl, rfl⟩ := haEq
  rw [hbv] at hbEq; simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hbEq
  obtain ⟨rfl, rfl⟩ := hbEq
  obtain ⟨rfl, etSvA, hsvAC⟩ := aff_single_var_refines hta esvA
  obtain ⟨rfl, rfl⟩ := tuple2 etSvA
  set svA := affSingleVar a.c a.ts
  have hS1 : ∀ {m0 v1 m1 cs1},
      MultiStarkSource.Aggregate.Obs.«StarkVerifier::process_pair».Seg_pnpdngho
        (natV svA.fst) (natV svA.snd) (natV b.c) tbv (natV a.c) tav av bv
        zvv vbv zwv djv zav exv tgv m0 v1 m1 cs1 →
      RepAffTermList m0 a.ts tav → RepAffTermList m0 b.ts tbv → RepNatList m0 st.zvars zvv →
      Heap.Extends m0 m1 ∧ RepNatList m1
        (if svA.fst == 1 && affEqUpToSign a.c a.ts b.c b.ts == 1 then addFieldUniq st.zvars svA.snd else st.zvars) v1 := by
    intro m0 v1 m1 cs1 s hta0 htb0 hzv0
    cases s with
    | n1 =>
      rename_i eeq hmul eadd _
      obtain ⟨extA, rfl⟩ := aff_eq_up_to_sign_refines hca hcb hta0 htb0 eeq
      have hm := byte_mul_natV hmul
      have hm1 : svA.fst * affEqUpToSign a.c a.ts b.c b.ts = 1 :=
        (bit_eq1 (bit_mul_le_one (affSingleVar_le_one _ _) (affEqUpToSign_le_one _ _ _ _))).mp hm.symm
      obtain ⟨h1, h2⟩ := bit_mul_eq_one (affSingleVar_le_one _ _) hm1
      obtain ⟨extB, hz⟩ := add_field_uniq_refines hsvAC (repNatList_mono extA hzv0) eadd
      exact ⟨extA.trans extB, by simpa [svA, h1, h2] using hz⟩
    | other =>
      rename_i eeq hmul hne hr' hh' _
      obtain ⟨extA, rfl⟩ := aff_eq_up_to_sign_refines hca hcb hta0 htb0 eeq
      obtain rfl := byte_mul_natV hmul
      have hnot : (svA.fst == 1 && affEqUpToSign a.c a.ts b.c b.ts == 1) = false := by
        cases hc : (svA.fst == 1 && affEqUpToSign a.c a.ts b.c b.ts == 1)
        · rfl
        · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at hc
          apply hne; rw [hc.1, hc.2]; rfl
      subst hr' hh'
      exact ⟨extA, by simp only [hnot, Bool.false_eq_true, ↓reduceIte]; exact repNatList_mono extA hzv0⟩
  obtain ⟨ext1, hzv1⟩ := hS1 segZ hta htb hzv
  let d0 : PairDirState :=
    { vbool := st.vbool, zwo := st.zwo, disj := st.disj
      zaffs := st.zaffs, excls := st.excls, tags := st.tags }
  obtain ⟨ext2, vb1, zw1, dj1, za1, ex1, tg1, et1, hvb1, hzw1, hdj1, hza1, hex1, htg1⟩ :=
    process_pair_dir_refines (st := d0) hcb
      (repAffTermList_mono ext1 hta) (repAffTermList_mono ext1 htb) htbLen
      (repNatList_mono ext1 hvb) (repFieldPairList_mono ext1 hzw) (repFieldPairList_mono ext1 hdj)
      (repZwoAffList_mono ext1 hza) (repExclEdgeList_mono ext1 hex) (repTagEqList_mono ext1 htg) ed1
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := tuple6 et1
  obtain ⟨ext3, vb2, zw2, dj2, za2, ex2, tg2, et2, hvb2, hzw2, hdj2, hza2, hex2, htg2⟩ :=
    process_pair_dir_refines hca
      (repAffTermList_mono (ext1.trans ext2) htb) (repAffTermList_mono (ext1.trans ext2) hta) htaLen
      hvb1 hzw1 hdj1 hza1 hex1 htg1 ed2
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := tuple6 et2
  subst hr hh
  exact ⟨(ext1.trans ext2).trans ext3, _, _, _, _, _, _, _, rfl,
    repNatList_mono (ext2.trans ext3) hzv1, hvb2, hzw2, hdj2, hza2, hex2, htg2⟩

theorem scan_zeros_facts_refines (zeros : NatList) : ∀ {nodes : SysNodeList} {nc : Nat}
    {affsRev : OptAffList} {st : ScanZerosState}
    {nv av zv zvv vbv zwv djv zav exv tgv lnv trv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)},
    nc < 2 ^ 16 → (optAffsL affsRev).length = nc →
    RepSysNodes h nodes nv → (∀ nd ∈ sysNodesL nodes, NodeDagOk nd) →
    RepOptAffList h affsRev av → RepNatList h zeros zv → (∀ z ∈ zeros.toL, z < 2 ^ 16) →
    RepNatList h st.zvars zvv → RepNatList h st.vbool vbv →
    RepFieldPairList h st.zwo zwv → RepFieldPairList h st.disj djv →
    RepZwoAffList h st.zaffs zav → RepExclEdgeList h st.excls exv →
    RepTagEqList h st.tags tgv → RepAffNodeList h st.lins lnv →
    RepTripleZeroList h st.triples trv →
    ObsFn W "StarkVerifier::scan_zeros_facts"
      [nv, natV nc, av, zv, zvv, vbv, zwv, djv, zav, exv, tgv, lnv, trv] h r h' cs →
    Heap.Extends h h' ∧
      let out := scanZerosFacts nodes nc affsRev zeros st
      ∃ zv1 vb1 zw1 dj1 za1 ex1 tg1 ln1 tr1,
        r = .tuple [zv1, vb1, zw1, dj1, za1, ex1, tg1, ln1, tr1] ∧
        RepNatList h' out.zvars zv1 ∧ RepNatList h' out.vbool vb1 ∧
        RepFieldPairList h' out.zwo zw1 ∧ RepFieldPairList h' out.disj dj1 ∧
        RepZwoAffList h' out.zaffs za1 ∧ RepExclEdgeList h' out.excls ex1 ∧
        RepTagEqList h' out.tags tg1 ∧ RepAffNodeList h' out.lins ln1 ∧
        RepTripleZeroList h' out.triples tr1 := by
  induction zeros with
  | nil =>
    intro nodes nc affsRev st nv av zv zvv vbv zwv djv zav exv tgv lnv trv r h h' cs
      _ _ _ _ _ hzs _ hzv hvb hzw hdj hza hex htg hln htr ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::scan_zeros_facts».obs ob with
    | Nil =>
      rename_i _ hr hh _
      subst hr hh
      exact ⟨Heap.Extends.refl _, _, _, _, _, _, _, _, _, _, rfl, hzv, hvb, hzw, hdj, hza, hex, htg, hln, htr⟩
    | Cons_n0 => rename_i ld _ _ _; obtain ⟨_, _, he, -⟩ := natL_cons hzs ld; cases he
    | Cons_other_n1 => rename_i ld _ _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := natL_cons hzs ld; cases he
    | Cons_other_n2 => rename_i ld _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := natL_cons hzs ld; cases he
    | Cons_other_n3 => rename_i ld _ _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := natL_cons hzs ld; cases he
    | Cons_other_other => rename_i ld _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := natL_cons hzs ld; cases he
  | cons z0 rest0 ih =>
    intro nodes nc affsRev st nv av zv zvv vbv zwv djv zav exv tgv lnv trv r h h' cs
      hnc hlen hns hdag hav hzs hz16 hzv hvb hzw hdj hza hex htg hln htr ob
    have hz0 : z0 < 2 ^ 16 := hz16 z0 (by simp [NatList.toL])
    have hzR : ∀ z ∈ rest0.toL, z < 2 ^ 16 := fun z hm => hz16 z (by simp [NatList.toL, hm])
    have inv := collectMulFactors_inv nodes nc affsRev 8 z0
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::scan_zeros_facts».obs ob with
    | Nil => rename_i ld _ _ _; cases natL_nil hzs ld
    | Cons_n0 =>
      rename_i ld ecmf rec _
      obtain ⟨z', rest', he, rfl, -, hrest⟩ := natL_cons hzs ld; cases he
      rw [show (Value.field 8 : SourceValue F) = natV 8 by rfl] at ecmf
      obtain ⟨ext1, fv, et, _⟩ := collect_mul_factors_refines 8 (canon_of_lt (by omega)) hnc hz0 hlen hns hdag hav ecmf
      obtain ⟨eo, rfl, rfl⟩ := tuple3 et
      have hok0 : (collectMulFactors nodes nc affsRev z0 8).ok = 0 := (bit_eq0 inv.1).mp eo.symm
      obtain ⟨ext2, res⟩ := ih hnc hlen (repSysNodes_mono ext1 hns) hdag (repOptAffList_mono ext1 hav)
        (repNatList_mono ext1 hrest) hzR (repNatList_mono ext1 hzv) (repNatList_mono ext1 hvb)
        (repFieldPairList_mono ext1 hzw) (repFieldPairList_mono ext1 hdj) (repZwoAffList_mono ext1 hza)
        (repExclEdgeList_mono ext1 hex) (repTagEqList_mono ext1 htg) (repAffNodeList_mono ext1 hln)
        (repTripleZeroList_mono ext1 htr) rec
      exact ⟨ext1.trans ext2, by simpa [scanZerosFacts, hok0] using res⟩
    | Cons_other_n1 =>
      rename_i ld ecmf hokNe ldF esv segZ segL rec _
      obtain ⟨z', rest', he, rfl, -, hrest⟩ := natL_cons hzs ld; cases he
      rw [show (Value.field 8 : SourceValue F) = natV 8 by rfl] at ecmf
      obtain ⟨ext1, fv, et, hfv⟩ := collect_mul_factors_refines 8 (canon_of_lt (by omega)) hnc hz0 hlen hns hdag hav ecmf
      obtain ⟨rfl, ec, rfl⟩ := tuple3 et
      have hokNe0 : (collectMulFactors nodes nc affsRev z0 8).ok ≠ 0 := (bit_ne0 inv.1).mp hokNe
      have hcnt1 : (collectMulFactors nodes nc affsRev z0 8).count = 1 :=
        (natV_eq_iff (canon_of_lt (by omega)) (canon_of_lt (by omega))).mp ec.symm
      obtain ⟨f0, r0, hfEq, ⟨tv0, hf0v, hfc0, hft0, hftLen⟩, -⟩ := affNodeL_cons hfv ldF
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hf0v
      obtain ⟨rfl, rfl⟩ := hf0v
      obtain ⟨rfl, etSv, hsvC⟩ := aff_single_var_refines hft0 esv
      obtain ⟨rfl, rfl⟩ := tuple2 etSv
      set sv := affSingleVar f0.c f0.ts
      have hS2 : ∀ {tv0 xr0 xok xfs xrest m0 v1 m1 cs1},
          MultiStarkSource.Aggregate.Obs.«StarkVerifier::scan_zeros_facts».Seg_zxjdasbz
            (natV sv.fst) (natV sv.snd) (natV f0.c) tv0 (.construct "StarkVerifier::AffNode" "Mk" [natV f0.c, tv0])
            xr0 xok (.field 1) xfs (natV z0) xrest nv (natV nc) av zv zvv vbv zwv djv zav exv tgv lnv trv
            m0 v1 m1 cs1 →
          RepNatList m0 st.zvars zvv →
          Heap.Extends m0 m1 ∧ RepNatList m1
            (if sv.fst == 1 then addFieldUniq st.zvars sv.snd else st.zvars) v1 := by
        intro tv0 xr0 xok xfs xrest m0 v1 m1 cs1 s hzv0
        cases s with
        | n1 =>
          rename_i h1 eadd _
          have hs1 : sv.fst = 1 := (bit_eq1 (affSingleVar_le_one _ _)).mp h1
          obtain ⟨ext, hz⟩ := add_field_uniq_refines hsvC hzv0 eadd
          exact ⟨ext, by simpa [hs1] using hz⟩
        | other =>
          rename_i hne hr' hh' _
          have hs0 : sv.fst ≠ 1 := (bit_ne1 (affSingleVar_le_one _ _)).mp hne
          subst hr' hh'
          exact ⟨Heap.Extends.refl _, by simp only [hs0, beq_iff_eq, ↓reduceIte]; exact hzv0⟩
      obtain ⟨ext2, hzv1⟩ := hS2 segZ (repNatList_mono ext1 hzv)
      have ext12 := ext1.trans ext2
      have hS3 : ∀ {vt tv0 xr0 xok xfs xrest m0 v1 m1 cs1},
          MultiStarkSource.Aggregate.Obs.«StarkVerifier::scan_zeros_facts».Seg_wbxosnig
            vt (natV sv.fst) (natV sv.snd) (natV f0.c) tv0 (.construct "StarkVerifier::AffNode" "Mk" [natV f0.c, tv0])
            xr0 xok (.field 1) xfs (natV z0) xrest nv (natV nc) av zv zvv vbv zwv djv zav exv tgv lnv trv
            m0 v1 m1 cs1 →
          RepAffTermList m0 f0.ts tv0 → RepAffNodeList m0 st.lins lnv →
          Heap.Extends m0 m1 ∧ RepAffNodeList m1
            (if sv.fst == 0 then .cons f0 st.lins else st.lins) v1 := by
        intro vt tv0 xr0 xok xfs xrest m0 v1 m1 cs1 s hft0' hln0
        cases s with
        | n0 =>
          rename_i h0 hr' hh' _
          have hs0 : sv.fst = 0 := (bit_eq0 (affSingleVar_le_one _ _)).mp h0
          subst hr' hh'
          refine ⟨Heap.Extends.snoc _ _, ?_⟩
          simp only [hs0, beq_self_eq_true, ↓reduceIte]
          exact repList_store_cons repAffNode_mono ⟨tv0, rfl, hfc0, hft0', hftLen⟩ hln0
        | other =>
          rename_i hne hr' hh' _
          have hsne : sv.fst ≠ 0 := (bit_ne0 (affSingleVar_le_one _ _)).mp hne
          subst hr' hh'
          exact ⟨Heap.Extends.refl _, by simp only [hsne, beq_iff_eq, ↓reduceIte]; exact hln0⟩
      obtain ⟨ext3, hln1⟩ := hS3 segL (repAffTermList_mono ext2 hft0) (repAffNodeList_mono ext12 hln)
      have ext13 := ext12.trans ext3
      let st1 : ScanZerosState :=
        { st with
          zvars := if sv.fst == 1 then addFieldUniq st.zvars sv.snd else st.zvars
          lins := if sv.fst == 0 then .cons f0 st.lins else st.lins }
      obtain ⟨ext4, res⟩ := ih (st := st1) hnc hlen (repSysNodes_mono ext13 hns) hdag
        (repOptAffList_mono ext13 hav) (repNatList_mono ext13 hrest) hzR
        (repNatList_mono ext3 hzv1) (repNatList_mono ext13 hvb)
        (repFieldPairList_mono ext13 hzw) (repFieldPairList_mono ext13 hdj)
        (repZwoAffList_mono ext13 hza) (repExclEdgeList_mono ext13 hex)
        (repTagEqList_mono ext13 htg) hln1 (repTripleZeroList_mono ext13 htr) rec
      exact ⟨ext13.trans ext4, by simpa [scanZerosFacts, hokNe0, hcnt1, hfEq, st1, sv] using res⟩
    | Cons_other_n2 =>
      rename_i ld ecmf hokNe ld1 ld2 epp rec _
      obtain ⟨z', rest', he, rfl, -, hrest⟩ := natL_cons hzs ld; cases he
      rw [show (Value.field 8 : SourceValue F) = natV 8 by rfl] at ecmf
      obtain ⟨ext1, fv, et, hfv⟩ := collect_mul_factors_refines 8 (canon_of_lt (by omega)) hnc hz0 hlen hns hdag hav ecmf
      obtain ⟨rfl, ec, rfl⟩ := tuple3 et
      have hokNe0 : (collectMulFactors nodes nc affsRev z0 8).ok ≠ 0 := (bit_ne0 inv.1).mp hokNe
      have hcnt2 : (collectMulFactors nodes nc affsRev z0 8).count = 2 :=
        (natV_eq_iff (canon_of_lt (by omega)) (canon_of_lt (by omega))).mp ec.symm
      obtain ⟨f0, r1, hfEq1, hf0, hr1⟩ := affNodeL_cons hfv ld1
      obtain ⟨f1, r2, hfEq2, hf1, -⟩ := affNodeL_cons hr1 ld2
      let p0 : PairState :=
        { zvars := st.zvars, vbool := st.vbool, zwo := st.zwo, disj := st.disj
          zaffs := st.zaffs, excls := st.excls, tags := st.tags }
      obtain ⟨ext2, zv1, vb1, zw1, dj1, za1, ex1, tg1, etp, hzv1, hvb1, hzw1, hdj1, hza1, hex1, htg1⟩ :=
        process_pair_refines (st := p0) hf0 hf1
          (repNatList_mono ext1 hzv) (repNatList_mono ext1 hvb)
          (repFieldPairList_mono ext1 hzw) (repFieldPairList_mono ext1 hdj)
          (repZwoAffList_mono ext1 hza) (repExclEdgeList_mono ext1 hex)
          (repTagEqList_mono ext1 htg) epp
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := tuple7 etp
      have ext12 := ext1.trans ext2
      let p := processPair f0 f1 p0
      let st1 : ScanZerosState :=
        { zvars := p.zvars, vbool := p.vbool, zwo := p.zwo, disj := p.disj
          zaffs := p.zaffs, excls := p.excls, tags := p.tags
          lins := st.lins, triples := st.triples }
      obtain ⟨ext3, res⟩ := ih (st := st1) hnc hlen (repSysNodes_mono ext12 hns) hdag
        (repOptAffList_mono ext12 hav) (repNatList_mono ext12 hrest) hzR
        hzv1 hvb1 hzw1 hdj1 hza1 hex1 htg1
        (repAffNodeList_mono ext12 hln) (repTripleZeroList_mono ext12 htr) rec
      exact ⟨ext12.trans ext3, by simpa [scanZerosFacts, hokNe0, hcnt2, hfEq1, hfEq2, st1, p, p0] using res⟩
    | Cons_other_n3 =>
      rename_i ld ecmf hokNe ld1 ld2 ld3 hm1 rec _
      obtain ⟨z', rest', he, rfl, -, hrest⟩ := natL_cons hzs ld; cases he
      rw [show (Value.field 8 : SourceValue F) = natV 8 by rfl] at ecmf
      obtain ⟨ext1, fv, et, hfv⟩ := collect_mul_factors_refines 8 (canon_of_lt (by omega)) hnc hz0 hlen hns hdag hav ecmf
      obtain ⟨rfl, ec, rfl⟩ := tuple3 et
      have hokNe0 : (collectMulFactors nodes nc affsRev z0 8).ok ≠ 0 := (bit_ne0 inv.1).mp hokNe
      have hcnt3 : (collectMulFactors nodes nc affsRev z0 8).count = 3 :=
        (natV_eq_iff (canon_of_lt (by omega)) (canon_of_lt (by omega))).mp ec.symm
      obtain ⟨f0, r1, hfEq1, hf0, hr1⟩ := affNodeL_cons hfv ld1
      obtain ⟨f1, r2, hfEq2, hf1, hr2⟩ := affNodeL_cons hr1 ld2
      obtain ⟨f2, r3, hfEq3, hf2, -⟩ := affNodeL_cons hr2 ld3
      subst hm1
      let st1 : ScanZerosState := { st with triples := .cons { f0 := f0, f1 := f1, f2 := f2 } st.triples }
      obtain ⟨ext3, res⟩ := ih (st := st1) hnc hlen (repSysNodes_mono (ext1.trans (Heap.Extends.snoc _ _)) hns) hdag
        (repOptAffList_mono (ext1.trans (Heap.Extends.snoc _ _)) hav) (repNatList_mono (ext1.trans (Heap.Extends.snoc _ _)) hrest) hzR
        (repNatList_mono (ext1.trans (Heap.Extends.snoc _ _)) hzv) (repNatList_mono (ext1.trans (Heap.Extends.snoc _ _)) hvb)
        (repFieldPairList_mono (ext1.trans (Heap.Extends.snoc _ _)) hzw) (repFieldPairList_mono (ext1.trans (Heap.Extends.snoc _ _)) hdj)
        (repZwoAffList_mono (ext1.trans (Heap.Extends.snoc _ _)) hza) (repExclEdgeList_mono (ext1.trans (Heap.Extends.snoc _ _)) hex)
        (repTagEqList_mono (ext1.trans (Heap.Extends.snoc _ _)) htg) (repAffNodeList_mono (ext1.trans (Heap.Extends.snoc _ _)) hln)
        (repList_store_cons repTripleZero_mono ⟨_, _, _, rfl, hf0, hf1, hf2⟩ (repTripleZeroList_mono ext1 htr)) rec
      exact ⟨(ext1.trans (Heap.Extends.snoc _ _)).trans ext3, by simpa [scanZerosFacts, hokNe0, hcnt3, hfEq1, hfEq2, hfEq3, st1] using res⟩
    | Cons_other_other =>
      rename_i ld ecmf hokNe hne1 hne2 hne3 rec _
      obtain ⟨z', rest', he, rfl, -, hrest⟩ := natL_cons hzs ld; cases he
      rw [show (Value.field 8 : SourceValue F) = natV 8 by rfl] at ecmf
      obtain ⟨ext1, fv, et, _⟩ := collect_mul_factors_refines 8 (canon_of_lt (by omega)) hnc hz0 hlen hns hdag hav ecmf
      obtain ⟨rfl, rfl, rfl⟩ := tuple3 et
      have hokNe0 : (collectMulFactors nodes nc affsRev z0 8).ok ≠ 0 := (bit_ne0 inv.1).mp hokNe
      have hc1 : (collectMulFactors nodes nc affsRev z0 8).count ≠ 1 := fun e => hne1 (by rw [e]; rfl)
      have hc2 : (collectMulFactors nodes nc affsRev z0 8).count ≠ 2 := fun e => hne2 (by rw [e]; rfl)
      have hc3 : (collectMulFactors nodes nc affsRev z0 8).count ≠ 3 := fun e => hne3 (by rw [e]; rfl)
      obtain ⟨ext2, res⟩ := ih hnc hlen (repSysNodes_mono ext1 hns) hdag (repOptAffList_mono ext1 hav)
        (repNatList_mono ext1 hrest) hzR (repNatList_mono ext1 hzv) (repNatList_mono ext1 hvb)
        (repFieldPairList_mono ext1 hzw) (repFieldPairList_mono ext1 hdj) (repZwoAffList_mono ext1 hza)
        (repExclEdgeList_mono ext1 hex) (repTagEqList_mono ext1 htg) (repAffNodeList_mono ext1 hln)
        (repTripleZeroList_mono ext1 htr) rec
      exact ⟨ext1.trans ext2, by simpa [scanZerosFacts, hokNe0, hc1, hc2, hc3] using res⟩

/-! ## Transitive closure (`zwo_step_inner`, `zwo_step`, `zwo_close`) -/

theorem zwo_step_inner_refines (zwoScan : FieldPairList) : ∀ {s p0 : Nat} {acc : FieldPairList}
    {zv accv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    Canon s → Canon p0 → RepFieldPairList h zwoScan zv → RepFieldPairList h acc accv →
    ObsFn W "StarkVerifier::zwo_step_inner" [zv, natV s, natV p0, accv] h r h' cs →
    Heap.Extends h h' ∧ RepFieldPairList h' (zwoStepInner zwoScan s p0 acc) r := by
  induction zwoScan with
  | nil =>
    intro s p0 acc zv accv r h h' cs _ _ hzv hacc ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::zwo_step_inner».obs ob with
    | Nil => rename_i _ hr hh _; subst hr hh; exact ⟨Heap.Extends.refl _, hacc⟩
    | Cons => rename_i ld _ _ _; obtain ⟨_, _, he, -⟩ := fieldPairL_cons hzv ld; cases he
  | cons pr rest ih =>
    intro s p0 acc zv accv r h h' cs hs hp0 hzv hacc ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::zwo_step_inner».obs ob with
    | Nil => rename_i ld _ _ _; cases fieldPairL_nil hzv ld
    | Cons =>
      rename_i ld seg rec _
      obtain ⟨pr', rest', he, ⟨hpr, hpx, hpy⟩, hrest⟩ := fieldPairL_cons hzv ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hpr
      obtain ⟨rfl, rfl⟩ := hpr
      have hS1 : ∀ {xrest m0 v1 m1 cs1},
          MultiStarkSource.Aggregate.Obs.«StarkVerifier::zwo_step_inner».Seg_lxtdgkjg
            (natV pr.fst) (natV pr.snd) (.construct "StarkVerifier::FieldPair" "Mk" [natV pr.fst, natV pr.snd])
            xrest zv (natV s) (natV p0) accv m0 v1 m1 cs1 →
          RepFieldPairList m0 acc accv →
          Heap.Extends m0 m1 ∧ RepFieldPairList m1
            (if pr.fst == p0 && s != pr.snd then addPairUniq acc s pr.snd else acc) v1 := by
        intro xrest m0 v1 m1 cs1 sg hacc0
        cases sg with
        | n1 =>
          rename_i sub1 ez1 sub2 ez2 subI hmul eadd _
          rw [natV_glSub] at sub1 sub2; cases sub1; cases sub2
          obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez1; rw [glIsZero_sub_eq_glEq] at hmul
          obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez2; rw [glIsZero_sub_eq_glEq] at subI
          obtain rfl := bit_sub1_natV (glEq_le_one s pr.snd) subI
          have hm := byte_mul_natV hmul
          have hm1 : glEq pr.fst p0 * (1 - glEq s pr.snd) = 1 :=
            (bit_eq1 (bit_mul_le_one (glEq_le_one _ _) (by omega))).mp hm.symm
          obtain ⟨h1, h2⟩ := bit_mul_eq_one (glEq_le_one _ _) hm1
          have h1' : pr.fst = p0 := (glEq_canon_iff hpx hp0).mp h1
          have h2' : s ≠ pr.snd := fun e => by rw [(glEq_canon_iff hs hpy).mpr e] at h2; omega
          obtain ⟨ext, ha⟩ := add_pair_uniq_refines hs hpy hacc0 eadd
          exact ⟨ext, by simpa [h1', h2'] using ha⟩
        | other =>
          rename_i sub1 ez1 sub2 ez2 subI hmul hne hr' hh' _
          rw [natV_glSub] at sub1 sub2; cases sub1; cases sub2
          obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez1; rw [glIsZero_sub_eq_glEq] at hmul
          obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez2; rw [glIsZero_sub_eq_glEq] at subI
          obtain rfl := bit_sub1_natV (glEq_le_one s pr.snd) subI
          obtain rfl := byte_mul_natV hmul
          have hnot : (pr.fst == p0 && s != pr.snd) = false := by
            cases hc : (pr.fst == p0 && s != pr.snd)
            · rfl
            · exfalso; simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
              have h0 : glEq s pr.snd = 0 := by
                have := glEq_le_one s pr.snd
                have hne' : glEq s pr.snd ≠ 1 := fun e => hc.2 ((glEq_canon_iff hs hpy).mp e)
                omega
              apply hne; rw [(glEq_canon_iff hpx hp0).mpr hc.1, h0]; rfl
          subst hr' hh'
          exact ⟨Heap.Extends.refl _, by simp only [hnot, Bool.false_eq_true, ↓reduceIte]; exact hacc0⟩
      obtain ⟨ext1, hacc1⟩ := hS1 seg hacc
      obtain ⟨ext2, hres⟩ := ih hs hp0 (repFieldPairList_mono ext1 hrest) hacc1 rec
      exact ⟨ext1.trans ext2, hres⟩

theorem zwo_step_refines (rem : FieldPairList) : ∀ {zwoAll acc : FieldPairList}
    {rv av accv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepFieldPairList h rem rv → RepFieldPairList h zwoAll av → RepFieldPairList h acc accv →
    ObsFn W "StarkVerifier::zwo_step" [rv, av, accv] h r h' cs →
    Heap.Extends h h' ∧ RepFieldPairList h' (zwoStep rem zwoAll acc) r := by
  induction rem with
  | nil =>
    intro zwoAll acc rv av accv r h h' cs hr _ hacc ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::zwo_step».obs ob with
    | Nil => rename_i _ hr' hh' _; subst hr' hh'; exact ⟨Heap.Extends.refl _, hacc⟩
    | Cons => rename_i ld _ _ _; obtain ⟨_, _, he, -⟩ := fieldPairL_cons hr ld; cases he
  | cons pr rest ih =>
    intro zwoAll acc rv av accv r h h' cs hr ha hacc ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::zwo_step».obs ob with
    | Nil => rename_i ld _ _ _; cases fieldPairL_nil hr ld
    | Cons =>
      rename_i ld einn rec _
      obtain ⟨pr', rest', he, ⟨hpr, hpx, hpy⟩, hrest⟩ := fieldPairL_cons hr ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hpr
      obtain ⟨rfl, rfl⟩ := hpr
      obtain ⟨ext1, hacc1⟩ := zwo_step_inner_refines zwoAll hpx hpy ha hacc einn
      obtain ⟨ext2, hres⟩ := ih (repFieldPairList_mono ext1 hrest) (repFieldPairList_mono ext1 ha) hacc1 rec
      exact ⟨ext1.trans ext2, hres⟩

theorem zwo_close_refines : ∀ (rounds : Nat) {zwo : FieldPairList} {zv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, Canon rounds → RepFieldPairList h zwo zv →
    ObsFn W "StarkVerifier::zwo_close" [zv, natV rounds] h r h' cs →
    Heap.Extends h h' ∧ RepFieldPairList h' (zwoClose zwo rounds) r
  | 0, zwo, zv, r, h, h', cs, _, hzv, ob => by
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::zwo_close».obs ob with
    | n0 => rename_i _ hr hh _; subst hr hh; exact ⟨Heap.Extends.refl _, hzv⟩
    | other => rename_i hne _ _ _ _; exact (hne rfl).elim
  | rounds + 1, zwo, zv, r, h, h', cs, hrc, hzv, ob => by
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::zwo_close».obs ob with
    | n0 =>
      rename_i h0 _ _ _
      have := (natV_eq_iff hrc (canon_of_lt (n := 0) (by omega))).mp h0; omega
    | other =>
      rename_i _ estep hsub rec _
      obtain ⟨ext1, hzw1⟩ := zwo_step_refines zwo hzv hzv hzv estep
      have hsubr : evalBinOp .sub (natV (rounds + 1) : SourceValue F) (.field 1) = .ok (natV rounds) := by
        simp [natV, sub_field]
      rw [hsubr] at hsub; cases hsub
      obtain ⟨ext2, hres⟩ := zwo_close_refines rounds (by unfold Canon at hrc ⊢; omega) hzw1 rec
      exact ⟨ext1.trans ext2, hres⟩

/-! ## Triple lifting (`aff_terms_zwo`, `aff_vanishes_at`, `try_lift_triple_perm`, `lift_triples`) -/

theorem affTermsZwo_le_one (ts : AffTermList) (s : Nat) (zwo : FieldPairList) :
    affTermsZwo ts s zwo ≤ 1 := by
  induction ts with
  | nil => simp [affTermsZwo]
  | cons _ _ ih => unfold affTermsZwo; split <;> [exact ih; omega]

theorem aff_terms_zwo_refines (ts : AffTermList) : ∀ {s : Nat} {zwo : FieldPairList}
    {tv zwv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    Canon s → RepAffTermList h ts tv → RepFieldPairList h zwo zwv →
    ObsFn W "StarkVerifier::aff_terms_zwo" [tv, natV s, zwv] h r h' cs →
    h' = h ∧ r = natV (affTermsZwo ts s zwo) := by
  induction ts with
  | nil =>
    intro s zwo tv zwv r h h' cs _ hts _ ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_terms_zwo».obs ob with
    | Nil => rename_i _ hr hh _; exact ⟨hh, by rw [hr]; rfl⟩
    | Cons_n1 => rename_i ld _ _ _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := affTermL_cons hts ld; cases he
    | Cons_other => rename_i ld _ _ _ _ _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := affTermL_cons hts ld; cases he
  | cons t0 rest ih =>
    intro s zwo tv zwv r h h' cs hs hts hzw ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_terms_zwo».obs ob with
    | Nil => rename_i ld _ _ _; cases affTermL_nil hts ld
    | Cons_n1 =>
      rename_i ld hsub ez hsub1 epil hsub2 hmul hsub3 rec _
      obtain ⟨t0', rest', he, ⟨ht0v, ht0c, -⟩, hrest⟩ := affTermL_cons hts ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at ht0v
      obtain ⟨rfl, rfl⟩ := ht0v
      rw [natV_glSub] at hsub; cases hsub
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez; rw [glIsZero_sub_eq_glEq] at hsub1
      obtain rfl := bit_sub1_natV (glEq_le_one t0.col s) hsub1
      obtain ⟨rfl, rfl⟩ := pair_in_list_refines zwo hs (canon16 ht0c) hzw epil
      obtain rfl := bit_sub1_natV (pairInList_le_one zwo s t0.col) hsub2
      obtain rfl := byte_mul_natV hmul
      have h1 := bit_sub1_natV (bit_mul_le_one (by have := glEq_le_one t0.col s; omega)
        (by have := pairInList_le_one zwo s t0.col; omega)) hsub3
      rw [bit_or_eq (glEq_le_one t0.col s) (pairInList_le_one zwo s t0.col)] at h1
      have hor : (glEq t0.col s == 1 || pairInList zwo s t0.col == 1) = true := by
        cases hb : (glEq t0.col s == 1 || pairInList zwo s t0.col == 1)
        · rw [hb] at h1; simp [natV] at h1
        · rfl
      have hcond : (t0.col == s || pairInList zwo s t0.col == 1) = true := by
        simp only [Bool.or_eq_true, beq_iff_eq] at hor ⊢
        exact hor.imp (glEq_canon_iff (canon16 ht0c) hs).mp id
      obtain ⟨hh, hr⟩ := ih hs hrest hzw rec
      exact ⟨hh, by simpa [affTermsZwo, hcond] using hr⟩
    | Cons_other =>
      rename_i ld hsub ez hsub1 epil hsub2 hmul hsub3 hne hr hh _
      obtain ⟨t0', rest', he, ⟨ht0v, ht0c, -⟩, -⟩ := affTermL_cons hts ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at ht0v
      obtain ⟨rfl, rfl⟩ := ht0v
      rw [natV_glSub] at hsub; cases hsub
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez; rw [glIsZero_sub_eq_glEq] at hsub1
      obtain rfl := bit_sub1_natV (glEq_le_one t0.col s) hsub1
      obtain ⟨rfl, rfl⟩ := pair_in_list_refines zwo hs (canon16 ht0c) hzw epil
      obtain rfl := bit_sub1_natV (pairInList_le_one zwo s t0.col) hsub2
      obtain rfl := byte_mul_natV hmul
      obtain rfl := bit_sub1_natV (bit_mul_le_one (by have := glEq_le_one t0.col s; omega)
        (by have := pairInList_le_one zwo s t0.col; omega)) hsub3
      rw [bit_or_eq (glEq_le_one t0.col s) (pairInList_le_one zwo s t0.col)] at hne
      have hcond : (t0.col == s || pairInList zwo s t0.col == 1) = false := by
        cases hc : (t0.col == s || pairInList zwo s t0.col == 1)
        · rfl
        · exfalso; simp only [Bool.or_eq_true, beq_iff_eq] at hc
          apply hne
          rcases hc with h1 | h2
          · rw [(glEq_canon_iff (canon16 ht0c) hs).mpr h1]; rfl
          · rw [h2]; simp [natV]
      exact ⟨hh, by rw [hr]; simp [affTermsZwo, hcond, natV]⟩

theorem affVanishesAt_le_one (a : AffNode) (s : Nat) (zwo : FieldPairList) :
    affVanishesAt a s zwo ≤ 1 := by
  unfold affVanishesAt; split <;> omega

theorem aff_vanishes_at_refines {a : AffNode} {s : Nat} {zwo : FieldPairList}
    {av zwv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hs : Canon s) (ha : RepAffNode h a av) (hzw : RepFieldPairList h zwo zwv)
    (ob : ObsFn W "StarkVerifier::aff_vanishes_at" [av, natV s, zwv] h r h' cs) :
    h' = h ∧ r = natV (affVanishesAt a s zwo) := by
  obtain ⟨tv, hv, -, hts, -⟩ := ha
  cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_vanishes_at».obs ob
  rename_i heq ez etz hmul _
  rw [hv] at heq; simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at heq
  obtain ⟨rfl, rfl⟩ := heq
  obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez
  obtain ⟨rfl, rfl⟩ := aff_terms_zwo_refines a.ts hs hts hzw etz
  obtain rfl := byte_mul_natV hmul
  refine ⟨rfl, ?_⟩; apply congrArg natV
  unfold affVanishesAt
  have h1 := glIsZero_le_one a.c
  have h2 := affTermsZwo_le_one a.ts s zwo
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h1 | h1 <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with h2 | h2 <;> simp [h1, h2]

theorem try_lift_triple_perm_refines {sf af bf : AffNode} {st : PairState}
    {sfv afv bfv zvv vbv zwv djv zav exv tgv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hsf : RepAffNode h sf sfv) (haf : RepAffNode h af afv) (hbf : RepAffNode h bf bfv)
    (hzv : RepNatList h st.zvars zvv) (hvb : RepNatList h st.vbool vbv)
    (hzw : RepFieldPairList h st.zwo zwv) (hdj : RepFieldPairList h st.disj djv)
    (hza : RepZwoAffList h st.zaffs zav) (hex : RepExclEdgeList h st.excls exv)
    (htg : RepTagEqList h st.tags tgv)
    (ob : ObsFn W "StarkVerifier::try_lift_triple_perm"
      [sfv, afv, bfv, zvv, vbv, zwv, djv, zav, exv, tgv] h r h' cs) :
    Heap.Extends h h' ∧
      let out := tryLiftTriplePerm sf af bf st
      ∃ zv1 vb1 zw1 dj1 za1 ex1 tg1, r = .tuple [zv1, vb1, zw1, dj1, za1, ex1, tg1] ∧
        RepNatList h' out.zvars zv1 ∧ RepNatList h' out.vbool vb1 ∧
        RepFieldPairList h' out.zwo zw1 ∧ RepFieldPairList h' out.disj dj1 ∧
        RepZwoAffList h' out.zaffs za1 ∧ RepExclEdgeList h' out.excls ex1 ∧
        RepTagEqList h' out.tags tg1 := by
  obtain ⟨stv, hsfv, -, hsts, -⟩ := hsf
  cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::try_lift_triple_perm».obs ob with
  | n1 =>
    rename_i heq esv ein hm1 eva hsub1 evb hsub2 hm2 hsub3 hm3 epp _
    rw [hsfv] at heq; simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at heq
    obtain ⟨rfl, rfl⟩ := heq
    obtain ⟨rfl, etSv, hsC⟩ := aff_single_var_refines hsts esv
    obtain ⟨rfl, rfl⟩ := tuple2 etSv
    set sv := affSingleVar sf.c sf.ts
    obtain ⟨rfl, rfl⟩ := field_in_list_refines st.vbool hsC hvb ein
    obtain rfl := byte_mul_natV hm1
    obtain ⟨rfl, rfl⟩ := aff_vanishes_at_refines hsC haf hzw eva
    obtain rfl := bit_sub1_natV (affVanishesAt_le_one af sv.snd st.zwo) hsub1
    obtain ⟨rfl, rfl⟩ := aff_vanishes_at_refines hsC hbf hzw evb
    obtain rfl := bit_sub1_natV (affVanishesAt_le_one bf sv.snd st.zwo) hsub2
    obtain rfl := byte_mul_natV hm2
    obtain rfl := bit_sub1_natV (bit_mul_le_one (by have := affVanishesAt_le_one af sv.snd st.zwo; omega)
      (by have := affVanishesAt_le_one bf sv.snd st.zwo; omega)) hsub3
    rw [bit_or_eq (affVanishesAt_le_one af sv.snd st.zwo) (affVanishesAt_le_one bf sv.snd st.zwo)] at hm3
    have hm := byte_mul_natV hm3
    have hle1 := bit_mul_le_one (affSingleVar_le_one sf.c sf.ts) (natInList_le_one st.vbool sv.snd)
    have hle2 : (if affVanishesAt af sv.snd st.zwo == 1 || affVanishesAt bf sv.snd st.zwo == 1 then 1 else 0) ≤ 1 := by
      split <;> omega
    have hm1' := (bit_eq1 (bit_mul_le_one hle1 hle2)).mp hm.symm
    obtain ⟨h12, h3⟩ := bit_mul_eq_one hle1 hm1'
    obtain ⟨h1, h2⟩ := bit_mul_eq_one (affSingleVar_le_one _ _) h12
    have h3' : (affVanishesAt af sv.snd st.zwo == 1 || affVanishesAt bf sv.snd st.zwo == 1) = true := by
      cases hb : (affVanishesAt af sv.snd st.zwo == 1 || affVanishesAt bf sv.snd st.zwo == 1)
      · rw [hb] at h3; simp at h3
      · rfl
    obtain ⟨ext, res⟩ := process_pair_refines haf hbf hzv hvb hzw hdj hza hex htg epp
    exact ⟨ext, by simpa [tryLiftTriplePerm, sv, h1, h2, h3'] using res⟩
  | other =>
    rename_i heq esv ein hm1 eva hsub1 evb hsub2 hm2 hsub3 hm3 hne hr hh _
    rw [hsfv] at heq; simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at heq
    obtain ⟨rfl, rfl⟩ := heq
    obtain ⟨rfl, etSv, hsC⟩ := aff_single_var_refines hsts esv
    obtain ⟨rfl, rfl⟩ := tuple2 etSv
    set sv := affSingleVar sf.c sf.ts
    obtain ⟨rfl, rfl⟩ := field_in_list_refines st.vbool hsC hvb ein
    obtain rfl := byte_mul_natV hm1
    obtain ⟨rfl, rfl⟩ := aff_vanishes_at_refines hsC haf hzw eva
    obtain rfl := bit_sub1_natV (affVanishesAt_le_one af sv.snd st.zwo) hsub1
    obtain ⟨rfl, rfl⟩ := aff_vanishes_at_refines hsC hbf hzw evb
    obtain rfl := bit_sub1_natV (affVanishesAt_le_one bf sv.snd st.zwo) hsub2
    obtain rfl := byte_mul_natV hm2
    obtain rfl := bit_sub1_natV (bit_mul_le_one (by have := affVanishesAt_le_one af sv.snd st.zwo; omega)
      (by have := affVanishesAt_le_one bf sv.snd st.zwo; omega)) hsub3
    rw [bit_or_eq (affVanishesAt_le_one af sv.snd st.zwo) (affVanishesAt_le_one bf sv.snd st.zwo)] at hm3
    obtain rfl := byte_mul_natV hm3
    have hnot : (sv.fst == 1 && natInList st.vbool sv.snd == 1 &&
        (affVanishesAt af sv.snd st.zwo == 1 || affVanishesAt bf sv.snd st.zwo == 1)) = false := by
      cases hc : (sv.fst == 1 && natInList st.vbool sv.snd == 1 &&
          (affVanishesAt af sv.snd st.zwo == 1 || affVanishesAt bf sv.snd st.zwo == 1))
      · rfl
      · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at hc
        apply hne; rw [hc.1.1, hc.1.2, hc.2]; rfl
    subst hr hh
    exact ⟨Heap.Extends.refl _, _, _, _, _, _, _, _, rfl,
      by simp only [tryLiftTriplePerm, sv, hnot, Bool.false_eq_true, ↓reduceIte]; exact hzv,
      by simp only [tryLiftTriplePerm, sv, hnot, Bool.false_eq_true, ↓reduceIte]; exact hvb,
      by simp only [tryLiftTriplePerm, sv, hnot, Bool.false_eq_true, ↓reduceIte]; exact hzw,
      by simp only [tryLiftTriplePerm, sv, hnot, Bool.false_eq_true, ↓reduceIte]; exact hdj,
      by simp only [tryLiftTriplePerm, sv, hnot, Bool.false_eq_true, ↓reduceIte]; exact hza,
      by simp only [tryLiftTriplePerm, sv, hnot, Bool.false_eq_true, ↓reduceIte]; exact hex,
      by simp only [tryLiftTriplePerm, sv, hnot, Bool.false_eq_true, ↓reduceIte]; exact htg⟩

theorem lift_triples_refines (triples : TripleZeroList) : ∀ {st : PairState}
    {trv zvv vbv zwv djv zav exv tgv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepTripleZeroList h triples trv →
    RepNatList h st.zvars zvv → RepNatList h st.vbool vbv →
    RepFieldPairList h st.zwo zwv → RepFieldPairList h st.disj djv →
    RepZwoAffList h st.zaffs zav → RepExclEdgeList h st.excls exv →
    RepTagEqList h st.tags tgv →
    ObsFn W "StarkVerifier::lift_triples" [trv, zvv, vbv, zwv, djv, zav, exv, tgv] h r h' cs →
    Heap.Extends h h' ∧
      let out := liftTriples triples st
      ∃ zv1 vb1 zw1 dj1 za1 ex1 tg1, r = .tuple [zv1, vb1, zw1, dj1, za1, ex1, tg1] ∧
        RepNatList h' out.zvars zv1 ∧ RepNatList h' out.vbool vb1 ∧
        RepFieldPairList h' out.zwo zw1 ∧ RepFieldPairList h' out.disj dj1 ∧
        RepZwoAffList h' out.zaffs za1 ∧ RepExclEdgeList h' out.excls ex1 ∧
        RepTagEqList h' out.tags tg1 := by
  induction triples with
  | nil =>
    intro st trv zvv vbv zwv djv zav exv tgv r h h' cs htr hzv hvb hzw hdj hza hex htg ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::lift_triples».obs ob with
    | Nil =>
      rename_i _ hr hh _; subst hr hh
      exact ⟨Heap.Extends.refl _, _, _, _, _, _, _, _, rfl, hzv, hvb, hzw, hdj, hza, hex, htg⟩
    | Cons => rename_i ld _ _ _ _ _; obtain ⟨_, _, he, -⟩ := tripleZeroL_cons htr ld; cases he
  | cons tr rest ih =>
    intro st trv zvv vbv zwv djv zav exv tgv r h h' cs htr hzv hvb hzw hdj hza hex htg ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::lift_triples».obs ob with
    | Nil => rename_i ld _ _ _; cases tripleZeroL_nil htr ld
    | Cons =>
      rename_i ld ep1 ep2 ep3 rec _
      obtain ⟨tr', rest', he, ⟨v0, v1, v2, htv, hf0, hf1, hf2⟩, hrest⟩ := tripleZeroL_cons htr ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at htv
      obtain ⟨rfl, rfl, rfl⟩ := htv
      obtain ⟨ext1, zv1, vb1, zw1, dj1, za1, ex1, tg1, et1, hzv1, hvb1, hzw1, hdj1, hza1, hex1, htg1⟩ :=
        try_lift_triple_perm_refines hf0 hf1 hf2 hzv hvb hzw hdj hza hex htg ep1
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := tuple7 et1
      obtain ⟨ext2, zv2, vb2, zw2, dj2, za2, ex2, tg2, et2, hzv2, hvb2, hzw2, hdj2, hza2, hex2, htg2⟩ :=
        try_lift_triple_perm_refines (repAffNode_mono ext1 hf1) (repAffNode_mono ext1 hf0)
          (repAffNode_mono ext1 hf2) hzv1 hvb1 hzw1 hdj1 hza1 hex1 htg1 ep2
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := tuple7 et2
      have ext12 := ext1.trans ext2
      obtain ⟨ext3, zv3, vb3, zw3, dj3, za3, ex3, tg3, et3, hzv3, hvb3, hzw3, hdj3, hza3, hex3, htg3⟩ :=
        try_lift_triple_perm_refines (repAffNode_mono ext12 hf2) (repAffNode_mono ext12 hf0)
          (repAffNode_mono ext12 hf1) hzv2 hvb2 hzw2 hdj2 hza2 hex2 htg2 ep3
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := tuple7 et3
      have ext13 := ext12.trans ext3
      obtain ⟨ext4, res⟩ := ih (repTripleZeroList_mono ext13 hrest) hzv3 hvb3 hzw3 hdj3 hza3 hex3 htg3 rec
      exact ⟨ext13.trans ext4, res⟩

/-! ## Clique / exclusion / tag lifting (`all_in_list`, `add_pairs_with`, `add_clique_pairs`,
`add_zwo_list`, `split_lin_sb`, `lift_lins`, `lift_excls`, `lift_tags_inner`, `lift_tags`) -/

theorem allInList_le_one (xs set : NatList) : allInList xs set ≤ 1 := by
  induction xs with
  | nil => simp [allInList]
  | cons _ _ ih => unfold allInList; split <;> [exact ih; omega]

theorem all_in_list_refines (xs : NatList) : ∀ {set : NatList} {xv sv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}, RepNatList h xs xv → RepNatList h set sv →
    ObsFn W "StarkVerifier::all_in_list" [xv, sv] h r h' cs →
    h' = h ∧ r = natV (allInList xs set) := by
  induction xs with
  | nil =>
    intro set xv sv r h h' cs hxs _ ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::all_in_list».obs ob with
    | Nil => rename_i _ hr hh _; exact ⟨hh, by rw [hr]; rfl⟩
    | Cons_n1 => rename_i ld _ _ _; obtain ⟨_, _, he, -⟩ := natL_cons hxs ld; cases he
    | Cons_other => rename_i ld _ _ _ _ _; obtain ⟨_, _, he, -⟩ := natL_cons hxs ld; cases he
  | cons x rest ih =>
    intro set xv sv r h h' cs hxs hset ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::all_in_list».obs ob with
    | Nil => rename_i ld _ _ _; cases natL_nil hxs ld
    | Cons_n1 =>
      rename_i ld ein rec _
      obtain ⟨x', rest', he, rfl, hxc, hrest⟩ := natL_cons hxs ld; cases he
      obtain ⟨rfl, he1⟩ := field_in_list_refines set hxc hset ein
      have h1 : natInList set x = 1 := (bit_eq1 (natInList_le_one _ _)).mp he1.symm
      obtain ⟨hh, hr⟩ := ih hrest hset rec
      exact ⟨hh, by simpa [allInList, h1] using hr⟩
    | Cons_other =>
      rename_i ld ein hne hr hh _
      obtain ⟨x', rest', he, rfl, hxc, -⟩ := natL_cons hxs ld; cases he
      obtain ⟨rfl, rfl⟩ := field_in_list_refines set hxc hset ein
      have h0 : natInList set x ≠ 1 := (bit_ne1 (natInList_le_one _ _)).mp hne
      exact ⟨hh, by rw [hr]; simp [allInList, h0, natV]⟩

theorem add_pairs_with_refines (vs : NatList) : ∀ {u : Nat} {disj : FieldPairList}
    {vv djv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    Canon u → RepNatList h vs vv → RepFieldPairList h disj djv →
    ObsFn W "StarkVerifier::add_pairs_with" [natV u, vv, djv] h r h' cs →
    Heap.Extends h h' ∧ RepFieldPairList h' (addPairsWith u vs disj) r := by
  induction vs with
  | nil =>
    intro u disj vv djv r h h' cs _ hvs hdj ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::add_pairs_with».obs ob with
    | Nil => rename_i _ hr hh _; subst hr hh; exact ⟨Heap.Extends.refl _, hdj⟩
    | Cons => rename_i ld _ _ _; obtain ⟨_, _, he, -⟩ := natL_cons hvs ld; cases he
  | cons v rest ih =>
    intro u disj vv djv r h h' cs hu hvs hdj ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::add_pairs_with».obs ob with
    | Nil => rename_i ld _ _ _; cases natL_nil hvs ld
    | Cons =>
      rename_i ld seg rec _
      obtain ⟨v', rest', he, rfl, hvc, hrest⟩ := natL_cons hvs ld; cases he
      have hS1 : ∀ {xrest m0 v1 m1 cs1},
          MultiStarkSource.Aggregate.Obs.«StarkVerifier::add_pairs_with».Seg_ikhfnfbc
            (natV v) xrest (natV u) vv djv m0 v1 m1 cs1 →
          RepFieldPairList m0 disj djv →
          Heap.Extends m0 m1 ∧ RepFieldPairList m1
            (if u == v then disj else addPairUniq disj u v) v1 := by
        intro xrest m0 v1 m1 cs1 sg hdj0
        cases sg with
        | n1 =>
          rename_i hsub ez hr' hh' _
          rw [natV_glSub] at hsub; cases hsub
          obtain ⟨rfl, he1⟩ := fields_is_zero_natV ez; rw [glIsZero_sub_eq_glEq] at he1
          have huv : u = v := (glEq_canon_iff hu hvc).mp ((bit_eq1 (glEq_le_one _ _)).mp he1.symm)
          subst hr' hh'
          exact ⟨Heap.Extends.refl _, by simpa [huv] using hdj0⟩
        | other =>
          rename_i hsub ez hne eadd _
          rw [natV_glSub] at hsub; cases hsub
          obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez; rw [glIsZero_sub_eq_glEq] at hne
          have huv : u ≠ v := fun e => hne (by rw [(glEq_canon_iff hu hvc).mpr e]; rfl)
          obtain ⟨ext, hd⟩ := add_pair_uniq_refines hu hvc hdj0 eadd
          exact ⟨ext, by simpa [huv] using hd⟩
      obtain ⟨ext1, hdj1⟩ := hS1 seg hdj
      obtain ⟨ext2, hres⟩ := ih hu (repNatList_mono ext1 hrest) hdj1 rec
      exact ⟨ext1.trans ext2, hres⟩

theorem add_clique_pairs_refines (vs : NatList) : ∀ {disj : FieldPairList}
    {vv djv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepNatList h vs vv → RepFieldPairList h disj djv →
    ObsFn W "StarkVerifier::add_clique_pairs" [vv, djv] h r h' cs →
    Heap.Extends h h' ∧ RepFieldPairList h' (addCliquePairs vs disj) r := by
  induction vs with
  | nil =>
    intro disj vv djv r h h' cs hvs hdj ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::add_clique_pairs».obs ob with
    | Nil => rename_i _ hr hh _; subst hr hh; exact ⟨Heap.Extends.refl _, hdj⟩
    | Cons => rename_i ld _ _ _; obtain ⟨_, _, he, -⟩ := natL_cons hvs ld; cases he
  | cons v rest ih =>
    intro disj vv djv r h h' cs hvs hdj ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::add_clique_pairs».obs ob with
    | Nil => rename_i ld _ _ _; cases natL_nil hvs ld
    | Cons =>
      rename_i ld epw rec _
      obtain ⟨v', rest', he, rfl, hvc, hrest⟩ := natL_cons hvs ld; cases he
      obtain ⟨ext1, hdj1⟩ := add_pairs_with_refines rest hvc hrest hdj epw
      obtain ⟨ext2, hres⟩ := ih (repNatList_mono ext1 hrest) hdj1 rec
      exact ⟨ext1.trans ext2, hres⟩

theorem add_zwo_list_refines (vs : NatList) : ∀ {s : Nat} {zwo : FieldPairList}
    {vv zwv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    Canon s → RepNatList h vs vv → RepFieldPairList h zwo zwv →
    ObsFn W "StarkVerifier::add_zwo_list" [natV s, vv, zwv] h r h' cs →
    Heap.Extends h h' ∧ RepFieldPairList h' (addZwoList s vs zwo) r := by
  induction vs with
  | nil =>
    intro s zwo vv zwv r h h' cs _ hvs hzw ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::add_zwo_list».obs ob with
    | Nil => rename_i _ hr hh _; subst hr hh; exact ⟨Heap.Extends.refl _, hzw⟩
    | Cons => rename_i ld _ _ _; obtain ⟨_, _, he, -⟩ := natL_cons hvs ld; cases he
  | cons v rest ih =>
    intro s zwo vv zwv r h h' cs hs hvs hzw ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::add_zwo_list».obs ob with
    | Nil => rename_i ld _ _ _; cases natL_nil hvs ld
    | Cons =>
      rename_i ld eadd rec _
      obtain ⟨v', rest', he, rfl, hvc, hrest⟩ := natL_cons hvs ld; cases he
      obtain ⟨ext1, hzw1⟩ := add_pair_uniq_refines hs hvc hzw eadd
      obtain ⟨ext2, hres⟩ := ih hs (repNatList_mono ext1 hrest) hzw1 rec
      exact ⟨ext1.trans ext2, hres⟩

theorem splitLinSb_ok_le (ts : AffTermList) : ∀ (posCnt posCol : Nat) (negs vbool : NatList),
    (splitLinSb ts posCnt posCol negs vbool).ok ≤ 1 := by
  induction ts with
  | nil => intro posCnt posCol negs vbool; simp only [splitLinSb]; split <;> omega
  | cons _ _ ih =>
    intro posCnt posCol negs vbool; simp only [splitLinSb]
    split
    · simp
    · split
      · split
        · exact ih _ _ _ _
        · simp
      · split
        · exact ih _ _ _ _
        · simp

theorem split_lin_sb_refines (ts : AffTermList) : ∀ {posCnt posCol : Nat} {negs vbool : NatList}
    {tv nv vbv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    posCnt ≤ 1 → Canon posCol → RepAffTermList h ts tv →
    RepNatList h negs nv → RepNatList h vbool vbv →
    ObsFn W "StarkVerifier::split_lin_sb" [tv, natV posCnt, natV posCol, nv, vbv] h r h' cs →
    Heap.Extends h h' ∧
      let out := splitLinSb ts posCnt posCol negs vbool
      ∃ rnv, r = .tuple [natV out.ok, natV out.posCol, rnv] ∧
        Canon out.posCol ∧ RepNatList h' out.negs rnv := by
  induction ts with
  | nil =>
    intro posCnt posCol negs vbool tv nv vbv r h h' cs hpc hcol hts hnegs _ ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::split_lin_sb».obs ob with
    | Nil =>
      rename_i _ hr hsub ez hh _
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at hsub; cases hsub
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez
      rw [glIsZero_sub_eq_glEq] at hr
      subst hr hh
      have hge : glEq posCnt 1 = if posCnt == 1 then 1 else 0 := by
        unfold glEq; rw [glPrime_eq_p, Nat.mod_eq_of_lt (by rw [p_eq]; omega),
          Nat.mod_eq_of_lt (show 1 < p by rw [p_eq]; omega)]
      exact ⟨Heap.Extends.refl _, nv, by simp [splitLinSb, hge], hcol, hnegs⟩
    | Cons_n0 => rename_i ld _ _ _ _ _; obtain ⟨_, _, he, -⟩ := affTermL_cons hts ld; cases he
    | Cons_other_n1_n0 => rename_i ld _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := affTermL_cons hts ld; cases he
    | Cons_other_n1_other => rename_i ld _ _ _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := affTermL_cons hts ld; cases he
    | Cons_other_other_n1 => rename_i ld _ _ _ _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := affTermL_cons hts ld; cases he
    | Cons_other_other_other => rename_i ld _ _ _ _ _ _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := affTermL_cons hts ld; cases he
  | cons t0 rest ih =>
    intro posCnt posCol negs vbool tv nv vbv r h h' cs hpc hcol hts hnegs hvb ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::split_lin_sb».obs ob with
    | Nil => rename_i ld _ _ _ _ _; cases affTermL_nil hts ld
    | Cons_n0 =>
      rename_i ld ein hr hm hh _
      obtain ⟨t0', rest', he, ⟨ht0v, ht0c, -⟩, -⟩ := affTermL_cons hts ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at ht0v
      obtain ⟨rfl, rfl⟩ := ht0v
      obtain ⟨rfl, he0⟩ := field_in_list_refines vbool (canon16 ht0c) hvb ein
      have h0 : natInList vbool t0.col = 0 := (bit_eq0 (natInList_le_one _ _)).mp he0.symm
      subst hr hm hh
      simp only [splitLinSb, h0, beq_self_eq_true, ↓reduceIte]
      exact ⟨Heap.Extends.snoc _ _, _, rfl, canon_of_lt (n := 0) (by omega), natL_store_nil _⟩
    | Cons_other_n1_n0 =>
      rename_i ld ein hne0 subV ez1 hpc0 rec _
      obtain ⟨t0', rest', he, ⟨ht0v, ht0c, -⟩, hrest⟩ := affTermL_cons hts ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at ht0v
      obtain ⟨rfl, rfl⟩ := ht0v
      obtain ⟨rfl, rfl⟩ := field_in_list_refines vbool (canon16 ht0c) hvb ein
      have hin : natInList vbool t0.col ≠ 0 := (bit_ne0 (natInList_le_one _ _)).mp hne0
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at subV; cases subV
      obtain ⟨rfl, he1⟩ := fields_is_zero_natV ez1; rw [glIsZero_sub_eq_glEq] at he1
      have hv1 : glEq t0.coeff 1 = 1 := (bit_eq1 (glEq_le_one _ _)).mp he1.symm
      have hp0 : posCnt = 0 := (bit_eq0 hpc).mp hpc0
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl] at rec
      obtain ⟨ext, res⟩ := ih (by omega) (canon16 ht0c) hrest hnegs hvb rec
      exact ⟨ext, by simpa [splitLinSb, hin, hv1, hp0] using res⟩
    | Cons_other_n1_other =>
      rename_i ld ein hne0 subV ez1 hpcNe hr hm hh _
      obtain ⟨t0', rest', he, ⟨ht0v, ht0c, -⟩, -⟩ := affTermL_cons hts ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at ht0v
      obtain ⟨rfl, rfl⟩ := ht0v
      obtain ⟨rfl, rfl⟩ := field_in_list_refines vbool (canon16 ht0c) hvb ein
      have hin : natInList vbool t0.col ≠ 0 := (bit_ne0 (natInList_le_one _ _)).mp hne0
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at subV; cases subV
      obtain ⟨rfl, he1⟩ := fields_is_zero_natV ez1; rw [glIsZero_sub_eq_glEq] at he1
      have hv1 : glEq t0.coeff 1 = 1 := (bit_eq1 (glEq_le_one _ _)).mp he1.symm
      have hpNe : posCnt ≠ 0 := (bit_ne0 hpc).mp hpcNe
      subst hr hm hh
      simp only [splitLinSb, hin, hv1, hpNe, beq_iff_eq, ↓reduceIte]
      exact ⟨Heap.Extends.snoc _ _, _, rfl, canon_of_lt (n := 0) (by omega), natL_store_nil _⟩
    | Cons_other_other_n1 =>
      rename_i ld ein hne0 subV ez1 hne1 addV ez2 hm1 rec _
      obtain ⟨t0', rest', he, ⟨ht0v, ht0c, -⟩, hrest⟩ := affTermL_cons hts ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at ht0v
      obtain ⟨rfl, rfl⟩ := ht0v
      obtain ⟨rfl, rfl⟩ := field_in_list_refines vbool (canon16 ht0c) hvb ein
      have hin : natInList vbool t0.col ≠ 0 := (bit_ne0 (natInList_le_one _ _)).mp hne0
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at subV; cases subV
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez1; rw [glIsZero_sub_eq_glEq] at hne1
      have hvNe : glEq t0.coeff 1 ≠ 1 := (bit_ne1 (glEq_le_one _ _)).mp hne1
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glAdd] at addV; cases addV
      obtain ⟨rfl, he2⟩ := fields_is_zero_natV ez2
      have hv2 : glIsZero (glAdd t0.coeff 1) = 1 := (bit_eq1 (glIsZero_le_one _)).mp he2.symm
      subst hm1
      obtain ⟨ext1, res⟩ := ih hpc hcol (repAffTermList_mono (Heap.Extends.snoc _ _) hrest)
        (natL_store_cons (canon16 ht0c) hnegs) (repNatList_mono (Heap.Extends.snoc _ _) hvb) rec
      exact ⟨(Heap.Extends.snoc _ _).trans ext1, by simpa [splitLinSb, hin, hvNe, hv2] using res⟩
    | Cons_other_other_other =>
      rename_i ld ein hne0 subV ez1 hne1 addV ez2 hne2 hr hm hh _
      obtain ⟨t0', rest', he, ⟨ht0v, ht0c, -⟩, -⟩ := affTermL_cons hts ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at ht0v
      obtain ⟨rfl, rfl⟩ := ht0v
      obtain ⟨rfl, rfl⟩ := field_in_list_refines vbool (canon16 ht0c) hvb ein
      have hin : natInList vbool t0.col ≠ 0 := (bit_ne0 (natInList_le_one _ _)).mp hne0
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at subV; cases subV
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez1; rw [glIsZero_sub_eq_glEq] at hne1
      have hvNe : glEq t0.coeff 1 ≠ 1 := (bit_ne1 (glEq_le_one _ _)).mp hne1
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glAdd] at addV; cases addV
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez2
      have hv2 : glIsZero (glAdd t0.coeff 1) ≠ 1 := (bit_ne1 (glIsZero_le_one _)).mp hne2
      subst hr hm hh
      simp only [splitLinSb, hin, hvNe, hv2, beq_iff_eq, ↓reduceIte]
      exact ⟨Heap.Extends.snoc _ _, _, rfl, canon_of_lt (n := 0) (by omega), natL_store_nil _⟩

private def liftLinStep (ln : AffNode) (vbool : NatList) (zwo disj : FieldPairList) : LiftLinsOut :=
  if glEq ln.c 1 == 1 || glIsZero (glAdd ln.c 1) == 1 then
    let u := affUniformVars ln.ts (glNeg ln.c)
    if u.ok == 1 && allInList u.cols vbool == 1 then
      { zwo := zwo, disj := addCliquePairs u.cols disj }
    else { zwo := zwo, disj := disj }
  else if glIsZero ln.c == 1 then
    let r1 := splitLinSb ln.ts 0 0 .nil vbool
    if r1.ok == 1 then
      { zwo := addZwoList r1.posCol r1.negs zwo, disj := addCliquePairs r1.negs disj }
    else
      let r2 := splitLinSb (affTermsScale ln.ts (glNeg 1)) 0 0 .nil vbool
      if r2.ok == 1 then
        { zwo := addZwoList r2.posCol r2.negs zwo, disj := addCliquePairs r2.negs disj }
      else { zwo := zwo, disj := disj }
  else { zwo := zwo, disj := disj }

theorem lift_lins_refines (lins : AffNodeList) : ∀ {vbool : NatList} {zwo disj : FieldPairList}
    {lv vbv zwv djv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepAffNodeList h lins lv → RepNatList h vbool vbv →
    RepFieldPairList h zwo zwv → RepFieldPairList h disj djv →
    ObsFn W "StarkVerifier::lift_lins" [lv, vbv, zwv, djv] h r h' cs →
    Heap.Extends h h' ∧
      let out := liftLins lins vbool zwo disj
      ∃ zw1 dj1, r = .tuple [zw1, dj1] ∧
        RepFieldPairList h' out.zwo zw1 ∧ RepFieldPairList h' out.disj dj1 := by
  induction lins with
  | nil =>
    intro vbool zwo disj lv vbv zwv djv r h h' cs hln _ hzw hdj ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::lift_lins».obs ob with
    | Nil => rename_i _ hr hh _; subst hr hh; exact ⟨Heap.Extends.refl _, _, _, rfl, hzw, hdj⟩
    | Cons => rename_i ld _ _ _; obtain ⟨_, _, he, -⟩ := affNodeL_cons hln ld; cases he
  | cons ln rest ih =>
    intro vbool zwo disj lv vbv zwv djv r h h' cs hln hvb hzw hdj ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::lift_lins».obs ob with
    | Nil => rename_i ld _ _ _; cases affNodeL_nil hln ld
    | Cons =>
      rename_i ld seg rec _
      obtain ⟨ln', rest', he, ⟨tv, hlnv, hlc, hts, -⟩, hrest⟩ := affNodeL_cons hln ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hlnv
      obtain ⟨rfl, rfl⟩ := hlnv
      have ⟨hle, hiff⟩ := bit_sum_eq1_iff (glEq_le_one ln.c 1) (glIsZero_le_one (glAdd ln.c 1)) (glEq1_add1_false ln.c)
      have hS1 : ∀ {tv xrest m0 v1 v2 m1 cs1},
          MultiStarkSource.Aggregate.Obs.«StarkVerifier::lift_lins».Seg_urqomgkn
            (natV ln.c) tv (.construct "StarkVerifier::AffNode" "Mk" [natV ln.c, tv])
            xrest lv vbv zwv djv m0 (.tuple [v1, v2]) m1 cs1 →
          RepAffTermList m0 ln.ts tv → RepNatList m0 vbool vbv →
          RepFieldPairList m0 zwo zwv → RepFieldPairList m0 disj djv →
          Heap.Extends m0 m1 ∧
            RepFieldPairList m1 (liftLinStep ln vbool zwo disj).zwo v1 ∧
            RepFieldPairList m1 (liftLinStep ln vbool zwo disj).disj v2 := by
        intro tv xrest m0 v1 v2 m1 cs1 sg hts0 hvb0 hzw0 hdj0
        cases sg with
        | n1_n1 =>
          rename_i sub1 ez1 add1 ez2 hadd hneg euv eall hmul hr' ecp hh' _
          rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at sub1; cases sub1
          obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez1; rw [glIsZero_sub_eq_glEq] at hadd
          rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glAdd] at add1; cases add1
          obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez2
          have ha := byte_add_natV hadd
          have hpm : (glEq ln.c 1 == 1 || glIsZero (glAdd ln.c 1) == 1) = true := hiff.mp ((bit_eq1 hle).mp ha.symm)
          rw [natV_glNeg] at hneg; cases hneg
          obtain ⟨extA, cv, etU, hcv⟩ := aff_uniform_vars_refines ln.ts hts0 euv
          obtain ⟨rfl, rfl⟩ := tuple2 etU
          obtain ⟨rfl, rfl⟩ := all_in_list_refines _ hcv (repNatList_mono extA hvb0) eall
          have hm := byte_mul_natV hmul
          have hm1 : (affUniformVars ln.ts (glNeg ln.c)).ok * allInList (affUniformVars ln.ts (glNeg ln.c)).cols vbool = 1 :=
            (bit_eq1 (bit_mul_le_one (affUniformVars_ok_le _ _) (allInList_le_one _ _))).mp hm.symm
          obtain ⟨h1, h2⟩ := bit_mul_eq_one (affUniformVars_ok_le _ _) hm1
          obtain ⟨extB, hdj'⟩ := add_clique_pairs_refines _ hcv (repFieldPairList_mono extA hdj0) ecp
          obtain ⟨rfl, rfl⟩ := tuple2 hr'; subst hh'
          exact ⟨extA.trans extB, by simpa [liftLinStep, hpm, h1, h2] using repFieldPairList_mono (extA.trans extB) hzw0,
            by simpa [liftLinStep, hpm, h1, h2] using hdj'⟩
        | n1_other =>
          rename_i sub1 ez1 add1 ez2 hadd hneg euv eall hmul hne hr' hh' _
          rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at sub1; cases sub1
          obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez1; rw [glIsZero_sub_eq_glEq] at hadd
          rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glAdd] at add1; cases add1
          obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez2
          have ha := byte_add_natV hadd
          have hpm : (glEq ln.c 1 == 1 || glIsZero (glAdd ln.c 1) == 1) = true := hiff.mp ((bit_eq1 hle).mp ha.symm)
          rw [natV_glNeg] at hneg; cases hneg
          obtain ⟨extA, cv, etU, hcv⟩ := aff_uniform_vars_refines ln.ts hts0 euv
          obtain ⟨rfl, rfl⟩ := tuple2 etU
          obtain ⟨rfl, rfl⟩ := all_in_list_refines _ hcv (repNatList_mono extA hvb0) eall
          obtain rfl := byte_mul_natV hmul
          have hnot : ((affUniformVars ln.ts (glNeg ln.c)).ok == 1 &&
              allInList (affUniformVars ln.ts (glNeg ln.c)).cols vbool == 1) = false := by
            cases hc : ((affUniformVars ln.ts (glNeg ln.c)).ok == 1 &&
                allInList (affUniformVars ln.ts (glNeg ln.c)).cols vbool == 1)
            · rfl
            · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at hc; apply hne; rw [hc.1, hc.2]; rfl
          obtain ⟨rfl, rfl⟩ := tuple2 hr'; subst hh'
          exact ⟨extA, by simp only [liftLinStep, hpm, hnot, Bool.false_eq_true, ↓reduceIte]; exact repFieldPairList_mono extA hzw0,
            by simp only [liftLinStep, hpm, hnot, Bool.false_eq_true, ↓reduceIte]; exact repFieldPairList_mono extA hdj0⟩
        | other_n1_n1 =>
          rename_i sub1 ez1 add1 ez2 hadd hneP ez0 hm0 esp hr' eazl ecp hh' _
          rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at sub1; cases sub1
          obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez1; rw [glIsZero_sub_eq_glEq] at hadd
          rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glAdd] at add1; cases add1
          obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez2
          obtain rfl := byte_add_natV hadd
          have hpm : (glEq ln.c 1 == 1 || glIsZero (glAdd ln.c 1) == 1) = false := by
            cases hb : (glEq ln.c 1 == 1 || glIsZero (glAdd ln.c 1) == 1)
            · rfl
            · exact ((bit_ne1 hle).mp hneP (hiff.mpr hb)).elim
          obtain ⟨rfl, hez0⟩ := fields_is_zero_natV ez0
          have hc0 : glIsZero ln.c = 1 := (bit_eq1 (glIsZero_le_one _)).mp hez0.symm
          subst hm0
          rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at esp
          obtain ⟨extA, rnv, etS, hpcC, hrnv⟩ := split_lin_sb_refines ln.ts (by omega)
            (canon_of_lt (n := 0) (by omega)) (repAffTermList_mono (Heap.Extends.snoc _ _) hts0) (natL_store_nil _)
            (repNatList_mono (Heap.Extends.snoc _ _) hvb0) esp
          obtain ⟨eo1, rfl, rfl⟩ := tuple3 etS
          have hok1 : (splitLinSb ln.ts 0 0 .nil vbool).ok = 1 := (bit_eq1 (splitLinSb_ok_le _ _ _ _ _)).mp eo1.symm
          obtain ⟨extB, hzw'⟩ := add_zwo_list_refines _ hpcC hrnv (repFieldPairList_mono ((Heap.Extends.snoc _ _).trans extA) hzw0) eazl
          obtain ⟨extC, hdj'⟩ := add_clique_pairs_refines _ (repNatList_mono extB hrnv)
            (repFieldPairList_mono (((Heap.Extends.snoc _ _).trans extA).trans extB) hdj0) ecp
          obtain ⟨rfl, rfl⟩ := tuple2 hr'; subst hh'
          exact ⟨((((Heap.Extends.snoc _ _).trans extA).trans extB).trans extC),
            by simpa [liftLinStep, hpm, hc0, hok1] using repFieldPairList_mono extC hzw',
            by simpa [liftLinStep, hpm, hc0, hok1] using hdj'⟩
        | other_n1_other_n1 =>
          rename_i sub1 ez1 add1 ez2 hadd hneP ez0 hm0 esp1 hne1 hneg1 esc hm1 esp2 hr' eazl ecp hh' _
          rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at sub1; cases sub1
          obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez1; rw [glIsZero_sub_eq_glEq] at hadd
          rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glAdd] at add1; cases add1
          obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez2
          obtain rfl := byte_add_natV hadd
          have hpm : (glEq ln.c 1 == 1 || glIsZero (glAdd ln.c 1) == 1) = false := by
            cases hb : (glEq ln.c 1 == 1 || glIsZero (glAdd ln.c 1) == 1)
            · rfl
            · exact ((bit_ne1 hle).mp hneP (hiff.mpr hb)).elim
          obtain ⟨rfl, hez0⟩ := fields_is_zero_natV ez0
          have hc0 : glIsZero ln.c = 1 := (bit_eq1 (glIsZero_le_one _)).mp hez0.symm
          subst hm0
          rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at esp1
          obtain ⟨extA, rnv1, etS1, -, -⟩ := split_lin_sb_refines ln.ts (by omega)
            (canon_of_lt (n := 0) (by omega)) (repAffTermList_mono (Heap.Extends.snoc _ _) hts0) (natL_store_nil _)
            (repNatList_mono (Heap.Extends.snoc _ _) hvb0) esp1
          obtain ⟨rfl, rfl, rfl⟩ := tuple3 etS1
          have hok1 : (splitLinSb ln.ts 0 0 .nil vbool).ok ≠ 1 := (bit_ne1 (splitLinSb_ok_le _ _ _ _ _)).mp hne1
          rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glNeg] at hneg1; cases hneg1
          obtain ⟨extS, hsc⟩ := aff_terms_scale_refines ln.ts (glNeg_canon 1)
            (repAffTermList_mono ((Heap.Extends.snoc _ _).trans extA) hts0) esc
          subst hm1
          rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at esp2
          obtain ⟨extB, rnv2, etS2, hpc2C, hrnv2⟩ := split_lin_sb_refines _ (by omega)
            (canon_of_lt (n := 0) (by omega)) (repAffTermList_mono (Heap.Extends.snoc _ _) hsc) (natL_store_nil _)
            (repNatList_mono ((((Heap.Extends.snoc _ _).trans extA).trans extS).trans (Heap.Extends.snoc _ _)) hvb0) esp2
          obtain ⟨eo2, rfl, rfl⟩ := tuple3 etS2
          have hok2 : (splitLinSb (affTermsScale ln.ts (glNeg 1)) 0 0 .nil vbool).ok = 1 :=
            (bit_eq1 (splitLinSb_ok_le _ _ _ _ _)).mp eo2.symm
          obtain ⟨extC, hzw'⟩ := add_zwo_list_refines _ hpc2C hrnv2
            (repFieldPairList_mono (((((Heap.Extends.snoc _ _).trans extA).trans extS).trans (Heap.Extends.snoc _ _)).trans extB) hzw0) eazl
          obtain ⟨extD, hdj'⟩ := add_clique_pairs_refines _ (repNatList_mono extC hrnv2)
            (repFieldPairList_mono ((((((Heap.Extends.snoc _ _).trans extA).trans extS).trans (Heap.Extends.snoc _ _)).trans extB).trans extC) hdj0) ecp
          obtain ⟨rfl, rfl⟩ := tuple2 hr'; subst hh'
          exact ⟨((((((Heap.Extends.snoc _ _).trans extA).trans extS).trans (Heap.Extends.snoc _ _)).trans extB).trans extC).trans extD,
            by simpa [liftLinStep, hpm, hc0, hok1, hok2] using repFieldPairList_mono extD hzw',
            by simpa [liftLinStep, hpm, hc0, hok1, hok2] using hdj'⟩
        | other_n1_other_other =>
          rename_i sub1 ez1 add1 ez2 hadd hneP ez0 hm0 esp1 hne1 hneg1 esc hm1 esp2 hne2 hr' hh' _
          rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at sub1; cases sub1
          obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez1; rw [glIsZero_sub_eq_glEq] at hadd
          rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glAdd] at add1; cases add1
          obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez2
          obtain rfl := byte_add_natV hadd
          have hpm : (glEq ln.c 1 == 1 || glIsZero (glAdd ln.c 1) == 1) = false := by
            cases hb : (glEq ln.c 1 == 1 || glIsZero (glAdd ln.c 1) == 1)
            · rfl
            · exact ((bit_ne1 hle).mp hneP (hiff.mpr hb)).elim
          obtain ⟨rfl, hez0⟩ := fields_is_zero_natV ez0
          have hc0 : glIsZero ln.c = 1 := (bit_eq1 (glIsZero_le_one _)).mp hez0.symm
          subst hm0
          rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at esp1
          obtain ⟨extA, rnv1, etS1, -, -⟩ := split_lin_sb_refines ln.ts (by omega)
            (canon_of_lt (n := 0) (by omega)) (repAffTermList_mono (Heap.Extends.snoc _ _) hts0) (natL_store_nil _)
            (repNatList_mono (Heap.Extends.snoc _ _) hvb0) esp1
          obtain ⟨rfl, rfl, rfl⟩ := tuple3 etS1
          have hok1 : (splitLinSb ln.ts 0 0 .nil vbool).ok ≠ 1 := (bit_ne1 (splitLinSb_ok_le _ _ _ _ _)).mp hne1
          rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glNeg] at hneg1; cases hneg1
          obtain ⟨extS, hsc⟩ := aff_terms_scale_refines ln.ts (glNeg_canon 1)
            (repAffTermList_mono ((Heap.Extends.snoc _ _).trans extA) hts0) esc
          subst hm1
          rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at esp2
          obtain ⟨extB, rnv2, etS2, -, -⟩ := split_lin_sb_refines _ (by omega)
            (canon_of_lt (n := 0) (by omega)) (repAffTermList_mono (Heap.Extends.snoc _ _) hsc) (natL_store_nil _)
            (repNatList_mono ((((Heap.Extends.snoc _ _).trans extA).trans extS).trans (Heap.Extends.snoc _ _)) hvb0) esp2
          obtain ⟨rfl, rfl, rfl⟩ := tuple3 etS2
          have hok2 : (splitLinSb (affTermsScale ln.ts (glNeg 1)) 0 0 .nil vbool).ok ≠ 1 :=
            (bit_ne1 (splitLinSb_ok_le _ _ _ _ _)).mp hne2
          obtain ⟨rfl, rfl⟩ := tuple2 hr'; subst hh'
          exact ⟨((((Heap.Extends.snoc _ _).trans extA).trans extS).trans (Heap.Extends.snoc _ _)).trans extB,
            by simp only [liftLinStep, hpm, hc0, hok1, hok2, Bool.false_eq_true, beq_iff_eq, ↓reduceIte]; exact repFieldPairList_mono (((((Heap.Extends.snoc _ _).trans extA).trans extS).trans (Heap.Extends.snoc _ _)).trans extB) hzw0,
            by simp only [liftLinStep, hpm, hc0, hok1, hok2, Bool.false_eq_true, beq_iff_eq, ↓reduceIte]; exact repFieldPairList_mono (((((Heap.Extends.snoc _ _).trans extA).trans extS).trans (Heap.Extends.snoc _ _)).trans extB) hdj0⟩
        | other_other =>
          rename_i sub1 ez1 add1 ez2 hadd hneP ez0 hne0 hr' hh' _
          rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at sub1; cases sub1
          obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez1; rw [glIsZero_sub_eq_glEq] at hadd
          rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glAdd] at add1; cases add1
          obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez2
          obtain rfl := byte_add_natV hadd
          have hpm : (glEq ln.c 1 == 1 || glIsZero (glAdd ln.c 1) == 1) = false := by
            cases hb : (glEq ln.c 1 == 1 || glIsZero (glAdd ln.c 1) == 1)
            · rfl
            · exact ((bit_ne1 hle).mp hneP (hiff.mpr hb)).elim
          obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez0
          have hc0 : glIsZero ln.c ≠ 1 := (bit_ne1 (glIsZero_le_one _)).mp hne0
          obtain ⟨rfl, rfl⟩ := tuple2 hr'; subst hh'
          exact ⟨Heap.Extends.refl _,
            by simp only [liftLinStep, hpm, hc0, Bool.false_eq_true, beq_iff_eq, ↓reduceIte]; exact hzw0,
            by simp only [liftLinStep, hpm, hc0, Bool.false_eq_true, beq_iff_eq, ↓reduceIte]; exact hdj0⟩
      obtain ⟨ext1, hzw1, hdj1⟩ := hS1 seg hts hvb hzw hdj
      obtain ⟨ext2, res⟩ := ih (repAffNodeList_mono ext1 hrest) (repNatList_mono ext1 hvb) hzw1 hdj1 rec
      exact ⟨ext1.trans ext2, res⟩

theorem lift_excls_refines (excls : ExclEdgeList) : ∀ {vbool : NatList} {disj : FieldPairList}
    {exv vbv djv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepExclEdgeList h excls exv → RepNatList h vbool vbv → RepFieldPairList h disj djv →
    ObsFn W "StarkVerifier::lift_excls" [exv, vbv, djv] h r h' cs →
    Heap.Extends h h' ∧ RepFieldPairList h' (liftExcls excls vbool disj) r := by
  induction excls with
  | nil =>
    intro vbool disj exv vbv djv r h h' cs hex _ hdj ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::lift_excls».obs ob with
    | Nil => rename_i _ hr hh _; subst hr hh; exact ⟨Heap.Extends.refl _, hdj⟩
    | Cons => rename_i ld _ _ _; obtain ⟨_, _, he, -⟩ := exclEdgeL_cons hex ld; cases he
  | cons ex rest ih =>
    intro vbool disj exv vbv djv r h h' cs hex hvb hdj ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::lift_excls».obs ob with
    | Nil => rename_i ld _ _ _; cases exclEdgeL_nil hex ld
    | Cons =>
      rename_i ld seg rec _
      obtain ⟨ex', rest', he, ⟨cv, hexv, huC, hcv⟩, hrest⟩ := exclEdgeL_cons hex ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hexv
      obtain ⟨rfl, rfl⟩ := hexv
      have hS1 : ∀ {cv xrest m0 v1 m1 cs1},
          MultiStarkSource.Aggregate.Obs.«StarkVerifier::lift_excls».Seg_nxtdzxjt
            (natV ex.uCol) cv (.construct "StarkVerifier::ExclEdge" "Mk" [natV ex.uCol, cv])
            xrest exv vbv djv m0 v1 m1 cs1 →
          RepNatList m0 ex.cols cv → RepNatList m0 vbool vbv → RepFieldPairList m0 disj djv →
          Heap.Extends m0 m1 ∧ RepFieldPairList m1
            (if natInList vbool ex.uCol == 1 && allInList ex.cols vbool == 1 then
              addPairsWith ex.uCol ex.cols disj else disj) v1 := by
        intro cv xrest m0 v1 m1 cs1 sg hcv0 hvb0 hdj0
        cases sg with
        | n1 =>
          rename_i ein eall hmul epw _
          obtain ⟨rfl, rfl⟩ := field_in_list_refines vbool huC hvb0 ein
          obtain ⟨rfl, rfl⟩ := all_in_list_refines ex.cols hcv0 hvb0 eall
          have hm := byte_mul_natV hmul
          have hm1 : natInList vbool ex.uCol * allInList ex.cols vbool = 1 :=
            (bit_eq1 (bit_mul_le_one (natInList_le_one _ _) (allInList_le_one _ _))).mp hm.symm
          obtain ⟨h1, h2⟩ := bit_mul_eq_one (natInList_le_one _ _) hm1
          obtain ⟨ext, hd⟩ := add_pairs_with_refines ex.cols huC hcv0 hdj0 epw
          exact ⟨ext, by simpa [h1, h2] using hd⟩
        | other =>
          rename_i ein eall hmul hne hr' hh' _
          obtain ⟨rfl, rfl⟩ := field_in_list_refines vbool huC hvb0 ein
          obtain ⟨rfl, rfl⟩ := all_in_list_refines ex.cols hcv0 hvb0 eall
          obtain rfl := byte_mul_natV hmul
          have hnot : (natInList vbool ex.uCol == 1 && allInList ex.cols vbool == 1) = false := by
            cases hc : (natInList vbool ex.uCol == 1 && allInList ex.cols vbool == 1)
            · rfl
            · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at hc; apply hne; rw [hc.1, hc.2]; rfl
          subst hr' hh'
          exact ⟨Heap.Extends.refl _, by simp only [hnot, Bool.false_eq_true, ↓reduceIte]; exact hdj0⟩
      obtain ⟨ext1, hdj1⟩ := hS1 seg hcv hvb hdj
      obtain ⟨ext2, hres⟩ := ih (repExclEdgeList_mono ext1 hrest) (repNatList_mono ext1 hvb) hdj1 rec
      exact ⟨ext1.trans ext2, hres⟩

theorem lift_tags_inner_refines (rest : TagEqList) : ∀ {x1 u1 v1 : Nat} {vbool : NatList}
    {disj : FieldPairList} {rv vbv djv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    Canon x1 → Canon u1 → Canon v1 →
    RepTagEqList h rest rv → RepNatList h vbool vbv → RepFieldPairList h disj djv →
    ObsFn W "StarkVerifier::lift_tags_inner" [natV x1, natV u1, natV v1, rv, vbv, djv] h r h' cs →
    Heap.Extends h h' ∧ RepFieldPairList h' (liftTagsInner x1 u1 v1 rest vbool disj) r := by
  induction rest with
  | nil =>
    intro x1 u1 v1 vbool disj rv vbv djv r h h' cs _ _ _ htg _ hdj ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::lift_tags_inner».obs ob with
    | Nil => rename_i _ hr hh _; subst hr hh; exact ⟨Heap.Extends.refl _, hdj⟩
    | Cons => rename_i ld _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := tagEqL_cons htg ld; cases he
  | cons tg tail ih =>
    intro x1 u1 v1 vbool disj rv vbv djv r h h' cs hx1 hu1 hv1 htg hvb hdj ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::lift_tags_inner».obs ob with
    | Nil => rename_i ld _ _ _; cases tagEqL_nil htg ld
    | Cons =>
      rename_i ld subX ezX subU ezU subU1 hm1 subV ezV subV1 hm2 ein hm3 seg rec _
      obtain ⟨tg', tail', he, ⟨htgv, hx2, hu2, hv2⟩, htail⟩ := tagEqL_cons htg ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at htgv
      obtain ⟨rfl, rfl, rfl⟩ := htgv
      rw [natV_glSub] at subX subU subV; cases subX; cases subU; cases subV
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezX; rw [glIsZero_sub_eq_glEq] at hm1
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezU; rw [glIsZero_sub_eq_glEq] at subU1
      obtain rfl := bit_sub1_natV (glEq_le_one u1 tg.uCol) subU1
      obtain rfl := byte_mul_natV hm1
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezV; rw [glIsZero_sub_eq_glEq] at subV1
      obtain rfl := bit_sub1_natV (glEq_le_one v1 tg.val) subV1
      obtain rfl := byte_mul_natV hm2
      obtain ⟨rfl, rfl⟩ := field_in_list_refines vbool hu2 hvb ein
      obtain rfl := byte_mul_natV hm3
      have hleA : glEq x1 tg.xCol * (1 - glEq u1 tg.uCol) ≤ 1 :=
        bit_mul_le_one (glEq_le_one x1 tg.xCol) (show 1 - glEq u1 tg.uCol ≤ 1 by omega)
      have hleB : glEq x1 tg.xCol * (1 - glEq u1 tg.uCol) * (1 - glEq v1 tg.val) ≤ 1 :=
        bit_mul_le_one hleA (show 1 - glEq v1 tg.val ≤ 1 by omega)
      have hleC : glEq x1 tg.xCol * (1 - glEq u1 tg.uCol) * (1 - glEq v1 tg.val) * natInList vbool tg.uCol ≤ 1 :=
        bit_mul_le_one hleB (natInList_le_one vbool tg.uCol)
      have hS1 : ∀ {xtail m0 vres m1 cs1},
          MultiStarkSource.Aggregate.Obs.«StarkVerifier::lift_tags_inner».Seg_mjoxwody
            (natV (glEq x1 tg.xCol * (1 - glEq u1 tg.uCol) * (1 - glEq v1 tg.val) * natInList vbool tg.uCol))
            (natV tg.xCol) (natV tg.uCol) (natV tg.val)
            (.construct "StarkVerifier::TagEq" "Mk" [natV tg.xCol, natV tg.uCol, natV tg.val])
            xtail (natV x1) (natV u1) (natV v1) rv vbv djv m0 vres m1 cs1 →
          RepFieldPairList m0 disj djv →
          Heap.Extends m0 m1 ∧ RepFieldPairList m1
            (if x1 == tg.xCol && u1 != tg.uCol && glEq v1 tg.val == 0 && natInList vbool tg.uCol == 1
             then addPairUniq disj u1 tg.uCol else disj) vres := by
        intro xtail m0 vres m1 cs1 sg hdj0
        cases sg with
        | n1 =>
          rename_i h1 eadd _
          have hm1' := (bit_eq1 hleC).mp h1
          obtain ⟨h123, h4⟩ := bit_mul_eq_one hleB hm1'
          obtain ⟨h12, h3⟩ := bit_mul_eq_one hleA h123
          obtain ⟨h1', h2⟩ := bit_mul_eq_one (glEq_le_one _ _) h12
          have hxEq : x1 = tg.xCol := (glEq_canon_iff hx1 hx2).mp h1'
          have huNe : u1 ≠ tg.uCol := fun e => by rw [(glEq_canon_iff hu1 hu2).mpr e] at h2; omega
          have hv0 : glEq v1 tg.val = 0 := by have := glEq_le_one v1 tg.val; omega
          obtain ⟨ext, hd⟩ := add_pair_uniq_refines hu1 hu2 hdj0 eadd
          exact ⟨ext, by simpa [hxEq, huNe, hv0, h4] using hd⟩
        | other =>
          rename_i hne hr' hh' _
          have hnot : (x1 == tg.xCol && u1 != tg.uCol && glEq v1 tg.val == 0 && natInList vbool tg.uCol == 1) = false := by
            cases hc : (x1 == tg.xCol && u1 != tg.uCol && glEq v1 tg.val == 0 && natInList vbool tg.uCol == 1)
            · rfl
            · exfalso; simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
              have hu0 : glEq u1 tg.uCol = 0 := by
                have := glEq_le_one u1 tg.uCol
                have hne' : glEq u1 tg.uCol ≠ 1 := fun e => hc.1.1.2 ((glEq_canon_iff hu1 hu2).mp e)
                omega
              apply hne; rw [(glEq_canon_iff hx1 hx2).mpr hc.1.1.1, hu0, hc.1.2, hc.2]; rfl
          subst hr' hh'
          exact ⟨Heap.Extends.refl _, by simp only [hnot, Bool.false_eq_true, ↓reduceIte]; exact hdj0⟩
      obtain ⟨ext1, hdj1⟩ := hS1 seg hdj
      obtain ⟨ext2, hres⟩ := ih hx1 hu1 hv1 (repTagEqList_mono ext1 htail) (repNatList_mono ext1 hvb) hdj1 rec
      exact ⟨ext1.trans ext2, hres⟩

theorem lift_tags_refines (tags : TagEqList) : ∀ {vbool : NatList} {disj : FieldPairList}
    {tgv vbv djv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepTagEqList h tags tgv → RepNatList h vbool vbv → RepFieldPairList h disj djv →
    ObsFn W "StarkVerifier::lift_tags" [tgv, vbv, djv] h r h' cs →
    Heap.Extends h h' ∧ RepFieldPairList h' (liftTags tags vbool disj) r := by
  induction tags with
  | nil =>
    intro vbool disj tgv vbv djv r h h' cs htg _ hdj ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::lift_tags».obs ob with
    | Nil => rename_i _ hr hh _; subst hr hh; exact ⟨Heap.Extends.refl _, hdj⟩
    | Cons => rename_i ld _ _ _; obtain ⟨_, _, he, -⟩ := tagEqL_cons htg ld; cases he
  | cons tg rest ih =>
    intro vbool disj tgv vbv djv r h h' cs htg hvb hdj ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::lift_tags».obs ob with
    | Nil => rename_i ld _ _ _; cases tagEqL_nil htg ld
    | Cons =>
      rename_i ld seg rec _
      obtain ⟨tg', rest', he, ⟨htgv, hx1, hu1, hv1⟩, hrest⟩ := tagEqL_cons htg ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at htgv
      obtain ⟨rfl, rfl, rfl⟩ := htgv
      have hS1 : ∀ {xrest m0 v1 m1 cs1},
          MultiStarkSource.Aggregate.Obs.«StarkVerifier::lift_tags».Seg_mjoxwody
            (natV tg.xCol) (natV tg.uCol) (natV tg.val)
            (.construct "StarkVerifier::TagEq" "Mk" [natV tg.xCol, natV tg.uCol, natV tg.val])
            xrest tgv vbv djv m0 v1 m1 cs1 →
          RepTagEqList m0 rest xrest → RepNatList m0 vbool vbv → RepFieldPairList m0 disj djv →
          Heap.Extends m0 m1 ∧ RepFieldPairList m1
            (if natInList vbool tg.uCol == 1 then liftTagsInner tg.xCol tg.uCol tg.val rest vbool disj else disj) v1 := by
        intro xrest m0 v1 m1 cs1 sg hrest0 hvb0 hdj0
        cases sg with
        | n1 =>
          rename_i ein einn _
          obtain ⟨rfl, he1⟩ := field_in_list_refines vbool hu1 hvb0 ein
          have h1 : natInList vbool tg.uCol = 1 := (bit_eq1 (natInList_le_one _ _)).mp he1.symm
          obtain ⟨ext, hd⟩ := lift_tags_inner_refines rest hx1 hu1 hv1 hrest0 hvb0 hdj0 einn
          exact ⟨ext, by simpa [h1] using hd⟩
        | other =>
          rename_i ein hne hr' hh' _
          obtain ⟨rfl, rfl⟩ := field_in_list_refines vbool hu1 hvb0 ein
          have h0 : natInList vbool tg.uCol ≠ 1 := (bit_ne1 (natInList_le_one _ _)).mp hne
          subst hr' hh'
          exact ⟨Heap.Extends.refl _, by simp only [h0, beq_iff_eq, ↓reduceIte]; exact hdj0⟩
      obtain ⟨ext1, hdj1⟩ := hS1 seg hrest hvb hdj
      obtain ⟨ext2, hres⟩ := ih (repTagEqList_mono ext1 hrest) (repNatList_mono ext1 hvb) hdj1 rec
      exact ⟨ext1.trans ext2, hres⟩

/-! ## Top-level `build_bool_facts` and `empty_bool_facts` -/

/-- **`StarkVerifier::build_bool_facts(nodes, nc, zeros, affs_rev)`** refines
`CompressWrapPure.buildBoolFacts`. -/
theorem build_bool_facts_refines {nodes : SysNodeList} {nc : Nat} {zeros : NatList}
    {affsRev : OptAffList} {nv av zv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hnc : nc < 2 ^ 16) (hlen : (optAffsL affsRev).length = nc)
    (hns : RepSysNodes h nodes nv) (hdag : ∀ nd ∈ sysNodesL nodes, NodeDagOk nd)
    (hav : RepOptAffList h affsRev av) (hzs : RepNatList h zeros zv)
    (hz16 : ∀ z ∈ zeros.toL, z < 2 ^ 16)
    (ob : ObsFn W "StarkVerifier::build_bool_facts" [nv, natV nc, zv, av] h r h' cs) :
    Heap.Extends h h' ∧ RepBoolFacts h' (buildBoolFacts nodes nc zeros affsRev) r := by
  cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::build_bool_facts».obs ob
  rename_i hm1 hm2 hm3 hm4 hm5 hm6 hm7 escan ezc1 eltr ell ezc2 elex eltg hr hh _
  subst hm1 hm2 hm3 hm4 hm5 hm6 hm7
  let h1 : Heap F := h ++ [.construct «Lists::Node<Field>» "Nil" []]
  let h2 : Heap F := h1 ++ [.construct «Lists::Node<StarkVerifier::FieldPair>» "Nil" []]
  let h3 : Heap F := h2 ++ [.construct «Lists::Node<StarkVerifier::ZwoAff>» "Nil" []]
  let h4 : Heap F := h3 ++ [.construct «Lists::Node<StarkVerifier::ExclEdge>» "Nil" []]
  let h5 : Heap F := h4 ++ [.construct «Lists::Node<StarkVerifier::TagEq>» "Nil" []]
  let h6 : Heap F := h5 ++ [.construct «Lists::Node<StarkVerifier::AffNode>» "Nil" []]
  have e1 : Heap.Extends h h1 := Heap.Extends.snoc h _
  have e2 : Heap.Extends h1 h2 := Heap.Extends.snoc h1 _
  have e3 : Heap.Extends h2 h3 := Heap.Extends.snoc h2 _
  have e4 : Heap.Extends h3 h4 := Heap.Extends.snoc h3 _
  have e5 : Heap.Extends h4 h5 := Heap.Extends.snoc h4 _
  have e6 : Heap.Extends h5 h6 := Heap.Extends.snoc h5 _
  have e7 : Heap.Extends h6 (h6 ++ [.construct «Lists::Node<StarkVerifier::TripleZero>» "Nil" []]) :=
    Heap.Extends.snoc h6 _
  have extInit := (((((e1.trans e2).trans e3).trans e4).trans e5).trans e6).trans e7
  have hnF : RepNatList _ .nil (.ptr (.enum «Lists::Node<Field>») h.length) :=
    repNatList_mono (((((e2.trans e3).trans e4).trans e5).trans e6).trans e7) (natL_store_nil h)
  have hnFP : RepFieldPairList _ .nil (.ptr (.enum «Lists::Node<StarkVerifier::FieldPair>») h1.length) :=
    repFieldPairList_mono ((((e3.trans e4).trans e5).trans e6).trans e7) (repList_store_nil h1)
  have hnZA : RepZwoAffList _ .nil (.ptr (.enum «Lists::Node<StarkVerifier::ZwoAff>») h2.length) :=
    repZwoAffList_mono (((e4.trans e5).trans e6).trans e7) (repList_store_nil h2)
  have hnEX : RepExclEdgeList _ .nil (.ptr (.enum «Lists::Node<StarkVerifier::ExclEdge>») h3.length) :=
    repExclEdgeList_mono ((e5.trans e6).trans e7) (repList_store_nil h3)
  have hnTG : RepTagEqList _ .nil (.ptr (.enum «Lists::Node<StarkVerifier::TagEq>») h4.length) :=
    repTagEqList_mono (e6.trans e7) (repList_store_nil h4)
  have hnAN : RepAffNodeList _ .nil (.ptr (.enum «Lists::Node<StarkVerifier::AffNode>») h5.length) :=
    repAffNodeList_mono e7 (repList_store_nil h5)
  have hnTZ : RepTripleZeroList _ .nil (.ptr (.enum «Lists::Node<StarkVerifier::TripleZero>») h6.length) :=
    repList_store_nil h6
  let st0 : ScanZerosState :=
    { zvars := .nil, vbool := .nil, zwo := .nil, disj := .nil
      zaffs := .nil, excls := .nil, tags := .nil, lins := .nil, triples := .nil }
  obtain ⟨extS, zv0, vb0, zw0, dj0, za0, ex0, tg0, ln0, tr0, etS,
      hzv0, hvb0, hzw0, hdj0, hza0, hex0, htg0, hln0, htr0⟩ :=
    scan_zeros_facts_refines zeros (st := st0) hnc hlen
      (repSysNodes_mono extInit hns) hdag (repOptAffList_mono extInit hav)
      (repNatList_mono extInit hzs) hz16 hnF hnF hnFP hnFP hnZA hnEX hnTG hnAN hnTZ escan
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := tuple9 etS
  rw [show (Value.field 4 : SourceValue F) = natV 4 by rfl] at ezc1
  obtain ⟨extZ1, hzw1⟩ := zwo_close_refines 4 (canon_of_lt (by omega)) hzw0 ezc1
  let ps1 : PairState :=
    { zvars := (scanZerosFacts nodes nc affsRev zeros st0).zvars
      vbool := (scanZerosFacts nodes nc affsRev zeros st0).vbool
      zwo := zwoClose (scanZerosFacts nodes nc affsRev zeros st0).zwo 4
      disj := (scanZerosFacts nodes nc affsRev zeros st0).disj
      zaffs := (scanZerosFacts nodes nc affsRev zeros st0).zaffs
      excls := (scanZerosFacts nodes nc affsRev zeros st0).excls
      tags := (scanZerosFacts nodes nc affsRev zeros st0).tags }
  obtain ⟨extT, zv2, vb2, zw2, dj2, za2, ex2, tg2, etT,
      hzv2, hvb2, hzw2, hdj2, hza2, hex2, htg2⟩ :=
    lift_triples_refines _ (st := ps1) (repTripleZeroList_mono extZ1 htr0)
      (repNatList_mono extZ1 hzv0) (repNatList_mono extZ1 hvb0) hzw1
      (repFieldPairList_mono extZ1 hdj0) (repZwoAffList_mono extZ1 hza0)
      (repExclEdgeList_mono extZ1 hex0) (repTagEqList_mono extZ1 htg0) eltr
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := tuple7 etT
  obtain ⟨extL, zw3, dj3, etL, hzw3, hdj3⟩ :=
    lift_lins_refines _ (repAffNodeList_mono (extZ1.trans extT) hln0) hvb2 hzw2 hdj2 ell
  obtain ⟨rfl, rfl⟩ := tuple2 etL
  rw [show (Value.field 2 : SourceValue F) = natV 2 by rfl] at ezc2
  obtain ⟨extZ2, hzw4⟩ := zwo_close_refines 2 (canon_of_lt (by omega)) hzw3 ezc2
  obtain ⟨extE, hdj4⟩ := lift_excls_refines _ (repExclEdgeList_mono (extL.trans extZ2) hex2)
    (repNatList_mono (extL.trans extZ2) hvb2) (repFieldPairList_mono extZ2 hdj3) elex
  obtain ⟨extG, hdj5⟩ := lift_tags_refines _ (repTagEqList_mono ((extL.trans extZ2).trans extE) htg2)
    (repNatList_mono ((extL.trans extZ2).trans extE) hvb2) hdj4 eltg
  subst hr hh
  have extTail := ((extL.trans extZ2).trans extE).trans extG
  refine ⟨((((extInit.trans extS).trans extZ1).trans extT).trans extTail), ?_⟩
  exact ⟨_, _, _, _, _, rfl,
    repNatList_mono extTail hzv2,
    repNatList_mono extTail hvb2,
    repFieldPairList_mono (extE.trans extG) hzw4,
    hdj5,
    repZwoAffList_mono extTail hza2⟩

/-- **`StarkVerifier::empty_bool_facts()`** refines `CompressWrapPure.emptyBoolFacts`. -/
theorem empty_bool_facts_refines {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "StarkVerifier::empty_bool_facts" [] h r h' cs) :
    Heap.Extends h h' ∧ RepBoolFacts h' emptyBoolFacts r := by
  cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::empty_bool_facts».obs ob
  rename_i hr hm1 hm2 hm3 hm4 hm5 hh _
  subst hr hm1 hm2 hm3 hm4 hm5 hh
  let h1 : Heap F := h ++ [.construct «Lists::Node<Field>» "Nil" []]
  let h2 : Heap F := h1 ++ [.construct «Lists::Node<Field>» "Nil" []]
  let h3 : Heap F := h2 ++ [.construct «Lists::Node<StarkVerifier::FieldPair>» "Nil" []]
  let h4 : Heap F := h3 ++ [.construct «Lists::Node<StarkVerifier::FieldPair>» "Nil" []]
  have e1 : Heap.Extends h h1 := Heap.Extends.snoc h _
  have e2 : Heap.Extends h1 h2 := Heap.Extends.snoc h1 _
  have e3 : Heap.Extends h2 h3 := Heap.Extends.snoc h2 _
  have e4 : Heap.Extends h3 h4 := Heap.Extends.snoc h3 _
  have e5 : Heap.Extends h4 (h4 ++ [.construct «Lists::Node<StarkVerifier::ZwoAff>» "Nil" []]) :=
    Heap.Extends.snoc h4 _
  exact ⟨(((e1.trans e2).trans e3).trans e4).trans e5, _, _, _, _, _, rfl,
    repNatList_mono (((e2.trans e3).trans e4).trans e5) (natL_store_nil h),
    repNatList_mono ((e3.trans e4).trans e5) (natL_store_nil h1),
    repFieldPairList_mono (e4.trans e5) (repList_store_nil h2),
    repFieldPairList_mono e5 (repList_store_nil h3),
    repList_store_nil h4⟩

end Refine.StarkVerifier
