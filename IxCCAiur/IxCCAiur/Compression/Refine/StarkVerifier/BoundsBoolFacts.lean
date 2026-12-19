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

open Lean Elab Command in
local elab "#multistark_obs_scan_zeros_facts" : command => do
  letI : Aiur.Generic.Derive.Target MultiStark.F :=
    { MultiStarkSource.Derive.aggregateTarget with
      obsGenerous := ["StarkVerifier::scan_zeros_facts"] }
  Aiur.Generic.Derive.deriveObs MultiStarkSource.Aggregate.source
    (fun n => n == "StarkVerifier::scan_zeros_facts")

#multistark_obs_scan_zeros_facts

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

private theorem tuple10 {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : SourceValue F}
    (e : (Value.tuple [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10] : SourceValue F) =
      .tuple [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10]) :
    a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 ∧ a6 = b6 ∧ a7 = b7 ∧ a8 = b8 ∧ a9 = b9 ∧
      a10 = b10 := by
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at e; exact e

private theorem tuple12
    {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 : SourceValue F}
    (e : (Value.tuple [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12] : SourceValue F) =
      .tuple [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12]) :
    a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 ∧ a6 = b6 ∧ a7 = b7 ∧ a8 = b8 ∧ a9 = b9 ∧
      a10 = b10 ∧ a11 = b11 ∧ a12 = b12 := by
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at e; exact e

private theorem heap_extends_snoc2 (h : Heap F) (a b : SourceValue F) :
    Heap.Extends h ((h ++ [a]) ++ [b]) :=
  (Heap.Extends.snoc h a).trans (Heap.Extends.snoc (h ++ [a]) b)

private theorem heap_extends_trans_snoc2 {h0 h1 : Heap F} (e : Heap.Extends h0 h1)
    (a b : SourceValue F) : Heap.Extends h0 ((h1 ++ [a]) ++ [b]) :=
  (e.trans (Heap.Extends.snoc h1 a)).trans (Heap.Extends.snoc (h1 ++ [a]) b)

private theorem affTermsEq_le_one (a : AffTermList) : ∀ b : AffTermList, affTermsEq a b ≤ 1 := by
  induction a with
  | nil => intro b; cases b <;> simp [affTermsEq]
  | cons _ _ ih =>
    intro b; cases b with
    | nil => simp [affTermsEq]
    | cons _ _ => unfold affTermsEq; split <;> [exact ih _; omega]

private theorem list_length_field_refines {xs : NatList} {v r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hxs : RepNatList h xs v)
    (ob : ObsFn W «Lists::length<Field>» [v] h r h' cs) :
    h' = h ∧ r = natV (natListLen xs) := by
  rw [show «Lists::length<Field>» = (Instance.mk "Lists::length" [.field]).symbol by decide +kernel] at ob
  unfold RepNatList at hxs
  rw [Refine.StarkVerifier.fieldNodeEnum_eq,
    show «Lists::Node<Field>» = nodeEnumName .field by decide +kernel] at hxs
  obtain ⟨rfl, rfl⟩ := listLength_obs .field hxs ob
  exact ⟨rfl, by simp [natV, natListLen_toL]⟩

private theorem affUniformVars_cols_len_le (ts : AffTermList) (expV : Nat) :
    natListLen (affUniformVars ts expV).cols ≤ (affTermsL ts).length := by
  induction ts with
  | nil => simp [affUniformVars, natListLen]
  | cons _ _ ih =>
    unfold affUniformVars; split
    · simp only [natListLen, affTermsL, List.length_cons]; omega
    · simp [natListLen]

private theorem affUniformCols_cols_len_le (c : Nat) (ts : AffTermList) :
    natListLen (affUniformCols c ts).cols ≤ (affTermsL ts).length := by
  unfold affUniformCols; split
  · split
    · split
      · exact affUniformVars_cols_len_le _ _
      · simp [natListLen]
    · simp [natListLen]
  · simp [natListLen]

private theorem affDropTerm_terms_len_le (ts : AffTermList) (u uCoeff : Nat) :
    (affTermsL (affDropTerm ts u uCoeff).terms).length ≤ (affTermsL ts).length := by
  induction ts with
  | nil => simp [affDropTerm]
  | cons _ _ ih =>
    unfold affDropTerm; split
    · simp [affTermsL]
    · simp only [affTermsL, List.length_cons]; omega

private theorem affDropAllCols_terms_len_le (cols : NatList) : ∀ (ts : AffTermList) (expV : Nat),
    (affTermsL (affDropAllCols ts cols expV).terms).length ≤ (affTermsL ts).length
  | ts, expV => by
    cases cols with
    | nil => simp [affDropAllCols]
    | cons col rest =>
      simp only [affDropAllCols]
      split
      · exact (affDropAllCols_terms_len_le rest _ _).trans (affDropTerm_terms_len_le ts col expV)
      · simp [affTermsL]

private def MExclsOk (xs : ColListPairList) : Prop :=
  ∀ cp ∈ colListPairsL xs, natListLen cp.rcols ≤ 128

private def LeSumsOk (xs : ExclEdgeList) : Prop :=
  ∀ ls ∈ exclEdgesL xs, natListLen ls.cols ≤ 128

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

/-! ## Multi-var boolean and sum-dominance extractors (`aff_terms_has_two` .. `check_le_sum_pair`) -/

theorem affTermsHasTwo_le_one (ts : AffTermList) : affTermsHasTwo ts ≤ 1 := by
  cases ts with
  | nil => simp [affTermsHasTwo]
  | cons _ r1 => cases r1 <;> simp [affTermsHasTwo]

theorem aff_terms_has_two_refines {ts : AffTermList} {tv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} (hts : RepAffTermList h ts tv)
    (ob : ObsFn W "StarkVerifier::aff_terms_has_two" [tv] h r h' cs) :
    h' = h ∧ r = natV (affTermsHasTwo ts) := by
  cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_terms_has_two».obs ob with
  | Cons_Cons =>
    rename_i ld1 ld2 hr hh _
    obtain ⟨_, r1, rfl, -, hr1⟩ := affTermL_cons hts ld1
    obtain ⟨_, _, rfl, -, -⟩ := affTermL_cons hr1 ld2
    exact ⟨hh, by rw [hr]; rfl⟩
  | Cons_other =>
    rename_i ld1 ld2 hne hr hh _
    obtain ⟨_, r1, rfl, -, hr1⟩ := affTermL_cons hts ld1
    obtain rfl := affTermL_not_cons' hr1 ld2 hne
    exact ⟨hh, by rw [hr]; rfl⟩
  | other =>
    rename_i ld hne hr hh _
    obtain rfl := affTermL_not_cons' hts ld hne
    exact ⟨hh, by rw [hr]; rfl⟩

theorem affNodeInList_le_one (xs : AffNodeList) (target : AffTermList) :
    affNodeInList xs target ≤ 1 := by
  induction xs with
  | nil => simp [affNodeInList]
  | cons _ _ ih => unfold affNodeInList; split <;> [omega; exact ih]

theorem aff_node_in_list_refines (xs : AffNodeList) : ∀ {target : AffTermList}
    {xv tv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepAffNodeList h xs xv → RepAffTermList h target tv →
    ObsFn W "StarkVerifier::aff_node_in_list" [xv, tv] h r h' cs →
    h' = h ∧ r = natV (affNodeInList xs target) := by
  induction xs with
  | nil =>
    intro target xv tv r h h' cs hxs _ ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_node_in_list».obs ob with
    | Nil => rename_i _ hr hh _; exact ⟨hh, by rw [hr]; rfl⟩
    | Cons_n1 => rename_i ld _ _ _ _; obtain ⟨_, _, he, -⟩ := affNodeL_cons hxs ld; cases he
    | Cons_other => rename_i ld _ _ _ _; obtain ⟨_, _, he, -⟩ := affNodeL_cons hxs ld; cases he
  | cons nd rest ih =>
    intro target xv tv r h h' cs hxs ht ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_node_in_list».obs ob with
    | Nil => rename_i ld _ _ _; cases affNodeL_nil hxs ld
    | Cons_n1 =>
      rename_i ld eeq hr hh _
      obtain ⟨nd', rest', he, ⟨tv0, hndv, -, hts0, -⟩, -⟩ := affNodeL_cons hxs ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hndv
      obtain ⟨rfl, rfl⟩ := hndv
      obtain ⟨rfl, he1⟩ := aff_terms_eq_refines nd.ts hts0 ht eeq
      have h1 : affTermsEq nd.ts target = 1 := (bit_eq1 (affTermsEq_le_one _ _)).mp he1.symm
      exact ⟨hh, by rw [hr]; simp [affNodeInList, h1, natV]⟩
    | Cons_other =>
      rename_i ld eeq hne rec _
      obtain ⟨nd', rest', he, ⟨tv0, hndv, -, hts0, -⟩, hrest⟩ := affNodeL_cons hxs ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hndv
      obtain ⟨rfl, rfl⟩ := hndv
      obtain ⟨rfl, rfl⟩ := aff_terms_eq_refines nd.ts hts0 ht eeq
      have hne1 : affTermsEq nd.ts target ≠ 1 := (bit_ne1 (affTermsEq_le_one _ _)).mp hne
      obtain ⟨hh, hr⟩ := ih hrest ht rec
      exact ⟨hh, by simpa [affNodeInList, hne1] using hr⟩

theorem add_mbool_uniq_refines {xs : AffNodeList} {ts : AffTermList} {xv tv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hxs : RepAffNodeList h xs xv) (hts : RepAffTermList h ts tv)
    (htsLen : (affTermsL ts).length ≤ 128)
    (ob : ObsFn W "StarkVerifier::add_mbool_uniq" [xv, tv] h r h' cs) :
    Heap.Extends h h' ∧ RepAffNodeList h' (addMboolUniq xs ts) r := by
  cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::add_mbool_uniq».obs ob with
  | n1 =>
    rename_i ein hr hh _
    obtain ⟨rfl, he1⟩ := aff_node_in_list_refines xs hxs hts ein
    have h1 : affNodeInList xs ts = 1 := (bit_eq1 (affNodeInList_le_one _ _)).mp he1.symm
    subst hr hh
    exact ⟨Heap.Extends.refl _, by simpa [addMboolUniq, h1] using hxs⟩
  | other =>
    rename_i ein hne hr hh _
    obtain ⟨rfl, rfl⟩ := aff_node_in_list_refines xs hxs hts ein
    have hne1 : affNodeInList xs ts ≠ 1 := (bit_ne1 (affNodeInList_le_one _ _)).mp hne
    subst hr hh
    refine ⟨Heap.Extends.snoc _ _, ?_⟩
    simp only [addMboolUniq, hne1, beq_iff_eq, ↓reduceIte]
    exact repList_store_cons repAffNode_mono (x := { c := 0, ts := ts })
      ⟨tv, rfl, canon_of_lt (n := 0) (by omega), hts, htsLen⟩ hxs

theorem affDropAllCols_ok_le (cols : NatList) : ∀ (ts : AffTermList) (expV : Nat),
    (affDropAllCols ts cols expV).ok ≤ 1 := by
  induction cols with
  | nil => intro ts expV; simp [affDropAllCols]
  | cons _ _ ih => intro ts expV; simp only [affDropAllCols]; split <;> [exact ih _ _; simp]

theorem aff_drop_all_cols_refines (cols : NatList) : ∀ {ts : AffTermList} {expV : Nat}
    {tv cv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepAffTermList h ts tv → RepNatList h cols cv →
    ObsFn W "StarkVerifier::aff_drop_all_cols" [tv, cv, natV expV] h r h' cs →
    Heap.Extends h h' ∧
      let out := affDropAllCols ts cols expV
      ∃ rv, r = .tuple [natV out.ok, rv] ∧ RepAffTermList h' out.terms rv := by
  induction cols with
  | nil =>
    intro ts expV tv cv r h h' cs hts hcs ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_drop_all_cols».obs ob with
    | Nil => rename_i _ hr hh _; subst hr hh; exact ⟨Heap.Extends.refl _, tv, rfl, hts⟩
    | Cons_n1 => rename_i ld _ _ _; obtain ⟨_, _, he, -⟩ := natL_cons hcs ld; cases he
    | Cons_other => rename_i ld _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := natL_cons hcs ld; cases he
  | cons col rest ih =>
    intro ts expV tv cv r h h' cs hts hcs ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::aff_drop_all_cols».obs ob with
    | Nil => rename_i ld _ _ _; cases natL_nil hcs ld
    | Cons_n1 =>
      rename_i ld edrop rec _
      obtain ⟨col', rest', he, rfl, hcolC, hrest⟩ := natL_cons hcs ld; cases he
      obtain ⟨ext1, rv1, etD, hrv1⟩ := aff_drop_term_refines ts hcolC hts edrop
      obtain ⟨eoD, rfl⟩ := tuple2 etD
      have hokD : (affDropTerm ts col expV).ok = 1 := (bit_eq1 (affDropTerm_ok_le _ _ _)).mp eoD.symm
      obtain ⟨ext2, res⟩ := ih hrv1 (repNatList_mono ext1 hrest) rec
      exact ⟨ext1.trans ext2, by simpa [affDropAllCols, hokD] using res⟩
    | Cons_other =>
      rename_i ld edrop hne hr hm hh _
      obtain ⟨col', rest', he, rfl, hcolC, -⟩ := natL_cons hcs ld; cases he
      obtain ⟨ext1, rv1, etD, _⟩ := aff_drop_term_refines ts hcolC hts edrop
      obtain ⟨rfl, rfl⟩ := tuple2 etD
      have hokD : (affDropTerm ts col expV).ok ≠ 1 := (bit_ne1 (affDropTerm_ok_le _ _ _)).mp hne
      subst hr hm hh
      simp only [affDropAllCols, hokD, beq_iff_eq, ↓reduceIte]
      exact ⟨ext1.trans (Heap.Extends.snoc _ _), _, rfl, repList_store_nil _⟩

theorem check_mbool_pair_refines {ca cb : Nat} {ta tb : AffTermList}
    {mbools : AffNodeList} {mExcls : ColListPairList}
    {tav tbv mbv mev r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hta : RepAffTermList h ta tav) (htaLen : (affTermsL ta).length ≤ 128)
    (htb : RepAffTermList h tb tbv) (htbLen : (affTermsL tb).length ≤ 128)
    (hmb : RepAffNodeList h mbools mbv) (hme : RepColListPairList h mExcls mev)
    (hmeOk : MExclsOk mExcls)
    (ob : ObsFn W "StarkVerifier::check_mbool_pair" [natV ca, tav, natV cb, tbv, mbv, mev] h r h' cs) :
    Heap.Extends h h' ∧
      let out := checkMboolPair ca ta cb tb mbools mExcls
      ∃ mb1 me1, r = .tuple [mb1, me1] ∧
        RepAffNodeList h' out.mbools mb1 ∧ RepColListPairList h' out.mExcls me1 ∧
        MExclsOk out.mExcls := by
  cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::check_mbool_pair».obs ob with
  | n0 =>
    rename_i ez eht hmul hr hh _
    obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez
    obtain ⟨rfl, rfl⟩ := aff_terms_has_two_refines hta eht
    have hm := byte_mul_natV hmul
    have hm0 : glIsZero ca * affTermsHasTwo ta = 0 :=
      (bit_eq0 (bit_mul_le_one (glIsZero_le_one _) (affTermsHasTwo_le_one _))).mp hm.symm
    have hcond : (glIsZero ca == 0 || affTermsHasTwo ta == 0) = true := by
      have h1 := glIsZero_le_one ca
      have h2 := affTermsHasTwo_le_one ta
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h1 | h1 <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with h2 | h2 <;> simp_all
    subst hr hh
    exact ⟨Heap.Extends.refl _, mbv, mev, rfl,
      by simp only [checkMboolPair, hcond, ↓reduceIte]; exact hmb,
      by simp only [checkMboolPair, hcond, ↓reduceIte]; exact hme,
      by simp only [checkMboolPair, hcond, ↓reduceIte]; exact hmeOk⟩
  | other =>
    rename_i ez eht hmul hne add1 ezM1 sub1 ezP1 segMb eua segMe hr hh _
    obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez
    obtain ⟨rfl, rfl⟩ := aff_terms_has_two_refines hta eht
    obtain rfl := byte_mul_natV hmul
    have hcond : (glIsZero ca == 0 || affTermsHasTwo ta == 0) = false := by
      cases hb : (glIsZero ca == 0 || affTermsHasTwo ta == 0)
      · rfl
      · exfalso; simp only [Bool.or_eq_true, beq_iff_eq] at hb
        apply hne; rcases hb with h1 | h1 <;> simp [h1, natV]
    rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glAdd] at add1; cases add1
    obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezM1
    rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glSub] at sub1; cases sub1
    obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezP1
    rw [glIsZero_sub_eq_glEq] at segMb segMe
    set isCbM1 := glIsZero (glAdd cb 1)
    set isCbP1 := glEq cb 1
    have ⟨hleMP, hiffMP⟩ := bit_sum_eq1_iff (glIsZero_le_one (glAdd cb 1)) (glEq_le_one cb 1)
      (fun ⟨h1, h2⟩ => glEq1_add1_false cb ⟨h2, h1⟩)
    have ⟨hlePM, hiffPM⟩ := bit_sum_eq1_iff (glEq_le_one cb 1) (glIsZero_le_one (glAdd cb 1))
      (glEq1_add1_false cb)
    let mbStep : AffNodeList :=
      if isCbM1 == 1 || isCbP1 == 1 then
        let eqSame := affTermsEq ta tb
        if isCbM1 == 1 && eqSame == 1 then addMboolUniq mbools ta
        else if isCbP1 == 1 && eqSame == 1 then addMboolUniq mbools (affTermsScale ta (glNeg 1))
        else
          let negTb := affTermsScale tb (glNeg 1)
          let eqOpp := affTermsEq ta negTb
          if isCbP1 == 1 && eqOpp == 1 then addMboolUniq mbools ta
          else if isCbM1 == 1 && eqOpp == 1 then addMboolUniq mbools (affTermsScale ta (glNeg 1))
          else mbools
      else mbools
    have hS1 : ∀ {m0 v1 m1 cs1},
        MultiStarkSource.Aggregate.Obs.«StarkVerifier::check_mbool_pair».Seg_bdvcfdrh
          (natV isCbP1) (natV isCbM1) (natV ca) tav (natV cb) tbv mbv mev m0 v1 m1 cs1 →
        RepAffTermList m0 ta tav → RepAffTermList m0 tb tbv → RepAffNodeList m0 mbools mbv →
        Heap.Extends m0 m1 ∧ RepAffNodeList m1 mbStep v1 := by
      intro m0 v1 m1 cs1 sg hta0 htb0 hmb0
      cases sg with
      | n1_n1 =>
        rename_i hadd eeq hmul1 eadd _
        have ha := byte_add_natV hadd
        have hpm : (isCbM1 == 1 || isCbP1 == 1) = true := hiffMP.mp ((bit_eq1 hleMP).mp ha.symm)
        obtain ⟨rfl, rfl⟩ := aff_terms_eq_refines ta hta0 htb0 eeq
        have hm1 := byte_mul_natV hmul1
        have h12 := bit_mul_eq_one (glIsZero_le_one _)
          ((bit_eq1 (bit_mul_le_one (glIsZero_le_one _) (affTermsEq_le_one _ _))).mp hm1.symm)
        obtain ⟨ext, hr'⟩ := add_mbool_uniq_refines hmb0 hta0 htaLen eadd
        exact ⟨ext, by simpa [mbStep, isCbM1, isCbP1, hpm, h12.1, h12.2] using hr'⟩
      | n1_other_n1 =>
        rename_i hadd eeq hmul1 hne1 hmul2 hneg esc eadd _
        have ha := byte_add_natV hadd
        have hpm : (isCbM1 == 1 || isCbP1 == 1) = true := hiffMP.mp ((bit_eq1 hleMP).mp ha.symm)
        obtain ⟨rfl, rfl⟩ := aff_terms_eq_refines ta hta0 htb0 eeq
        obtain rfl := byte_mul_natV hmul1
        have hnot1 : (isCbM1 == 1 && affTermsEq ta tb == 1) = false := by
          cases hc : (isCbM1 == 1 && affTermsEq ta tb == 1)
          · rfl
          · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at hc; apply hne1; rw [hc.1, hc.2]; rfl
        have hm2 := byte_mul_natV hmul2
        have h12 := bit_mul_eq_one (glEq_le_one _ _)
          ((bit_eq1 (bit_mul_le_one (glEq_le_one _ _) (affTermsEq_le_one _ _))).mp hm2.symm)
        rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glNeg] at hneg; cases hneg
        obtain ⟨extA, hsc⟩ := aff_terms_scale_refines ta (glNeg_canon 1) hta0 esc
        obtain ⟨extB, hr'⟩ := add_mbool_uniq_refines (repAffNodeList_mono extA hmb0) hsc
          ((affTermsScale_len_le ta (glNeg 1)).trans htaLen) eadd
        refine ⟨extA.trans extB, ?_⟩
        simp only [mbStep, hpm, hnot1, Bool.false_eq_true, ↓reduceIte]
        simpa [isCbP1, h12.1, h12.2] using hr'
      | n1_other_other_n1 =>
        rename_i hadd eeq1 hmul1 hne1 hmul2 hne2 hneg esc eeq2 hmul3 eadd _
        have ha := byte_add_natV hadd
        have hpm : (isCbM1 == 1 || isCbP1 == 1) = true := hiffMP.mp ((bit_eq1 hleMP).mp ha.symm)
        obtain ⟨rfl, rfl⟩ := aff_terms_eq_refines ta hta0 htb0 eeq1
        obtain rfl := byte_mul_natV hmul1
        have hnot1 : (isCbM1 == 1 && affTermsEq ta tb == 1) = false := by
          cases hc : (isCbM1 == 1 && affTermsEq ta tb == 1)
          · rfl
          · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at hc; apply hne1; rw [hc.1, hc.2]; rfl
        obtain rfl := byte_mul_natV hmul2
        have hnot2 : (isCbP1 == 1 && affTermsEq ta tb == 1) = false := by
          cases hc : (isCbP1 == 1 && affTermsEq ta tb == 1)
          · rfl
          · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at hc; apply hne2; rw [hc.1, hc.2]; rfl
        rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glNeg] at hneg; cases hneg
        obtain ⟨extA, hsc⟩ := aff_terms_scale_refines tb (glNeg_canon 1) htb0 esc
        obtain ⟨rfl, rfl⟩ := aff_terms_eq_refines ta (repAffTermList_mono extA hta0) hsc eeq2
        have hm3 := byte_mul_natV hmul3
        have h12 := bit_mul_eq_one (glEq_le_one _ _)
          ((bit_eq1 (bit_mul_le_one (glEq_le_one _ _) (affTermsEq_le_one _ _))).mp hm3.symm)
        obtain ⟨extB, hr'⟩ := add_mbool_uniq_refines (repAffNodeList_mono extA hmb0)
          (repAffTermList_mono extA hta0) htaLen eadd
        refine ⟨extA.trans extB, ?_⟩
        simp only [mbStep, hpm, hnot1, hnot2, Bool.false_eq_true, ↓reduceIte]
        simpa [isCbP1, h12.1, h12.2] using hr'
      | n1_other_other_other_n1 =>
        rename_i hadd eeq1 hmul1 hne1 hmul2 hne2 hneg1 esc1 eeq2 hmul3 hne3 hmul4 hneg2 esc2 eadd _
        have ha := byte_add_natV hadd
        have hpm : (isCbM1 == 1 || isCbP1 == 1) = true := hiffMP.mp ((bit_eq1 hleMP).mp ha.symm)
        obtain ⟨rfl, rfl⟩ := aff_terms_eq_refines ta hta0 htb0 eeq1
        obtain rfl := byte_mul_natV hmul1
        have hnot1 : (isCbM1 == 1 && affTermsEq ta tb == 1) = false := by
          cases hc : (isCbM1 == 1 && affTermsEq ta tb == 1)
          · rfl
          · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at hc; apply hne1; rw [hc.1, hc.2]; rfl
        obtain rfl := byte_mul_natV hmul2
        have hnot2 : (isCbP1 == 1 && affTermsEq ta tb == 1) = false := by
          cases hc : (isCbP1 == 1 && affTermsEq ta tb == 1)
          · rfl
          · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at hc; apply hne2; rw [hc.1, hc.2]; rfl
        rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glNeg] at hneg1; cases hneg1
        obtain ⟨extA, hsc1⟩ := aff_terms_scale_refines tb (glNeg_canon 1) htb0 esc1
        obtain ⟨rfl, rfl⟩ := aff_terms_eq_refines ta (repAffTermList_mono extA hta0) hsc1 eeq2
        obtain rfl := byte_mul_natV hmul3
        have hnot3 : (isCbP1 == 1 && affTermsEq ta (affTermsScale tb (glNeg 1)) == 1) = false := by
          cases hc : (isCbP1 == 1 && affTermsEq ta (affTermsScale tb (glNeg 1)) == 1)
          · rfl
          · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at hc; apply hne3; rw [hc.1, hc.2]; rfl
        have hm4 := byte_mul_natV hmul4
        have h12 := bit_mul_eq_one (glIsZero_le_one _)
          ((bit_eq1 (bit_mul_le_one (glIsZero_le_one _) (affTermsEq_le_one _ _))).mp hm4.symm)
        rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glNeg] at hneg2; cases hneg2
        obtain ⟨extB, hsc2⟩ := aff_terms_scale_refines ta (glNeg_canon 1) (repAffTermList_mono extA hta0) esc2
        obtain ⟨extC, hr'⟩ := add_mbool_uniq_refines (repAffNodeList_mono (extA.trans extB) hmb0) hsc2
          ((affTermsScale_len_le ta (glNeg 1)).trans htaLen) eadd
        refine ⟨(extA.trans extB).trans extC, ?_⟩
        simp only [mbStep, hpm, hnot1, hnot2, hnot3, Bool.false_eq_true, ↓reduceIte]
        simpa [isCbM1, h12.1, h12.2] using hr'
      | n1_other_other_other_other =>
        rename_i hadd eeq1 hmul1 hne1 hmul2 hne2 hneg1 esc1 eeq2 hmul3 hne3 hmul4 hne4 hr' hh' _
        have ha := byte_add_natV hadd
        have hpm : (isCbM1 == 1 || isCbP1 == 1) = true := hiffMP.mp ((bit_eq1 hleMP).mp ha.symm)
        obtain ⟨rfl, rfl⟩ := aff_terms_eq_refines ta hta0 htb0 eeq1
        obtain rfl := byte_mul_natV hmul1
        have hnot1 : (isCbM1 == 1 && affTermsEq ta tb == 1) = false := by
          cases hc : (isCbM1 == 1 && affTermsEq ta tb == 1)
          · rfl
          · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at hc; apply hne1; rw [hc.1, hc.2]; rfl
        obtain rfl := byte_mul_natV hmul2
        have hnot2 : (isCbP1 == 1 && affTermsEq ta tb == 1) = false := by
          cases hc : (isCbP1 == 1 && affTermsEq ta tb == 1)
          · rfl
          · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at hc; apply hne2; rw [hc.1, hc.2]; rfl
        rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glNeg] at hneg1; cases hneg1
        obtain ⟨extA, hsc1⟩ := aff_terms_scale_refines tb (glNeg_canon 1) htb0 esc1
        obtain ⟨rfl, rfl⟩ := aff_terms_eq_refines ta (repAffTermList_mono extA hta0) hsc1 eeq2
        obtain rfl := byte_mul_natV hmul3
        have hnot3 : (isCbP1 == 1 && affTermsEq ta (affTermsScale tb (glNeg 1)) == 1) = false := by
          cases hc : (isCbP1 == 1 && affTermsEq ta (affTermsScale tb (glNeg 1)) == 1)
          · rfl
          · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at hc; apply hne3; rw [hc.1, hc.2]; rfl
        obtain rfl := byte_mul_natV hmul4
        have hnot4 : (isCbM1 == 1 && affTermsEq ta (affTermsScale tb (glNeg 1)) == 1) = false := by
          cases hc : (isCbM1 == 1 && affTermsEq ta (affTermsScale tb (glNeg 1)) == 1)
          · rfl
          · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at hc; apply hne4; rw [hc.1, hc.2]; rfl
        subst hr' hh'
        exact ⟨extA, by simp only [mbStep, hpm, hnot1, hnot2, hnot3, hnot4, Bool.false_eq_true, ↓reduceIte]; exact repAffNodeList_mono extA hmb0⟩
      | other =>
        rename_i hadd hneP hr' hh' _
        obtain rfl := byte_add_natV hadd
        have hpm : (isCbM1 == 1 || isCbP1 == 1) = false := by
          cases hb : (isCbM1 == 1 || isCbP1 == 1)
          · rfl
          · exact ((bit_ne1 hleMP).mp hneP (hiffMP.mpr hb)).elim
        subst hr' hh'
        exact ⟨Heap.Extends.refl _, by simp only [mbStep, hpm, Bool.false_eq_true, ↓reduceIte]; exact hmb0⟩
    obtain ⟨ext1, hmb1⟩ := hS1 segMb hta htb hmb
    rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at eua
    obtain ⟨ext2, _, etUa, hacv⟩ := aff_uniform_cols_refines (repAffTermList_mono ext1 hta) eua
    obtain ⟨rfl, rfl⟩ := tuple2 etUa
    set ua := affUniformCols 0 ta
    have ext12 := ext1.trans ext2
    let meStep : ColListPairList :=
      if ua.ok == 0 then mExcls
      else if isCbP1 == 1 || isCbM1 == 1 then
        let dr := affDropAllCols tb ua.cols (glNeg cb)
        if dr.ok == 1 then
          let ur := affUniformCols 0 dr.terms
          if ur.ok == 1 then .cons { acols := ua.cols, rcols := ur.cols } mExcls
          else mExcls
        else mExcls
      else if glIsZero cb == 1 then
        let ub := affUniformCols 0 tb
        if ub.ok == 1 then .cons { acols := ua.cols, rcols := ub.cols } mExcls
        else mExcls
      else mExcls
    have hS2 : ∀ {xacv vm m0 v1 m1 cs1},
        MultiStarkSource.Aggregate.Obs.«StarkVerifier::check_mbool_pair».Seg_rpaldrda
          (natV ua.ok) xacv vm (natV isCbP1) (natV isCbM1) (natV ca) tav (natV cb) tbv mbv mev
          m0 v1 m1 cs1 →
        RepNatList m0 ua.cols xacv → RepAffTermList m0 tb tbv → RepColListPairList m0 mExcls mev →
        Heap.Extends m0 m1 ∧ RepColListPairList m1 meStep v1 ∧ MExclsOk meStep := by
      intro xacv vm m0 v1 m1 cs1 sg hac0 htb0 hme0
      cases sg with
      | n0 =>
        rename_i h0 hr' hh' _
        have hua0 : ua.ok = 0 := (bit_eq0 (affUniformCols_ok_le _ _)).mp h0
        subst hr' hh'
        exact ⟨Heap.Extends.refl _,
          by simp only [meStep, hua0, beq_self_eq_true, ↓reduceIte]; exact hme0,
          by simp only [meStep, hua0, beq_self_eq_true, ↓reduceIte]; exact hmeOk⟩
      | other_n1_n1_n1 =>
        rename_i hne0 hadd hneg edrop eur hr' hh' _
        have huaNe : ua.ok ≠ 0 := (bit_ne0 (affUniformCols_ok_le _ _)).mp hne0
        have ha := byte_add_natV hadd
        have hpm : (isCbP1 == 1 || isCbM1 == 1) = true := hiffPM.mp ((bit_eq1 hlePM).mp ha.symm)
        rw [natV_glNeg] at hneg; cases hneg
        obtain ⟨extA, _, etD, hrvD⟩ := aff_drop_all_cols_refines ua.cols htb0 hac0 edrop
        obtain ⟨eoD, rfl⟩ := tuple2 etD
        have hokD : (affDropAllCols tb ua.cols (glNeg cb)).ok = 1 :=
          (bit_eq1 (affDropAllCols_ok_le _ _ _)).mp eoD.symm
        rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at eur
        obtain ⟨extB, _, etU, hrcv⟩ := aff_uniform_cols_refines hrvD eur
        obtain ⟨eoU, rfl⟩ := tuple2 etU
        have hokU : (affUniformCols 0 (affDropAllCols tb ua.cols (glNeg cb)).terms).ok = 1 :=
          (bit_eq1 (affUniformCols_ok_le _ _)).mp eoU.symm
        subst hr' hh'
        have hrLen : natListLen (affUniformCols 0 (affDropAllCols tb ua.cols (glNeg cb)).terms).cols ≤ 128 :=
          ((affUniformCols_cols_len_le _ _).trans (affDropAllCols_terms_len_le _ _ _)).trans htbLen
        refine ⟨(extA.trans extB).trans (Heap.Extends.snoc _ _), ?_, ?_⟩
        · simp only [meStep, huaNe, hpm, hokD, hokU, beq_iff_eq, ↓reduceIte]
          exact repList_store_cons repColListPair_mono
            (x := { acols := ua.cols, rcols := (affUniformCols 0 (affDropAllCols tb ua.cols (glNeg cb)).terms).cols })
            ⟨xacv, _, rfl, repNatList_mono (extA.trans extB) hac0, hrcv⟩
            (repColListPairList_mono (extA.trans extB) hme0)
        · simp only [meStep, huaNe, hpm, hokD, hokU, beq_iff_eq, ↓reduceIte]
          intro cp hmem
          simp only [colListPairsL, List.mem_cons] at hmem
          rcases hmem with rfl | hmem'
          · exact hrLen
          · exact hmeOk cp hmem'
      | other_n1_n1_other =>
        rename_i hne0 hadd hneg edrop eur hneU hr' hh' _
        have huaNe : ua.ok ≠ 0 := (bit_ne0 (affUniformCols_ok_le _ _)).mp hne0
        have ha := byte_add_natV hadd
        have hpm : (isCbP1 == 1 || isCbM1 == 1) = true := hiffPM.mp ((bit_eq1 hlePM).mp ha.symm)
        rw [natV_glNeg] at hneg; cases hneg
        obtain ⟨extA, _, etD, hrvD⟩ := aff_drop_all_cols_refines ua.cols htb0 hac0 edrop
        obtain ⟨eoD, rfl⟩ := tuple2 etD
        have hokD : (affDropAllCols tb ua.cols (glNeg cb)).ok = 1 :=
          (bit_eq1 (affDropAllCols_ok_le _ _ _)).mp eoD.symm
        rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at eur
        obtain ⟨extB, _, etU, _⟩ := aff_uniform_cols_refines hrvD eur
        obtain ⟨rfl, rfl⟩ := tuple2 etU
        have hokU : (affUniformCols 0 (affDropAllCols tb ua.cols (glNeg cb)).terms).ok ≠ 1 :=
          (bit_ne1 (affUniformCols_ok_le _ _)).mp hneU
        subst hr' hh'
        exact ⟨extA.trans extB,
          by simp only [meStep, huaNe, hpm, hokD, hokU, beq_iff_eq, ↓reduceIte]; exact repColListPairList_mono (extA.trans extB) hme0,
          by simp only [meStep, huaNe, hpm, hokD, hokU, beq_iff_eq, ↓reduceIte]; exact hmeOk⟩
      | other_n1_other =>
        rename_i hne0 hadd hneg edrop hneD hr' hh' _
        have huaNe : ua.ok ≠ 0 := (bit_ne0 (affUniformCols_ok_le _ _)).mp hne0
        have ha := byte_add_natV hadd
        have hpm : (isCbP1 == 1 || isCbM1 == 1) = true := hiffPM.mp ((bit_eq1 hlePM).mp ha.symm)
        rw [natV_glNeg] at hneg; cases hneg
        obtain ⟨extA, _, etD, _⟩ := aff_drop_all_cols_refines ua.cols htb0 hac0 edrop
        obtain ⟨rfl, rfl⟩ := tuple2 etD
        have hokD : (affDropAllCols tb ua.cols (glNeg cb)).ok ≠ 1 :=
          (bit_ne1 (affDropAllCols_ok_le _ _ _)).mp hneD
        subst hr' hh'
        exact ⟨extA,
          by simp only [meStep, huaNe, hpm, hokD, beq_iff_eq, ↓reduceIte]; exact repColListPairList_mono extA hme0,
          by simp only [meStep, huaNe, hpm, hokD, beq_iff_eq, ↓reduceIte]; exact hmeOk⟩
      | other_other_n1_n1 =>
        rename_i hne0 hadd hneP ezB eub hr' hh' _
        have huaNe : ua.ok ≠ 0 := (bit_ne0 (affUniformCols_ok_le _ _)).mp hne0
        obtain rfl := byte_add_natV hadd
        have hpm : (isCbP1 == 1 || isCbM1 == 1) = false := by
          cases hb : (isCbP1 == 1 || isCbM1 == 1)
          · rfl
          · exact ((bit_ne1 hlePM).mp hneP (hiffPM.mpr hb)).elim
        obtain ⟨rfl, hezB⟩ := fields_is_zero_natV ezB
        have hcb0 : glIsZero cb = 1 := (bit_eq1 (glIsZero_le_one _)).mp hezB.symm
        rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at eub
        obtain ⟨extA, _, etU, hbcv⟩ := aff_uniform_cols_refines htb0 eub
        obtain ⟨eoU, rfl⟩ := tuple2 etU
        have hokU : (affUniformCols 0 tb).ok = 1 := (bit_eq1 (affUniformCols_ok_le _ _)).mp eoU.symm
        subst hr' hh'
        have hrLen : natListLen (affUniformCols 0 tb).cols ≤ 128 :=
          (affUniformCols_cols_len_le _ _).trans htbLen
        refine ⟨extA.trans (Heap.Extends.snoc _ _), ?_, ?_⟩
        · simp only [meStep, huaNe, hpm, hcb0, hokU, beq_iff_eq, Bool.false_eq_true, ↓reduceIte]
          exact repList_store_cons repColListPair_mono
            (x := { acols := ua.cols, rcols := (affUniformCols 0 tb).cols })
            ⟨xacv, _, rfl, repNatList_mono extA hac0, hbcv⟩ (repColListPairList_mono extA hme0)
        · simp only [meStep, huaNe, hpm, hcb0, hokU, beq_iff_eq, Bool.false_eq_true, ↓reduceIte]
          intro cp hmem
          simp only [colListPairsL, List.mem_cons] at hmem
          rcases hmem with rfl | hmem'
          · exact hrLen
          · exact hmeOk cp hmem'
      | other_other_n1_other =>
        rename_i hne0 hadd hneP ezB eub hneU hr' hh' _
        have huaNe : ua.ok ≠ 0 := (bit_ne0 (affUniformCols_ok_le _ _)).mp hne0
        obtain rfl := byte_add_natV hadd
        have hpm : (isCbP1 == 1 || isCbM1 == 1) = false := by
          cases hb : (isCbP1 == 1 || isCbM1 == 1)
          · rfl
          · exact ((bit_ne1 hlePM).mp hneP (hiffPM.mpr hb)).elim
        obtain ⟨rfl, hezB⟩ := fields_is_zero_natV ezB
        have hcb0 : glIsZero cb = 1 := (bit_eq1 (glIsZero_le_one _)).mp hezB.symm
        rw [show (Value.field 0 : SourceValue F) = natV 0 by rfl] at eub
        obtain ⟨extA, bcv, etU, _⟩ := aff_uniform_cols_refines htb0 eub
        obtain ⟨rfl, rfl⟩ := tuple2 etU
        have hokU : (affUniformCols 0 tb).ok ≠ 1 := (bit_ne1 (affUniformCols_ok_le _ _)).mp hneU
        subst hr' hh'
        exact ⟨extA,
          by simp only [meStep, huaNe, hpm, hcb0, hokU, beq_iff_eq, Bool.false_eq_true, ↓reduceIte]; exact repColListPairList_mono extA hme0,
          by simp only [meStep, huaNe, hpm, hcb0, hokU, beq_iff_eq, Bool.false_eq_true, ↓reduceIte]; exact hmeOk⟩
      | other_other_other =>
        rename_i hne0 hadd hneP ezB hneB hr' hh' _
        have huaNe : ua.ok ≠ 0 := (bit_ne0 (affUniformCols_ok_le _ _)).mp hne0
        obtain rfl := byte_add_natV hadd
        have hpm : (isCbP1 == 1 || isCbM1 == 1) = false := by
          cases hb : (isCbP1 == 1 || isCbM1 == 1)
          · rfl
          · exact ((bit_ne1 hlePM).mp hneP (hiffPM.mpr hb)).elim
        obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ezB
        have hcbNe : glIsZero cb ≠ 1 := (bit_ne1 (glIsZero_le_one _)).mp hneB
        subst hr' hh'
        exact ⟨Heap.Extends.refl _,
          by simp only [meStep, huaNe, hpm, hcbNe, beq_iff_eq, Bool.false_eq_true, ↓reduceIte]; exact hme0,
          by simp only [meStep, huaNe, hpm, hcbNe, beq_iff_eq, Bool.false_eq_true, ↓reduceIte]; exact hmeOk⟩
    obtain ⟨ext3, hme1, hme1Ok⟩ := hS2 segMe hacv (repAffTermList_mono ext12 htb)
      (repColListPairList_mono ext12 hme)
    subst hr hh
    refine ⟨ext12.trans ext3, _, _, rfl, ?_, ?_, ?_⟩
    · simp only [checkMboolPair, hcond, Bool.false_eq_true, ↓reduceIte]
      exact repAffNodeList_mono (ext2.trans ext3) hmb1
    · simp only [checkMboolPair, hcond, Bool.false_eq_true, ↓reduceIte]; exact hme1
    · simp only [checkMboolPair, hcond, Bool.false_eq_true, ↓reduceIte]; exact hme1Ok

theorem check_le_sum_pair_refines {u cb : Nat} {tb : AffTermList} {leSums : ExclEdgeList}
    {tbv lsv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hu : Canon u) (htb : RepAffTermList h tb tbv) (htbLen : (affTermsL tb).length ≤ 128)
    (hls : RepExclEdgeList h leSums lsv) (hlsOk : LeSumsOk leSums)
    (ob : ObsFn W "StarkVerifier::check_le_sum_pair" [natV u, natV cb, tbv, lsv] h r h' cs) :
    Heap.Extends h h' ∧ RepExclEdgeList h' (checkLeSumPair u cb tb leSums) r ∧
      LeSumsOk (checkLeSumPair u cb tb leSums) := by
  cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::check_le_sum_pair».obs ob with
  | n0 =>
    rename_i ez eht hmul hr hh _
    obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez
    obtain ⟨rfl, rfl⟩ := aff_terms_has_two_refines htb eht
    have hm := byte_mul_natV hmul
    have hm0 : glIsZero cb * affTermsHasTwo tb = 0 :=
      (bit_eq0 (bit_mul_le_one (glIsZero_le_one _) (affTermsHasTwo_le_one _))).mp hm.symm
    have hcond : (glIsZero cb == 0 || affTermsHasTwo tb == 0) = true := by
      have h1 := glIsZero_le_one cb
      have h2 := affTermsHasTwo_le_one tb
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h1 | h1 <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with h2 | h2 <;> simp_all
    subst hr hh
    exact ⟨Heap.Extends.refl _,
      by simp only [checkLeSumPair, hcond, ↓reduceIte]; exact hls,
      by simp only [checkLeSumPair, hcond, ↓reduceIte]; exact hlsOk⟩
  | other_n1_n1 =>
    rename_i ez eht hmul hne ed1 hneg eu1 hr hh _
    obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez
    obtain ⟨rfl, rfl⟩ := aff_terms_has_two_refines htb eht
    obtain rfl := byte_mul_natV hmul
    have hcond : (glIsZero cb == 0 || affTermsHasTwo tb == 0) = false := by
      cases hb : (glIsZero cb == 0 || affTermsHasTwo tb == 0)
      · rfl
      · exfalso; simp only [Bool.or_eq_true, beq_iff_eq] at hb
        apply hne; rcases hb with h1 | h1 <;> simp [h1, natV]
    rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl] at ed1
    obtain ⟨ext1, _, et1, hr1v⟩ := aff_drop_term_refines tb hu htb ed1
    obtain ⟨eo1, rfl⟩ := tuple2 et1
    have hok1 : (affDropTerm tb u 1).ok = 1 := (bit_eq1 (affDropTerm_ok_le _ _ _)).mp eo1.symm
    rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glNeg] at hneg; cases hneg
    obtain ⟨ext2, _, etu1, hcv1⟩ := aff_uniform_vars_refines _ hr1v eu1
    obtain ⟨eou1, rfl⟩ := tuple2 etu1
    have hoku1 : (affUniformVars (affDropTerm tb u 1).terms (glNeg 1)).ok = 1 :=
      (bit_eq1 (affUniformVars_ok_le _ _)).mp eou1.symm
    subst hr hh
    have hcLen : natListLen (affUniformVars (affDropTerm tb u 1).terms (glNeg 1)).cols ≤ 128 :=
      ((affUniformVars_cols_len_le _ _).trans (affDropTerm_terms_len_le _ _ _)).trans htbLen
    refine ⟨(ext1.trans ext2).trans (Heap.Extends.snoc _ _), ?_, ?_⟩
    · simp only [checkLeSumPair, hcond, hok1, hoku1, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
      exact repList_store_cons repExclEdge_mono
        (x := { uCol := u, cols := (affUniformVars (affDropTerm tb u 1).terms (glNeg 1)).cols })
        ⟨_, rfl, hu, hcv1⟩ (repExclEdgeList_mono (ext1.trans ext2) hls)
    · simp only [checkLeSumPair, hcond, hok1, hoku1, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
      intro ls hmem
      simp only [exclEdgesL, List.mem_cons] at hmem
      rcases hmem with rfl | hmem'
      · exact hcLen
      · exact hlsOk ls hmem'
  | other_n1_other =>
    rename_i ez eht hmul hne ed1 hneg eu1 hneU hr hh _
    obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez
    obtain ⟨rfl, rfl⟩ := aff_terms_has_two_refines htb eht
    obtain rfl := byte_mul_natV hmul
    have hcond : (glIsZero cb == 0 || affTermsHasTwo tb == 0) = false := by
      cases hb : (glIsZero cb == 0 || affTermsHasTwo tb == 0)
      · rfl
      · exfalso; simp only [Bool.or_eq_true, beq_iff_eq] at hb
        apply hne; rcases hb with h1 | h1 <;> simp [h1, natV]
    rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl] at ed1
    obtain ⟨ext1, _, et1, hr1v⟩ := aff_drop_term_refines tb hu htb ed1
    obtain ⟨eo1, rfl⟩ := tuple2 et1
    have hok1 : (affDropTerm tb u 1).ok = 1 := (bit_eq1 (affDropTerm_ok_le _ _ _)).mp eo1.symm
    rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glNeg] at hneg; cases hneg
    obtain ⟨ext2, _, etu1, _⟩ := aff_uniform_vars_refines _ hr1v eu1
    obtain ⟨rfl, rfl⟩ := tuple2 etu1
    have hoku1 : (affUniformVars (affDropTerm tb u 1).terms (glNeg 1)).ok ≠ 1 :=
      (bit_ne1 (affUniformVars_ok_le _ _)).mp hneU
    subst hr hh
    exact ⟨ext1.trans ext2,
      by simp only [checkLeSumPair, hcond, hok1, hoku1, Bool.false_eq_true, beq_iff_eq, ↓reduceIte]; exact repExclEdgeList_mono (ext1.trans ext2) hls,
      by simp only [checkLeSumPair, hcond, hok1, hoku1, Bool.false_eq_true, beq_iff_eq, ↓reduceIte]; exact hlsOk⟩
  | other_other_n1_n1 =>
    rename_i ez eht hmul hne ed1 hne1 hneg ed2 eu2 hr hh _
    obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez
    obtain ⟨rfl, rfl⟩ := aff_terms_has_two_refines htb eht
    obtain rfl := byte_mul_natV hmul
    have hcond : (glIsZero cb == 0 || affTermsHasTwo tb == 0) = false := by
      cases hb : (glIsZero cb == 0 || affTermsHasTwo tb == 0)
      · rfl
      · exfalso; simp only [Bool.or_eq_true, beq_iff_eq] at hb
        apply hne; rcases hb with h1 | h1 <;> simp [h1, natV]
    rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl] at ed1
    obtain ⟨ext1, _, et1, _⟩ := aff_drop_term_refines tb hu htb ed1
    obtain ⟨rfl, rfl⟩ := tuple2 et1
    have hok1 : (affDropTerm tb u 1).ok ≠ 1 := (bit_ne1 (affDropTerm_ok_le _ _ _)).mp hne1
    rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glNeg] at hneg; cases hneg
    obtain ⟨ext2, _, et2, hr2v⟩ := aff_drop_term_refines tb hu (repAffTermList_mono ext1 htb) ed2
    obtain ⟨eo2, rfl⟩ := tuple2 et2
    have hok2 : (affDropTerm tb u (glNeg 1)).ok = 1 := (bit_eq1 (affDropTerm_ok_le _ _ _)).mp eo2.symm
    rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl] at eu2
    obtain ⟨ext3, _, etu2, hcv2⟩ := aff_uniform_vars_refines _ hr2v eu2
    obtain ⟨eou2, rfl⟩ := tuple2 etu2
    have hoku2 : (affUniformVars (affDropTerm tb u (glNeg 1)).terms 1).ok = 1 :=
      (bit_eq1 (affUniformVars_ok_le _ _)).mp eou2.symm
    subst hr hh
    have hcLen : natListLen (affUniformVars (affDropTerm tb u (glNeg 1)).terms 1).cols ≤ 128 :=
      ((affUniformVars_cols_len_le _ _).trans (affDropTerm_terms_len_le _ _ _)).trans htbLen
    refine ⟨((ext1.trans ext2).trans ext3).trans (Heap.Extends.snoc _ _), ?_, ?_⟩
    · simp only [checkLeSumPair, hcond, hok1, hok2, hoku2, Bool.false_eq_true, beq_iff_eq, ↓reduceIte]
      exact repList_store_cons repExclEdge_mono
        (x := { uCol := u, cols := (affUniformVars (affDropTerm tb u (glNeg 1)).terms 1).cols })
        ⟨_, rfl, hu, hcv2⟩ (repExclEdgeList_mono ((ext1.trans ext2).trans ext3) hls)
    · simp only [checkLeSumPair, hcond, hok1, hok2, hoku2, Bool.false_eq_true, beq_iff_eq, ↓reduceIte]
      intro ls hmem
      simp only [exclEdgesL, List.mem_cons] at hmem
      rcases hmem with rfl | hmem'
      · exact hcLen
      · exact hlsOk ls hmem'
  | other_other_n1_other =>
    rename_i ez eht hmul hne ed1 hne1 hneg ed2 eu2 hneU hr hh _
    obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez
    obtain ⟨rfl, rfl⟩ := aff_terms_has_two_refines htb eht
    obtain rfl := byte_mul_natV hmul
    have hcond : (glIsZero cb == 0 || affTermsHasTwo tb == 0) = false := by
      cases hb : (glIsZero cb == 0 || affTermsHasTwo tb == 0)
      · rfl
      · exfalso; simp only [Bool.or_eq_true, beq_iff_eq] at hb
        apply hne; rcases hb with h1 | h1 <;> simp [h1, natV]
    rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl] at ed1
    obtain ⟨ext1, _, et1, _⟩ := aff_drop_term_refines tb hu htb ed1
    obtain ⟨rfl, rfl⟩ := tuple2 et1
    have hok1 : (affDropTerm tb u 1).ok ≠ 1 := (bit_ne1 (affDropTerm_ok_le _ _ _)).mp hne1
    rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glNeg] at hneg; cases hneg
    obtain ⟨ext2, _, et2, hr2v⟩ := aff_drop_term_refines tb hu (repAffTermList_mono ext1 htb) ed2
    obtain ⟨eo2, rfl⟩ := tuple2 et2
    have hok2 : (affDropTerm tb u (glNeg 1)).ok = 1 := (bit_eq1 (affDropTerm_ok_le _ _ _)).mp eo2.symm
    rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl] at eu2
    obtain ⟨ext3, _, etu2, _⟩ := aff_uniform_vars_refines _ hr2v eu2
    obtain ⟨rfl, rfl⟩ := tuple2 etu2
    have hoku2 : (affUniformVars (affDropTerm tb u (glNeg 1)).terms 1).ok ≠ 1 :=
      (bit_ne1 (affUniformVars_ok_le _ _)).mp hneU
    subst hr hh
    exact ⟨(ext1.trans ext2).trans ext3,
      by simp only [checkLeSumPair, hcond, hok1, hok2, hoku2, Bool.false_eq_true, beq_iff_eq, ↓reduceIte]; exact repExclEdgeList_mono ((ext1.trans ext2).trans ext3) hls,
      by simp only [checkLeSumPair, hcond, hok1, hok2, hoku2, Bool.false_eq_true, beq_iff_eq, ↓reduceIte]; exact hlsOk⟩
  | other_other_other =>
    rename_i ez eht hmul hne ed1 hne1 hneg ed2 hne2 hr hh _
    obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez
    obtain ⟨rfl, rfl⟩ := aff_terms_has_two_refines htb eht
    obtain rfl := byte_mul_natV hmul
    have hcond : (glIsZero cb == 0 || affTermsHasTwo tb == 0) = false := by
      cases hb : (glIsZero cb == 0 || affTermsHasTwo tb == 0)
      · rfl
      · exfalso; simp only [Bool.or_eq_true, beq_iff_eq] at hb
        apply hne; rcases hb with h1 | h1 <;> simp [h1, natV]
    rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl] at ed1
    obtain ⟨ext1, r1v, et1, _⟩ := aff_drop_term_refines tb hu htb ed1
    obtain ⟨rfl, rfl⟩ := tuple2 et1
    have hok1 : (affDropTerm tb u 1).ok ≠ 1 := (bit_ne1 (affDropTerm_ok_le _ _ _)).mp hne1
    rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl, natV_glNeg] at hneg; cases hneg
    obtain ⟨ext2, r2v, et2, _⟩ := aff_drop_term_refines tb hu (repAffTermList_mono ext1 htb) ed2
    obtain ⟨rfl, rfl⟩ := tuple2 et2
    have hok2 : (affDropTerm tb u (glNeg 1)).ok ≠ 1 := (bit_ne1 (affDropTerm_ok_le _ _ _)).mp hne2
    subst hr hh
    exact ⟨ext1.trans ext2,
      by simp only [checkLeSumPair, hcond, hok1, hok2, Bool.false_eq_true, beq_iff_eq, ↓reduceIte]; exact repExclEdgeList_mono (ext1.trans ext2) hls,
      by simp only [checkLeSumPair, hcond, hok1, hok2, Bool.false_eq_true, beq_iff_eq, ↓reduceIte]; exact hlsOk⟩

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
    {tav tbv vbv zwv djv zav exv tgv mbv mev lsv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hcb : Canon cb) (hta : RepAffTermList h ta tav) (htaLen : (affTermsL ta).length ≤ 128)
    (htb : RepAffTermList h tb tbv) (htbLen : (affTermsL tb).length ≤ 128)
    (hvb : RepNatList h st.vbool vbv) (hzw : RepFieldPairList h st.zwo zwv)
    (hdj : RepFieldPairList h st.disj djv) (hza : RepZwoAffList h st.zaffs zav)
    (hex : RepExclEdgeList h st.excls exv) (htg : RepTagEqList h st.tags tgv)
    (hmb : RepAffNodeList h st.mbools mbv) (hme : RepColListPairList h st.mExcls mev)
    (hls : RepExclEdgeList h st.leSums lsv) (hmeOk : MExclsOk st.mExcls) (hlsOk : LeSumsOk st.leSums)
    (ob : ObsFn W "StarkVerifier::process_pair_dir"
      [natV ca, tav, natV cb, tbv, vbv, zwv, djv, zav, exv, tgv, mbv, mev, lsv] h r h' cs) :
    Heap.Extends h h' ∧
      let out := processPairDir ca ta cb tb st
      ∃ vb1 zw1 dj1 za1 ex1 tg1 mb1 me1 ls1,
        r = .tuple [vb1, zw1, dj1, za1, ex1, tg1, mb1, me1, ls1] ∧
        RepNatList h' out.vbool vb1 ∧ RepFieldPairList h' out.zwo zw1 ∧
        RepFieldPairList h' out.disj dj1 ∧ RepZwoAffList h' out.zaffs za1 ∧
        RepExclEdgeList h' out.excls ex1 ∧ RepTagEqList h' out.tags tg1 ∧
        RepAffNodeList h' out.mbools mb1 ∧ RepColListPairList h' out.mExcls me1 ∧
        RepExclEdgeList h' out.leSums ls1 ∧ MExclsOk out.mExcls ∧ LeSumsOk out.leSums := by
  cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::process_pair_dir».obs ob
  rename_i ecm eomA esvB sZwo sZaff esvA eomB sVb sDj sEx sLs sTg hr hh _
  obtain ⟨ext0, _, _, etCm, hmb1, hme1, hme1Ok⟩ :=
    check_mbool_pair_refines hta htaLen htb htbLen hmb hme hmeOk ecm
  obtain ⟨rfl, rfl⟩ := tuple2 etCm
  obtain ⟨rfl, etOmA, homAC⟩ := aff_one_minus_var_refines (repAffTermList_mono ext0 hta) eomA
  obtain ⟨rfl, rfl⟩ := tuple2 etOmA
  obtain ⟨rfl, etSvB, hsvBC⟩ := aff_single_var_refines (repAffTermList_mono ext0 htb) esvB
  obtain ⟨rfl, rfl⟩ := tuple2 etSvB
  set om := affOneMinusVar ca ta
  set svB := affSingleVar cb tb
  -- Seg_xnjovwzt -> zwo1
  have hS1 : ∀ {xmb1 xme1 m0 v1 m1 cs1},
      MultiStarkSource.Aggregate.Obs.«StarkVerifier::process_pair_dir».Seg_xnjovwzt
        (natV svB.fst) (natV svB.snd) (natV om.fst) (natV om.snd) xmb1 xme1
        (natV ca) tav (natV cb) tbv vbv zwv djv zav exv tgv mbv mev lsv m0 v1 m1 cs1 →
      RepFieldPairList m0 st.zwo zwv →
      Heap.Extends m0 m1 ∧ RepFieldPairList m1
        (if om.fst == 1 && svB.fst == 1 then addPairUniq st.zwo om.snd svB.snd else st.zwo) v1 := by
    intro xmb1 xme1 m0 v1 m1 cs1 s hzw0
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
  obtain ⟨ext1, hzw1⟩ := hS1 sZwo (repFieldPairList_mono ext0 hzw)
  have ext01 := ext0.trans ext1
  -- Seg_mevlvzgs -> zaffs1
  let zaffsStep : AffTermList → ZwoAffList := fun tb' =>
    if om.fst == 1 && svB.fst == 0 && glIsZero cb == 1 then
      match tb' with | .nil => st.zaffs | _ => .cons { sCol := om.snd, c := cb, ts := tb' } st.zaffs
    else st.zaffs
  have hS2 : ∀ {vp xmb1 xme1 m0 v1 m1 cs1},
      MultiStarkSource.Aggregate.Obs.«StarkVerifier::process_pair_dir».Seg_mevlvzgs
        vp (natV svB.fst) (natV svB.snd) (natV om.fst) (natV om.snd) xmb1 xme1
        (natV ca) tav (natV cb) tbv vbv zwv djv zav exv tgv mbv mev lsv m0 v1 m1 cs1 →
      RepAffTermList m0 tb tbv → RepZwoAffList m0 st.zaffs zav →
      Heap.Extends m0 m1 ∧ RepZwoAffList m1 (zaffsStep tb) v1 := by
    intro vp xmb1 xme1 m0 v1 m1 cs1 s htb0 hza0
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
  obtain ⟨ext2, hza1⟩ := hS2 sZaff (repAffTermList_mono ext01 htb) (repZwoAffList_mono ext01 hza)
  have ext02 := ext01.trans ext2
  obtain ⟨rfl, etSvA, hsvAC⟩ := aff_single_var_refines (repAffTermList_mono ext02 hta) esvA
  obtain ⟨rfl, rfl⟩ := tuple2 etSvA
  obtain ⟨rfl, etOmB, homBC⟩ := aff_one_minus_var_refines (repAffTermList_mono ext02 htb) eomB
  obtain ⟨rfl, rfl⟩ := tuple2 etOmB
  set svA := affSingleVar ca ta
  set omB := affOneMinusVar cb tb
  -- Seg_hafzamhv -> vbool1
  have hS3 : ∀ {vq vp xmb1 xme1 m0 v1 m1 cs1},
      MultiStarkSource.Aggregate.Obs.«StarkVerifier::process_pair_dir».Seg_hafzamhv
        (natV omB.fst) (natV omB.snd) (natV svA.fst) (natV svA.snd) vq vp
        (natV svB.fst) (natV svB.snd) (natV om.fst) (natV om.snd) xmb1 xme1
        (natV ca) tav (natV cb) tbv vbv zwv djv zav exv tgv mbv mev lsv m0 v1 m1 cs1 →
      RepNatList m0 st.vbool vbv →
      Heap.Extends m0 m1 ∧ RepNatList m1
        (if svA.fst == 1 && omB.fst == 1 && svA.snd == omB.snd then addFieldUniq st.vbool svA.snd else st.vbool) v1 := by
    intro vq vp xmb1 xme1 m0 v1 m1 cs1 s hvb0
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
  obtain ⟨ext3, hvb1⟩ := hS3 sVb (repNatList_mono ext02 hvb)
  have ext03 := ext02.trans ext3
  -- Seg_jiylblyu -> disj1
  have hS4 : ∀ {vu vq vp xmb1 xme1 m0 v1 m1 cs1},
      MultiStarkSource.Aggregate.Obs.«StarkVerifier::process_pair_dir».Seg_jiylblyu
        vu (natV omB.fst) (natV omB.snd) (natV svA.fst) (natV svA.snd) vq vp
        (natV svB.fst) (natV svB.snd) (natV om.fst) (natV om.snd) xmb1 xme1
        (natV ca) tav (natV cb) tbv vbv zwv djv zav exv tgv mbv mev lsv m0 v1 m1 cs1 →
      RepFieldPairList m0 st.disj djv →
      Heap.Extends m0 m1 ∧ RepFieldPairList m1
        (if svA.fst == 1 && svB.fst == 1 && svA.snd != svB.snd then addPairUniq st.disj svA.snd svB.snd else st.disj) v1 := by
    intro vu vq vp xmb1 xme1 m0 v1 m1 cs1 s hdj0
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
  obtain ⟨ext4, hdj1⟩ := hS4 sDj (repFieldPairList_mono ext03 hdj)
  have ext04 := ext03.trans ext4
  -- Seg_tzcnvvct -> excls1
  have hS5 : ∀ {vh vu vq vp xmb1 xme1 m0 v1 m1 cs1},
      MultiStarkSource.Aggregate.Obs.«StarkVerifier::process_pair_dir».Seg_tzcnvvct
        vh vu (natV omB.fst) (natV omB.snd) (natV svA.fst) (natV svA.snd) vq vp
        (natV svB.fst) (natV svB.snd) (natV om.fst) (natV om.snd) xmb1 xme1
        (natV ca) tav (natV cb) tbv vbv zwv djv zav exv tgv mbv mev lsv m0 v1 m1 cs1 →
      RepAffTermList m0 tb tbv → RepExclEdgeList m0 st.excls exv →
      Heap.Extends m0 m1 ∧ RepExclEdgeList m1
        (if svA.fst == 1 then
          let uc := affUniformCols cb tb
          let e1 := if uc.ok == 1 then .cons { uCol := svA.snd, cols := uc.cols } st.excls else st.excls
          exclStep2 cb tb svA.snd e1
         else st.excls) v1 := by
    intro vh vu vq vp xmb1 xme1 m0 v1 m1 cs1 s htb0 hex0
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
  obtain ⟨ext5, hex1⟩ := hS5 sEx (repAffTermList_mono ext04 htb) (repExclEdgeList_mono ext04 hex)
  have ext05 := ext04.trans ext5
  -- Seg_hgvehwou -> ls1
  have hS5b : ∀ {vj vh vu vq vp xmb1 xme1 m0 v1 m1 cs1},
      MultiStarkSource.Aggregate.Obs.«StarkVerifier::process_pair_dir».Seg_hgvehwou
        vj vh vu (natV omB.fst) (natV omB.snd) (natV svA.fst) (natV svA.snd) vq vp
        (natV svB.fst) (natV svB.snd) (natV om.fst) (natV om.snd) xmb1 xme1
        (natV ca) tav (natV cb) tbv vbv zwv djv zav exv tgv mbv mev lsv m0 v1 m1 cs1 →
      RepAffTermList m0 tb tbv → RepExclEdgeList m0 st.leSums lsv →
      Heap.Extends m0 m1 ∧
        RepExclEdgeList m1 (if svA.fst == 1 then checkLeSumPair svA.snd cb tb st.leSums else st.leSums) v1 ∧
        LeSumsOk (if svA.fst == 1 then checkLeSumPair svA.snd cb tb st.leSums else st.leSums) := by
    intro vj vh vu vq vp xmb1 xme1 m0 v1 m1 cs1 s htb0 hls0
    cases s with
    | n1 =>
      rename_i h1 ecls _
      have hsv1 : svA.fst = 1 := (bit_eq1 (affSingleVar_le_one _ _)).mp h1
      obtain ⟨ext, hres, hok⟩ := check_le_sum_pair_refines hsvAC htb0 htbLen hls0 hlsOk ecls
      exact ⟨ext, by simpa [hsv1] using hres, by simpa [hsv1] using hok⟩
    | other =>
      rename_i hne hr' hh' _
      have h0 : svA.fst ≠ 1 := (bit_ne1 (affSingleVar_le_one _ _)).mp hne
      subst hr' hh'
      exact ⟨Heap.Extends.refl _,
        by simp only [h0, beq_iff_eq, ↓reduceIte]; exact hls0,
        by simp only [h0, beq_iff_eq, ↓reduceIte]; exact hlsOk⟩
  obtain ⟨ext6, hls1, hls1Ok⟩ := hS5b sLs (repAffTermList_mono ext05 htb) (repExclEdgeList_mono ext05 hls)
  have ext06 := ext05.trans ext6
  -- Seg_yzrdiqmh -> tags1
  have hS6 : ∀ {vl vj vh vu vq vp xmb1 xme1 m0 v1 m1 cs1},
      MultiStarkSource.Aggregate.Obs.«StarkVerifier::process_pair_dir».Seg_yzrdiqmh
        vl vj vh vu (natV omB.fst) (natV omB.snd) (natV svA.fst) (natV svA.snd) vq vp
        (natV svB.fst) (natV svB.snd) (natV om.fst) (natV om.snd) xmb1 xme1
        (natV ca) tav (natV cb) tbv vbv zwv djv zav exv tgv mbv mev lsv m0 v1 m1 cs1 →
      RepAffTermList m0 tb tbv → RepTagEqList m0 st.tags tgv →
      Heap.Extends m0 m1 ∧ RepTagEqList m1
        (if svA.fst == 1 then
          let tv := affVarMinusConst cb tb
          if tv.ok == 1 then .cons { xCol := tv.col, uCol := svA.snd, val := tv.val } st.tags else st.tags
         else st.tags) v1 := by
    intro vl vj vh vu vq vp xmb1 xme1 m0 v1 m1 cs1 s htb0 htg0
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
  obtain ⟨ext7, htg1⟩ := hS6 sTg (repAffTermList_mono ext06 htb) (repTagEqList_mono ext06 htg)
  subst hr hh
  have ext17 := (((((ext1.trans ext2).trans ext3).trans ext4).trans ext5).trans ext6).trans ext7
  refine ⟨ext06.trans ext7, _, _, _, _, _, _, _, _, _, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact repNatList_mono (((ext4.trans ext5).trans ext6).trans ext7) hvb1
  · exact repFieldPairList_mono ((((ext2.trans ext3).trans ext4).trans ext5).trans (ext6.trans ext7)) hzw1
  · exact repFieldPairList_mono ((ext5.trans ext6).trans ext7) hdj1
  · exact repZwoAffList_mono (((ext3.trans ext4).trans ext5).trans (ext6.trans ext7)) hza1
  · exact repExclEdgeList_mono (ext6.trans ext7) hex1
  · exact htg1
  · exact repAffNodeList_mono ext17 hmb1
  · exact repColListPairList_mono ext17 hme1
  · exact repExclEdgeList_mono ext7 hls1
  · exact hme1Ok
  · exact hls1Ok

theorem process_pair_refines {a b : AffNode} {st : PairState}
    {av bv zvv vbv zwv djv zav exv tgv mbv mev lsv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ha : RepAffNode h a av) (hb : RepAffNode h b bv)
    (hzv : RepNatList h st.zvars zvv) (hvb : RepNatList h st.vbool vbv)
    (hzw : RepFieldPairList h st.zwo zwv) (hdj : RepFieldPairList h st.disj djv)
    (hza : RepZwoAffList h st.zaffs zav) (hex : RepExclEdgeList h st.excls exv)
    (htg : RepTagEqList h st.tags tgv) (hmb : RepAffNodeList h st.mbools mbv)
    (hme : RepColListPairList h st.mExcls mev) (hls : RepExclEdgeList h st.leSums lsv)
    (hmeOk : MExclsOk st.mExcls) (hlsOk : LeSumsOk st.leSums)
    (ob : ObsFn W "StarkVerifier::process_pair"
      [av, bv, zvv, vbv, zwv, djv, zav, exv, tgv, mbv, mev, lsv] h r h' cs) :
    Heap.Extends h h' ∧
      let out := processPair a b st
      ∃ zv2 vb2 zw2 dj2 za2 ex2 tg2 mb2 me2 ls2,
        r = .tuple [zv2, vb2, zw2, dj2, za2, ex2, tg2, mb2, me2, ls2] ∧
        RepNatList h' out.zvars zv2 ∧ RepNatList h' out.vbool vb2 ∧
        RepFieldPairList h' out.zwo zw2 ∧ RepFieldPairList h' out.disj dj2 ∧
        RepZwoAffList h' out.zaffs za2 ∧ RepExclEdgeList h' out.excls ex2 ∧
        RepTagEqList h' out.tags tg2 ∧ RepAffNodeList h' out.mbools mb2 ∧
        RepColListPairList h' out.mExcls me2 ∧ RepExclEdgeList h' out.leSums ls2 ∧
        MExclsOk out.mExcls ∧ LeSumsOk out.leSums := by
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
        zvv vbv zwv djv zav exv tgv mbv mev lsv m0 v1 m1 cs1 →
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
      zaffs := st.zaffs, excls := st.excls, tags := st.tags
      mbools := st.mbools, mExcls := st.mExcls, leSums := st.leSums }
  obtain ⟨ext2, vb1, zw1, dj1, za1, ex1, tg1, mb1, me1, ls1, et1,
      hvb1, hzw1, hdj1, hza1, hex1, htg1, hmb1, hme1, hls1, hme1Ok, hls1Ok⟩ :=
    process_pair_dir_refines (st := d0) hcb
      (repAffTermList_mono ext1 hta) htaLen (repAffTermList_mono ext1 htb) htbLen
      (repNatList_mono ext1 hvb) (repFieldPairList_mono ext1 hzw) (repFieldPairList_mono ext1 hdj)
      (repZwoAffList_mono ext1 hza) (repExclEdgeList_mono ext1 hex) (repTagEqList_mono ext1 htg)
      (repAffNodeList_mono ext1 hmb) (repColListPairList_mono ext1 hme) (repExclEdgeList_mono ext1 hls)
      hmeOk hlsOk ed1
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := tuple9 et1
  obtain ⟨ext3, vb2, zw2, dj2, za2, ex2, tg2, mb2, me2, ls2, et2,
      hvb2, hzw2, hdj2, hza2, hex2, htg2, hmb2, hme2, hls2, hme2Ok, hls2Ok⟩ :=
    process_pair_dir_refines hca
      (repAffTermList_mono (ext1.trans ext2) htb) htbLen (repAffTermList_mono (ext1.trans ext2) hta) htaLen
      hvb1 hzw1 hdj1 hza1 hex1 htg1 hmb1 hme1 hls1 hme1Ok hls1Ok ed2
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := tuple9 et2
  subst hr hh
  exact ⟨(ext1.trans ext2).trans ext3, _, _, _, _, _, _, _, _, _, _, rfl,
    repNatList_mono (ext2.trans ext3) hzv1, hvb2, hzw2, hdj2, hza2, hex2, htg2, hmb2, hme2, hls2,
    hme2Ok, hls2Ok⟩

theorem scan_zeros_facts_refines (zeros : NatList) : ∀ {nodes : SysNodeList} {nc : Nat}
    {affsRev : OptAffList} {st : ScanZerosState}
    {nv av zv zvv vbv zwv djv zav exv tgv mbv mev lsv lnv trv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)},
    nc < 2 ^ 16 → (optAffsL affsRev).length = nc →
    RepSysNodes h nodes nv → (∀ nd ∈ sysNodesL nodes, NodeDagOk nd) →
    RepOptAffList h affsRev av → RepNatList h zeros zv → (∀ z ∈ zeros.toL, z < 2 ^ 16) →
    RepNatList h st.zvars zvv → RepNatList h st.vbool vbv →
    RepFieldPairList h st.zwo zwv → RepFieldPairList h st.disj djv →
    RepZwoAffList h st.zaffs zav → RepExclEdgeList h st.excls exv →
    RepTagEqList h st.tags tgv → RepAffNodeList h st.mbools mbv →
    RepColListPairList h st.mExcls mev → RepExclEdgeList h st.leSums lsv →
    RepAffNodeList h st.lins lnv → RepTripleZeroList h st.triples trv →
    MExclsOk st.mExcls → LeSumsOk st.leSums →
    ObsFn W "StarkVerifier::scan_zeros_facts"
      [nv, natV nc, av, zv, zvv, vbv, zwv, djv, zav, exv, tgv, mbv, mev, lsv, lnv, trv] h r h' cs →
    Heap.Extends h h' ∧
      let out := scanZerosFacts nodes nc affsRev zeros st
      ∃ zv1 vb1 zw1 dj1 za1 ex1 tg1 mb1 me1 ls1 ln1 tr1,
        r = .tuple [zv1, vb1, zw1, dj1, za1, ex1, tg1, mb1, me1, ls1, ln1, tr1] ∧
        RepNatList h' out.zvars zv1 ∧ RepNatList h' out.vbool vb1 ∧
        RepFieldPairList h' out.zwo zw1 ∧ RepFieldPairList h' out.disj dj1 ∧
        RepZwoAffList h' out.zaffs za1 ∧ RepExclEdgeList h' out.excls ex1 ∧
        RepTagEqList h' out.tags tg1 ∧ RepAffNodeList h' out.mbools mb1 ∧
        RepColListPairList h' out.mExcls me1 ∧ RepExclEdgeList h' out.leSums ls1 ∧
        RepAffNodeList h' out.lins ln1 ∧ RepTripleZeroList h' out.triples tr1 ∧
        MExclsOk out.mExcls ∧ LeSumsOk out.leSums := by
  induction zeros with
  | nil =>
    intro nodes nc affsRev st nv av zv zvv vbv zwv djv zav exv tgv mbv mev lsv lnv trv r h h' cs
      _ _ _ _ _ hzs _ hzv hvb hzw hdj hza hex htg hmb hme hls hln htr hmeOk hlsOk ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::scan_zeros_facts».obs ob with
    | Nil =>
      rename_i _ hr hh _
      subst hr hh
      exact ⟨Heap.Extends.refl _, _, _, _, _, _, _, _, _, _, _, _, _, rfl,
        hzv, hvb, hzw, hdj, hza, hex, htg, hmb, hme, hls, hln, htr, hmeOk, hlsOk⟩
    | Cons_n0 => rename_i ld _ _ _; obtain ⟨_, _, he, -⟩ := natL_cons hzs ld; cases he
    | Cons_other_n1 => rename_i ld _ _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := natL_cons hzs ld; cases he
    | Cons_other_n2 => rename_i ld _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := natL_cons hzs ld; cases he
    | Cons_other_n3 => rename_i ld _ _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := natL_cons hzs ld; cases he
    | Cons_other_other => rename_i ld _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := natL_cons hzs ld; cases he
  | cons z0 rest0 ih =>
    intro nodes nc affsRev st nv av zv zvv vbv zwv djv zav exv tgv mbv mev lsv lnv trv r h h' cs
      hnc hlen hns hdag hav hzs hz16 hzv hvb hzw hdj hza hex htg hmb hme hls hln htr hmeOk hlsOk ob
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
        (repExclEdgeList_mono ext1 hex) (repTagEqList_mono ext1 htg) (repAffNodeList_mono ext1 hmb)
        (repColListPairList_mono ext1 hme) (repExclEdgeList_mono ext1 hls)
        (repAffNodeList_mono ext1 hln) (repTripleZeroList_mono ext1 htr) hmeOk hlsOk rec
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
            xr0 xok (.field 1) xfs (natV z0) xrest nv (natV nc) av zv zvv vbv zwv djv zav exv tgv mbv mev lsv lnv trv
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
            xr0 xok (.field 1) xfs (natV z0) xrest nv (natV nc) av zv zvv vbv zwv djv zav exv tgv mbv mev lsv lnv trv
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
        (repTagEqList_mono ext13 htg) (repAffNodeList_mono ext13 hmb)
        (repColListPairList_mono ext13 hme) (repExclEdgeList_mono ext13 hls)
        hln1 (repTripleZeroList_mono ext13 htr) hmeOk hlsOk rec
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
          zaffs := st.zaffs, excls := st.excls, tags := st.tags
          mbools := st.mbools, mExcls := st.mExcls, leSums := st.leSums }
      obtain ⟨ext2, zv1, vb1, zw1, dj1, za1, ex1, tg1, mb1, me1, ls1, etp,
          hzv1, hvb1, hzw1, hdj1, hza1, hex1, htg1, hmb1, hme1, hls1, hme1Ok, hls1Ok⟩ :=
        process_pair_refines (st := p0) hf0 hf1
          (repNatList_mono ext1 hzv) (repNatList_mono ext1 hvb)
          (repFieldPairList_mono ext1 hzw) (repFieldPairList_mono ext1 hdj)
          (repZwoAffList_mono ext1 hza) (repExclEdgeList_mono ext1 hex)
          (repTagEqList_mono ext1 htg) (repAffNodeList_mono ext1 hmb)
          (repColListPairList_mono ext1 hme) (repExclEdgeList_mono ext1 hls)
          hmeOk hlsOk epp
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := tuple10 etp
      have ext12 := ext1.trans ext2
      let p := processPair f0 f1 p0
      let st1 : ScanZerosState :=
        { zvars := p.zvars, vbool := p.vbool, zwo := p.zwo, disj := p.disj
          zaffs := p.zaffs, excls := p.excls, tags := p.tags
          mbools := p.mbools, mExcls := p.mExcls, leSums := p.leSums
          lins := st.lins, triples := st.triples }
      obtain ⟨ext3, res⟩ := ih (st := st1) hnc hlen (repSysNodes_mono ext12 hns) hdag
        (repOptAffList_mono ext12 hav) (repNatList_mono ext12 hrest) hzR
        hzv1 hvb1 hzw1 hdj1 hza1 hex1 htg1 hmb1 hme1 hls1
        (repAffNodeList_mono ext12 hln) (repTripleZeroList_mono ext12 htr) hme1Ok hls1Ok rec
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
        (repTagEqList_mono (ext1.trans (Heap.Extends.snoc _ _)) htg) (repAffNodeList_mono (ext1.trans (Heap.Extends.snoc _ _)) hmb)
        (repColListPairList_mono (ext1.trans (Heap.Extends.snoc _ _)) hme) (repExclEdgeList_mono (ext1.trans (Heap.Extends.snoc _ _)) hls)
        (repAffNodeList_mono (ext1.trans (Heap.Extends.snoc _ _)) hln)
        (repList_store_cons repTripleZero_mono ⟨_, _, _, rfl, hf0, hf1, hf2⟩ (repTripleZeroList_mono ext1 htr)) hmeOk hlsOk rec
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
        (repExclEdgeList_mono ext1 hex) (repTagEqList_mono ext1 htg) (repAffNodeList_mono ext1 hmb)
        (repColListPairList_mono ext1 hme) (repExclEdgeList_mono ext1 hls)
        (repAffNodeList_mono ext1 hln) (repTripleZeroList_mono ext1 htr) hmeOk hlsOk rec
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
    {sfv afv bfv zvv vbv zwv djv zav exv tgv mbv mev lsv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hsf : RepAffNode h sf sfv) (haf : RepAffNode h af afv) (hbf : RepAffNode h bf bfv)
    (hzv : RepNatList h st.zvars zvv) (hvb : RepNatList h st.vbool vbv)
    (hzw : RepFieldPairList h st.zwo zwv) (hdj : RepFieldPairList h st.disj djv)
    (hza : RepZwoAffList h st.zaffs zav) (hex : RepExclEdgeList h st.excls exv)
    (htg : RepTagEqList h st.tags tgv) (hmb : RepAffNodeList h st.mbools mbv)
    (hme : RepColListPairList h st.mExcls mev) (hls : RepExclEdgeList h st.leSums lsv)
    (hmeOk : MExclsOk st.mExcls) (hlsOk : LeSumsOk st.leSums)
    (ob : ObsFn W "StarkVerifier::try_lift_triple_perm"
      [sfv, afv, bfv, zvv, vbv, zwv, djv, zav, exv, tgv, mbv, mev, lsv] h r h' cs) :
    Heap.Extends h h' ∧
      let out := tryLiftTriplePerm sf af bf st
      ∃ zv1 vb1 zw1 dj1 za1 ex1 tg1 mb1 me1 ls1,
        r = .tuple [zv1, vb1, zw1, dj1, za1, ex1, tg1, mb1, me1, ls1] ∧
        RepNatList h' out.zvars zv1 ∧ RepNatList h' out.vbool vb1 ∧
        RepFieldPairList h' out.zwo zw1 ∧ RepFieldPairList h' out.disj dj1 ∧
        RepZwoAffList h' out.zaffs za1 ∧ RepExclEdgeList h' out.excls ex1 ∧
        RepTagEqList h' out.tags tg1 ∧ RepAffNodeList h' out.mbools mb1 ∧
        RepColListPairList h' out.mExcls me1 ∧ RepExclEdgeList h' out.leSums ls1 ∧
        MExclsOk out.mExcls ∧ LeSumsOk out.leSums := by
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
    obtain ⟨ext, res⟩ := process_pair_refines haf hbf hzv hvb hzw hdj hza hex htg hmb hme hls hmeOk hlsOk epp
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
    exact ⟨Heap.Extends.refl _, _, _, _, _, _, _, _, _, _, _, rfl,
      by simp only [tryLiftTriplePerm, sv, hnot, Bool.false_eq_true, ↓reduceIte]; exact hzv,
      by simp only [tryLiftTriplePerm, sv, hnot, Bool.false_eq_true, ↓reduceIte]; exact hvb,
      by simp only [tryLiftTriplePerm, sv, hnot, Bool.false_eq_true, ↓reduceIte]; exact hzw,
      by simp only [tryLiftTriplePerm, sv, hnot, Bool.false_eq_true, ↓reduceIte]; exact hdj,
      by simp only [tryLiftTriplePerm, sv, hnot, Bool.false_eq_true, ↓reduceIte]; exact hza,
      by simp only [tryLiftTriplePerm, sv, hnot, Bool.false_eq_true, ↓reduceIte]; exact hex,
      by simp only [tryLiftTriplePerm, sv, hnot, Bool.false_eq_true, ↓reduceIte]; exact htg,
      by simp only [tryLiftTriplePerm, sv, hnot, Bool.false_eq_true, ↓reduceIte]; exact hmb,
      by simp only [tryLiftTriplePerm, sv, hnot, Bool.false_eq_true, ↓reduceIte]; exact hme,
      by simp only [tryLiftTriplePerm, sv, hnot, Bool.false_eq_true, ↓reduceIte]; exact hls,
      by simp only [tryLiftTriplePerm, sv, hnot, Bool.false_eq_true, ↓reduceIte]; exact hmeOk,
      by simp only [tryLiftTriplePerm, sv, hnot, Bool.false_eq_true, ↓reduceIte]; exact hlsOk⟩

theorem lift_triples_refines (triples : TripleZeroList) : ∀ {st : PairState}
    {trv zvv vbv zwv djv zav exv tgv mbv mev lsv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)},
    RepTripleZeroList h triples trv →
    RepNatList h st.zvars zvv → RepNatList h st.vbool vbv →
    RepFieldPairList h st.zwo zwv → RepFieldPairList h st.disj djv →
    RepZwoAffList h st.zaffs zav → RepExclEdgeList h st.excls exv →
    RepTagEqList h st.tags tgv → RepAffNodeList h st.mbools mbv →
    RepColListPairList h st.mExcls mev → RepExclEdgeList h st.leSums lsv →
    MExclsOk st.mExcls → LeSumsOk st.leSums →
    ObsFn W "StarkVerifier::lift_triples"
      [trv, zvv, vbv, zwv, djv, zav, exv, tgv, mbv, mev, lsv] h r h' cs →
    Heap.Extends h h' ∧
      let out := liftTriples triples st
      ∃ zv1 vb1 zw1 dj1 za1 ex1 tg1 mb1 me1 ls1,
        r = .tuple [zv1, vb1, zw1, dj1, za1, ex1, tg1, mb1, me1, ls1] ∧
        RepNatList h' out.zvars zv1 ∧ RepNatList h' out.vbool vb1 ∧
        RepFieldPairList h' out.zwo zw1 ∧ RepFieldPairList h' out.disj dj1 ∧
        RepZwoAffList h' out.zaffs za1 ∧ RepExclEdgeList h' out.excls ex1 ∧
        RepTagEqList h' out.tags tg1 ∧ RepAffNodeList h' out.mbools mb1 ∧
        RepColListPairList h' out.mExcls me1 ∧ RepExclEdgeList h' out.leSums ls1 ∧
        MExclsOk out.mExcls ∧ LeSumsOk out.leSums := by
  induction triples with
  | nil =>
    intro st trv zvv vbv zwv djv zav exv tgv mbv mev lsv r h h' cs
      htr hzv hvb hzw hdj hza hex htg hmb hme hls hmeOk hlsOk ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::lift_triples».obs ob with
    | Nil =>
      rename_i _ hr hh _; subst hr hh
      exact ⟨Heap.Extends.refl _, _, _, _, _, _, _, _, _, _, _, rfl,
        hzv, hvb, hzw, hdj, hza, hex, htg, hmb, hme, hls, hmeOk, hlsOk⟩
    | Cons => rename_i ld _ _ _ _ _; obtain ⟨_, _, he, -⟩ := tripleZeroL_cons htr ld; cases he
  | cons tr rest ih =>
    intro st trv zvv vbv zwv djv zav exv tgv mbv mev lsv r h h' cs
      htr hzv hvb hzw hdj hza hex htg hmb hme hls hmeOk hlsOk ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::lift_triples».obs ob with
    | Nil => rename_i ld _ _ _; cases tripleZeroL_nil htr ld
    | Cons =>
      rename_i ld ep1 ep2 ep3 rec _
      obtain ⟨tr', rest', he, ⟨v0, v1, v2, htv, hf0, hf1, hf2⟩, hrest⟩ := tripleZeroL_cons htr ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at htv
      obtain ⟨rfl, rfl, rfl⟩ := htv
      obtain ⟨ext1, zv1, vb1, zw1, dj1, za1, ex1, tg1, mb1, me1, ls1, et1,
          hzv1, hvb1, hzw1, hdj1, hza1, hex1, htg1, hmb1, hme1, hls1, hme1Ok, hls1Ok⟩ :=
        try_lift_triple_perm_refines hf0 hf1 hf2 hzv hvb hzw hdj hza hex htg hmb hme hls hmeOk hlsOk ep1
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := tuple10 et1
      obtain ⟨ext2, zv2, vb2, zw2, dj2, za2, ex2, tg2, mb2, me2, ls2, et2,
          hzv2, hvb2, hzw2, hdj2, hza2, hex2, htg2, hmb2, hme2, hls2, hme2Ok, hls2Ok⟩ :=
        try_lift_triple_perm_refines (repAffNode_mono ext1 hf1) (repAffNode_mono ext1 hf0)
          (repAffNode_mono ext1 hf2) hzv1 hvb1 hzw1 hdj1 hza1 hex1 htg1 hmb1 hme1 hls1 hme1Ok hls1Ok ep2
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := tuple10 et2
      have ext12 := ext1.trans ext2
      obtain ⟨ext3, zv3, vb3, zw3, dj3, za3, ex3, tg3, mb3, me3, ls3, et3,
          hzv3, hvb3, hzw3, hdj3, hza3, hex3, htg3, hmb3, hme3, hls3, hme3Ok, hls3Ok⟩ :=
        try_lift_triple_perm_refines (repAffNode_mono ext12 hf2) (repAffNode_mono ext12 hf0)
          (repAffNode_mono ext12 hf1) hzv2 hvb2 hzw2 hdj2 hza2 hex2 htg2 hmb2 hme2 hls2 hme2Ok hls2Ok ep3
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := tuple10 et3
      have ext13 := ext12.trans ext3
      obtain ⟨ext4, res⟩ := ih (repTripleZeroList_mono ext13 hrest)
        hzv3 hvb3 hzw3 hdj3 hza3 hex3 htg3 hmb3 hme3 hls3 hme3Ok hls3Ok rec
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

/-! ## Multi-var boolean and sum-dominance lifting (`lift_zaffs_zwo` .. `lift_le_sums`) -/

theorem lift_zaffs_zwo_refines (zaffs : ZwoAffList) : ∀ {vbool : NatList} {zwo : FieldPairList}
    {zav vbv zwv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepZwoAffList h zaffs zav → RepNatList h vbool vbv → RepFieldPairList h zwo zwv →
    ObsFn W "StarkVerifier::lift_zaffs_zwo" [zav, vbv, zwv] h r h' cs →
    Heap.Extends h h' ∧ RepFieldPairList h' (liftZaffsZwo zaffs vbool zwo) r := by
  induction zaffs with
  | nil =>
    intro vbool zwo zav vbv zwv r h h' cs hza _ hzw ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::lift_zaffs_zwo».obs ob with
    | Nil => rename_i _ hr hh _; subst hr hh; exact ⟨Heap.Extends.refl _, hzw⟩
    | Cons => rename_i ld _ _ _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := zwoAffL_cons hza ld; cases he
  | cons za rest ih =>
    intro vbool zwo zav vbv zwv r h h' cs hza hvb hzw ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::lift_zaffs_zwo».obs ob with
    | Nil => rename_i ld _ _ _; cases zwoAffL_nil hza ld
    | Cons =>
      rename_i ld euc eall hm1 elen ele hm2 seg rec _
      obtain ⟨za', rest', he, ⟨tv, hzav, hsC, -, hts, htsLen⟩, hrest⟩ := zwoAffL_cons hza ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hzav
      obtain ⟨rfl, rfl, rfl⟩ := hzav
      obtain ⟨ext1, cv, etU, hcv⟩ := aff_uniform_cols_refines hts euc
      obtain ⟨rfl, rfl⟩ := tuple2 etU
      set uc := affUniformCols za.c za.ts
      obtain ⟨rfl, rfl⟩ := all_in_list_refines uc.cols hcv (repNatList_mono ext1 hvb) eall
      obtain rfl := byte_mul_natV hm1
      obtain ⟨rfl, rfl⟩ := list_length_field_refines hcv elen
      have hlen128 : natListLen uc.cols ≤ 128 := (affUniformCols_cols_len_le za.c za.ts).trans htsLen
      obtain ⟨rfl, rfl⟩ := field_le_128_refines (canon_of_lt (by omega)) ele
      obtain rfl := byte_mul_natV hm2
      have hleA : uc.ok * allInList uc.cols vbool ≤ 1 :=
        bit_mul_le_one (affUniformCols_ok_le _ _) (allInList_le_one _ _)
      have hleB : uc.ok * allInList uc.cols vbool * fieldLe128 (natListLen uc.cols) ≤ 1 :=
        bit_mul_le_one hleA (fieldLe128_le_one _)
      have hS1 : ∀ {xcv xtv xrest m0 v1 m1 cs1},
          MultiStarkSource.Aggregate.Obs.«StarkVerifier::lift_zaffs_zwo».Seg_pabdfgqo
            (natV (uc.ok * allInList uc.cols vbool * fieldLe128 (natListLen uc.cols)))
            (natV uc.ok) xcv (natV za.sCol) (natV za.c) xtv
            (.construct "StarkVerifier::ZwoAff" "Mk" [natV za.sCol, natV za.c, xtv])
            xrest zav vbv zwv m0 v1 m1 cs1 →
          RepNatList m0 uc.cols xcv → RepFieldPairList m0 zwo zwv →
          Heap.Extends m0 m1 ∧ RepFieldPairList m1
            (if uc.ok == 1 && allInList uc.cols vbool == 1 && fieldLe128 (natListLen uc.cols) == 1
             then addZwoList za.sCol uc.cols zwo else zwo) v1 := by
        intro xcv xtv xrest m0 v1 m1 cs1 sg hcv0 hzw0
        cases sg with
        | n1 =>
          rename_i h1 eazl _
          have hm1' := (bit_eq1 hleB).mp h1
          obtain ⟨h12, h3⟩ := bit_mul_eq_one hleA hm1'
          obtain ⟨h1', h2⟩ := bit_mul_eq_one (affUniformCols_ok_le _ _) h12
          obtain ⟨ext, hz⟩ := add_zwo_list_refines uc.cols hsC hcv0 hzw0 eazl
          exact ⟨ext, by simpa [uc, h1', h2, h3] using hz⟩
        | other =>
          rename_i hne hr' hh' _
          have hnot : (uc.ok == 1 && allInList uc.cols vbool == 1 &&
              fieldLe128 (natListLen uc.cols) == 1) = false := by
            cases hc : (uc.ok == 1 && allInList uc.cols vbool == 1 &&
                fieldLe128 (natListLen uc.cols) == 1)
            · rfl
            · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at hc
              apply hne; rw [hc.1.1, hc.1.2, hc.2]; rfl
          subst hr' hh'
          exact ⟨Heap.Extends.refl _, by simp only [hnot, Bool.false_eq_true, ↓reduceIte]; exact hzw0⟩
      obtain ⟨ext2, hzw1⟩ := hS1 seg hcv (repFieldPairList_mono ext1 hzw)
      obtain ⟨ext3, hres⟩ := ih (repZwoAffList_mono (ext1.trans ext2) hrest)
        (repNatList_mono (ext1.trans ext2) hvb) hzw1 rec
      exact ⟨(ext1.trans ext2).trans ext3, hres⟩

theorem lift_mbools_cliques_refines (mbools : AffNodeList) : ∀ {vbool : NatList}
    {disj : FieldPairList} {unifMbools : ColListList}
    {mbv vbv djv umv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepAffNodeList h mbools mbv → RepNatList h vbool vbv →
    RepFieldPairList h disj djv → RepColListList h unifMbools umv →
    ObsFn W "StarkVerifier::lift_mbools_cliques" [mbv, vbv, djv, umv] h r h' cs →
    Heap.Extends h h' ∧
      let out := liftMboolsCliques mbools vbool disj unifMbools
      ∃ dj1 um1, r = .tuple [dj1, um1] ∧
        RepFieldPairList h' out.disj dj1 ∧ RepColListList h' out.unifMbools um1 := by
  induction mbools with
  | nil =>
    intro vbool disj unifMbools mbv vbv djv umv r h h' cs hmb _ hdj hum ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::lift_mbools_cliques».obs ob with
    | Nil => rename_i _ hr hh _; subst hr hh; exact ⟨Heap.Extends.refl _, _, _, rfl, hdj, hum⟩
    | Cons => rename_i ld _ _ _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := affNodeL_cons hmb ld; cases he
  | cons mb rest ih =>
    intro vbool disj unifMbools mbv vbv djv umv r h h' cs hmb hvb hdj hum ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::lift_mbools_cliques».obs ob with
    | Nil => rename_i ld _ _ _; cases affNodeL_nil hmb ld
    | Cons =>
      rename_i ld euv eall hm1 elen ele hm2 seg rec _
      obtain ⟨mb', rest', he, ⟨tv, hmbv, -, hts, htsLen⟩, hrest⟩ := affNodeL_cons hmb ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmbv
      obtain ⟨rfl, rfl⟩ := hmbv
      rw [show (Value.field 1 : SourceValue F) = natV 1 by rfl] at euv
      obtain ⟨ext1, cv, etU, hcv⟩ := aff_uniform_vars_refines mb.ts hts euv
      obtain ⟨rfl, rfl⟩ := tuple2 etU
      set u := affUniformVars mb.ts 1
      obtain ⟨rfl, rfl⟩ := all_in_list_refines u.cols hcv (repNatList_mono ext1 hvb) eall
      obtain rfl := byte_mul_natV hm1
      obtain ⟨rfl, rfl⟩ := list_length_field_refines hcv elen
      have hlen128 : natListLen u.cols ≤ 128 := (affUniformVars_cols_len_le mb.ts 1).trans htsLen
      obtain ⟨rfl, rfl⟩ := field_le_128_refines (canon_of_lt (by omega)) ele
      obtain rfl := byte_mul_natV hm2
      have hleA : u.ok * allInList u.cols vbool ≤ 1 :=
        bit_mul_le_one (affUniformVars_ok_le _ _) (allInList_le_one _ _)
      have hleB : u.ok * allInList u.cols vbool * fieldLe128 (natListLen u.cols) ≤ 1 :=
        bit_mul_le_one hleA (fieldLe128_le_one _)
      have hS1 : ∀ {xcv xtv xrest m0 v1 v2 m1 cs1},
          MultiStarkSource.Aggregate.Obs.«StarkVerifier::lift_mbools_cliques».Seg_uwdcfbhk
            (natV (u.ok * allInList u.cols vbool * fieldLe128 (natListLen u.cols)))
            (natV u.ok) xcv (natV mb.c) xtv
            (.construct "StarkVerifier::AffNode" "Mk" [natV mb.c, xtv])
            xrest mbv vbv djv umv m0 (.tuple [v1, v2]) m1 cs1 →
          RepNatList m0 u.cols xcv → RepFieldPairList m0 disj djv → RepColListList m0 unifMbools umv →
          Heap.Extends m0 m1 ∧
            RepFieldPairList m1
              (if u.ok == 1 && allInList u.cols vbool == 1 && fieldLe128 (natListLen u.cols) == 1
               then addCliquePairs u.cols disj else disj) v1 ∧
            RepColListList m1
              (if u.ok == 1 && allInList u.cols vbool == 1 && fieldLe128 (natListLen u.cols) == 1
               then .cons { cols := u.cols } unifMbools else unifMbools) v2 := by
        intro xcv xtv xrest m0 v1 v2 m1 cs1 sg hcv0 hdj0 hum0
        cases sg with
        | n1 =>
          rename_i h1 hr' ecp hmC hh' _
          have hm1' := (bit_eq1 hleB).mp h1
          obtain ⟨h12, h3⟩ := bit_mul_eq_one hleA hm1'
          obtain ⟨h1', h2⟩ := bit_mul_eq_one (affUniformVars_ok_le _ _) h12
          obtain ⟨ext, hd⟩ := add_clique_pairs_refines u.cols hcv0 hdj0 ecp
          obtain ⟨rfl, rfl⟩ := tuple2 hr'; subst hmC hh'
          refine ⟨ext.trans (Heap.Extends.snoc _ _), ?_, ?_⟩
          · simp only [u, h1', h2, h3, beq_self_eq_true, Bool.and_self, ↓reduceIte]
            exact repFieldPairList_mono (Heap.Extends.snoc _ _) hd
          · simp only [u, h1', h2, h3, beq_self_eq_true, Bool.and_self, ↓reduceIte]
            exact repList_store_cons repColList_mono (x := { cols := u.cols })
              ⟨xcv, rfl, repNatList_mono ext hcv0⟩ (repColListList_mono ext hum0)
        | other =>
          rename_i hne hr' hh' _
          have hnot : (u.ok == 1 && allInList u.cols vbool == 1 &&
              fieldLe128 (natListLen u.cols) == 1) = false := by
            cases hc : (u.ok == 1 && allInList u.cols vbool == 1 &&
                fieldLe128 (natListLen u.cols) == 1)
            · rfl
            · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at hc
              apply hne; rw [hc.1.1, hc.1.2, hc.2]; rfl
          obtain ⟨rfl, rfl⟩ := tuple2 hr'; subst hh'
          exact ⟨Heap.Extends.refl _,
            by simp only [hnot, Bool.false_eq_true, ↓reduceIte]; exact hdj0,
            by simp only [hnot, Bool.false_eq_true, ↓reduceIte]; exact hum0⟩
      obtain ⟨ext2, hdj1, hum1⟩ := hS1 seg hcv (repFieldPairList_mono ext1 hdj) (repColListList_mono ext1 hum)
      obtain ⟨ext3, res⟩ := ih (repAffNodeList_mono (ext1.trans ext2) hrest)
        (repNatList_mono (ext1.trans ext2) hvb) hdj1 hum1 rec
      refine ⟨(ext1.trans ext2).trans ext3, ?_⟩
      by_cases hcond : (u.ok == 1 && allInList u.cols vbool == 1 && fieldLe128 (natListLen u.cols) == 1) = true
      · simpa [liftMboolsCliques, u, hcond] using res
      · have hcf : (u.ok == 1 && allInList u.cols vbool == 1 && fieldLe128 (natListLen u.cols) == 1) = false := by
          cases h : (u.ok == 1 && allInList u.cols vbool == 1 && fieldLe128 (natListLen u.cols) == 1) <;> simp_all
        simpa [liftMboolsCliques, u, hcf] using res

theorem colsEq_le_one (a : NatList) : ∀ b : NatList, colsEq a b ≤ 1 := by
  induction a with
  | nil => intro b; cases b <;> simp [colsEq]
  | cons _ _ ih =>
    intro b; cases b with
    | nil => simp [colsEq]
    | cons _ _ => unfold colsEq; split <;> [exact ih _; omega]

theorem cols_eq_refines (a : NatList) : ∀ {b : NatList} {av bv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)},
    RepNatList h a av → RepNatList h b bv →
    ObsFn W "StarkVerifier::cols_eq" [av, bv] h r h' cs →
    h' = h ∧ r = natV (colsEq a b) := by
  induction a with
  | nil =>
    intro b av bv r h h' cs ha hb ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::cols_eq».obs ob with
    | Nil_Nil =>
      rename_i _ ldB hr hh _
      obtain rfl := natL_nil hb ldB
      exact ⟨hh, by rw [hr]; rfl⟩
    | Nil_other =>
      rename_i _ ldB hne hr hh _
      obtain ⟨y, rb, rfl⟩ := natL_ne_nil hb ldB hne
      exact ⟨hh, by rw [hr]; rfl⟩
    | Cons_Cons_n1 => rename_i ld _ _ _ _ _; obtain ⟨_, _, he, -⟩ := natL_cons ha ld; cases he
    | Cons_Cons_other => rename_i ld _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := natL_cons ha ld; cases he
    | Cons_other => rename_i ld _ _ _ _ _; obtain ⟨_, _, he, -⟩ := natL_cons ha ld; cases he
  | cons x ra ih =>
    intro b av bv r h h' cs ha hb ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::cols_eq».obs ob with
    | Nil_Nil => rename_i ld _ _ _ _; cases natL_nil ha ld
    | Nil_other => rename_i ld _ _ _ _ _; cases natL_nil ha ld
    | Cons_other =>
      rename_i ldA ldB hne hr hh _
      obtain ⟨_, _, he, -⟩ := natL_cons ha ldA; cases he
      obtain rfl := natL_not_cons hb ldB hne
      exact ⟨hh, by rw [hr]; rfl⟩
    | Cons_Cons_n1 =>
      rename_i ldA ldB hsub ez rec _
      obtain ⟨x', ra', he, rfl, hxc, hra⟩ := natL_cons ha ldA; cases he
      obtain ⟨y, rb, rfl, rfl, hyc, hrb⟩ := natL_cons hb ldB
      rw [natV_glSub] at hsub; cases hsub
      obtain ⟨rfl, he1⟩ := fields_is_zero_natV ez; rw [glIsZero_sub_eq_glEq] at he1
      have hxy : x = y := (glEq_canon_iff hxc hyc).mp ((bit_eq1 (glEq_le_one _ _)).mp he1.symm)
      obtain ⟨hh, hr⟩ := ih hra hrb rec
      exact ⟨hh, by simpa [colsEq, hxy] using hr⟩
    | Cons_Cons_other =>
      rename_i ldA ldB hsub ez hne hr hh _
      obtain ⟨x', ra', he, rfl, hxc, -⟩ := natL_cons ha ldA; cases he
      obtain ⟨y, rb, rfl, rfl, hyc, -⟩ := natL_cons hb ldB
      rw [natV_glSub] at hsub; cases hsub
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez; rw [glIsZero_sub_eq_glEq] at hne
      have hxy : x ≠ y := fun e => hne (by rw [(glEq_canon_iff hxc hyc).mpr e]; rfl)
      exact ⟨hh, by rw [hr]; simp [colsEq, hxy, natV]⟩

theorem colsInList_le_one (xs : ColListList) (target : NatList) : colsInList xs target ≤ 1 := by
  induction xs with
  | nil => simp [colsInList]
  | cons _ _ ih => unfold colsInList; split <;> [omega; exact ih]

theorem cols_in_list_refines (xs : ColListList) : ∀ {target : NatList}
    {xv tv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepColListList h xs xv → RepNatList h target tv →
    ObsFn W "StarkVerifier::cols_in_list" [xv, tv] h r h' cs →
    h' = h ∧ r = natV (colsInList xs target) := by
  induction xs with
  | nil =>
    intro target xv tv r h h' cs hxs _ ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::cols_in_list».obs ob with
    | Nil => rename_i _ hr hh _; exact ⟨hh, by rw [hr]; rfl⟩
    | Cons_n1 => rename_i ld _ _ _ _; obtain ⟨_, _, he, -⟩ := colListL_cons hxs ld; cases he
    | Cons_other => rename_i ld _ _ _ _; obtain ⟨_, _, he, -⟩ := colListL_cons hxs ld; cases he
  | cons cl rest ih =>
    intro target xv tv r h h' cs hxs ht ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::cols_in_list».obs ob with
    | Nil => rename_i ld _ _ _; cases colListL_nil hxs ld
    | Cons_n1 =>
      rename_i ld eeq hr hh _
      obtain ⟨cl', rest', he, ⟨cv, hclv, hcv⟩, -⟩ := colListL_cons hxs ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hclv
      obtain rfl := hclv
      obtain ⟨rfl, he1⟩ := cols_eq_refines cl.cols hcv ht eeq
      have h1 : colsEq cl.cols target = 1 := (bit_eq1 (colsEq_le_one _ _)).mp he1.symm
      exact ⟨hh, by rw [hr]; simp [colsInList, h1, natV]⟩
    | Cons_other =>
      rename_i ld eeq hne rec _
      obtain ⟨cl', rest', he, ⟨cv, hclv, hcv⟩, hrest⟩ := colListL_cons hxs ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hclv
      obtain rfl := hclv
      obtain ⟨rfl, rfl⟩ := cols_eq_refines cl.cols hcv ht eeq
      have hne1 : colsEq cl.cols target ≠ 1 := (bit_ne1 (colsEq_le_one _ _)).mp hne
      obtain ⟨hh, hr⟩ := ih hrest ht rec
      exact ⟨hh, by simpa [colsInList, hne1] using hr⟩

theorem add_cross_pairs_refines (as_ : NatList) : ∀ {bs : NatList} {disj : FieldPairList}
    {av bv djv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepNatList h as_ av → RepNatList h bs bv → RepFieldPairList h disj djv →
    ObsFn W "StarkVerifier::add_cross_pairs" [av, bv, djv] h r h' cs →
    Heap.Extends h h' ∧ RepFieldPairList h' (addCrossPairs as_ bs disj) r := by
  induction as_ with
  | nil =>
    intro bs disj av bv djv r h h' cs has _ hdj ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::add_cross_pairs».obs ob with
    | Nil => rename_i _ hr hh _; subst hr hh; exact ⟨Heap.Extends.refl _, hdj⟩
    | Cons => rename_i ld _ _ _; obtain ⟨_, _, he, -⟩ := natL_cons has ld; cases he
  | cons a rest ih =>
    intro bs disj av bv djv r h h' cs has hbs hdj ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::add_cross_pairs».obs ob with
    | Nil => rename_i ld _ _ _; cases natL_nil has ld
    | Cons =>
      rename_i ld epw rec _
      obtain ⟨a', rest', he, rfl, hac, hrest⟩ := natL_cons has ld; cases he
      obtain ⟨ext1, hdj1⟩ := add_pairs_with_refines bs hac hbs hdj epw
      obtain ⟨ext2, hres⟩ := ih (repNatList_mono ext1 hrest) (repNatList_mono ext1 hbs) hdj1 rec
      exact ⟨ext1.trans ext2, hres⟩

theorem lift_m_excls_refines (mExcls : ColListPairList) : ∀ {unifMbools : ColListList}
    {vbool : NatList} {disj : FieldPairList}
    {mev umv vbv djv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepColListPairList h mExcls mev → MExclsOk mExcls →
    RepColListList h unifMbools umv → RepNatList h vbool vbv → RepFieldPairList h disj djv →
    ObsFn W "StarkVerifier::lift_m_excls" [mev, umv, vbv, djv] h r h' cs →
    Heap.Extends h h' ∧ RepFieldPairList h' (liftMExcls mExcls unifMbools vbool disj) r := by
  induction mExcls with
  | nil =>
    intro unifMbools vbool disj mev umv vbv djv r h h' cs hme _ _ _ hdj ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::lift_m_excls».obs ob with
    | Nil => rename_i _ hr hh _; subst hr hh; exact ⟨Heap.Extends.refl _, hdj⟩
    | Cons => rename_i ld _ _ _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := colListPairL_cons hme ld; cases he
  | cons me rest ih =>
    intro unifMbools vbool disj mev umv vbv djv r h h' cs hme hmeOk hum hvb hdj ob
    have hmeLen : natListLen me.rcols ≤ 128 := hmeOk me (by simp [colListPairsL])
    have hrestOk : MExclsOk rest := fun cp hm => hmeOk cp (by simp [colListPairsL, hm])
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::lift_m_excls».obs ob with
    | Nil => rename_i ld _ _ _; cases colListPairL_nil hme ld
    | Cons =>
      rename_i ld ecin eall hm1 elen ele hm2 seg rec _
      obtain ⟨me', rest', he, ⟨acv, rcv, hmev, hac, hrc⟩, hrest⟩ := colListPairL_cons hme ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hmev
      obtain ⟨rfl, rfl⟩ := hmev
      obtain ⟨rfl, rfl⟩ := cols_in_list_refines unifMbools hum hac ecin
      obtain ⟨rfl, rfl⟩ := all_in_list_refines me.rcols hrc hvb eall
      obtain rfl := byte_mul_natV hm1
      obtain ⟨rfl, rfl⟩ := list_length_field_refines hrc elen
      obtain ⟨rfl, rfl⟩ := field_le_128_refines (canon_of_lt (by omega)) ele
      obtain rfl := byte_mul_natV hm2
      have hleA : colsInList unifMbools me.acols * allInList me.rcols vbool ≤ 1 :=
        bit_mul_le_one (colsInList_le_one _ _) (allInList_le_one _ _)
      have hleB : colsInList unifMbools me.acols * allInList me.rcols vbool * fieldLe128 (natListLen me.rcols) ≤ 1 :=
        bit_mul_le_one hleA (fieldLe128_le_one _)
      have hS1 : ∀ {xacv xrcv xrest m0 v1 m1 cs1},
          MultiStarkSource.Aggregate.Obs.«StarkVerifier::lift_m_excls».Seg_howdokhf
            (natV (colsInList unifMbools me.acols * allInList me.rcols vbool * fieldLe128 (natListLen me.rcols)))
            xacv xrcv (.construct "StarkVerifier::ColListPair" "Mk" [xacv, xrcv])
            xrest mev umv vbv djv m0 v1 m1 cs1 →
          RepNatList m0 me.acols xacv → RepNatList m0 me.rcols xrcv → RepFieldPairList m0 disj djv →
          Heap.Extends m0 m1 ∧ RepFieldPairList m1
            (if colsInList unifMbools me.acols == 1 && allInList me.rcols vbool == 1 &&
                fieldLe128 (natListLen me.rcols) == 1
             then addCrossPairs me.acols me.rcols disj else disj) v1 := by
        intro xacv xrcv xrest m0 v1 m1 cs1 sg hac0 hrc0 hdj0
        cases sg with
        | n1 =>
          rename_i h1 ecp _
          have hm1' := (bit_eq1 hleB).mp h1
          obtain ⟨h12, h3⟩ := bit_mul_eq_one hleA hm1'
          obtain ⟨h1', h2⟩ := bit_mul_eq_one (colsInList_le_one _ _) h12
          obtain ⟨ext, hd⟩ := add_cross_pairs_refines me.acols hac0 hrc0 hdj0 ecp
          exact ⟨ext, by simpa [h1', h2, h3] using hd⟩
        | other =>
          rename_i hne hr' hh' _
          have hnot : (colsInList unifMbools me.acols == 1 && allInList me.rcols vbool == 1 &&
              fieldLe128 (natListLen me.rcols) == 1) = false := by
            cases hc : (colsInList unifMbools me.acols == 1 && allInList me.rcols vbool == 1 &&
                fieldLe128 (natListLen me.rcols) == 1)
            · rfl
            · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at hc
              apply hne; rw [hc.1.1, hc.1.2, hc.2]; rfl
          subst hr' hh'
          exact ⟨Heap.Extends.refl _, by simp only [hnot, Bool.false_eq_true, ↓reduceIte]; exact hdj0⟩
      obtain ⟨ext1, hdj1⟩ := hS1 seg hac hrc hdj
      obtain ⟨ext2, hres⟩ := ih (repColListPairList_mono ext1 hrest) hrestOk
        (repColListList_mono ext1 hum) (repNatList_mono ext1 hvb) hdj1 rec
      exact ⟨ext1.trans ext2, hres⟩

private theorem collect_ancestors_refines_bf (zwo : FieldPairList) : ∀ {vbool acc : NatList} {col : Nat}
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

private theorem ancDisjOne_le_one_bf (a : Nat) (bs : NatList) (disj : FieldPairList) :
    ancDisjOne a bs disj ≤ 1 := by
  induction bs with
  | nil => simp [ancDisjOne]
  | cons _ _ ih => unfold ancDisjOne; split <;> [omega; exact ih]

private theorem anc_disj_one_refines_bf (bs : NatList) : ∀ {a : Nat} {disj : FieldPairList}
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

private theorem ancDisjLists_le_one_bf (as_ bs : NatList) (disj : FieldPairList) :
    ancDisjLists as_ bs disj ≤ 1 := by
  induction as_ with
  | nil => simp [ancDisjLists]
  | cons _ _ ih => unfold ancDisjLists; split <;> [omega; exact ih]

private theorem anc_disj_lists_refines_bf (as_ : NatList) : ∀ {bs : NatList} {disj : FieldPairList}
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
      obtain ⟨rfl, he1⟩ := anc_disj_one_refines_bf bs hac hbs hdj eone
      have h1 : ancDisjOne a bs disj = 1 := (bit_eq1 (ancDisjOne_le_one_bf _ _ _)).mp he1.symm
      exact ⟨hh, by rw [hr]; simp [ancDisjLists, h1, natV]⟩
    | Cons_other =>
      rename_i ld eone hne rec _
      obtain ⟨a', rest', he, rfl, hac, hrest⟩ := natL_cons has ld; cases he
      obtain ⟨rfl, rfl⟩ := anc_disj_one_refines_bf bs hac hbs hdj eone
      have hne1 : ancDisjOne a bs disj ≠ 1 := (bit_ne1 (ancDisjOne_le_one_bf _ _ _)).mp hne
      obtain ⟨hh, hr⟩ := ih hrest hbs hdj rec
      exact ⟨hh, by simpa [ancDisjLists, hne1] using hr⟩

private theorem varsDisjoint_le_one_bf (facts : BoolFacts) (u v : Nat) : varsDisjoint facts u v ≤ 1 := by
  unfold varsDisjoint; split
  · omega
  · exact ancDisjLists_le_one_bf _ _ _

private theorem vars_disjoint_refines_bf {facts : BoolFacts} {u v : Nat} {fv r : SourceValue F}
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
    obtain ⟨extU, hau⟩ := collect_ancestors_refines_bf facts.zwo hu
      (repFieldPairList_mono (heap_extends_snoc2 _ _ _) hzw)
      (repNatList_mono (heap_extends_snoc2 _ _ _) hvb)
      (natL_store_cons hu (natL_store_nil _)) ecU
    subst hmV1 hmV2
    obtain ⟨extV, hav⟩ := collect_ancestors_refines_bf facts.zwo hv
      (repFieldPairList_mono (heap_extends_trans_snoc2 ((heap_extends_snoc2 _ _ _).trans extU) _ _) hzw)
      (repNatList_mono (heap_extends_trans_snoc2 ((heap_extends_snoc2 _ _ _).trans extU) _ _) hvb)
      (natL_store_cons hv (natL_store_nil _)) ecV
    obtain ⟨rfl, hr⟩ := anc_disj_lists_refines_bf _
      (repNatList_mono ((heap_extends_snoc2 _ _ _).trans extV) hau) hav
      (repFieldPairList_mono ((heap_extends_trans_snoc2 ((heap_extends_snoc2 _ _ _).trans extU) _ _).trans extV) hdj) edl
    exact ⟨(heap_extends_trans_snoc2 ((heap_extends_snoc2 _ _ _).trans extU) _ _).trans extV,
      by simpa [varsDisjoint, huv] using hr⟩

private theorem allDisjWith_le_one_bf (facts : BoolFacts) (col : Nat) (cols : NatList) :
    allDisjWith facts col cols ≤ 1 := by
  induction cols with
  | nil => simp [allDisjWith]
  | cons _ _ ih => unfold allDisjWith; split <;> [exact ih; omega]

private theorem all_disj_with_refines_bf (cols : NatList) : ∀ {facts : BoolFacts} {col : Nat}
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
      obtain ⟨ext1, hd1⟩ := vars_disjoint_refines_bf hcol hcc hf evd
      have h1 : varsDisjoint facts col c = 1 := (bit_eq1 (varsDisjoint_le_one_bf _ _ _)).mp hd1.symm
      obtain ⟨ext2, hr⟩ := ih hcol (repBoolFacts_mono ext1 hf) (repNatList_mono ext1 hrest) rec
      exact ⟨ext1.trans ext2, by simpa [allDisjWith, h1] using hr⟩
    | Cons_other =>
      rename_i ld evd hne hr hh _
      obtain ⟨c', rest', he, rfl, hcc, -⟩ := natL_cons hcs ld; cases he
      obtain ⟨ext1, rfl⟩ := vars_disjoint_refines_bf hcol hcc hf evd
      have hne1 : varsDisjoint facts col c ≠ 1 := (bit_ne1 (varsDisjoint_le_one_bf _ _ _)).mp hne
      subst hr hh
      exact ⟨ext1, by simp [allDisjWith, hne1, natV]⟩

theorem lift_le_sums_inner_refines (vs : NatList) : ∀ {u : Nat} {cols : NatList}
    {facts : BoolFacts} {disj : FieldPairList}
    {cv vsv fv djv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    Canon u → RepNatList h cols cv → RepNatList h vs vsv →
    RepBoolFacts h facts fv → RepFieldPairList h disj djv →
    ObsFn W "StarkVerifier::lift_le_sums_inner" [natV u, cv, vsv, fv, djv] h r h' cs →
    Heap.Extends h h' ∧ RepFieldPairList h' (liftLeSumsInner u cols vs facts disj) r := by
  induction vs with
  | nil =>
    intro u cols facts disj cv vsv fv djv r h h' cs _ _ hvs _ hdj ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::lift_le_sums_inner».obs ob with
    | Nil => rename_i _ hr hh _; subst hr hh; exact ⟨Heap.Extends.refl _, hdj⟩
    | Cons => rename_i ld _ _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := natL_cons hvs ld; cases he
  | cons v rest ih =>
    intro u cols facts disj cv vsv fv djv r h h' cs hu hcols hvs hf hdj ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::lift_le_sums_inner».obs ob with
    | Nil => rename_i ld _ _ _; cases natL_nil hvs ld
    | Cons =>
      rename_i ld hsub ez hsub1 ead hmul seg rec _
      obtain ⟨v', rest', he, rfl, hvc, hrest⟩ := natL_cons hvs ld; cases he
      rw [natV_glSub] at hsub; cases hsub
      obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez; rw [glIsZero_sub_eq_glEq] at hsub1
      obtain rfl := bit_sub1_natV (glEq_le_one u v) hsub1
      obtain ⟨ext1, rfl⟩ := all_disj_with_refines_bf cols hvc hf hcols ead
      obtain rfl := byte_mul_natV hmul
      have hleA : (1 - glEq u v) * allDisjWith facts v cols ≤ 1 :=
        bit_mul_le_one (by have := glEq_le_one u v; omega) (allDisjWith_le_one_bf _ _ _)
      have hS1 : ∀ {xrest m0 v1 m1 cs1},
          MultiStarkSource.Aggregate.Obs.«StarkVerifier::lift_le_sums_inner».Seg_ikhfnfbc
            (natV ((1 - glEq u v) * allDisjWith facts v cols)) (natV v) xrest
            (natV u) cv vsv fv djv m0 v1 m1 cs1 →
          RepFieldPairList m0 disj djv →
          Heap.Extends m0 m1 ∧ RepFieldPairList m1
            (if u != v && allDisjWith facts v cols == 1 then addPairUniq disj u v else disj) v1 := by
        intro xrest m0 v1 m1 cs1 sg hdj0
        cases sg with
        | n1 =>
          rename_i h1 eadd _
          have hm1' := (bit_eq1 hleA).mp h1
          obtain ⟨h1', h2⟩ := bit_mul_eq_one (by have := glEq_le_one u v; omega) hm1'
          have huv : u ≠ v := fun e => by rw [(glEq_canon_iff hu hvc).mpr e] at h1'; omega
          obtain ⟨ext, hd⟩ := add_pair_uniq_refines hu hvc hdj0 eadd
          exact ⟨ext, by simpa [huv, h2] using hd⟩
        | other =>
          rename_i hne hr' hh' _
          have hnot : (u != v && allDisjWith facts v cols == 1) = false := by
            cases hc : (u != v && allDisjWith facts v cols == 1)
            · rfl
            · exfalso; simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hc
              have hu0 : glEq u v = 0 := by
                have := glEq_le_one u v
                have hne' : glEq u v ≠ 1 := fun e => hc.1 ((glEq_canon_iff hu hvc).mp e)
                omega
              apply hne; rw [hu0, hc.2]; rfl
          subst hr' hh'
          exact ⟨Heap.Extends.refl _, by simp only [hnot, Bool.false_eq_true, ↓reduceIte]; exact hdj0⟩
      obtain ⟨ext2, hdj1⟩ := hS1 seg (repFieldPairList_mono ext1 hdj)
      obtain ⟨ext3, hres⟩ := ih hu (repNatList_mono (ext1.trans ext2) hcols)
        (repNatList_mono (ext1.trans ext2) hrest) (repBoolFacts_mono (ext1.trans ext2) hf) hdj1 rec
      exact ⟨(ext1.trans ext2).trans ext3, hres⟩

theorem lift_le_sums_refines (leSums : ExclEdgeList) : ∀ {vbool : NatList}
    {facts : BoolFacts} {disj : FieldPairList}
    {lsv vbv fv djv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepExclEdgeList h leSums lsv → LeSumsOk leSums →
    RepNatList h vbool vbv → RepBoolFacts h facts fv → RepFieldPairList h disj djv →
    ObsFn W "StarkVerifier::lift_le_sums" [lsv, vbv, fv, djv] h r h' cs →
    Heap.Extends h h' ∧ RepFieldPairList h' (liftLeSums leSums vbool facts disj) r := by
  induction leSums with
  | nil =>
    intro vbool facts disj lsv vbv fv djv r h h' cs hls _ _ _ hdj ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::lift_le_sums».obs ob with
    | Nil => rename_i _ hr hh _; subst hr hh; exact ⟨Heap.Extends.refl _, hdj⟩
    | Cons => rename_i ld _ _ _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := exclEdgeL_cons hls ld; cases he
  | cons ls rest ih =>
    intro vbool facts disj lsv vbv fv djv r h h' cs hls hlsOk hvb hf hdj ob
    have hlsLen : natListLen ls.cols ≤ 128 := hlsOk ls (by simp [exclEdgesL])
    have hrestOk : LeSumsOk rest := fun e hm => hlsOk e (by simp [exclEdgesL, hm])
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::lift_le_sums».obs ob with
    | Nil => rename_i ld _ _ _; cases exclEdgeL_nil hls ld
    | Cons =>
      rename_i ld ein eall hm1 elen ele hm2 seg rec _
      obtain ⟨ls', rest', he, ⟨cv, hlsv, huC, hcv⟩, hrest⟩ := exclEdgeL_cons hls ld; cases he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hlsv
      obtain ⟨rfl, rfl⟩ := hlsv
      obtain ⟨rfl, rfl⟩ := field_in_list_refines vbool huC hvb ein
      obtain ⟨rfl, rfl⟩ := all_in_list_refines ls.cols hcv hvb eall
      obtain rfl := byte_mul_natV hm1
      obtain ⟨rfl, rfl⟩ := list_length_field_refines hcv elen
      obtain ⟨rfl, rfl⟩ := field_le_128_refines (canon_of_lt (by omega)) ele
      obtain rfl := byte_mul_natV hm2
      have hleA : natInList vbool ls.uCol * allInList ls.cols vbool ≤ 1 :=
        bit_mul_le_one (natInList_le_one _ _) (allInList_le_one _ _)
      have hleB : natInList vbool ls.uCol * allInList ls.cols vbool * fieldLe128 (natListLen ls.cols) ≤ 1 :=
        bit_mul_le_one hleA (fieldLe128_le_one _)
      have hS1 : ∀ {xcv xrest m0 v1 m1 cs1},
          MultiStarkSource.Aggregate.Obs.«StarkVerifier::lift_le_sums».Seg_nxtdzxjt
            (natV (natInList vbool ls.uCol * allInList ls.cols vbool * fieldLe128 (natListLen ls.cols)))
            (natV ls.uCol) xcv (.construct "StarkVerifier::ExclEdge" "Mk" [natV ls.uCol, xcv])
            xrest lsv vbv fv djv m0 v1 m1 cs1 →
          RepNatList m0 ls.cols xcv → RepNatList m0 vbool vbv →
          RepBoolFacts m0 facts fv → RepFieldPairList m0 disj djv →
          Heap.Extends m0 m1 ∧ RepFieldPairList m1
            (if natInList vbool ls.uCol == 1 && allInList ls.cols vbool == 1 &&
                fieldLe128 (natListLen ls.cols) == 1
             then liftLeSumsInner ls.uCol ls.cols vbool facts disj else disj) v1 := by
        intro xcv xrest m0 v1 m1 cs1 sg hcv0 hvb0 hf0 hdj0
        cases sg with
        | n1 =>
          rename_i h1 einn _
          have hm1' := (bit_eq1 hleB).mp h1
          obtain ⟨h12, h3⟩ := bit_mul_eq_one hleA hm1'
          obtain ⟨h1', h2⟩ := bit_mul_eq_one (natInList_le_one _ _) h12
          obtain ⟨ext, hd⟩ := lift_le_sums_inner_refines vbool huC hcv0 hvb0 hf0 hdj0 einn
          exact ⟨ext, by simpa [h1', h2, h3] using hd⟩
        | other =>
          rename_i hne hr' hh' _
          have hnot : (natInList vbool ls.uCol == 1 && allInList ls.cols vbool == 1 &&
              fieldLe128 (natListLen ls.cols) == 1) = false := by
            cases hc : (natInList vbool ls.uCol == 1 && allInList ls.cols vbool == 1 &&
                fieldLe128 (natListLen ls.cols) == 1)
            · rfl
            · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at hc
              apply hne; rw [hc.1.1, hc.1.2, hc.2]; rfl
          subst hr' hh'
          exact ⟨Heap.Extends.refl _, by simp only [hnot, Bool.false_eq_true, ↓reduceIte]; exact hdj0⟩
      obtain ⟨ext1, hdj1⟩ := hS1 seg hcv hvb hf hdj
      obtain ⟨ext2, hres⟩ := ih (repExclEdgeList_mono ext1 hrest) hrestOk
        (repNatList_mono ext1 hvb) (repBoolFacts_mono ext1 hf) hdj1 rec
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
  rename_i hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 hm10
    escan elzz1 ezc1 eltr elzz2 ell hm11 elmc ezc2 elex elme eltg ells hr hh _
  subst hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 hm10
  let h1 : Heap F := h ++ [.construct «Lists::Node<Field>» "Nil" []]
  let h2 : Heap F := h1 ++ [.construct «Lists::Node<StarkVerifier::FieldPair>» "Nil" []]
  let h3 : Heap F := h2 ++ [.construct «Lists::Node<StarkVerifier::ZwoAff>» "Nil" []]
  let h4 : Heap F := h3 ++ [.construct «Lists::Node<StarkVerifier::ExclEdge>» "Nil" []]
  let h5 : Heap F := h4 ++ [.construct «Lists::Node<StarkVerifier::TagEq>» "Nil" []]
  let h6 : Heap F := h5 ++ [.construct «Lists::Node<StarkVerifier::AffNode>» "Nil" []]
  let h7 : Heap F := h6 ++ [.construct «Lists::Node<StarkVerifier::ColListPair>» "Nil" []]
  let h8 : Heap F := h7 ++ [.construct «Lists::Node<StarkVerifier::ExclEdge>» "Nil" []]
  let h9 : Heap F := h8 ++ [.construct «Lists::Node<StarkVerifier::AffNode>» "Nil" []]
  have e1 : Heap.Extends h h1 := Heap.Extends.snoc h _
  have e2 : Heap.Extends h1 h2 := Heap.Extends.snoc h1 _
  have e3 : Heap.Extends h2 h3 := Heap.Extends.snoc h2 _
  have e4 : Heap.Extends h3 h4 := Heap.Extends.snoc h3 _
  have e5 : Heap.Extends h4 h5 := Heap.Extends.snoc h4 _
  have e6 : Heap.Extends h5 h6 := Heap.Extends.snoc h5 _
  have e7 : Heap.Extends h6 h7 := Heap.Extends.snoc h6 _
  have e8 : Heap.Extends h7 h8 := Heap.Extends.snoc h7 _
  have e9 : Heap.Extends h8 h9 := Heap.Extends.snoc h8 _
  have e10 : Heap.Extends h9 (h9 ++ [.construct «Lists::Node<StarkVerifier::TripleZero>» "Nil" []]) :=
    Heap.Extends.snoc h9 _
  have e910 := e9.trans e10
  have e810 := e8.trans e910
  have e710 := e7.trans e810
  have e610 := e6.trans e710
  have e510 := e5.trans e610
  have e410 := e4.trans e510
  have e310 := e3.trans e410
  have e210 := e2.trans e310
  have extInit := e1.trans e210
  have hnF : RepNatList _ .nil (.ptr (.enum «Lists::Node<Field>») h.length) :=
    repNatList_mono e210 (natL_store_nil h)
  have hnFP : RepFieldPairList _ .nil (.ptr (.enum «Lists::Node<StarkVerifier::FieldPair>») h1.length) :=
    repFieldPairList_mono e310 (repList_store_nil h1)
  have hnZA : RepZwoAffList _ .nil (.ptr (.enum «Lists::Node<StarkVerifier::ZwoAff>») h2.length) :=
    repZwoAffList_mono e410 (repList_store_nil h2)
  have hnEX : RepExclEdgeList _ .nil (.ptr (.enum «Lists::Node<StarkVerifier::ExclEdge>») h3.length) :=
    repExclEdgeList_mono e510 (repList_store_nil h3)
  have hnTG : RepTagEqList _ .nil (.ptr (.enum «Lists::Node<StarkVerifier::TagEq>») h4.length) :=
    repTagEqList_mono e610 (repList_store_nil h4)
  have hnMB : RepAffNodeList _ .nil (.ptr (.enum «Lists::Node<StarkVerifier::AffNode>») h5.length) :=
    repAffNodeList_mono e710 (repList_store_nil h5)
  have hnME : RepColListPairList _ .nil (.ptr (.enum «Lists::Node<StarkVerifier::ColListPair>») h6.length) :=
    repColListPairList_mono e810 (repList_store_nil h6)
  have hnLS : RepExclEdgeList _ .nil (.ptr (.enum «Lists::Node<StarkVerifier::ExclEdge>») h7.length) :=
    repExclEdgeList_mono e910 (repList_store_nil h7)
  have hnLN : RepAffNodeList _ .nil (.ptr (.enum «Lists::Node<StarkVerifier::AffNode>») h8.length) :=
    repAffNodeList_mono e10 (repList_store_nil h8)
  have hnTZ : RepTripleZeroList _ .nil (.ptr (.enum «Lists::Node<StarkVerifier::TripleZero>») h9.length) :=
    repList_store_nil h9
  let st0 : ScanZerosState :=
    { zvars := .nil, vbool := .nil, zwo := .nil, disj := .nil
      zaffs := .nil, excls := .nil, tags := .nil
      mbools := .nil, mExcls := .nil, leSums := .nil
      lins := .nil, triples := .nil }
  obtain ⟨extS, zv0, vb0, zw0, dj0, za0, ex0, tg0, mb0, me0, ls0, ln0, tr0, etS,
      hzv0, hvb0, hzw0, hdj0, hza0, hex0, htg0, hmb0, hme0, hls0, hln0, htr0, hme0Ok, hls0Ok⟩ :=
    scan_zeros_facts_refines zeros (st := st0) hnc hlen
      (repSysNodes_mono extInit hns) hdag (repOptAffList_mono extInit hav)
      (repNatList_mono extInit hzs) hz16
      hnF hnF hnFP hnFP hnZA hnEX hnTG hnMB hnME hnLS hnLN hnTZ
      (fun _ hm => nomatch hm) (fun _ hm => nomatch hm) escan
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := tuple12 etS
  obtain ⟨extZZ1, hzw0b⟩ := lift_zaffs_zwo_refines _ hza0 hvb0 hzw0 elzz1
  rw [show (Value.field 4 : SourceValue F) = natV 4 by rfl] at ezc1
  obtain ⟨extZ1, hzw1⟩ := zwo_close_refines 4 (canon_of_lt (by omega)) hzw0b ezc1
  have extSZ1 := extZZ1.trans extZ1
  let s0 := scanZerosFacts nodes nc affsRev zeros st0
  let ps1 : PairState :=
    { zvars := s0.zvars, vbool := s0.vbool
      zwo := zwoClose (liftZaffsZwo s0.zaffs s0.vbool s0.zwo) 4
      disj := s0.disj, zaffs := s0.zaffs, excls := s0.excls, tags := s0.tags
      mbools := s0.mbools, mExcls := s0.mExcls, leSums := s0.leSums }
  obtain ⟨extT, _, _, _, _, _, _, _, _, _, _, etT,
      hzv2, hvb2, hzw2, hdj2, hza2, hex2, htg2, hmb2, hme2, hls2, hme2Ok, hls2Ok⟩ :=
    lift_triples_refines _ (st := ps1) (repTripleZeroList_mono extSZ1 htr0)
      (repNatList_mono extSZ1 hzv0) (repNatList_mono extSZ1 hvb0) hzw1
      (repFieldPairList_mono extSZ1 hdj0) (repZwoAffList_mono extSZ1 hza0)
      (repExclEdgeList_mono extSZ1 hex0) (repTagEqList_mono extSZ1 htg0)
      (repAffNodeList_mono extSZ1 hmb0) (repColListPairList_mono extSZ1 hme0)
      (repExclEdgeList_mono extSZ1 hls0) hme0Ok hls0Ok eltr
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := tuple10 etT
  obtain ⟨extZZ2, hzw2b⟩ := lift_zaffs_zwo_refines _ hza2 hvb2 hzw2 elzz2
  obtain ⟨extL, _, _, etL, hzw3, hdj3⟩ :=
    lift_lins_refines _ (repAffNodeList_mono ((extSZ1.trans extT).trans extZZ2) hln0)
      (repNatList_mono extZZ2 hvb2) hzw2b (repFieldPairList_mono extZZ2 hdj2) ell
  obtain ⟨rfl, rfl⟩ := tuple2 etL
  subst hm11
  obtain ⟨extMC, _, _, etMC, hdj3b, hum2⟩ :=
    lift_mbools_cliques_refines _ (unifMbools := .nil)
      (repAffNodeList_mono ((extZZ2.trans extL).trans (Heap.Extends.snoc _ _)) hmb2)
      (repNatList_mono ((extZZ2.trans extL).trans (Heap.Extends.snoc _ _)) hvb2)
      (repFieldPairList_mono (Heap.Extends.snoc _ _) hdj3)
      (repList_store_nil _) elmc
  obtain ⟨rfl, rfl⟩ := tuple2 etMC
  have extMC1 := ((extZZ2.trans extL).trans (Heap.Extends.snoc _ _)).trans extMC
  rw [show (Value.field 2 : SourceValue F) = natV 2 by rfl] at ezc2
  obtain ⟨extZ2, hzw4⟩ :=
    zwo_close_refines 2 (canon_of_lt (by omega))
      (repFieldPairList_mono ((Heap.Extends.snoc _ _).trans extMC) hzw3) ezc2
  have extMZ2 := extMC1.trans extZ2
  obtain ⟨extE, hdj4⟩ :=
    lift_excls_refines _ (repExclEdgeList_mono extMZ2 hex2)
      (repNatList_mono extMZ2 hvb2) (repFieldPairList_mono extZ2 hdj3b) elex
  have extME := extMZ2.trans extE
  obtain ⟨extME2, hdj5⟩ :=
    lift_m_excls_refines _ (repColListPairList_mono extME hme2) hme2Ok
      (repColListList_mono (extZ2.trans extE) hum2) (repNatList_mono extME hvb2) hdj4 elme
  have extMM := extME.trans extME2
  obtain ⟨extG, hdj6⟩ :=
    lift_tags_refines _ (repTagEqList_mono extMM htg2) (repNatList_mono extMM hvb2) hdj5 eltg
  have extPre := extMM.trans extG
  let p2 := liftTriples s0.triples ps1
  let l3 := liftLins s0.lins p2.vbool (liftZaffsZwo p2.zaffs p2.vbool p2.zwo) p2.disj
  let mc := liftMboolsCliques p2.mbools p2.vbool l3.disj .nil
  let zw4 := zwoClose l3.zwo 2
  let dj4 := liftExcls p2.excls p2.vbool mc.disj
  let dj5 := liftMExcls p2.mExcls mc.unifMbools p2.vbool dj4
  let dj6 := liftTags p2.tags p2.vbool dj5
  let factsPre : BoolFacts :=
    { zvars := p2.zvars, vbool := p2.vbool, zwo := zw4, disj := dj6
      zaffs := p2.zaffs, mbools := p2.mbools }
  obtain ⟨extLS, hdj7⟩ :=
    lift_le_sums_refines _ (repExclEdgeList_mono extPre hls2) hls2Ok
      (repNatList_mono extPre hvb2)
      (facts := factsPre)
      ⟨_, _, _, _, _, _, rfl,
        repNatList_mono extPre hzv2,
        repNatList_mono extPre hvb2,
        repFieldPairList_mono ((extE.trans extME2).trans extG) hzw4,
        hdj6,
        repZwoAffList_mono extPre hza2,
        repAffNodeList_mono extPre hmb2⟩
      hdj6 ells
  subst hr hh
  have extTail := extPre.trans extLS
  refine ⟨((((extInit.trans extS).trans extSZ1).trans extT).trans extTail), ?_⟩
  exact ⟨_, _, _, _, _, _, rfl,
    repNatList_mono extTail hzv2,
    repNatList_mono extTail hvb2,
    repFieldPairList_mono (((extE.trans extME2).trans extG).trans extLS) hzw4,
    hdj7,
    repZwoAffList_mono extTail hza2,
    repAffNodeList_mono extTail hmb2⟩

/-- **`StarkVerifier::empty_bool_facts()`** refines `CompressWrapPure.emptyBoolFacts`. -/
theorem empty_bool_facts_refines {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "StarkVerifier::empty_bool_facts" [] h r h' cs) :
    Heap.Extends h h' ∧ RepBoolFacts h' emptyBoolFacts r := by
  cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::empty_bool_facts».obs ob
  rename_i hr hm1 hm2 hm3 hm4 hm5 hm6 hh _
  subst hr hm1 hm2 hm3 hm4 hm5 hm6 hh
  let h1 : Heap F := h ++ [.construct «Lists::Node<Field>» "Nil" []]
  let h2 : Heap F := h1 ++ [.construct «Lists::Node<Field>» "Nil" []]
  let h3 : Heap F := h2 ++ [.construct «Lists::Node<StarkVerifier::FieldPair>» "Nil" []]
  let h4 : Heap F := h3 ++ [.construct «Lists::Node<StarkVerifier::FieldPair>» "Nil" []]
  let h5 : Heap F := h4 ++ [.construct «Lists::Node<StarkVerifier::ZwoAff>» "Nil" []]
  have e1 : Heap.Extends h h1 := Heap.Extends.snoc h _
  have e2 : Heap.Extends h1 h2 := Heap.Extends.snoc h1 _
  have e3 : Heap.Extends h2 h3 := Heap.Extends.snoc h2 _
  have e4 : Heap.Extends h3 h4 := Heap.Extends.snoc h3 _
  have e5 : Heap.Extends h4 h5 := Heap.Extends.snoc h4 _
  have e6 : Heap.Extends h5 (h5 ++ [.construct «Lists::Node<StarkVerifier::AffNode>» "Nil" []]) :=
    Heap.Extends.snoc h5 _
  exact ⟨((((e1.trans e2).trans e3).trans e4).trans e5).trans e6, _, _, _, _, _, _, rfl,
    repNatList_mono ((((e2.trans e3).trans e4).trans e5).trans e6) (natL_store_nil h),
    repNatList_mono (((e3.trans e4).trans e5).trans e6) (natL_store_nil h1),
    repFieldPairList_mono ((e4.trans e5).trans e6) (repList_store_nil h2),
    repFieldPairList_mono (e5.trans e6) (repList_store_nil h3),
    repZwoAffList_mono e6 (repList_store_nil h4),
    repList_store_nil h5⟩

/-! ## Lightweight boolean extractor (`scan_vbool_lite`, `build_bool_facts_lite`) -/

theorem scan_vbool_lite_refines (zeros : NatList) : ∀ {nodes : SysNodeList} {nc : Nat}
    {affsRev : OptAffList} {zvars vbool : NatList}
    {nv av zv zvv vbv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    nc < 2 ^ 16 → (optAffsL affsRev).length = nc →
    RepSysNodes h nodes nv → (∀ nd ∈ sysNodesL nodes, NodeDagOk nd) →
    RepOptAffList h affsRev av → RepNatList h zeros zv → (∀ z ∈ zeros.toL, z < 2 ^ 16) →
    RepNatList h zvars zvv → RepNatList h vbool vbv →
    ObsFn W "StarkVerifier::scan_vbool_lite" [nv, natV nc, av, zv, zvv, vbv] h r h' cs →
    Heap.Extends h h' ∧
      let out := scanVboolLite nodes nc affsRev zeros zvars vbool
      ∃ zv1 vb1, r = .tuple [zv1, vb1] ∧
        RepNatList h' out.zvars zv1 ∧ RepNatList h' out.vbool vb1 := by
  induction zeros with
  | nil =>
    intro nodes nc affsRev zvars vbool nv av zv zvv vbv r h h' cs
      _ _ _ _ _ hzs _ hzv hvb ob
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::scan_vbool_lite».obs ob with
    | Nil =>
      rename_i _ hr hh _
      subst hr hh
      exact ⟨Heap.Extends.refl _, _, _, rfl, hzv, hvb⟩
    | Cons_n0 => rename_i ld _ _ _; obtain ⟨_, _, he, -⟩ := natL_cons hzs ld; cases he
    | Cons_other_n1 => rename_i ld _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := natL_cons hzs ld; cases he
    | Cons_other_n2 =>
      rename_i ld _ _ _ _ _ _ _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := natL_cons hzs ld; cases he
    | Cons_other_other => rename_i ld _ _ _ _ _ _; obtain ⟨_, _, he, -⟩ := natL_cons hzs ld; cases he
  | cons z0 rest0 ih =>
    intro nodes nc affsRev zvars vbool nv av zv zvv vbv r h h' cs
      hnc hlen hns hdag hav hzs hz16 hzv hvb ob
    have hz0 : z0 < 2 ^ 16 := hz16 z0 (by simp [NatList.toL])
    have hzR : ∀ z ∈ rest0.toL, z < 2 ^ 16 := fun z hm => hz16 z (by simp [NatList.toL, hm])
    have inv := collectMulFactors_inv nodes nc affsRev 8 z0
    cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::scan_vbool_lite».obs ob with
    | Nil => rename_i ld _ _ _; cases natL_nil hzs ld
    | Cons_n0 =>
      rename_i ld ecmf rec _
      obtain ⟨z', rest', he, rfl, -, hrest⟩ := natL_cons hzs ld; cases he
      rw [show (Value.field 8 : SourceValue F) = natV 8 by rfl] at ecmf
      obtain ⟨ext1, fv, et, _⟩ :=
        collect_mul_factors_refines 8 (canon_of_lt (by omega)) hnc hz0 hlen hns hdag hav ecmf
      obtain ⟨eo, rfl, rfl⟩ := tuple3 et
      have hok0 : (collectMulFactors nodes nc affsRev z0 8).ok = 0 := (bit_eq0 inv.1).mp eo.symm
      obtain ⟨ext2, res⟩ := ih hnc hlen (repSysNodes_mono ext1 hns) hdag
        (repOptAffList_mono ext1 hav) (repNatList_mono ext1 hrest) hzR
        (repNatList_mono ext1 hzv) (repNatList_mono ext1 hvb) rec
      exact ⟨ext1.trans ext2, by simpa [scanVboolLite, hok0] using res⟩
    | Cons_other_n1 =>
      rename_i ld ecmf hokNe ldF esv segZ rec _
      obtain ⟨z', rest', he, rfl, -, hrest⟩ := natL_cons hzs ld; cases he
      rw [show (Value.field 8 : SourceValue F) = natV 8 by rfl] at ecmf
      obtain ⟨ext1, fv, et, hfv⟩ :=
        collect_mul_factors_refines 8 (canon_of_lt (by omega)) hnc hz0 hlen hns hdag hav ecmf
      obtain ⟨rfl, ec, rfl⟩ := tuple3 et
      have hokNe0 : (collectMulFactors nodes nc affsRev z0 8).ok ≠ 0 := (bit_ne0 inv.1).mp hokNe
      have hcnt1 : (collectMulFactors nodes nc affsRev z0 8).count = 1 :=
        (natV_eq_iff (canon_of_lt (by omega)) (canon_of_lt (by omega))).mp ec.symm
      obtain ⟨f0, r0, hfEq, ⟨tv0, hf0v, -, hft0, -⟩, -⟩ := affNodeL_cons hfv ldF
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hf0v
      obtain ⟨rfl, rfl⟩ := hf0v
      obtain ⟨rfl, etSv, hsvC⟩ := aff_single_var_refines hft0 esv
      obtain ⟨rfl, rfl⟩ := tuple2 etSv
      set sv := affSingleVar f0.c f0.ts
      have hS1 : ∀ {tv0 xr0 xok xfs xrest m0 v1 m1 cs1},
          MultiStarkSource.Aggregate.Obs.«StarkVerifier::scan_vbool_lite».Seg_zxjdasbz
            (natV sv.fst) (natV sv.snd) (natV f0.c) tv0
            (.construct "StarkVerifier::AffNode" "Mk" [natV f0.c, tv0])
            xr0 xok (.field 1) xfs (natV z0) xrest nv (natV nc) av zv zvv vbv
            m0 v1 m1 cs1 →
          RepNatList m0 zvars zvv →
          Heap.Extends m0 m1 ∧ RepNatList m1
            (if sv.fst == 1 then addFieldUniq zvars sv.snd else zvars) v1 := by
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
      obtain ⟨ext2, hzv1⟩ := hS1 segZ (repNatList_mono ext1 hzv)
      have ext12 := ext1.trans ext2
      obtain ⟨ext3, res⟩ := ih hnc hlen (repSysNodes_mono ext12 hns) hdag
        (repOptAffList_mono ext12 hav) (repNatList_mono ext12 hrest) hzR
        hzv1 (repNatList_mono ext12 hvb) rec
      exact ⟨ext12.trans ext3, by simpa [scanVboolLite, hokNe0, hcnt1, hfEq, sv] using res⟩
    | Cons_other_n2 =>
      rename_i ld ecmf hokNe ld1 ld2 esvA eomB seg1 esvB eomA seg2 rec _
      obtain ⟨z', rest', he, rfl, -, hrest⟩ := natL_cons hzs ld; cases he
      rw [show (Value.field 8 : SourceValue F) = natV 8 by rfl] at ecmf
      obtain ⟨ext1, fv, et, hfv⟩ :=
        collect_mul_factors_refines 8 (canon_of_lt (by omega)) hnc hz0 hlen hns hdag hav ecmf
      obtain ⟨rfl, ec, rfl⟩ := tuple3 et
      have hokNe0 : (collectMulFactors nodes nc affsRev z0 8).ok ≠ 0 := (bit_ne0 inv.1).mp hokNe
      have hcnt2 : (collectMulFactors nodes nc affsRev z0 8).count = 2 :=
        (natV_eq_iff (canon_of_lt (by omega)) (canon_of_lt (by omega))).mp ec.symm
      obtain ⟨f0, r1, hfEq1, ⟨ta0, hf0v, -, hft0, -⟩, hr1⟩ := affNodeL_cons hfv ld1
      obtain ⟨f1, r2, hfEq2, ⟨tb0, hf1v, -, hft1, -⟩, -⟩ := affNodeL_cons hr1 ld2
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hf0v hf1v
      obtain ⟨rfl, rfl⟩ := hf0v
      obtain ⟨rfl, rfl⟩ := hf1v
      obtain ⟨rfl, etSvA, hsvAC⟩ := aff_single_var_refines hft0 esvA
      obtain ⟨rfl, rfl⟩ := tuple2 etSvA
      obtain ⟨rfl, etOmB, homBC⟩ := aff_one_minus_var_refines hft1 eomB
      obtain ⟨rfl, rfl⟩ := tuple2 etOmB
      set svA := affSingleVar f0.c f0.ts
      set omB := affOneMinusVar f1.c f1.ts
      let vb1 :=
        if svA.fst == 1 && omB.fst == 1 && svA.snd == omB.snd then addFieldUniq vbool svA.snd
        else vbool
      have hS1 : ∀ {xtb xta xr2 xr1 xok xfs xrest m0 v1 m1 cs1},
          MultiStarkSource.Aggregate.Obs.«StarkVerifier::scan_vbool_lite».Seg_gvbbjqjx
            (natV omB.fst) (natV omB.snd) (natV svA.fst) (natV svA.snd)
            (natV f1.c) xtb (natV f0.c) xta
            (.construct "StarkVerifier::AffNode" "Mk" [natV f1.c, xtb]) xr2
            (.construct "StarkVerifier::AffNode" "Mk" [natV f0.c, xta]) xr1
            xok (.field 2) xfs (natV z0) xrest nv (natV nc) av zv zvv vbv
            m0 v1 m1 cs1 →
          RepNatList m0 vbool vbv →
          Heap.Extends m0 m1 ∧ RepNatList m1 vb1 v1 := by
        intro xtb xta xr2 xr1 xok xfs xrest m0 v1 m1 cs1 s hvb0
        cases s with
        | n1 =>
          rename_i hm1 hsub ez hm2 eadd _
          obtain rfl := byte_mul_natV hm1
          rw [natV_glSub] at hsub; cases hsub
          obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez; rw [glIsZero_sub_eq_glEq] at hm2
          have hm := byte_mul_natV hm2
          have hle1 := bit_mul_le_one (affSingleVar_le_one f0.c f0.ts) (affOneMinusVar_le_one f1.c f1.ts)
          have hm1' : svA.fst * omB.fst * glEq svA.snd omB.snd = 1 :=
            (bit_eq1 (bit_mul_le_one hle1 (glEq_le_one _ _))).mp hm.symm
          obtain ⟨h12, h3⟩ := bit_mul_eq_one hle1 hm1'
          obtain ⟨h1, h2⟩ := bit_mul_eq_one (affSingleVar_le_one _ _) h12
          have h3' : svA.snd = omB.snd := (glEq_canon_iff hsvAC homBC).mp h3
          obtain ⟨ext, hr⟩ := add_field_uniq_refines hsvAC hvb0 eadd
          exact ⟨ext, by simpa [vb1, svA, omB, h1, h2, h3'] using hr⟩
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
          exact ⟨Heap.Extends.refl _, by simp only [vb1, hnot, Bool.false_eq_true, ↓reduceIte]; exact hvb0⟩
      obtain ⟨ext2, hvb1⟩ := hS1 seg1 (repNatList_mono ext1 hvb)
      have ext12 := ext1.trans ext2
      obtain ⟨rfl, etSvB, hsvBC⟩ := aff_single_var_refines (repAffTermList_mono ext2 hft1) esvB
      obtain ⟨rfl, rfl⟩ := tuple2 etSvB
      obtain ⟨rfl, etOmA, homAC⟩ := aff_one_minus_var_refines (repAffTermList_mono ext2 hft0) eomA
      obtain ⟨rfl, rfl⟩ := tuple2 etOmA
      set svB := affSingleVar f1.c f1.ts
      set omA := affOneMinusVar f0.c f0.ts
      let vb2 :=
        if svB.fst == 1 && omA.fst == 1 && svB.snd == omA.snd then addFieldUniq vb1 svB.snd
        else vb1
      have hS2 : ∀ {xvb1 xtb xta xr2 xr1 xok xfs xrest m0 v1 m1 cs1},
          MultiStarkSource.Aggregate.Obs.«StarkVerifier::scan_vbool_lite».Seg_ugmpdpoi
            (natV omA.fst) (natV omA.snd) (natV svB.fst) (natV svB.snd) xvb1
            (natV omB.fst) (natV omB.snd) (natV svA.fst) (natV svA.snd)
            (natV f1.c) xtb (natV f0.c) xta
            (.construct "StarkVerifier::AffNode" "Mk" [natV f1.c, xtb]) xr2
            (.construct "StarkVerifier::AffNode" "Mk" [natV f0.c, xta]) xr1
            xok (.field 2) xfs (natV z0) xrest nv (natV nc) av zv zvv vbv
            m0 v1 m1 cs1 →
          RepNatList m0 vb1 xvb1 →
          Heap.Extends m0 m1 ∧ RepNatList m1 vb2 v1 := by
        intro xvb1 xtb xta xr2 xr1 xok xfs xrest m0 v1 m1 cs1 s hvb0
        cases s with
        | n1 =>
          rename_i hm1 hsub ez hm2 eadd _
          obtain rfl := byte_mul_natV hm1
          rw [natV_glSub] at hsub; cases hsub
          obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez; rw [glIsZero_sub_eq_glEq] at hm2
          have hm := byte_mul_natV hm2
          have hle1 := bit_mul_le_one (affSingleVar_le_one f1.c f1.ts) (affOneMinusVar_le_one f0.c f0.ts)
          have hm1' : svB.fst * omA.fst * glEq svB.snd omA.snd = 1 :=
            (bit_eq1 (bit_mul_le_one hle1 (glEq_le_one _ _))).mp hm.symm
          obtain ⟨h12, h3⟩ := bit_mul_eq_one hle1 hm1'
          obtain ⟨h1, h2⟩ := bit_mul_eq_one (affSingleVar_le_one _ _) h12
          have h3' : svB.snd = omA.snd := (glEq_canon_iff hsvBC homAC).mp h3
          obtain ⟨ext, hr⟩ := add_field_uniq_refines hsvBC hvb0 eadd
          exact ⟨ext, by simpa [vb2, svB, omA, h1, h2, h3'] using hr⟩
        | other =>
          rename_i hm1 hsub ez hm2 hne hr' hh' _
          obtain rfl := byte_mul_natV hm1
          rw [natV_glSub] at hsub; cases hsub
          obtain ⟨rfl, rfl⟩ := fields_is_zero_natV ez; rw [glIsZero_sub_eq_glEq] at hm2
          obtain rfl := byte_mul_natV hm2
          have hnot : (svB.fst == 1 && omA.fst == 1 && svB.snd == omA.snd) = false := by
            cases hc : (svB.fst == 1 && omA.fst == 1 && svB.snd == omA.snd)
            · rfl
            · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at hc
              apply hne; rw [hc.1.1, hc.1.2, (glEq_canon_iff hsvBC homAC).mpr hc.2]; rfl
          subst hr' hh'
          exact ⟨Heap.Extends.refl _, by simp only [vb2, hnot, Bool.false_eq_true, ↓reduceIte]; exact hvb0⟩
      obtain ⟨ext3, hvb2⟩ := hS2 seg2 hvb1
      have ext13 := ext12.trans ext3
      obtain ⟨ext4, res⟩ := ih hnc hlen (repSysNodes_mono ext13 hns) hdag
        (repOptAffList_mono ext13 hav) (repNatList_mono ext13 hrest) hzR
        (repNatList_mono ext13 hzv) hvb2 rec
      exact ⟨ext13.trans ext4,
        by simpa [scanVboolLite, hokNe0, hcnt2, hfEq1, hfEq2, vb2, vb1, svA, omB, svB, omA] using res⟩
    | Cons_other_other =>
      rename_i ld ecmf hokNe hcnt1 hcnt2 rec _
      obtain ⟨z', rest', he, rfl, -, hrest⟩ := natL_cons hzs ld; cases he
      rw [show (Value.field 8 : SourceValue F) = natV 8 by rfl] at ecmf
      obtain ⟨ext1, fv, et, _⟩ :=
        collect_mul_factors_refines 8 (canon_of_lt (by omega)) hnc hz0 hlen hns hdag hav ecmf
      obtain ⟨rfl, rfl, rfl⟩ := tuple3 et
      have hokNe0 : (collectMulFactors nodes nc affsRev z0 8).ok ≠ 0 := (bit_ne0 inv.1).mp hokNe
      have hcntNe1 : (collectMulFactors nodes nc affsRev z0 8).count ≠ 1 := fun e =>
        hcnt1 (by rw [e]; rfl)
      have hcntNe2 : (collectMulFactors nodes nc affsRev z0 8).count ≠ 2 := fun e =>
        hcnt2 (by rw [e]; rfl)
      obtain ⟨ext2, res⟩ := ih hnc hlen (repSysNodes_mono ext1 hns) hdag
        (repOptAffList_mono ext1 hav) (repNatList_mono ext1 hrest) hzR
        (repNatList_mono ext1 hzv) (repNatList_mono ext1 hvb) rec
      exact ⟨ext1.trans ext2, by simpa [scanVboolLite, hokNe0, hcntNe1, hcntNe2] using res⟩

/-- **`StarkVerifier::build_bool_facts_lite(nodes, nc, zeros, affs_rev)`** refines
`CompressWrapPure.buildBoolFactsLite`. -/
theorem build_bool_facts_lite_refines {nodes : SysNodeList} {nc : Nat} {zeros : NatList}
    {affsRev : OptAffList} {nv av zv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hnc : nc < 2 ^ 16) (hlen : (optAffsL affsRev).length = nc)
    (hns : RepSysNodes h nodes nv) (hdag : ∀ nd ∈ sysNodesL nodes, NodeDagOk nd)
    (hav : RepOptAffList h affsRev av) (hzs : RepNatList h zeros zv)
    (hz16 : ∀ z ∈ zeros.toL, z < 2 ^ 16)
    (ob : ObsFn W "StarkVerifier::build_bool_facts_lite" [nv, natV nc, zv, av] h r h' cs) :
    Heap.Extends h h' ∧ RepBoolFacts h' (buildBoolFactsLite nodes nc zeros affsRev) r := by
  cases MultiStarkSource.Aggregate.Obs.«StarkVerifier::build_bool_facts_lite».obs ob
  rename_i hm1 hm2 escan hr hm3 hm4 hh _
  subst hm1 hm2 hr hm3 hm4 hh
  let h1 : Heap F := h ++ [.construct «Lists::Node<Field>» "Nil" []]
  let h2 : Heap F := h1 ++ [.construct «Lists::Node<StarkVerifier::FieldPair>» "Nil" []]
  have e1 : Heap.Extends h h1 := Heap.Extends.snoc h _
  have e2 : Heap.Extends h1 h2 := Heap.Extends.snoc h1 _
  have extInit : Heap.Extends h h2 := e1.trans e2
  have hnF : RepNatList h2 .nil (.ptr (.enum «Lists::Node<Field>») h.length) :=
    repNatList_mono e2 (natL_store_nil h)
  have hnFP : RepFieldPairList h2 .nil (.ptr (.enum «Lists::Node<StarkVerifier::FieldPair>») h1.length) :=
    repList_store_nil h1
  obtain ⟨extS, zv1, vb1, etS, hzv1, hvb1⟩ :=
    scan_vbool_lite_refines zeros hnc hlen
      (repSysNodes_mono extInit hns) hdag (repOptAffList_mono extInit hav)
      (repNatList_mono extInit hzs) hz16 hnF hnF escan
  obtain ⟨rfl, rfl⟩ := tuple2 etS
  refine ⟨(extInit.trans extS).trans ((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)),
    _, _, _, _, _, _, rfl,
    repNatList_mono ((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)) hzv1,
    repNatList_mono ((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _)) hvb1,
    repFieldPairList_mono (extS.trans ((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _))) hnFP,
    repFieldPairList_mono (extS.trans ((Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _))) hnFP,
    repZwoAffList_mono (Heap.Extends.snoc _ _) (repList_store_nil _),
    repList_store_nil _⟩

end Refine.StarkVerifier
